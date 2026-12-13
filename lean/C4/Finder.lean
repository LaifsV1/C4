import C4.Bouncer

/-!
# Finding non-halting certificates

Unverified search: everything here only proposes certificates, which `checkCert` verifies.
Ported from the Python provers. Three strategies, tried in order:

* one parameter: counters `a + b·x` at a loop head, mapped to `x ↦ gc + ge·x`;
* two parameters (with tied components): counters affine in `(x, y)`, the map solved from the
  symbolic run;
* residue classes: one growing counter `M·y + c`, a family of patterns closed under the map.
-/

namespace C4
open Cmd

/-- Index of the `]` matching the `[` at `i` (or `p.length`). -/
def closeOf (p : List Cmd) (i : Nat) : Nat :=
  go (p.drop (i + 1)) (i + 1) 0
where
  go : List Cmd → Nat → Nat → Nat
    | [], j, _ => j
    | T :: r, j, d => go r (j + 1) (d + 1)
    | J :: r, j, d => if d = 0 then j else go r (j + 1) (d - 1)
    | _ :: r, j, d => go r (j + 1) d

def regs (s : SConf) : List Lin := [s.r1, s.r2, s.r3, s.r4]

/-- A template super-iteration of the loop at `s.pos`: number of steps, end state, and for each
zero-sensitive step the current counter and its index in the start frame. -/
def template (Mx My : Int) (p : List Cmd) (s : SConf) (returns : Nat) (sameRot : Bool)
    (limit : Nat) : Option (Nat × SConf × List (Lin × Nat)) :=
  go limit 0 0 0 s []
where
  go : Nat → Nat → Nat → Nat → SConf → List (Lin × Nat) → Option (Nat × SConf × List (Lin × Nat))
    | 0, _, _, _, _, _ => none
    | f + 1, steps, rot, rets, cur, obs =>
      let L := s.pos; let close := closeOf p L
      if steps > 0 && cur.pos == L then
        let rets := if rot % 4 == 0 then rets + 1 else rets
        if rot % 4 == 0 && rets == returns then some (steps, cur, obs.reverse)
        else if sameRot && rot % 4 != 0 then none
        else stepIt f steps rot rets cur obs
      else if cur.pos > close || cur.pos < L then none
      else stepIt f steps rot rets cur obs
  stepIt (f steps rot rets : Nat) (cur : SConf) (obs : List (Lin × Nat)) :
      Option (Nat × SConf × List (Lin × Nat)) :=
    match (zipAt p cur.pos).1 with
    | [] => none
    | cmd :: _ =>
      let obs := if cmd == D || cmd == T || cmd == J then (cur.r1, rot % 4) :: obs else obs
      match sstep (outer Mx My) p cur with
      | none => none
      | some nxt => go f (steps + 1) (if cmd == N then rot + 1 else rot) rets nxt obs

def getD4 (D : Vec4) : Nat → Int
  | 0 => D.1 | 1 => D.2.1 | 2 => D.2.2.1 | _ => D.2.2.2

/-- One candidate acceleration of the loop at `s.pos` using a template of `rets` returns. -/
def accelWith (Mx My : Int) (p : List Cmd) (s : SConf) (sameRot : Bool) (rets : Nat) :
    Option (Move × SConf × Int × Int × Int) :=
    match template Mx My p s rets sameRot 4000 with
    | none => none
    | some (L, e, obs) =>
      let rs := regs s; let re := regs e
      if (rs.zip re).any (fun (a, b) => a.bx != b.bx || a.bY != b.bY || a.bt != 0 || b.bt != 0)
      then none else
      let dl := (rs.zip re).map fun (a, b) => b.c - a.c
      let D : Vec4 := (dl[0]!, dl[1]!, dl[2]!, dl[3]!)
      -- a counter seen at exactly zero must not change, or the template is no real period
      if obs.any (fun (v, i) => v == Lin.zero && getD4 D i != 0) then none else
      let ks : List (Option (Int × Int × Int)) := obs.filterMap fun (v, i) =>
        let d := getD4 D i
        if d < 0 then
          let q := -d
          if v.bx % q == 0 && v.bY % q == 0 then some (some ((v.c - 1) / q + 1, v.bx / q, v.bY / q))
          else some none
        else none
      if ks.isEmpty || ks.any Option.isNone then none else
      let ks := ks.filterMap id
      let lt (a b : Int × Int × Int) : Bool :=
        a.2.1 < b.2.1 || (a.2.1 == b.2.1 && (a.2.2 < b.2.2 || (a.2.2 == b.2.2 && a.1 < b.1)))
      let k := ks.foldl (fun best k => if lt k best then k else best) ks.head!
      if accelOK Mx My p s L D k.1 k.2.1 k.2.2 then
        some (.accel L D k.1 k.2.1 k.2.2, jump s D k.1 k.2.1 k.2.2, k)
      else none

/-- Try to accelerate the loop at `s.pos`: prefer a jump count that grows with the parameters;
a constant count is only worth it if it is at least 2. -/
def tryAccel (Mx My : Int) (p : List Cmd) (s : SConf) (sameRot : Bool) : Option (Move × SConf) :=
  let cands := [1, 2, 3, 4].filterMap (accelWith Mx My p s sameRot)
  match cands.find? (fun c => c.2.2.2.1 != 0 || c.2.2.2.2 != 0) with
  | some c => some (c.1, c.2.1)
  | none =>
    match cands.find? (fun c => c.2.2.1 ≥ 2) with
    | some c => some (c.1, c.2.1)
    | none => none

/-- Choose an acceleration at `s`, if the loop there may be skipped. -/
def accelHere (Mx My : Int) (p : List Cmd) (head : Nat) (smode : Bool) (steps : Nat) (s : SConf) :
    Option (Move × SConf) :=
  match (zipAt p s.pos).1 with
  | T :: _ =>
    if s.r1 == Lin.zero then none
    else if s.pos == head then (if smode && steps > 0 then tryAccel Mx My p s true else none)
    else if s.pos < head && head ≤ closeOf p s.pos then none
    else tryAccel Mx My p s false
  | _ => none

/-- Plan moves from `P` to exactly `target`. -/
def plan (Mx My : Int) (p : List Cmd) (P target : SConf) (smode : Bool) (fuel : Nat) :
    Option (List Move) :=
  go fuel P [] 0 false
where
  go : Nat → SConf → List Move → Nat → Bool → Option (List Move)
    | 0, _, _, _, _ => none
    | f + 1, s, ms, steps, justAcc =>
      if steps > 0 && s == target then some ms.reverse else
      match (if justAcc then none else accelHere Mx My p P.pos smode steps s) with
      | some (mv, s') => go f s' (mv :: ms) steps true
      | none =>
        match sstep (outer Mx My) p s with
        | none => none
        | some s' => go f s' (.step :: ms) (steps + 1) false

/-- Plan moves from `P` until the next arrival at its loop head with the same rotation (in
`smode`: the first such arrival right after a different rotation). -/
def planStop (Mx My : Int) (p : List Cmd) (P : SConf) (smode : Bool) (fuel : Nat) :
    Option (List Move × SConf) :=
  go fuel P [] 0 false 0 0
where
  go : Nat → SConf → List Move → Nat → Bool → Nat → Nat → Option (List Move × SConf)
    | 0, _, _, _, _, _, _ => none
    | f + 1, s, ms, steps, justAcc, rot, lastRot =>
      let atHead := steps > 0 && s.pos == P.pos && !justAcc
      if atHead && rot % 4 == 0 && (!smode || lastRot % 4 != 0) then some (ms.reverse, s) else
      let lastRot := if atHead then rot else lastRot
      match (if justAcc then none else accelHere Mx My p P.pos smode steps s) with
      | some (mv, s') => go f s' (mv :: ms) steps true rot lastRot
      | none =>
        match (zipAt p s.pos).1, sstep (outer Mx My) p s with
        | cmd :: _, some s' =>
          go f s' (.step :: ms) (steps + 1) false (if cmd == N then rot + 1 else rot) lastRot
        | _, _ => none

/-- Concrete run, recording arrivals at `[`: (time, pos, rotation, counters, rotation changed). -/
def arrivals (p : List Cmd) (limit : Nat) : List (Nat × Nat × Nat × List Nat × Bool) :=
  go limit 0 0 (init p) [] []
where
  go : Nat → Nat → Nat → Config → List (Nat × Nat) → List (Nat × Nat × Nat × List Nat × Bool) →
      List (Nat × Nat × Nat × List Nat × Bool)
    | 0, _, _, _, _, acc => acc.reverse
    | f + 1, t, rot, c, lastRot, acc =>
      match c.new with
      | [] => acc.reverse
      | cmd :: _ =>
        let pos := c.old.length
        let (acc, lastRot) :=
          if cmd == T then
            let changed := match lastRot.lookup pos with | some r => r != rot % 4 | none => true
            ((t, pos, rot % 4, [c.r1, c.r2, c.r3, c.r4], changed) :: acc,
             (pos, rot % 4) :: lastRot.filter (·.1 != pos))
          else (acc, lastRot)
        go f (t + 1) (if cmd == N then rot + 1 else rot) (step c) lastRot acc

def divisors (g : Nat) : List Nat := (List.range 64).filterMap fun k =>
  if k + 1 ≤ g && g % (k + 1) == 0 then some (k + 1) else none

abbrev Arr := Nat × Nat × Nat × List Nat × Bool

/-- The arrival sequences to try: per (position, rotation), all arrivals or rotation-change ones. -/
def sequences (arr : List Arr) : List (Nat × Bool × List Arr) := Id.run do
  let keys := (arr.map fun a => (a.2.1, a.2.2.1)).eraseDups
  let mut out := []
  for (pos, rot) in keys do
    let all := arr.filter fun a => a.2.1 == pos && a.2.2.1 == rot
    out := out ++ [(pos, true, all.filter (·.2.2.2.2)), (pos, false, all)]
  return out

def mkP (pos : Nat) (ls : List Lin) : SConf := ⟨ls[0]!, ls[1]!, ls[2]!, ls[3]!, pos⟩

/-- Strategy 1: one parameter. -/
def findOne (p : List Cmd) (arr : List Arr) : Option Cert := Id.run do
  for (pos, smode, seq) in sequences arr do
    if seq.length < 3 then continue
    let n := seq.length
    for j in (List.range (min 12 (n - 2))).map (fun i => n - 3 - i) do
      let (t1, _, _, s1, _) := seq[j]!
      let (_, _, _, s2, _) := seq[j + 1]!
      let (_, _, _, s3, _) := seq[j + 2]!
      let d : List Int := (s2.zip s1).map fun ((a : Nat), (b : Nat)) => (a : Int) - (b : Int)
      if d.any (· < 0) || d.all (· == 0) then continue
      let g : Nat := d.foldl (fun (g : Nat) (x : Int) => Nat.gcd g x.toNat) 0
      for kk in divisors g do
        let b : List Int := d.map fun (x : Int) => x / (g : Int) * (kk : Int)
        let x1 := ((s1.zip b).filterMap fun (v, bi) => if bi > 0 then some ((v : Int) / bi) else none).foldl min (1000000000 : Int)
        let a := (s1.zip b).map fun (v, bi) => (v : Int) - x1 * bi
        let P := mkP pos ((a.zip b).map fun (ai, bi) => ⟨ai, bi, 0, 0⟩)
        let xOf (s : List Nat) : Option Int :=
          let xs := ((s.zip (a.zip b)).filterMap fun (v, ai, bi) =>
            if bi > 0 then some (((v : Int) - ai) / bi) else none)
          match xs with
          | x :: _ => if (s.zip (a.zip b)).all (fun (v, ai, bi) => (v : Int) == ai + bi * x) then some x else none
          | [] => none
        match xOf s1, xOf s2, xOf s3 with
        | some x1', some x2, some x3 =>
          let gs : List (Int × Int) :=
            (if x3 - x2 == x2 - x1' then [(x2 - x1', 1)] else []) ++
            (if x2 - x1' != 0 && (x3 - x2) % (x2 - x1') == 0 then
              let e := (x3 - x2) / (x2 - x1'); [(x2 - e * x1', e)] else [])
          for (gc, ge) in gs do
            let gm : AMap := ⟨(gc, ge, 0), (0, 0, 0)⟩
            match plan x1' 0 p P (subst P gm) smode 20000 with
            | some ms =>
              let c : Cert := ⟨[⟨P, x1', 0, 0, gm, ms⟩], 0, x1', 0, t1⟩
              if checkCert p c then return some c
            | none => pure ()
        | _, _, _ => pure ()
  return none

/-- Strategy 2: up to two parameters, with tied components. -/
def findTwo (p : List Cmd) (arr : List Arr) : Option Cert := Id.run do
  for (pos, smode, full) in sequences arr do
    for stride in [1, 2, 3, 4] do
      for off in List.range stride do
        let idx := (List.range full.length).filter fun i => (full.length - 1 - i) % stride == off
        let seq := idx.map fun i => full[i]!
        if seq.length < 3 then continue
        let recent := seq.drop (seq.length - 3)
        let col (i : Nat) : List Int := recent.map fun a => ((a.2.2.2.1[i]! : Nat) : Int)
        let V := (List.range 4).filter fun i => (col i).eraseDups.length > 1
        if V.isEmpty then continue
        -- tie components affine in an earlier parameter
        let mut params : List Nat := []
        let mut ties : List (Nat × Nat × Int × Int) := []
        for i in V do
          let mut tied := false
          for j in params do
            let xs := col j; let ys := col i
            if xs[1]! == xs[0]! then continue
            let num := ys[1]! - ys[0]!; let den := xs[1]! - xs[0]!
            if num % den != 0 then continue
            let al := num / den; let be := ys[0]! - al * xs[0]!
            if (xs.zip ys).all (fun (x, y) => y == al * x + be) then
              ties := (i, j, al, be) :: ties; tied := true; break
          if !tied then params := params ++ [i]
        if params.length > 2 then continue
        let k := params.length
        let scaleSets : List (List Int) :=
          if k == 1 then [[1], [2], [4]] else
          [1, 2, 4].flatMap fun s1 => [1, 2, 4].map fun s2 => [s1, s2]
        for sc in scaleSets do
          for bi in (List.range (seq.length - 2)).map (fun i => seq.length - 2 - i) do
            let (t0, _, _, s0n, _) := seq[bi]!
            let s0 : List Int := s0n.map (fun (v : Nat) => (v : Int))
            let pidx (i : Nat) : Option Nat := params.findIdx? (· == i)
            let xs : List Int := (List.range k).map fun j => s0[params[j]!]! / sc[j]!
            let aOf (i : Nat) : Int := match pidx i with
              | some j => s0[i]! - sc[j]! * xs[j]!
              | none => s0[i]!
            let linOf (i : Nat) : Lin :=
              match pidx i with
              | some j => if j == 0 then ⟨aOf i, sc[0]!, 0, 0⟩ else ⟨aOf i, 0, sc[1]!, 0⟩
              | none =>
                match ties.find? (·.1 == i) with
                | some (_, jj, al, be) =>
                  match pidx jj with
                  | some j =>
                    let c := al * aOf jj + be
                    if j == 0 then ⟨c, al * sc[0]!, 0, 0⟩ else ⟨c, 0, al * sc[1]!, 0⟩
                  | none => ⟨s0[i]!, 0, 0, 0⟩
                | none => ⟨s0[i]!, 0, 0, 0⟩
            let P := mkP pos ((List.range 4).map linOf)
            let Mx := xs[0]!; let My := if k == 2 then xs[1]! else 0
            let want : Config := ⟨s0n[0]!, s0n[1]!, s0n[2]!, s0n[3]!, (zipAt p pos).1, (zipAt p pos).2, [], []⟩
            if conc p Mx My 0 P != want then continue
            match planStop Mx My p P smode 30000 with
            | none => continue
            | some (ms, rn) =>
              -- solve the map from the parameter components
              let gOf (j : Nat) : Option (Int × Int × Int) :=
                let l := (regs rn)[params[j]!]!
                let a := aOf params[j]!; let s := sc[j]!
                if (l.c - a) % s == 0 && l.bx % s == 0 && l.bY % s == 0 then
                  some ((l.c - a) / s, l.bx / s, l.bY / s) else none
              let gx := gOf 0
              let gy : Option (Int × Int × Int) := if k == 2 then gOf 1 else some (0, 0, 0)
              match gx, gy with
              | some gx, some gy =>
                let gm : AMap := ⟨gx, gy⟩
                let c : Cert := ⟨[⟨P, Mx, My, 0, gm, ms⟩], 0, Mx, My, t0⟩
                if checkCert p c then return some c
              | _, _ => pure ()
  return none

/-- Strategy 3: residue classes of one growing counter. -/
def findResidue (p : List Cmd) (arr : List Arr) : Option Cert := Id.run do
  for (pos, smode, seq) in sequences arr do
    if seq.length < 4 then continue
    let (t0, _, _, base, _) := seq[seq.length - 2]!
    let i := (List.range 4).foldl (fun b j => if base[j]! > base[b]! then j else b) 0
    for M in [2, 3, 4, 5, 6, 8, 9, 12, 16, 27] do
      let L : Int := (base[i]! : Int) / M
      let mkPat (c : Int) (consts : List Int) : SConf :=
        mkP pos ((List.range 4).map fun j => if j == i then ⟨c, M, 0, 0⟩ else ⟨consts[j]!, 0, 0, 0⟩)
      let baseI : List Int := base.map fun (v : Nat) => (v : Int)
      let key0 : Int × List Int := (baseI[i]! % M, baseI.set i 0)
      let mut keys : List (Int × List Int) := [key0]
      let mut pats : List Pat := []
      let mut ok := true
      let mut k := 0
      while k < keys.length && k < 60 && ok do
        let (c, consts) := keys[k]!
        let P := mkPat c consts
        match planStop L 0 p P smode 30000 with
        | none => ok := false
        | some (ms, rn) =>
          let rl := regs rn
          if (List.range 4).any (fun j => j != i && (rl[j]!.bx != 0 || rl[j]!.bY != 0)) then ok := false
          else
            let l := rl[i]!
            if l.bY != 0 || l.bx % M != 0 || l.bx < M then ok := false
            else
              let c2 := l.c % M
              let key := (c2, (List.range 4).map fun j => if j == i then (0 : Int) else rl[j]!.c)
              let idx := match keys.findIdx? (· == key) with
                | some ix => ix
                | none => keys.length
              if idx == keys.length then keys := keys ++ [key]
              let gm : AMap := ⟨((l.c - c2) / M, l.bx / M, 0), (0, 0, 0)⟩
              pats := pats ++ [⟨P, L, 0, idx, gm, ms⟩]
        k := k + 1
      if ok && pats.length == keys.length then
        let c : Cert := ⟨pats, 0, (base[i]! : Int) / M, 0, t0⟩
        if checkCert p c then return some c
  return none

def bouncer (p : List Cmd) : Bool :=
  let arr := arrivals p 100000
  (match findOne p arr with | some c => checkCert p c | none => false) ||
  (match findTwo p (arrivals p 300000) with | some c => checkCert p c | none => false) ||
  (match findResidue p (arrivals p 1000000) with | some c => checkCert p c | none => false)

theorem bouncer_sound {p : List Cmd} (h : bouncer p = true) : ∀ k, ¬ halted (iter k (init p)) := by
  simp only [bouncer, Bool.or_eq_true] at h
  rcases h with (h | h) | h <;> (split at h <;> first | exact checkCert_sound h | simp at h)

end C4
