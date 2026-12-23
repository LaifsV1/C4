import Guards.VirtualStep

namespace Virtual
open Indirect (Code)
open Indirect.Op
open Mixed (MState mstep iterate)

variable {m i : Nat} {p : Code} {g : Prog}

-- The leading run of turns gets two instructions shorter on each pass.
-- When the address reaches 2*N, it skips the first + as well.
theorem warm (h : Built p m g) (i : Nat) (hi : i < rounds g.length) :
    Path p (2*i,2*i,i*m) (2*(i+1),2*(i+1),(i+1)*m) := by
  let n := rounds g.length
  have pm := h.scale.pos
  have big := h.scale.big
  have l := (space h.scale).2
  have b : Has p 0 (boot g.length m) := h.code.1
  obtain ⟨r,e⟩ := b.skip (n := 2*i)
  rw [Nat.zero_add] at e
  have pre : turns (2*n-1) = turns (2*i) ++ turns (2*(n-1-i)) ++ [turn] := by
    have ht : 2*n-1 = 2*i+2*(n-1-i)+1 := by unfold n; omega
    rw [ht,turns,turns,turns,← List.replicate_append_replicate]
    rw [List.replicate_append_replicate (n := 2*i)]; rfl
  have preEq : boot g.length m = turns (2*i) ++
      (turns (2*(n-1-i)) ++ [turn] ++ plus m ++ [turn] ++ plus 2 ++ [jump]) := by
    unfold boot
    unfold n at *; simp only [pre,List.append_assoc]
  rw [preEq,List.drop_left' (by simp [turns] : (turns (2*i)).length = 2*i)] at e
  apply Path.one
  have lim : 2*(i+1) < m*m := by
    have := (space h.scale).1
    omega
  simp only [step,e,h.len,List.append_assoc,even,adds,List.cons_append,List.nil_append,
    scan,← Nat.succ_mul,← Nat.mul_succ,Nat.mod_eq_of_lt lim]

theorem startup (h : Built p m g) : Path p (0,0,0) (entry m 0 0 0) := by
  have hr : 128 ≤ rounds g.length := by unfold rounds; omega
  have pm := h.scale.pos
  have runup (j : Nat) (pos : 0 < j) (le : j ≤ rounds g.length) :
      Path p (0,0,0) (2*j,2*j,j*m) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj : j = 0
      · subst j; simpa using warm h 0 (by omega)
      · exact (ih (by omega) (by omega)).trans (warm h j le)
  refine (runup _ (by omega) (Nat.le_refl _)).trans ?_
  have b : Has p 0 (boot g.length m) := h.code.1
  obtain ⟨r,e⟩ := b.skip (n := 2*rounds g.length)
  rw [Nat.zero_add] at e
  have split : boot g.length m = (turns (2*rounds g.length-1) ++ [inc]) ++
      (plus (m-1) ++ [turn] ++ plus 2 ++ [jump]) := by
    have eq : plus m = inc :: plus (m-1) := by
      exact (congrArg plus (show m = (m-1)+1 by omega)).trans (List.replicate_succ ..)
    simp only [boot,eq,List.append_assoc,List.cons_append,List.nil_append]
  rw [split,List.drop_left' (by simp [turns]; omega :
    (turns (2*rounds g.length-1) ++ [inc]).length = 2*rounds g.length)] at e
  let a := start g.length m
  have hl : a < m*m := (space h.scale).2
  refine Path.trans (v := (a,a,2*rounds g.length + m - 1)) (.one ?_) (.one ?_)
  · simp only [step,e,h.len,List.append_assoc,adds,List.cons_append,List.nil_append,scan]
    unfold a start at *
    rw [Nat.mod_eq_of_lt hl,show 2*rounds g.length+(m-1) = 2*rounds g.length+m-1 by omega]
  · have hh : Has p (start g.length m) (init g.length m) := h.code.2.2.2.2.1
    obtain ⟨r',e'⟩ := hh
    have hs := siteOK h.scale (Nat.zero_le g.length)
    have bound := (siteBounds (m := m) (Nat.zero_le g.length)).2
    have eq : a - (a-site m 0) = site m 0 := by unfold a start; omega
    simp only [step,a,e',h.len,init,List.append_assoc,subs,List.cons_append,List.nil_append,
      scan,eq,Nat.sub_self,Nat.mod_eq_of_lt hs.2,entry,val,Nat.zero_mul,Nat.zero_add]


-- The register operated on by the next source instruction is always
-- the second counter at entry. Return code exchanges roles as needed.
def encode (g : Prog) (m : Nat) (s : MState) :=
  entry m s.1 (Mixed.reg (orient g s.1) s) (Mixed.reg (!(orient g s.1)) s)

def Link (p : Code) (g : Prog) (m : Nat) (s : MState) (u : St) :=
  if g.length ≤ s.1 then Halts p u else u = encode g m s

theorem update {s : MState} {a : Mixed.Ins} (ha : g[s.1]? = some a) :
    let x := Mixed.reg (reg a) s
    let y := Mixed.reg (!(reg a)) s
    let q := dest a (branch a x)
    (mstep g s).1 = q ∧
    encode g m (mstep g s) =
      (if reg a != orient g q then entry m q y (changed a x)
       else entry m q (changed a x) y) := by
  obtain ⟨i,u,v⟩ := s
  change g[i]? = some a at ha
  cases a with
  | inc r q =>
    cases r <;> cases h : orient g q <;>
      simp [encode,mstep,ha,Mixed.setReg,Mixed.reg,reg,dest,changed,h]
  | dec r q z =>
    cases r <;> cases hq : orient g q <;> cases hz : orient g z <;>
      simp [encode,mstep,ha,Mixed.setReg,Mixed.reg,reg,dest,branch,changed] <;>
      split <;> simp_all

theorem simulation (h : Built p m g) {s : MState} {u : St}
    (link : Link p g m s u) (live : s.1 < g.length) :
    ∃ v, Path p u v ∧ Link p g m (mstep g s) v := by
  simp only [Link,ite_eq_right (Nat.not_le.mpr live)] at link
  subst u
  let a := g[s.1]
  have ha : g[s.1]? = some a := List.getElem?_eq_getElem live
  have ea : orient g s.1 = reg a := by simp [orient,ha]
  let x := Mixed.reg (reg a) s
  let y := Mixed.reg (!(reg a)) s
  let z := branch a x
  let q := dest a z
  have d := dispatch h ha x y
  have upd := update (m := m) ha
  unfold encode
  rw [ea]
  by_cases hq : q < g.length
  · have r := resume h ha z (changed a x) y hq
    refine ⟨_,d.trans r,?_⟩
    unfold Link
    rw [upd.1,ite_eq_right (Nat.not_le.mpr hq)]
    exact upd.2.symm
  · refine ⟨_,d,?_⟩
    unfold Link
    rw [upd.1,ite_eq_left (Nat.le_of_not_gt hq)]
    exact finish h _ _ _ _ (ite_eq_right hq)


theorem link_iff (h : Built p m g) {s : MState} {u : St} (link : Link p g m s u) :
    Halts p u ↔ Mixed.Halts g s := by
  constructor
  · rintro ⟨n,stop⟩
    induction n using Nat.strongRecOn generalizing s u with
    | ind n ih =>
      by_cases endPC : g.length ≤ s.1
      · exact ⟨0,endPC⟩
      obtain ⟨v,path,next⟩ := simulation h link (Nat.lt_of_not_ge endPC)
      obtain ⟨k,lt,done⟩ := path.forward stop
      obtain ⟨j,hj⟩ := ih k lt next done
      exact ⟨j+1,hj⟩
  · rintro ⟨n,stop⟩
    induction n generalizing s u with
    | zero =>
      change g.length ≤ s.1 at stop
      simpa only [Link,ite_eq_left stop] using link
    | succ n ih =>
      by_cases endPC : g.length ≤ s.1
      · simpa only [Link,ite_eq_left endPC] using link
      obtain ⟨v,path,next⟩ := simulation h link (Nat.lt_of_not_ge endPC)
      exact path.back (ih next stop)

-- No input counters or control addresses need to be supplied externally.
theorem universal (g : Prog) :
    Halts (compile g) (0,0,0) ↔ Mixed.Halts g (0,0,0) := by
  by_cases ne : g = []
  · subst g
    exact iff_of_true ⟨0,.done rfl⟩ ⟨0,Nat.zero_le _⟩
  have h := built g ne
  have init := startup h
  have l : Link (compile g) g (size g.length) (0,0,0) (entry (size g.length) 0 0 0) := by
    simp [Link,ne,encode,Mixed.reg]
  rw [← link_iff h l]
  refine ⟨?_,init.back⟩
  rintro ⟨n,hn⟩
  obtain ⟨k,_,e⟩ := init.forward hn
  exact ⟨k,e⟩


-- Prepending one increment moves every old instruction and target by one.
def relocate : Mixed.Ins → Mixed.Ins
  | .inc r q => .inc r (q+1)
  | .dec r q z => .dec r (q+1) (z+1)

def prepend (r : Bool) (g : Prog) : Prog := .inc r 1 :: g.map relocate
def shift (s : MState) : MState := (s.1+1,s.2)

theorem commute (r : Bool) (g : Prog) (s : MState) :
    mstep (prepend r g) (shift s) = shift (mstep g s) := by
  obtain ⟨i,x,y⟩ := s
  simp only [mstep,prepend,shift,List.getElem?_cons_succ,List.getElem?_map]
  cases g[i]? with
  | none => rfl
  | some a =>
    cases a with
    | inc b => cases b <;> rfl
    | dec b =>
      cases b <;> simp [relocate,Mixed.reg,Mixed.setReg] <;> split <;> rfl

theorem prep (r : Bool) (g : Prog) (x y : Nat) :
    Mixed.Halts (prepend r g) (0,x,y) ↔
    Mixed.Halts g (0,if r then x else x+1,if r then y+1 else y) := by
  let s : MState := (0,if r then x else x+1,if r then y+1 else y)
  have e : mstep (prepend r g) (0,x,y) = shift s := by cases r <;> rfl
  have move (n : Nat) (v : MState) :
      iterate (prepend r g) n (shift v) = shift (iterate g n v) := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih => rw [iterate,commute,ih,iterate]
  have iffstep (n : Nat) :
      (prepend r g).length ≤ (iterate (prepend r g) (n+1) (0,x,y)).1 ↔
      g.length ≤ (iterate g n s).1 := by
    rw [iterate,e,move]
    simp [prepend,shift]
  constructor
  · rintro ⟨n,h⟩
    cases n with
    | zero => simp [iterate,prepend] at h
    | succ n => exact ⟨n,(iffstep n).mp h⟩
  · rintro ⟨n,h⟩
    exact ⟨n+1,(iffstep n).mpr h⟩

def seed (r : Bool) (g : Prog) : Nat → Prog
  | 0 => g
  | n+1 => prepend r (seed r g n)

theorem seed_spec (r : Bool) (g : Prog) (n x y : Nat) :
    Mixed.Halts (seed r g n) (0,x,y) ↔
    Mixed.Halts g (0,if r then x else x+n,if r then y+n else y) := by
  induction n generalizing x y with
  | zero => simp [seed]
  | succ n ih =>
    rw [seed,prep,ih]
    cases r <;> simp [Nat.add_assoc,Nat.add_comm 1]

def translate (g : Prog) (x y : Nat) := compile (seed false (seed true g y) x)

theorem reduction (g : Prog) (x y : Nat) :
    Halts (translate g x y) (0,0,0) ↔ Mixed.Halts g (0,x,y) := by
  simp [translate,universal,seed_spec]

theorem length (g : Prog) (ne : g ≠ []) :
    (compile g).length = size g.length * size g.length := (built g ne).len


-- Direct one-command rules, independent of the grouping into scans.
inductive Finishes (p : Code) : Code → Nat → Nat → Prop
  | endOfCode : Finishes p [] x y
  | add : Finishes p r (x+1) y → Finishes p (inc::r) x y
  | sub : Finishes p r (x-1) y → Finishes p (dec::r) x y
  | swap : Finishes p r y x → Finishes p (turn::r) x y
  | go : Finishes p (p.drop (x % p.length)) x y → Finishes p (jump::r) x y

private theorem expand (p r : Code) (x y : Nat)
    (h : ∀ t : St, scan p.length r x y = some t → Finishes p (p.drop t.1) t.2.1 t.2.2) :
    Finishes p r x y := by
  induction r generalizing x y with
  | nil => exact .endOfCode
  | cons a r ih =>
    cases a with
    | inc => exact .add (ih _ _ h)
    | dec => exact .sub (ih _ _ h)
    | turn => exact .swap (ih _ _ h)
    | jump => exact .go (h (x%p.length,x,y) rfl)

private theorem restart {p : Code} {s : St} :
    (∀ t, step p s = some t → Halts p t) → Halts p s := by
  intro h
  cases e : step p s with
  | none => exact ⟨0,.done e⟩
  | some t => exact (Path.one e).back (h t e)

theorem direct (p : Code) (x y : Nat) :
    Finishes p p x y ↔ Halts p (0,x,y) := by
  constructor
  · intro h
    apply restart
    change ∀ t, scan p.length p x y = some t → Halts p t
    suffices ∀ r a b, Finishes p r a b → ∀ t, scan p.length r a b = some t → Halts p t from
      this p x y h
    intro r a b f
    induction f with
    | endOfCode => simp [scan]
    | add _ ih | sub _ ih | swap _ ih => exact ih
    | go _ ih =>
      intro t e
      rw [scan] at e
      cases e
      exact restart ih
  · rintro ⟨n,h⟩
    suffices ∀ s : St, Stops p n s → Finishes p (p.drop s.1) s.2.1 s.2.2 from
      this _ h
    clear h
    intro s st
    induction st with
    | done e =>
      apply expand
      intro t ht
      rw [step,ht] at e
      contradiction
    | more e _ ih =>
      apply expand
      intro t ht
      rw [step,ht] at e
      cases e
      exact ih

theorem two_counters (g : Prog) (x y : Nat) :
    let code := translate g x y
    Finishes code code 0 0 ↔ Mixed.Halts g (0,x,y) :=
  (direct _ _ _).trans (reduction g x y)

end Virtual
