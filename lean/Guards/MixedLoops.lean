import Init

/- Machine and encoding adapted from LaifsV1/C4
   (8b26174), lean/counters/Counters/{Ring,Universal}.lean. -/
/-!
# Two counters with complementary guards

Check with lake build Guards from lean/ (Lean 4.36.0, standard library only).
The main results are universal and depthBound at the end of the file.
The Minsky model halts on any out-of-range program counter.
The target is structured syntax with inductive big-step semantics.
See branchRun for the one-shot property and dispatchRun for table selection.
-/
namespace Mixed

inductive Ins
  | inc (r : Bool) (q : Nat)          -- add 1 to register `r`, go to `q`
  | dec (r : Bool) (q z : Nat)        -- if register `r` is 0 go to `z`, else subtract 1 and go to `q`

/-- State, register `false`, register `true`. -/
abbrev MState := Nat × Nat × Nat

def reg (r : Bool) (s : MState) : Nat := if r then s.2.2 else s.2.1
def setReg (r : Bool) (v : Nat) (s : MState) : MState := if r then (s.1, s.2.1, v) else (s.1, v, s.2.2)

def mstep (prog : List Ins) (s : MState) : MState :=
  match prog[s.1]? with
  | none => s
  | some (.inc r q) => (q, (setReg r (reg r s + 1) s).2)
  | some (.dec r q z) => if reg r s = 0 then (z, s.2) else (q, (setReg r (reg r s - 1) s).2)

def pr (r : Bool) : Nat := if r then 3 else 2
def code (a b : Nat) : Nat := 2 ^ a * 3 ^ b
def enc (L : Nat) (s : MState) : Nat := (L + 1) * code s.2.1 s.2.2 + min s.1 L

def entry (prog : List Ins) (i : Nat) : Nat × Nat × Nat :=
  let L := prog.length
  let K := L + 1
  let t := i / K
  match prog[i % K]? with
  | none => (6 * K, i, 0)
  | some (.inc r q) => (6 * K * pr r, K * pr r * t + min q L, 1)
  | some (.dec r q z) =>
    if t % pr r = 0 then (6 * K / pr r, K * (t / pr r) + min q L, 1)
    else (6 * K, K * t + min z L, 1)

def table (prog : List Ins) : List (Nat × Nat × Nat) :=
  (List.range (6 * (prog.length + 1))).map (entry prog)

theorem code_even (a b : Nat) : code a b % 2 = 0 ↔ a ≠ 0 := by
  cases a with
  | zero =>
    have h : 3^b % 2 = 1 := by
      induction b with
      | zero => rfl
      | succ b ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    simp [code, h]
  | succ a => simp [code, Nat.pow_succ, Nat.mul_mod]

theorem code_three (a b : Nat) : code a b % 3 = 0 ↔ b ≠ 0 := by
  cases b with
  | zero =>
    have h : 2^a % 3 ≠ 0 := by
      induction a with
      | zero => decide
      | succ a ih => rw [Nat.pow_succ, Nat.mul_mod]; omega
    simpa [code] using h
  | succ b => simp [code, Nat.pow_succ, Nat.mul_mod]

theorem code_succ_left (a b : Nat) : code (a + 1) b = 2 * code a b := by simp [code, Nat.pow_succ]; ac_rfl
theorem code_succ_right (a b : Nat) : code a (b + 1) = 3 * code a b := by simp [code, Nat.pow_succ]; ac_rfl

/-- The table row for an encoded configuration, and what it does. -/
theorem enc_row (prog : List Ins) (s : MState) :
    ∃ h : enc prog.length s % (table prog).length < (table prog).length,
      ((table prog)[enc prog.length s % (table prog).length].2.2 = 0 ↔ prog.length ≤ s.1) ∧
      (s.1 < prog.length →
        (table prog)[enc prog.length s % (table prog).length].1 *
            (enc prog.length s / (table prog).length) +
          (table prog)[enc prog.length s % (table prog).length].2.1 =
          enc prog.length (mstep prog s)) := by
  obtain ⟨q, a, b⟩ := s
  have hm : (table prog).length = 6 * (prog.length + 1) := by simp [table]
  obtain ⟨x, hx⟩ : ∃ x, code a b = x := ⟨_, rfl⟩
  have hsK : min q prog.length < prog.length + 1 := by omega
  have hrem : (prog.length + 1) * (x % 6) + min q prog.length < 6 * (prog.length + 1) := by
    have : (prog.length + 1) * (x % 6) ≤ (prog.length + 1) * 5 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hn : enc prog.length (q, a, b) =
      6 * (prog.length + 1) * (x / 6) + ((prog.length + 1) * (x % 6) + min q prog.length) := by
    simp only [enc, hx]
    have := Nat.div_add_mod x 6
    calc (prog.length + 1) * x + min q prog.length
        = (prog.length + 1) * (6 * (x / 6) + x % 6) + min q prog.length := by rw [this]
      _ = _ := by grind
  have hdiv : enc prog.length (q, a, b) / (table prog).length = x / 6 := by
    rw [hm, hn, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrem]; simp
  have hmod : enc prog.length (q, a, b) % (table prog).length =
      (prog.length + 1) * (x % 6) + min q prog.length := by
    rw [hm, hn, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
  refine ⟨by rw [hmod, hm]; exact hrem, ?_⟩
  have hget : (table prog)[enc prog.length (q, a, b) % (table prog).length] =
      entry prog ((prog.length + 1) * (x % 6) + min q prog.length) := by
    have : ∀ i (h : i < (table prog).length), (table prog)[i] = entry prog i := by
      intro i h; simp [table]
    rw [this, hmod]
  have hi1 : ((prog.length + 1) * (x % 6) + min q prog.length) / (prog.length + 1) = x % 6 := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hsK]; simp
  have hi2 : ((prog.length + 1) * (x % 6) + min q prog.length) % (prog.length + 1) =
      min q prog.length := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsK]
  rw [hget, hdiv]
  simp only [entry, hi1, hi2]
  obtain ⟨u, hu⟩ : ∃ u, x / 6 = u := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, x % 6 = w := ⟨_, rfl⟩
  have hxuw : x = 6 * u + w := by omega
  have hw6 : w < 6 := by omega
  rw [hu, hw]
  by_cases hq : q < prog.length
  · rw [show min q prog.length = q by omega]
    have hsome : prog[q]? = some prog[q] := List.getElem?_eq_getElem hq
    rw [hsome]
    simp only [mstep, hsome]
    generalize prog[q] = ins
    refine ⟨?_, fun _ => ?_⟩
    · constructor
      · intro h; exfalso
        cases ins with
        | inc r q' => simp at h
        | dec r q' z => simp only at h; split at h <;> simp at h
      · intro h; omega
    · cases ins with
      | inc r q' =>
        cases r
        · simp only [enc, reg, setReg, pr, Bool.false_eq_true, ite_false, code_succ_left, hx, hxuw]
          grind
        · simp only [enc, reg, setReg, pr, ite_true, code_succ_right, hx, hxuw]
          grind
      | dec r q' z =>
        cases r
        · simp only [reg, setReg, pr, Bool.false_eq_true, ite_false]
          by_cases ha : a = 0
          · have hodd : x % 2 ≠ 0 := by rw [← hx]; intro h; exact (code_even a b).mp h ha
            rw [ite_eq_right (by omega), ite_eq_left ha]
            simp only [enc, hx, hxuw]
            grind
          · have hev : x % 2 = 0 := by rw [← hx]; exact (code_even a b).mpr ha
            rw [ite_eq_left (by omega), ite_eq_right ha]
            obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
            simp only [enc, Nat.succ_sub_one]
            have hx2 : x = 2 * code a' b := by rw [← hx, code_succ_left]
            have hcode : code a' b = 3 * u + w / 2 := by omega
            rw [hcode, show 6 * (prog.length + 1) / 2 = 3 * (prog.length + 1) by omega]; grind
        · simp only [reg, setReg, pr, ite_true]
          by_cases hb : b = 0
          · have hodd : x % 3 ≠ 0 := by rw [← hx]; intro h; exact (code_three a b).mp h hb
            rw [ite_eq_right (by omega), ite_eq_left hb]
            simp only [enc, hx, hxuw]
            grind
          · have hev : x % 3 = 0 := by rw [← hx]; exact (code_three a b).mpr hb
            rw [ite_eq_left (by omega), ite_eq_right hb]
            obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
            simp only [enc, Nat.succ_sub_one]
            have hx3 : x = 3 * code a b' := by rw [← hx, code_succ_right]
            have hcode : code a b' = 2 * u + w / 3 := by omega
            rw [hcode, show 6 * (prog.length + 1) / 3 = 2 * (prog.length + 1) by omega]; grind
  · rw [show min q prog.length = prog.length by omega, List.getElem?_eq_none (by omega)]
    simp; omega

/- A state lists the current counter first. The same syntax is interpreted
   twice. With repeatZero = false the zero guard is a one-armed conditional. -/
inductive P where
  | skip | inc | dec | swap
  | seq (p q : P)
  | loop (p : P)
  | zero (p : P)

open P
infixr:60 " ;; " => P.seq
abbrev State := Nat × Nat

inductive Run (repeatZero : Bool) : P → State → State → Prop where
  | nop : Run repeatZero skip s s
  | up : Run repeatZero inc (x,y) (x+1,y)
  | down : Run repeatZero dec (x,y) (x-1,y)
  | turn : Run repeatZero swap (x,y) (y,x)
  | both : Run repeatZero p s t → Run repeatZero q t u → Run repeatZero (p ;; q) s u
  | stop : Run repeatZero (loop p) (0,y) (0,y)
  | more : Run repeatZero p (x+1,y) t → Run repeatZero (loop p) t u →
      Run repeatZero (loop p) (x+1,y) u
  | bypass : Run repeatZero (zero p) (x+1,y) (x+1,y)
  | once : repeatZero = false → Run repeatZero p (0,y) t → Run repeatZero (zero p) (0,y) t
  | again : repeatZero = true → Run repeatZero p (0,y) t → Run repeatZero (zero p) t u →
      Run repeatZero (zero p) (0,y) u

variable {z : Bool} {p : P} {s t : State}

theorem uniqueRun (h : Run z p s t) : ∀ {u}, Run z p s u → t = u := by
  induction h <;> intro u hu <;> cases hu <;> grind

def plus : Nat → P
  | 0 => skip
  | n+1 => inc ;; plus n

theorem addRun (n x y : Nat) : Run z (plus n) (x,y) (x+n,y) := by
  induction n generalizing x with
  | zero => exact .nop
  | succ n ih =>
    rw [show x + (n+1) = x+1+n by omega]
    exact .both .up (ih _)

def transfer (a : Nat) := loop (dec ;; swap ;; plus a ;; swap)

theorem moveRun (a x y : Nat) : Run z (transfer a) (x,y) (0,y+a*x) := by
  induction x generalizing y with
  | zero => simp [transfer]; exact .stop
  | succ x ih =>
    rw [show y+a*(x+1) = y+a+a*x by rw [Nat.mul_succ]; omega]
    exact .more (.both .down (.both .turn (.both (addRun a y x) .turn))) (ih _)

abbrev Row := Nat × Nat × Nat
def value (e : Row) (q : Nat) := if e.2.2 = 0 then 0 else e.1*q + e.2.1

def branch (e : Row) (k : Nat) :=
  swap ;; transfer (if e.2.2 = 0 then 0 else e.1) ;; swap ;; transfer 1 ;;
  swap ;; plus (if e.2.2 = 0 then 0 else e.2.1) ;; swap ;; plus (2*k+1)

theorem branchRun (e : Row) (k q : Nat) :
    Run z (zero (branch e k)) (0,q) (2*k+1,value e q) := by
  have h : Run z (branch e k) (0,q) (2*k+1,value e q) := by
    unfold branch
    refine .both .turn (.both (moveRun ..) (.both .turn (.both (moveRun ..)
      (.both .turn (.both (addRun ..) (.both .turn ?_))))))
    have last := addRun (z := z) (2*k+1) 0 (value e q)
    by_cases hc : e.2.2 = 0 <;> simp [value,hc] at last ⊢ <;> exact last
  cases z
  · exact .once rfl h
  · exact .again rfl h .bypass

/- Each block consumes two units. The selected branch supplies exactly
   enough units to get through the remaining decrements. -/
def scan : List Row → P
  | [] => skip
  | e::es => dec ;; zero (branch e es.length) ;; dec ;; scan es

theorem skipScan (es : List Row) (x y : Nat) :
    Run z (scan es) (2*es.length+x,y) (x,y) := by
  induction es with
  | nil => simp [scan]; exact .nop
  | cons e es ih =>
    rw [show 2*(e::es).length+x = 2*es.length+x+1+1 by simp; omega]
    exact .both .down (.both .bypass (.both .down ih))

theorem selectRow (es : List Row) (r y : Nat) (hr : r < es.length) :
    Run z (scan es) (2*r+1,y) (0,value es[r] y) := by
  induction es generalizing r with
  | nil => simp at hr
  | cons e es ih =>
    cases r with
    | zero =>
      have h := skipScan (z := z) es 0 (value e y)
      rw [Nat.add_zero] at h
      exact .both .down (.both (branchRun e es.length y) (.both .down h))
    | succ r =>
      rw [show 2*(r+1)+1 = 2*r+1+1+1 by omega]
      exact .both .down (.both .bypass (.both .down (ih r (by simpa using hr))))

/- After transfer and increment the current counter is 2*n+1.
Each full sweep subtracts twice the modulus and increments the other
counter. The last sweep selects the residue and adds one to the output.
The trailing swap and decrement remove that extra unit. -/
def sweep (es : List Row) := scan es ;; swap ;; inc ;; swap

theorem divideRun (es : List Row) (q r y : Nat) (hr : r < es.length) :
    Run z (loop (sweep es)) (2*(es.length*q+r)+1,y) (0,value es[r] (y+q)+1) := by
  induction q generalizing y with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    exact .more (.both (selectRow es r y hr) (.both .turn (.both .up .turn))) .stop
  | succ q ih =>
    have h := skipScan (z := z) es (2*(es.length*q+r)+1) y
    rw [show 2*es.length+(2*(es.length*q+r)+1) = 2*(es.length*(q+1)+r)+1 by
      rw [Nat.mul_succ]; omega] at h
    rw [show y+(q+1) = y+1+q by omega]
    exact .more (.both h (.both .turn (.both .up .turn))) (ih _)

def dispatch (es : List Row) :=
  transfer 2 ;; swap ;; inc ;; loop (sweep es) ;; swap ;; dec

theorem dispatchRun (es : List Row) (n : Nat) (h : n % es.length < es.length) :
    Run z (dispatch es) (n,0) (value es[n % es.length] (n / es.length),0) := by
  have hd := divideRun (z := z) es (n / es.length) (n % es.length) 0 h
  rw [Nat.div_add_mod, Nat.zero_add] at hd
  have ht := moveRun (z := z) 2 n 0
  rw [Nat.zero_add] at ht
  exact .both ht (.both .turn (.both .up (.both hd (.both .turn .down))))

def encoded (prog : List Ins) (v : MState) : State := (enc prog.length v, 0)
def body (prog : List Ins) := dispatch (table prog)

theorem encodedPos (prog : List Ins) (v : MState) : 0 < enc prog.length v := by
  have h := Nat.mul_pos (Nat.succ_pos prog.length)
    (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := v.2.1))
      (Nat.pow_pos (by decide : 0 < 3) (n := v.2.2)))
  unfold enc code
  exact Nat.add_pos_left h _

theorem simulate (prog : List Ins) (v : MState) :
    Run z (body prog) (encoded prog v)
      (if prog.length ≤ v.1 then (0,0) else encoded prog (mstep prog v)) := by
  obtain ⟨h,halt,next⟩ := enc_row prog v
  have d := dispatchRun (z := z) (table prog) (enc prog.length v) h
  unfold value at d
  by_cases hv : prog.length ≤ v.1
  · rw [ite_eq_left hv]
    rw [ite_eq_left (halt.mpr hv)] at d
    exact d
  · rw [ite_eq_right hv]
    rw [ite_eq_right (mt halt.mp hv), next (by omega)] at d
    exact d

def iterate (prog : List Ins) : Nat → MState → MState
  | 0,v => v
  | n+1,v => iterate prog n (mstep prog v)

def Halts (prog : List Ins) (v : MState) := ∃ n, prog.length ≤ (iterate prog n v).1

theorem enter {v w : State} (h : 0 < v.1) (b : Run z p v w)
    (tail : Run z (loop p) w t) : Run z (loop p) v t := by
  obtain ⟨_|x,y⟩ := v
  · simp at h
  · exact .more b tail

theorem forward (prog : List Ins) (v : MState) (h : Halts prog v) :
    Run z (loop (body prog)) (encoded prog v) (0,0) := by
  obtain ⟨n,hn⟩ := h
  induction n generalizing v with
  | zero =>
    change prog.length ≤ v.1 at hn
    have d := simulate (z := z) prog v
    rw [ite_eq_left hn] at d
    exact enter (encodedPos prog v) d .stop
  | succ n ih =>
    have d := simulate (z := z) prog v
    apply enter (encodedPos prog v) d
    split
    · exact .stop
    · exact ih _ hn

theorem backward (prog : List Ins) (h : Run z p s t) :
    p = loop (body prog) → ∀ v, s = encoded prog v → Halts prog v := by
  induction h with
  | stop =>
    intro _ v he
    have := encodedPos prog v
    simp [encoded] at he
    omega
  | more b tail _ ih =>
    intro he v hv
    cases he
    have d := simulate (z := z) prog v
    rw [← hv] at d
    by_cases halt : prog.length ≤ v.1
    · exact ⟨0,halt⟩
    rw [ite_eq_right halt] at d
    obtain ⟨n,hn⟩ := ih rfl (mstep prog v) (uniqueRun b d)
    exact ⟨n+1,hn⟩
  | _ => intro he; cases he

def compile (prog : List Ins) (a b : Nat) :=
  plus (enc prog.length (0,a,b)) ;; loop (body prog)

/-- true uses while-zero, false uses if-zero. Both start with two zero counters. -/
theorem universal (z : Bool) (prog : List Ins) (a b : Nat) :
    (∃ t, Run z (compile prog a b) (0,0) t) ↔ Halts prog (0,a,b) := by
  have init := addRun (z := z) (enc prog.length (0,a,b)) 0 0
  rw [Nat.zero_add] at init
  constructor
  · rintro ⟨t,h⟩
    cases h with
    | both pre rest => exact backward prog rest rfl _ (uniqueRun pre init)
  · intro h
    exact ⟨(0,0), .both init (forward prog _ h)⟩

def depth : P → Nat
  | .seq a b => max (depth a) (depth b)
  | .loop b | .zero b => depth b + 1
  | _ => 0

@[simp] theorem plusDepth (n : Nat) : depth (plus n) = 0 := by
  induction n <;> simp_all [plus,depth]

theorem scanDepth (es : List Row) : depth (scan es) ≤ 2 := by
  induction es <;> simp_all [scan,depth,branch,transfer]

theorem depthBound (prog : List Ins) (a b : Nat) :
    depth (compile prog a b) ≤ 4 := by
  have := scanDepth (table prog)
  simp [compile,body,dispatch,transfer,sweep,depth]
  omega

/-- A decision procedure on the compiled fragment would decide Minsky halting.
    Computability of a proposed algorithm is external to this implication. -/
theorem transferDecision (z : Bool) (test : P → Bool)
    (correct : ∀ p, depth p ≤ 4 → (test p = true ↔ ∃ t, Run z p (0,0) t))
    (prog : List Ins) (a b : Nat) :
    test (compile prog a b) = true ↔ Halts prog (0,a,b) :=
  (correct _ (depthBound prog a b)).trans (universal z prog a b)

end Mixed
