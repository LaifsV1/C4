import Guards.MixedLoops

/-!
# Deciding halting with only while-zero loops

For a body a, a terminating loop entered at (0,y) needs at most
max (bound a) y + 1 passes. See decreases and shorten.
-/

namespace Mixed
open P

/- Zero-only programs. A large output can be traced to a positive input.
   Raising that input replays the run and raises only the selected output. -/
def onlyZero : P → Bool
  | .seq a b => onlyZero a && onlyZero b
  | .loop _ => false
  | .zero b => onlyZero b
  | _ => true

/-- Upper bound on growth along a lifted input, independent of iteration counts. -/
def cost : P → Nat
  | .seq a b => cost a + cost b
  | .zero b => cost b
  | _ => 1

/-- Output threshold above which the lifting lemma applies. -/
def bound : P → Nat
  | .seq a b => bound a + bound b + cost b
  | .zero b => bound b + cost b
  | _ => 1

def read (s : State) (i : Bool) := if i then s.2 else s.1
def bump (s : State) (i : Bool) (d : Nat) : State :=
  if i then (s.1, s.2+d) else (s.1+d, s.2)

def Lifts (p : P) (s t : State) : Prop :=
  ∀ i, bound p < read t i → ∃ j, 0 < read s j ∧ read t i ≤ read s j + cost p ∧
    ∀ d, Run true p (bump s j d) (bump t i d)

variable {p : P} {s t : State}

/-- A repeatable upwards translation rules out any finite loop derivation. -/
theorem pump (a : P) (y delta : Nat)
    (step : ∀ d, Run true a (0,y+d) (0,y+delta+d))
    (h : Run true p s t) : p = zero a → ∀ d, s ≠ (0,y+d) := by
  induction h with
  | again _ b _ _ ih =>
    intro he d hs
    cases he
    cases Prod.mk.inj hs with
    | intro _ e =>
      subst_vars
      have eq := uniqueRun b (step d)
      exact ih rfl (delta+d) (by rw [eq, Nat.add_assoc])
  | once h _ => contradiction
  | bypass => simp
  | _ => intro he; cases he

theorem decreases {a : P} {y w : Nat} (lift : Lifts a (0,y) (0,w))
    (tail : Run true (zero a) (0,w) t) (hw : bound a < w) : w < y := by
  obtain ⟨j,hj,_,rep⟩ := lift true hw
  cases j
  · simp [read] at hj
  simp [bump] at rep
  by_cases h : w < y
  · exact h
  have step : ∀ d, Run true a (0,y+d) (0,y+(w-y)+d) := by
    rw [show y+(w-y) = w by omega]
    exact rep
  exact False.elim (pump a y (w-y) step tail rfl (w-y) (by simp; omega))

theorem liftLoop {a : P} {y : Nat} (b : Run true a (0,y) s)
    (tail : Run true (zero a) s t) (lb : Lifts a (0,y) s)
    (lt : Lifts (zero a) s t) : Lifts (zero a) (0,y) t := by
  obtain ⟨_|x,w⟩ := s
  · intro i hi
    obtain ⟨j,hj,size,rep⟩ := lt i hi
    cases j
    · simp [read] at hj
    change read t i ≤ w + cost a at size
    change bound a + cost a < read t i at hi
    by_cases hw : bound a < w
    · have hdec := decreases lb tail hw
      obtain ⟨k,hk,_,first⟩ := lb true hw
      cases k
      · simp [read] at hk
      exact ⟨true,hk,by change read t i ≤ y + cost a; omega,
        fun d => .again rfl (first d) (rep d)⟩
    · omega
  · cases tail
    intro i hi
    obtain ⟨j,hj,size,rep⟩ := lb i (by simp only [bound] at hi; omega)
    cases j
    · simp [read] at hj
    refine ⟨true,hj,size,fun d => .again rfl (rep d) ?_⟩
    cases i <;> simp [bump,Nat.succ_add] <;> apply Run.bypass

theorem lifts (h : Run true p s t) : onlyZero p = true → Lifts p s t := by
  induction h with
  | nop =>
    intro _ i hi
    exact ⟨i,by simp [bound] at hi; omega, Nat.le_add_right .., fun _ => .nop⟩
  | up =>
    intro _ i hi
    refine ⟨i,?_,?_,?_⟩ <;> cases i <;> simp [read,bound,cost,bump,Nat.succ_add] at *
    all_goals first | omega | intro; exact .up
  | down =>
    intro _ i hi
    refine ⟨i,?_,?_,?_⟩ <;> cases i <;> simp [read,bound,cost,bump] at *
    all_goals first | omega | (intro; exact .down) | skip
    rename_i x y _
    intro d
    rw [show x-1+d=x+d-1 by omega]
    exact .down
  | turn =>
    intro _ i hi
    refine ⟨!i,?_,?_,?_⟩ <;> cases i <;> simp [read,bound,cost,bump] at *
    all_goals first | omega | intro; exact .turn
  | both b c ib ic =>
    simp only [onlyZero,Bool.and_eq_true]
    rintro ⟨hb,hc⟩ i hi
    simp only [bound] at hi
    obtain ⟨j,_,sz,rc⟩ := ic hc i (by omega)
    obtain ⟨k,hk,sz',rb⟩ := ib hb j (by omega)
    exact ⟨k,hk,by simp only [cost]; omega,fun d => .both (rb d) (rc d)⟩
  | stop | more => simp [onlyZero]
  | once h _ => contradiction
  | bypass =>
    intro _ i hi
    refine ⟨i,by omega, Nat.le_add_right ..,fun d => ?_⟩
    cases i <;> simp [bump,Nat.succ_add] <;> apply Run.bypass
  | again _ b tail ib it =>
    intro hz
    exact liftLoop b tail (ib hz) (it hz)

/- Fuel counts entries into the body of this loop only. -/
abbrev Eval := State → Option State

def drive (f : Eval) : Nat → Eval
  | _, (x+1,y) => some (x+1,y)
  | 0, (0,_) => none
  | n+1, (0,y) => (f (0,y)).bind (drive f n)

def Correct (a : P) (f : Eval) := ∀ s t, f s = some t ↔ Run true a s t

variable {a : P} {f : Eval} {n y : Nat}

theorem extendDrive (h : drive f n s = some t) : drive f (n+1) s = some t := by
  induction n generalizing s with
  | zero => obtain ⟨_|x,y⟩ := s <;> simp [drive] at *
            exact h
  | succ n ih =>
    obtain ⟨_|x,y⟩ := s
    · simp only [drive,Option.bind_eq_some_iff] at h ⊢
      obtain ⟨u,hu,ht⟩ := h
      exact ⟨u,hu,ih ht⟩
    · exact h

theorem driveSound (hf : Correct a f) (h : drive f n s = some t) :
    Run true (zero a) s t := by
  induction n generalizing s with
  | zero =>
    obtain ⟨_|x,y⟩ := s <;> simp [drive] at h
    subst t; exact .bypass
  | succ n ih =>
    obtain ⟨_|x,y⟩ := s
    · simp only [drive,Option.bind_eq_some_iff] at h
      obtain ⟨u,hu,ht⟩ := h
      exact .again rfl ((hf _ _).mp hu) (ih ht)
    · simp [drive] at h; subst t; exact .bypass

theorem driveComplete (hf : Correct a f) (h : Run true p s t) :
    p = zero a → ∃ k, drive f k s = some t := by
  induction h with
  | bypass => exact fun _ => ⟨0,rfl⟩
  | once h _ => contradiction
  | again _ b _ _ ih =>
    intro he
    cases he
    obtain ⟨k,hk⟩ := ih rfl
    exact ⟨k+1,by rw [drive,(hf _ _).mpr b]; exact hk⟩
  | _ => intro he; cases he


/-- A terminating loop only needs one body entry per possible loop-head value.
    The list contains all bounded values that can finish within n passes. -/
theorem shorten (ha : onlyZero a = true) (hf : Correct a f)
    (B : Nat) (hb : bound a ≤ B) (h : drive f n s = some t)
    (hs : s.1 = 0 → s.2 ≤ B) (xs : List Nat) (nd : xs.Nodup)
    (cover : ∀ w ≤ B, drive f n (0,w) = some t → w ∈ xs) :
    drive f xs.length s = some t := by
  induction n generalizing s xs with
  | zero =>
    obtain ⟨_|x,y⟩ := s <;> simp [drive] at h
    subst t; simp [drive]
  | succ n ih =>
    obtain ⟨_|x,y⟩ := s
    · have hy : y ∈ xs := cover y (hs rfl) h
      by_cases early : drive f n (0,y) = some t
      · exact ih early hs xs nd (fun w hw eq => cover w hw (extendDrive eq))
      simp only [drive,Option.bind_eq_some_iff] at h
      obtain ⟨⟨x,w⟩,first,tail⟩ := h
      have hw : x = 0 → w ≤ B := by
        intro hx
        subst x
        have hby : y ≤ B := hs rfl
        by_cases big : bound a < w
        · have drop := decreases (lifts ((hf _ _).mp first) ha) (driveSound hf tail) big
          omega
        · omega
      have short := ih tail hw (xs.erase y) (nd.erase y) (by
        intro v hv eq
        apply nd.mem_erase_iff.mpr
        exact ⟨by intro e; subst v; contradiction,cover v hv (extendDrive eq)⟩)
      have len : xs.length = (xs.erase y).length + 1 := by
        have pos := List.length_pos_of_mem hy
        rw [List.length_erase_of_mem hy]; omega
      rw [len,drive,first]
      exact short
    · simp [drive] at h; subst t; simp [drive]

def solveLoop (a : P) (f : Eval) (s : State) :=
  drive f (max (bound a) s.2 + 1) s

theorem solveCorrect (ha : onlyZero a = true) (hf : Correct a f) :
    Correct (zero a) (solveLoop a f) := by
  intro s t
  refine ⟨fun h => driveSound hf h, fun h => ?_⟩
  obtain ⟨k,hk⟩ := driveComplete hf h rfl
  let B := max (bound a) s.2
  have short := shorten ha hf B (Nat.le_max_left ..) hk (fun _ => Nat.le_max_right ..)
    (List.range (B+1)) List.nodup_range (fun w hw _ => List.mem_range.mpr (by omega))
  rw [List.length_range] at short
  exact short

/-- Evaluator for the fragment selected by onlyZero. -/
private def evalAux : P → Eval
  | .skip => some
  | .inc => fun (x,y) => some (x+1,y)
  | .dec => fun (x,y) => some (x-1,y)
  | .swap => fun (x,y) => some (y,x)
  | .seq b c => fun s => (evalAux b s).bind (evalAux c)
  | .zero b => solveLoop b (evalAux b)
  | .loop _ => fun _ => none

private theorem evalAuxCorrect (ha : onlyZero a = true) : Correct a (evalAux a) := by
  induction a with
  | loop => contradiction
  | zero b ih => exact solveCorrect ha (ih ha)
  | seq b c ib ic =>
    simp only [onlyZero,Bool.and_eq_true] at ha
    intro s t
    rw [evalAux,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨u,hb,hc⟩
      exact .both ((ib ha.1 _ _).mp hb) ((ic ha.2 _ _).mp hc)
    · intro h
      cases h with
      | both hb hc => exact ⟨_,(ib ha.1 _ _).mpr hb,(ic ha.2 _ _).mpr hc⟩
  | _ =>
    rintro ⟨x,y⟩ t
    simp only [evalAux,Option.some.injEq]
    constructor
    · rintro rfl; constructor
    · intro h; cases h; rfl

/-- The proof excludes ordinary loops, even inside a skipped body.
    For concrete programs Lean checks the fragment automatically. -/
def evalZero (p : P) (s : State) (_h : onlyZero p = true := by decide) : Option State :=
  evalAux p s

theorem evalCorrect (ha : onlyZero a = true) (s t : State) :
    evalZero a s ha = some t ↔ Run true a s t :=
  evalAuxCorrect ha s t

def decideZero (p : P) (s : State) (h : onlyZero p = true := by decide) : Bool :=
  (evalZero p s h).isSome

theorem decideZero_spec (ha : onlyZero a = true) (s : State) :
    decideZero a s ha = true ↔ ∃ t, Run true a s t := by
  simp only [decideZero, Option.isSome_iff_exists, evalCorrect ha _ _]

end Mixed
