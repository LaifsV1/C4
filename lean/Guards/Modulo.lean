import Guards.Indirect
import Guards.GotoSearch

/-! Address arithmetic and a one-counter halting decider for modulo jumps. -/
namespace Modulo
open Indirect (Code Op)

-- A test starts at x*L, decrements once and adds a. Both landing
-- addresses are in range, even when the source register is zero.
theorem branch (x L a : Nat) (ha : 0 < a) (hl : a < L) :
    (x*L - 1 + a) % L = (if x = 0 then a else a-1) ∧
    x*L - 1 + a - (if x = 0 then a else a-1) = x*L := by
  cases x with
  | zero => simp [Nat.mod_eq_of_lt hl]
  | succ x =>
    have pos : 0 < (x+1)*L := Nat.mul_pos (by omega) (by omega)
    rw [show (x+1)*L - 1 + a = (a-1)+(x+1)*L by omega,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : a-1 < L)]
    simp

theorem stride (x m w : Nat) :
    x*(m*w) + m*w = (x+1)*(m*w) ∧ x*(m*w) - m*w = (x-1)*(m*w) := by
  rw [Nat.add_mul,Nat.sub_mul,Nat.one_mul]
  exact ⟨rfl,rfl⟩

-- The positive cyclic distance, using a full turn for a self jump.
def distance (u q m : Nat) := if u < q then q-u else m+q-u

theorem route (r q m w : Nat) (hm : 0 < m) (hq : q < m) :
    let d := distance (r%m) q m
    0 < d ∧ d ≤ m ∧ (r*w + d*w) % (m*w) = q*w := by
  have hr := Nat.mod_lt r hm
  have e : ∃ t, r + distance (r%m) q m = q + t*m := by
    have := Nat.mod_add_div r m
    unfold distance
    split
    · exact ⟨r/m,by rw [Nat.mul_comm (r/m)]; omega⟩
    · exact ⟨r/m+1,by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (r/m)]; omega⟩
  obtain ⟨t,ht⟩ := e
  refine ⟨by unfold distance; split <;> omega,by unfold distance; split <;> omega,?_⟩
  rw [← Nat.add_mul,ht,Nat.add_mul,Nat.mul_assoc,Nat.add_mul_mod_self_right]
  by_cases hw : w = 0
  · simp [hw]
  exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hq (by omega))

namespace One
open Jump hiding Code Op
open Rings

-- Ordinary single-instruction semantics, with no auxiliary registers.
def step (p : Code) (pc x : Nat) : Option (Nat × Nat) :=
  match p[pc]? with
  | none => none
  | some .inc => some (pc+1,x+1)
  | some .dec => some (pc+1,x-1)
  | some .turn => some (pc+1,x)
  | some .jump => some (x % p.length,x)

def trace (p : Code) (x : Nat) : Nat → Nat × Nat
  | 0 => (0,x)
  | i+1 => let u := trace p x i; (step p u.1 u.2).getD u

def Halts (p : Code) (x : Nat) := ∃ i, p.length ≤ (trace p x i).1

-- The two redundant coordinates force equal residues when comparing
-- states with the generic componentwise order.
def enc (p : Code) (pc x : Nat) : State :=
  (pc,[x,x % p.length,p.length - x % p.length])

def next (p : Code) (s : State) :=
  (step p s.1 (s.2.headD 0)).map fun u => enc p u.1 u.2

def good (s : State) := decide (0 < s.2.headD 0)

variable (p : Code) (x : Nat)

private theorem reprRun (i : Nat) :
    run (next p) (enc p 0 x) i = enc p (trace p x i).1 (trace p x i).2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,advance,ih,trace]
    generalize trace p x i = u
    simp only [next, enc, List.headD_cons]
    cases step p u.1 u.2 <;> rfl


private theorem pcBound (n : Nat) : (trace p x n).1 ≤ p.length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [trace]
    generalize trace p x n = u at *
    by_cases h : u.1 < p.length
    · have hpos : 0 < p.length := by omega
      simp only [step,List.getElem?_eq_getElem h]
      cases p[u.1] <;> first | exact h | exact Nat.le_of_lt (Nat.mod_lt u.2 hpos)
    · simpa [step,List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem ready : Complete (next p) (enc p 0 x) good := by
  let r := run (next p) (enc p 0 x)
  by_cases nr : ∀ i j, i < j → r i ≠ r j
  · have pc (i : Nat) : (r i).1 ≤ p.length := by
      unfold r; rw [reprRun]; exact pcBound p x i
    have inj : ∀ i j, 1 ≤ i → 1 ≤ j → good (r i) = false → good (r j) = false →
        (r i).1 = (r j).1 → r i = r j := by
      intro i j _ _ hi hj e
      simp only [r,reprRun] at hi hj e ⊢
      simp [enc,good] at hi hj e ⊢
      simp [hi,hj,e]
    obtain ⟨N,hN⟩ := eventuallyGood r good p.length Prod.fst (fun i _ _ => pc i) inj nr
    let l := p.length
    obtain ⟨i,j,h,le⟩ := dickson 5
      (fun i => (r (N+i)).1 :: (l-(r (N+i)).1) :: (r (N+i)).2)
      (by intro i; simp only [r,reprRun]; rfl)
    have cmp : Jump.le (r (N+i)) (r (N+j)) := by
      have hi := pc (N+i)
      have hj := pc (N+j)
      simp only [leCells,l,Bool.and_eq_true,decide_eq_true_eq] at le
      simp only [Jump.le,Bool.and_eq_true,beq_iff_eq]
      exact ⟨by omega,le.2.2⟩
    refine ⟨N+j,?_⟩
    simp only [certificate,Bool.or_eq_true,List.any_eq_true,List.mem_range,
      Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    exact .inr ⟨N+i,by omega,.inr ⟨cmp,fun k _ => by
      by_cases hk : k < N+i
      · exact .inl hk
      · exact .inr (hN k (by omega))⟩⟩
  · simp only [Classical.not_forall] at nr
    obtain ⟨i,j,hij,he⟩ := nr
    refine ⟨j,?_⟩
    simp only [certificate,Bool.or_eq_true,List.any_eq_true,List.mem_range,beq_iff_eq]
    exact .inr ⟨i,hij,.inl (Classical.byContradiction he)⟩

private theorem liftStep (l a b : Nat) (h : a ≤ b) (e : a % l = b % l)
    (pos : 0 < a) (hl : 0 < l) :
    (a+1) % l = (b+1) % l ∧ (a-1) % l = (b-1) % l := by
  constructor
  · rw [Nat.add_mod, e, ← Nat.add_mod]
  have aux (u : Nat) (hu : 0 < u) : (u-1) % l = (u % l + (l-1) % l) % l := by
    rw [← Nat.add_mod,show u+(l-1) = (u-1)+l by omega,Nat.add_mod_right]
  rw [aux a pos,aux b (by omega),e]

private theorem sim : Sim (next p) (enc p 0 x) good := by
  intro i j _ g h live
  rw [run.eq_2,run.eq_2]
  simp only [reprRun] at g h live ⊢
  generalize trace p x i = u at *
  generalize trace p x j = v at *
  simp [good,enc,Jump.le,leCells] at g h
  by_cases e : u.1 < p.length
  · have l : 0 < p.length := by omega
    have := Nat.mod_lt u.2 l
    have := Nat.mod_lt v.2 l
    have r : u.2 % p.length = v.2 % p.length := by omega
    obtain ⟨inc,dec⟩ := liftStep _ _ _ h.2.1 r g l
    simp only [advance,next,enc,List.headD_cons,step,← h.1,List.getElem?_eq_getElem e]
    cases p[u.1] <;> simp [Jump.le,leCells,r,inc,dec] <;> omega
  · simp [next,step,enc,List.getElem?_eq_none (Nat.le_of_not_gt e)] at live

def decideHalt := decideRun (ready p x)

theorem decideHalt_spec : decideHalt p x = true ↔ Halts p x := by
  rw [decideHalt,decideRun_spec _ (sim p x)]
  unfold Stops Halts
  simp only [reprRun]
  apply exists_congr
  intro i
  generalize trace p x i = u
  by_cases h : u.1 < p.length
  · simp only [next,step,enc,List.headD_cons,List.getElem?_eq_getElem h]
    cases p[u.1] <;> simp [Nat.not_le.mpr h]
  · simp [next,step,enc,Nat.le_of_not_gt h]

end One
end Modulo
