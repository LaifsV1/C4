import Counters.Peak
import Counters.Bridge
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole

/-! Transfer the bound to the concrete bracket machine and count configurations. -/
namespace Counters.Growth
open Cmd

def mass (x : Config) := x.r1+x.r2+1

private def Trip (M : Nat) (x y : Config) : Prop :=
  ∃ k, iter k x = y ∧ ∀ j < k, ¬ halted (iter j x) ∧ mass (iter j x) ≤ M

private theorem Trip.trans {M x y z} (h1 : Trip M x y) (h2 : Trip M y z) : Trip M x z := by
  obtain ⟨a,rfl,ha⟩ := h1
  obtain ⟨b,rfl,hb⟩ := h2
  refine ⟨a+b,by rw [iter_add],fun j hj => ?_⟩
  by_cases h : j < a
  · exact ha j h
  · have := hb (j-a) (by omega)
    rwa [← iter_add,Nat.add_sub_cancel' (by omega)] at this

private theorem Trip.single {M x y} (hn : mass x ≤ M) (h : ¬ halted x)
    (e : step x = y) : Trip M x y :=
  ⟨1, e, fun j hj => by obtain rfl : j = 0 := (by omega); exact ⟨h,hn⟩⟩

-- The closing bracket exits immediately at zero. Only a positive value
-- makes the flat machine revisit the opening bracket (as in Bridge.forward).
private theorem follow {M p s t} (h : Safe M p s t) :
    ∀ R O, Trip M (cfg s (p.flat ++ R) O) (cfg t R (p.flat.reverse ++ O)) := by
  induction h with
  | nil => intro R O; exact ⟨0,rfl,by omega⟩
  | @inc p c o t hn _ ih =>
    intro R O
    refine (Trip.single (x := cfg (c,o) ((p.inc).flat ++ R) O) hn (by simp [halted,cfg,Prog.flat]) rfl).trans ?_
    simpa [step,cfg,Prog.flat] using ih R (I :: O)
  | @dec p c o t hn _ ih =>
    intro R O
    refine (Trip.single (x := cfg (c,o) ((p.dec).flat ++ R) O) hn (by simp [halted,cfg,Prog.flat]) rfl).trans ?_
    simpa [step,cfg,Prog.flat] using ih R (D :: O)
  | @swap p c o t hn _ ih =>
    intro R O
    refine (Trip.single (x := cfg (c,o) ((p.swap).flat ++ R) O) hn (by simp [halted,cfg,Prog.flat]) rfl).trans ?_
    simpa [step,cfg,Prog.flat] using ih R (N :: O)
  | @skip b p o t hs ih =>
    intro R O
    refine (Trip.single ?_ ?_ (step_T_zero (b := b) (p := p) (o := o) (R := R) (O := O))).trans ?_
    · exact hs.ends.1
    · simp [halted,cfg,Prog.flat]
    simpa [Prog.flat] using ih R (J :: (b.flat.reverse ++ T :: O))
  | @iter b p c o s1 s2 t hc hb hl _ ihb ihl ihp =>
    intro R O
    refine (Trip.single ?_ ?_ (step_T_pos (b := b) (p := p) (o := o) (R := R) (O := O) hc)).trans ?_
    · exact hb.ends.1
    · simp [halted,cfg,Prog.flat]
    refine (ihb (J :: (p.flat ++ R)) (T :: O)).trans ?_
    have hfin : (Prog.loop b p).flat.reverse ++ O = p.flat.reverse ++ J :: (b.flat.reverse ++ T :: O) := by
      simp [Prog.flat]
    rw [hfin]
    by_cases h1 : s1.1 = 0
    · have : s2 = s1 := by
        obtain ⟨x,y⟩ := s1; simp at h1; subst h1
        exact Exec.loop_zero_iff.mp hl.exec
      subst s2
      refine (Trip.single ?_ ?_ (step_J_zero (rest := p.flat ++ R)
        (old := b.flat.reverse ++ T :: O) h1)).trans (ihp R _)
      · exact hb.ends.2
      · simp [halted,cfg]
    · refine (Trip.single ?_ ?_ (step_J_pos (b := b) (p := p) (R := R) (O := O) h1)).trans ?_
      · exact hb.ends.2
      · simp [halted,cfg]
      have h2 := ihl (p.flat ++ R) O
      simp only [Prog.flat,List.cons_append,List.append_assoc,List.nil_append] at h2 ⊢
      refine h2.trans ?_
      simpa using ihp R (J :: (b.flat.reverse ++ T :: O))

def tape (c : Config) := c.old.reverse ++ c.new

private theorem seekTape (close d src dst) :
    (seek close d src dst).2.reverse ++ (seek close d src dst).1 = dst.reverse ++ src := by
  induction src generalizing d dst with
  | nil => simp [seek]
  | cons x xs ih =>
    rw [seek]
    split
    · simp
    · rw [ih]; simp

private theorem fixedTape (c : Config) : tape (step c) = tape c := by
  obtain ⟨x,y,l,r⟩ := c
  cases l with
  | nil => rfl
  | cons cmd l =>
    cases cmd <;> simp [tape,step]
    · split
      · simpa using seekTape J 0 l (T :: r)
      · simp
    · split
      · simp
      · simpa using congrArg List.reverse (seekTape T 0 r (J :: l))

private theorem iterTape (n : Nat) (c : Config) : tape (iter n c) = tape c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [iter,ih,fixedTape]

def First (c : Config) (k : Nat) : Prop :=
  halted (iter k c) ∧ ∀ j < k, ¬ halted (iter j c)

private theorem distinct {c : Config} {i j k : Nat} (h : First c k)
    (lt : i < j) (le : j ≤ k) (eq : iter i c = iter j c) : False := by
  apply h.2 (i+(k-j)) (by omega)
  rw [iter_add,eq,← iter_add,Nat.add_sub_cancel' le]
  exact h.1

private theorem count {k M : Nat} {c : Config} (h : First c k)
    (bound : ∀ j < k, mass (iter j c) ≤ M) :
    k ≤ M * (M * ((tape c).length+1)) := by
  let f (i : Fin k) : Fin M × Fin M × Fin ((tape c).length+1) :=
    let x := iter i.val c
    have hm : x.r1+x.r2+1 ≤ M := bound i.val i.isLt
    have hl := congrArg List.length (iterTape i.val c)
    have len : x.old.length + x.new.length = (tape c).length := by
      simpa only [tape,List.length_append,List.length_reverse] using hl
    (⟨x.r1,by omega⟩,⟨x.r2,by omega⟩,⟨x.old.length,by omega⟩)
  have inj : Function.Injective f := by
    intro i j e
    have hx := congrArg (fun z => z.1.val) e
    have hy := congrArg (fun z => z.2.1.val) e
    have ho := congrArg (fun z => z.2.2.val) e
    dsimp only [f] at hx hy ho
    have ht := (iterTape i.val c).trans (iterTape j.val c).symm
    unfold tape at ht
    obtain ⟨hl,hr⟩ := List.append_inj ht (by simpa using ho)
    have hold := List.reverse_inj.mp hl
    have eq : iter i.val c = iter j.val c := by
      generalize iter i.val c = u at hx hy hr hold ⊢
      generalize iter j.val c = v at hx hy hr hold ⊢
      cases u; cases v; simp_all only
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with lt | eq' | gt
    · exact False.elim (distinct h lt j.isLt.le eq)
    · exact eq'
    · exact False.elim (distinct h gt i.isLt.le eq.symm)
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f inj

def initial (p : Prog) (x y : Nat) := cfg (x,y) p.flat []

/-- Counts commands under Spec.step, including executed brackets.
Both constants depend only on the fixed program. -/
theorem linearSpace_quadraticTime (p : Prog) :
    ∃ A B, ∀ x y, Halts p.flat x y → ∃ k,
      First (initial p x y) k ∧ k ≤ B*(x+y+1)^2 ∧
      ∀ j ≤ k, mass (iter j (initial p x y)) ≤ A*(x+y+1) := by
  obtain ⟨A,hA⟩ := peak p
  refine ⟨A,A^2*(p.flat.length+1),fun x y h => ?_⟩
  obtain ⟨t,ht⟩ := (halts_iff p x y).mp h
  have safe := hA _ _ _ ht (le_refl _)
  have tr := follow safe [] []
  rw [List.append_nil] at tr
  obtain ⟨k,hk,hb⟩ := tr
  have hf : First (initial p x y) k :=
    ⟨by unfold initial; rw [hk]; rfl, fun j hj => (hb j hj).1⟩
  refine ⟨k,hf,?_,?_⟩
  · have hc := count (M := size (x,y)*A) hf (fun j hj => (hb j hj).2)
    change k ≤ (x+y+1)*A*((x+y+1)*A*(p.flat.length+1)) at hc
    exact hc.trans (by apply le_of_eq; ring)
  · intro j hj
    rw [Nat.mul_comm]
    rcases Nat.eq_or_lt_of_le hj with rfl | lt
    · unfold initial; rw [hk]; exact safe.ends.2
    · exact (hb j lt).2

end Counters.Growth
