import Counters.Ring
import Counters.Bridge

/-!
# Structured semantics on a ring, and simulation by the flat machine
-/

namespace Counters
open Cmd

inductive ExecR : Prog → List Nat → List Nat → Prop
  | nil (l) : ExecR .nil l l
  | inc {p l t} : ExecR p (l.modifyHead (· + 1)) t → ExecR (.inc p) l t
  | dec {p l t} : ExecR p (l.modifyHead (· - 1)) t → ExecR (.dec p) l t
  | swap {p l t} : ExecR p (rot1 l) t → ExecR (.swap p) l t
  | skip {b p l t} : l.headD 0 = 0 → ExecR p l t → ExecR (.loop b p) l t
  | iter {b p l s s' t} : l.headD 0 ≠ 0 → ExecR b l s → ExecR (.loop b .nil) s s' → ExecR p s' t →
      ExecR (.loop b p) l t

/-- Sequencing of syntax trees. -/
def Prog.app : Prog → Prog → Prog
  | .nil, q => q
  | .inc p, q => .inc (p.app q)
  | .dec p, q => .dec (p.app q)
  | .swap p, q => .swap (p.app q)
  | .loop b p, q => .loop b (p.app q)

theorem Prog.flat_app : ∀ (p q : Prog), (p.app q).flat = p.flat ++ q.flat
  | .nil, _ => rfl
  | .inc p, q | .dec p, q | .swap p, q => by simp [Prog.app, Prog.flat, Prog.flat_app p q]
  | .loop b p, q => by simp [Prog.app, Prog.flat, Prog.flat_app p q]

theorem ExecR.app {p q l s t} (h1 : ExecR p l s) (h2 : ExecR q s t) : ExecR (p.app q) l t := by
  induction h1 with
  | nil => exact h2
  | inc _ ih => exact .inc (ih h2)
  | dec _ ih => exact .dec (ih h2)
  | swap _ ih => exact .swap (ih h2)
  | skip h0 _ ih => exact .skip h0 (ih h2)
  | iter h0 hb hl _ _ _ ihp => exact .iter h0 hb hl (ihp h2)

theorem ExecR.loop_zero {b l} (h : l.headD 0 = 0) : ExecR (.loop b .nil) l l := .skip h (.nil _)

theorem ExecR.loop_step {b l s t} (h : l.headD 0 ≠ 0) (hb : ExecR b l s) (hl : ExecR (.loop b .nil) s t) :
    ExecR (.loop b .nil) l t := .iter h hb hl (.nil _)

/-! ## The flat machine follows structured runs -/

def rcfg (l : List Nat) (new old : List Cmd) : RConfig := ⟨l, new, old⟩

theorem riter_add (a b : Nat) (x : RConfig) : riter (a + b) x = riter b (riter a x) := by
  induction a generalizing x with
  | zero => simp [riter]
  | succ a ih => rw [Nat.add_right_comm]; simp [riter, ih]

def Reach (x y : RConfig) : Prop := ∃ n, riter n x = y

theorem Reach.trans {x y z} (h1 : Reach x y) (h2 : Reach y z) : Reach x z := by
  obtain ⟨a, rfl⟩ := h1; obtain ⟨b, rfl⟩ := h2; exact ⟨a + b, riter_add a b x⟩

theorem Reach.step {x y} (e : rstep x = y) : Reach x y := ⟨1, e⟩

theorem forwardR {t l l'} (h : ExecR t l l') :
    ∀ R O, Reach (rcfg l (t.flat ++ R) O) (rcfg l' R (t.flat.reverse ++ O)) := by
  induction h with
  | nil l => intro R O; exact ⟨0, by simp [Prog.flat, riter]⟩
  | @inc p l t _ ih =>
    intro R O
    exact (Reach.step (y := rcfg (l.modifyHead (· + 1)) (p.flat ++ R) (I :: O)) rfl).trans
      (by simpa [rcfg, Prog.flat] using ih R (I :: O))
  | @dec p l t _ ih =>
    intro R O
    exact (Reach.step (y := rcfg (l.modifyHead (· - 1)) (p.flat ++ R) (D :: O)) rfl).trans
      (by simpa [rcfg, Prog.flat] using ih R (D :: O))
  | @swap p l t _ ih =>
    intro R O
    exact (Reach.step (y := rcfg (rot1 l) (p.flat ++ R) (N :: O)) rfl).trans
      (by simpa [rcfg, Prog.flat] using ih R (N :: O))
  | @skip b p l t h0 _ ih =>
    intro R O
    refine (Reach.step (y := rcfg l (p.flat ++ R) (J :: (b.flat.reverse ++ T :: O))) ?_).trans
      (by simpa [Prog.flat] using ih R (J :: (b.flat.reverse ++ T :: O)))
    simp only [rstep, rcfg, Prog.flat, List.cons_append, List.append_assoc, h0, if_true]
    rw [seek_J b _ _ _ (by omega), seek_hit]
  | @iter b p l s1 s2 t h0 _ hl _ ihb ihl ihp =>
    intro R O
    have e1 : rstep (rcfg l ((Prog.loop b p).flat ++ R) O) =
        rcfg l (b.flat ++ (J :: (p.flat ++ R))) (T :: O) := by
      simp only [rstep, rcfg, Prog.flat, List.cons_append, List.append_assoc, h0, if_false]
    refine (Reach.step e1).trans ((ihb (J :: (p.flat ++ R)) (T :: O)).trans ?_)
    have hfin : (Prog.loop b p).flat.reverse ++ O = p.flat.reverse ++ J :: (b.flat.reverse ++ T :: O) := by
      simp [Prog.flat]
    rw [hfin]
    by_cases h1 : s1.headD 0 = 0
    · have : s2 = s1 := by
        cases hl with
        | skip _ hn => cases hn; rfl
        | iter h => exact absurd h1 h
      subst this
      refine (Reach.step (y := rcfg s2 (p.flat ++ R) (J :: (b.flat.reverse ++ T :: O))) ?_).trans
        (ihp R _)
      simp only [rstep, rcfg, h1, if_true]
    · have e2 : rstep (rcfg s1 (J :: (p.flat ++ R)) (b.flat.reverse ++ T :: O)) =
          rcfg s1 ((Prog.loop b .nil).flat ++ (p.flat ++ R)) O := by
        simp only [rstep, rcfg, h1, if_false]
        rw [seek_T b _ _ _ (by omega), seek_hit]; simp [Prog.flat]
      refine (Reach.step e2).trans ((ihl (p.flat ++ R) O).trans ?_)
      simpa [Prog.flat] using ihp R (J :: (b.flat.reverse ++ T :: O))

end Counters
