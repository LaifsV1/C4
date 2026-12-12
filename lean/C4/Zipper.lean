import C4.Basic

/-!
# The zipper invariant

The interpreter's program zipper always holds the whole program: `old.reverse ++ new = p`.
So the position `old.length` determines the zipper.
-/

namespace C4
open Cmd

/-- Seeking forward (`src` = commands to run, `dst` = commands run) keeps `dst.reverse ++ src`. -/
theorem seek_fwd (close : Cmd) : ∀ (d : Int) (src dst : List Cmd),
    (seek close d src dst).2.reverse ++ (seek close d src dst).1 = dst.reverse ++ src
  | _, [], dst => by simp [seek]
  | d, x :: src, dst => by
    unfold seek
    split
    · simp
    · rw [seek_fwd close _ src (x :: dst)]; simp

/-- Seeking backward (`src` = commands run, `dst` = commands to run) keeps `src.reverse ++ dst`. -/
theorem seek_bwd (close : Cmd) : ∀ (d : Int) (src dst : List Cmd),
    (seek close d src dst).1.reverse ++ (seek close d src dst).2 = src.reverse ++ dst
  | _, [], dst => by simp [seek]
  | d, x :: src, dst => by
    unfold seek
    split
    · simp
    · rw [seek_bwd close _ src (x :: dst)]; simp

def Inv (p : List Cmd) (c : Config) : Prop := c.old.reverse ++ c.new = p

theorem inv_init (p : List Cmd) (input : List Nat) : Inv p (init p input) := by
  simp [Inv, init]

theorem inv_step {p : List Cmd} {c : Config} (h : Inv p c) : Inv p (step c) := by
  unfold Inv at *
  unfold step
  match hn : c.new with
  | [] => simp [hn] at h ⊢; exact h
  | I :: new' => simp [hn] at h ⊢; exact h
  | D :: new' => simp [hn] at h ⊢; exact h
  | N :: new' => simp [hn] at h ⊢; exact h
  | Out :: new' => simp [hn] at h ⊢; exact h
  | In :: new' =>
    simp only [hn] at h ⊢
    split <;> simpa using h
  | T :: new' =>
    simp only [hn] at h ⊢
    split
    · have := seek_fwd J 0 new' (T :: c.old)
      simp only at this ⊢
      rw [this]; simpa using h
    · simpa using h
  | J :: new' =>
    simp only [hn] at h ⊢
    split
    · simpa using h
    · have := seek_bwd T 0 c.old (J :: new')
      simp only at this ⊢
      rw [this]; exact h

theorem inv_iter {p : List Cmd} {c : Config} (h : Inv p c) (k : Nat) : Inv p (iter k c) := by
  induction k generalizing c with
  | zero => exact h
  | succ k ih => exact ih (inv_step h)

/-- The zipper at position `pos`. -/
def zipAt (p : List Cmd) (pos : Nat) : List Cmd × List Cmd := (p.drop pos, (p.take pos).reverse)

theorem zip_of_inv {p : List Cmd} {c : Config} (h : Inv p c) :
    zipAt p c.old.length = (c.new, c.old) := by
  unfold Inv at h; subst h
  simp [zipAt]

end C4
