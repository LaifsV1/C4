import C4.Basic

/-!
# Non-halting prefixes

If a program `q` never halts when run on its own, then no program `q ++ s` halts: the two runs
agree for as long as `q` hasn't halted. (A forward `seek` that runs off the end of `q` would make
`q` halt, so every seek `q` performs finds its match inside `q`.) This lets the enumeration settle
a whole subtree of programs with one proof.
-/

namespace C4
open Cmd

/-- Seeking through `src ++ t`, when the match is found with something left in `src`. -/
theorem seek_src_append (close : Cmd) (t : List Cmd) : ∀ (d : Int) (src dst : List Cmd),
    (seek close d src dst).1 ≠ [] →
      seek close d (src ++ t) dst = ((seek close d src dst).1 ++ t, (seek close d src dst).2)
  | _, [], _, h => by simp [seek] at h
  | d, x :: src, dst, h => by
    unfold seek at h ⊢
    by_cases hc : x = close ∧ d = 0
    · simp [hc]
    · simp only [hc, if_false, List.cons_append] at h ⊢
      exact seek_src_append close t _ src (x :: dst) h

/-- Seeking with a longer destination: the extra part just stays at the end. -/
theorem seek_dst_append (close : Cmd) (t : List Cmd) : ∀ (d : Int) (src dst : List Cmd),
    seek close d src (dst ++ t) = ((seek close d src dst).1, (seek close d src dst).2 ++ t)
  | _, [], _ => by simp [seek]
  | d, x :: src, dst => by
    unfold seek
    by_cases hc : x = close ∧ d = 0
    · simp [hc]
    · simp only [hc, if_false]
      exact seek_dst_append close t _ src (x :: dst)

def ext (s : List Cmd) (c : Config) : Config := { c with new := c.new ++ s }

theorem step_ext (s : List Cmd) (c : Config) (h : ¬ halted (step c)) :
    step (ext s c) = ext s (step c) := by
  unfold halted at h
  unfold step at h ⊢
  unfold ext
  match hn : c.new with
  | [] => simp [hn] at h
  | I :: _ => simp [hn]
  | D :: _ => simp [hn]
  | N :: _ => simp [hn]
  | Out :: _ => simp [hn]
  | In :: _ => simp only [hn, List.cons_append]; split <;> simp
  | T :: rest =>
    simp only [hn] at h
    simp only [hn, List.cons_append]
    by_cases hz : c.r1 = 0
    · simp only [hz, if_true] at h ⊢
      rw [seek_src_append J s 0 rest (T :: c.old) h]
    · simp [hz]
  | J :: rest =>
    simp only [hn] at h
    simp only [hn, List.cons_append]
    by_cases hz : c.r1 = 0
    · simp [hz]
    · simp only [hz, if_false] at h ⊢
      have := seek_dst_append T s 0 c.old (J :: rest)
      simp only [List.cons_append] at this
      rw [this]

theorem prefix_nonhalt {q : List Cmd} (h : ∀ k, ¬ halted (iter k (init q))) (s : List Cmd) :
    ∀ k, ¬ halted (iter k (init (q ++ s))) := by
  have key : ∀ k, iter k (init (q ++ s)) = ext s (iter k (init q)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iter_succ', iter_succ', ih, step_ext s _ (by rw [← iter_succ']; exact h (k + 1))]
  intro k hk
  rw [key k] at hk
  unfold halted ext at hk
  simp only [List.append_eq_nil_iff] at hk
  exact h k hk.1

end C4
