import Counters.Big
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra

/-!
# The flat machine agrees with the structured semantics

For a syntax tree `t`, the machine of `Spec.lean` run on `t.flat` halts from `(c, o)`
exactly when `Exec t (c, o) s'` for some `s'`.
-/

namespace Counters
open Cmd

def cfg (s : State) (new old : List Cmd) : Config := ⟨s.1, s.2, new, old⟩

theorem iter_add (a b : Nat) (x : Config) : iter (a + b) x = iter b (iter a x) := by
  induction a generalizing x with
  | zero => simp [iter]
  | succ a ih => rw [Nat.add_right_comm]; simp [iter, ih]

theorem seek_skip {close x : Cmd} {d : Int} {src dst} (h : ¬(x = close ∧ d = 0)) :
    seek close d (x :: src) dst = seek close (d + nesting close x) src (x :: dst) := by
  rw [seek, if_neg h]

theorem seek_hit {close : Cmd} {src dst} : seek close 0 (close :: src) dst = (src, close :: dst) := by
  simp [seek]

theorem seek_J : ∀ (t : Prog) (d : Int) (xs acc : List Cmd), 0 ≤ d →
    seek J d (t.flat ++ xs) acc = seek J d xs (t.flat.reverse ++ acc)
  | .nil, _, _, _, _ => rfl
  | .inc p, d, xs, acc, hd => by
    simp only [Prog.flat, List.cons_append]
    rw [seek_skip (by simp), show d + nesting J I = d by simp [nesting], seek_J p _ _ _ hd]; simp
  | .dec p, d, xs, acc, hd => by
    simp only [Prog.flat, List.cons_append]
    rw [seek_skip (by simp), show d + nesting J D = d by simp [nesting], seek_J p _ _ _ hd]; simp
  | .swap p, d, xs, acc, hd => by
    simp only [Prog.flat, List.cons_append]
    rw [seek_skip (by simp), show d + nesting J N = d by simp [nesting], seek_J p _ _ _ hd]; simp
  | .loop b p, d, xs, acc, hd => by
    simp only [Prog.flat, List.cons_append, List.append_assoc]
    rw [seek_skip (by simp), show d + nesting J T = d + 1 by simp [nesting],
      seek_J b _ _ _ (by omega), seek_skip (by omega), show d + 1 + nesting J J = d by simp [nesting]; omega,
      seek_J p _ _ _ hd]
    simp

theorem seek_T : ∀ (t : Prog) (d : Int) (xs acc : List Cmd), 0 ≤ d →
    seek T d (t.flat.reverse ++ xs) acc = seek T d xs (t.flat ++ acc)
  | .nil, _, _, _, _ => rfl
  | .inc p, d, xs, acc, hd => by
    rw [show (Prog.inc p).flat.reverse ++ xs = p.flat.reverse ++ (I :: xs) by simp [Prog.flat],
      seek_T p _ _ _ hd, seek_skip (by simp), show d + nesting T I = d by simp [nesting]]
    simp [Prog.flat]
  | .dec p, d, xs, acc, hd => by
    rw [show (Prog.dec p).flat.reverse ++ xs = p.flat.reverse ++ (D :: xs) by simp [Prog.flat],
      seek_T p _ _ _ hd, seek_skip (by simp), show d + nesting T D = d by simp [nesting]]
    simp [Prog.flat]
  | .swap p, d, xs, acc, hd => by
    rw [show (Prog.swap p).flat.reverse ++ xs = p.flat.reverse ++ (N :: xs) by simp [Prog.flat],
      seek_T p _ _ _ hd, seek_skip (by simp), show d + nesting T N = d by simp [nesting]]
    simp [Prog.flat]
  | .loop b p, d, xs, acc, hd => by
    rw [show (Prog.loop b p).flat.reverse ++ xs = p.flat.reverse ++ (J :: (b.flat.reverse ++ (T :: xs)))
        by simp [Prog.flat],
      seek_T p _ _ _ hd, seek_skip (by simp), show d + nesting T J = d + 1 by simp [nesting],
      seek_T b _ _ _ (by omega), seek_skip (by omega), show d + 1 + nesting T T = d by simp [nesting]; omega]
    simp [Prog.flat]

/-- The machine is inside a run whose continuation is `R`. -/
def Inside (R : List Cmd) (x : Config) : Prop := ∃ y ys, x.new = y :: ys ++ R

theorem Inside.of_append {R R' x} (h : Inside (R' ++ R) x) : Inside R x := by
  obtain ⟨y, ys, h⟩ := h; exact ⟨y, ys ++ R', by simp [h]⟩

theorem Inside.not_halted {x} (h : Inside [] x) : ¬ halted x := by
  obtain ⟨y, ys, h⟩ := h; simp [halted, h]

/-- `x` reaches `y` in `k` steps, staying `Inside R` before that. -/
def Seg (R : List Cmd) (x y : Config) : Prop :=
  ∃ k, iter k x = y ∧ ∀ j < k, Inside R (iter j x)

theorem Seg.trans {R x y z} (h1 : Seg R x y) (h2 : Seg R y z) : Seg R x z := by
  obtain ⟨a, rfl, ha⟩ := h1; obtain ⟨b, rfl, hb⟩ := h2
  refine ⟨a + b, by rw [iter_add], fun j hj => ?_⟩
  by_cases h : j < a
  · exact ha j h
  · have := hb (j - a) (by omega); rwa [← iter_add, Nat.add_sub_cancel' (by omega)] at this

theorem Seg.step {R x} (h : Inside R x) : Seg R x (step x) :=
  ⟨1, rfl, fun j hj => by obtain rfl : j = 0 := (by omega); exact h⟩

theorem Seg.mono {R R' x y} (h : Seg (R' ++ R) x y) : Seg R x y := by
  obtain ⟨k, h1, h2⟩ := h; exact ⟨k, h1, fun j hj => (h2 j hj).of_append⟩

theorem Seg.refl {R x} : Seg R x x := ⟨0, rfl, by simp⟩

theorem Seg.step' {R x y} (h : Inside R x) (e : Counters.step x = y) : Seg R x y := e ▸ Seg.step h

theorem step_T_zero {b p o R O} : step (cfg (0, o) ((Prog.loop b p).flat ++ R) O) =
    cfg (0, o) (p.flat ++ R) (J :: (b.flat.reverse ++ T :: O)) := by
  simp only [step, cfg, Prog.flat, List.cons_append, List.append_assoc, if_true]
  rw [seek_J b _ _ _ (by omega), seek_hit]

theorem step_T_pos {b p c o R O} (hc : c ≠ 0) : step (cfg (c, o) ((Prog.loop b p).flat ++ R) O) =
    cfg (c, o) (b.flat ++ (J :: (p.flat ++ R))) (T :: O) := by
  simp [step, cfg, Prog.flat, hc]

theorem step_J_zero {s : State} {rest old} (h : s.1 = 0) :
    step (cfg s (J :: rest) old) = cfg s rest (J :: old) := by
  simp [step, cfg, h]

theorem step_J_pos {s : State} {b p R O} (h : s.1 ≠ 0) :
    step (cfg s (J :: (p.flat ++ R)) (b.flat.reverse ++ T :: O)) =
      cfg s ((Prog.loop b p).flat ++ R) O := by
  simp only [step, cfg, h, if_false]
  rw [seek_T b _ _ _ (by omega), seek_hit]; simp [Prog.flat]

theorem forward {t s s'} (h : Exec t s s') :
    ∀ R O, Seg R (cfg s (t.flat ++ R) O) (cfg s' R (t.flat.reverse ++ O)) := by
  induction h with
  | nil s => intro R O; simpa [Prog.flat] using Seg.refl
  | @inc p c o t _ ih =>
    intro R O
    refine (Seg.step ⟨I, _, rfl⟩).trans ?_
    simpa [step, cfg, Prog.flat] using ih R (I :: O)
  | @dec p c o t _ ih =>
    intro R O
    refine (Seg.step ⟨D, _, rfl⟩).trans ?_
    simpa [step, cfg, Prog.flat] using ih R (D :: O)
  | @swap p c o t _ ih =>
    intro R O
    refine (Seg.step ⟨N, _, rfl⟩).trans ?_
    simpa [step, cfg, Prog.flat] using ih R (N :: O)
  | @skip b p o t _ ih =>
    intro R O
    refine (Seg.step' ⟨T, b.flat ++ J :: p.flat, by simp [cfg, Prog.flat]⟩ step_T_zero).trans ?_
    simpa [Prog.flat] using ih R (J :: (b.flat.reverse ++ T :: O))
  | @iter b p c o s1 s2 t hc _ hl _ ihb ihl ihp =>
    intro R O
    refine (Seg.step' ⟨T, b.flat ++ J :: p.flat, by simp [cfg, Prog.flat]⟩ (step_T_pos hc)).trans ?_
    refine ((ihb (J :: (p.flat ++ R)) (T :: O)).mono (R' := J :: p.flat)).trans ?_
    have hfin : (Prog.loop b p).flat.reverse ++ O = p.flat.reverse ++ J :: (b.flat.reverse ++ T :: O) := by
      simp [Prog.flat]
    rw [hfin]
    by_cases h1 : s1.1 = 0
    · have : s2 = s1 := by
        obtain ⟨x, y⟩ := s1; simp at h1; subst h1
        exact (Exec.loop_zero_iff.mp hl)
      subst this
      exact (Seg.step' ⟨J, p.flat, rfl⟩ (step_J_zero h1)).trans (ihp R _)
    · refine (Seg.step' ⟨J, p.flat, rfl⟩ (step_J_pos h1)).trans ?_
      have h2 := (ihl (p.flat ++ R) O).mono (R' := p.flat)
      simp only [Prog.flat, List.cons_append, List.append_assoc, List.nil_append] at h2 ⊢
      refine h2.trans ?_
      simpa using ihp R (J :: (b.flat.reverse ++ T :: O))

theorem diverge : ∀ (k : Nat) (t : Prog) (s : State) (R O : List Cmd), (∀ s', ¬ Exec t s s') →
    Inside R (iter k (cfg s (t.flat ++ R) O)) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro t s R O hd
  obtain ⟨c, o⟩ := s
  cases k with
  | zero =>
    cases t with
    | nil => exact absurd (.nil _) (hd _)
    | inc p => exact ⟨I, _, rfl⟩
    | dec p => exact ⟨D, _, rfl⟩
    | swap p => exact ⟨N, _, rfl⟩
    | loop b p => exact ⟨T, b.flat ++ J :: p.flat, by simp [cfg, Prog.flat, iter]⟩
  | succ k =>
    cases t with
    | nil => exact absurd (.nil _) (hd _)
    | inc p =>
      have := ih k (by omega) p (c + 1, o) R (I :: O) (fun s' h => hd s' (.inc h))
      simpa [iter, step, cfg, Prog.flat] using this
    | dec p =>
      have := ih k (by omega) p (c - 1, o) R (D :: O) (fun s' h => hd s' (.dec h))
      simpa [iter, step, cfg, Prog.flat] using this
    | swap p =>
      have := ih k (by omega) p (o, c) R (N :: O) (fun s' h => hd s' (.swap h))
      simpa [iter, step, cfg, Prog.flat] using this
    | loop b p =>
      by_cases hc : c = 0
      · subst hc
        show Inside R (iter k (step _))
        rw [step_T_zero]
        exact ih k (by omega) p (0, o) R _ (fun s' h => hd s' (.skip h))
      · show Inside R (iter k (step _))
        rw [step_T_pos hc]
        by_cases hb : ∃ s1, Exec b (c, o) s1
        · obtain ⟨s1, hb⟩ := hb
          obtain ⟨k1, hk1, hin⟩ := forward hb (J :: (p.flat ++ R)) (T :: O)
          by_cases hk : k < k1
          · exact Inside.of_append (R' := J :: p.flat) (hin k hk)
          · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
            rw [iter_add, hk1]
            cases j with
            | zero => exact ⟨J, p.flat, rfl⟩
            | succ j =>
              show Inside R (iter j (step _))
              by_cases h1 : s1.1 = 0
              · rw [step_J_zero h1]
                exact ih j (by omega) p s1 R _ (fun s' h => hd s' (.iter hc hb (by
                    obtain ⟨x, y⟩ := s1; simp at h1; subst h1; exact Exec.loop_zero_iff.mpr rfl) h))
              · rw [step_J_pos h1]
                exact ih j (by omega) (.loop b p) s1 R O (fun s' h => by
                  obtain ⟨s2, hl, hp⟩ := Exec.loop_split.mp h
                  exact hd s' (.iter hc hb hl hp))
        · exact Inside.of_append (R' := J :: p.flat)
            (ih k (by omega) b (c, o) (J :: (p.flat ++ R)) (T :: O) (fun s' h => hb ⟨s', h⟩))

theorem halts_iff (t : Prog) (c o : Nat) : Halts t.flat c o ↔ ∃ s', Exec t (c, o) s' := by
  constructor
  · rintro ⟨k, hk⟩
    by_contra hd
    have := diverge k t (c, o) [] [] (fun s' h => hd ⟨s', h⟩)
    simp only [List.append_nil] at this
    exact this.not_halted hk
  · rintro ⟨s', h⟩
    obtain ⟨k, hk, -⟩ := forward h [] []
    exact ⟨k, by simp only [List.append_nil] at hk; simp [cfg] at hk ⊢; rw [hk]; rfl⟩

end Counters
