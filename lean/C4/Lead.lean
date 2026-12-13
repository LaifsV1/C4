import C4.Suffix
import C4.BusyBeaver

/-!
# Programs starting with `-`, `>` or `[`

On zero counters, a leading `-` or `>` changes nothing, so `c :: q` runs exactly one step longer
than `q`. A leading `[` skips to its matching `]`, so `[a]r` runs one step longer than `r`.
In both cases the rest of the run is the run of a shorter balanced program, with some extra
commands sitting below the zipper's `old` list; they're never reached, because in a balanced
program every backward jump finds its `[` (`found_back`).
-/

namespace C4
open Cmd

/-- `seek` finds its `close` within `src`. -/
def FoundIn (close : Cmd) : Int → List Cmd → Prop
  | _, [] => False
  | d, x :: r => (x = close ∧ d = 0) ∨ (¬ (x = close ∧ d = 0) ∧ FoundIn close (d + nesting close x) r)

theorem seek_found_append (close : Cmd) (t : List Cmd) : ∀ (d : Int) (src dst : List Cmd),
    FoundIn close d src →
      seek close d (src ++ t) dst = ((seek close d src dst).1 ++ t, (seek close d src dst).2)
  | _, [], _, h => by simp [FoundIn] at h
  | d, x :: src, dst, h => by
    unfold seek
    by_cases hx : x = close ∧ d = 0
    · simp [hx]
    · simp only [hx, ite_false, List.cons_append]
      simp only [FoundIn, hx, false_or, not_false_eq_true, true_and] at h
      exact seek_found_append close t _ src (x :: dst) h

theorem seek_cons (close : Cmd) (d : Int) (x : Cmd) (r dst : List Cmd) :
    seek close d (x :: r) dst =
      if x = close ∧ d = 0 then (r, x :: dst) else seek close (d + nesting close x) r (x :: dst) := by
  rw [seek]

/-- Forward: skipping from inside `e + 1` open brackets leaves a balanced rest. -/
theorem seek_fwd_bal : ∀ (e : Nat) (src dst : List Cmd), balB (e + 1) src = true →
    balB 0 (seek J (e : Int) src dst).1 = true
  | e, [], dst, h => by simp [balB] at h
  | e, x :: src, dst, h => by
    rw [seek_cons]
    cases x with
    | J =>
      by_cases he : e = 0
      · subst he; simp [balB] at h ⊢; exact h
      · have hne : ¬ (J = J ∧ (e : Int) = 0) := fun h => he (by have := h.2; omega)
        have e1 : (e : Int) + nesting J J = ((e - 1 : Nat) : Int) := by simp [nesting]; omega
        rw [if_neg hne, e1]
        apply seek_fwd_bal (e - 1) src
        simp only [balB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        have : e - 1 + 1 = e := by omega
        rw [this]; exact h.2
    | T =>
      have e1 : (e : Int) + nesting J T = ((e + 1 : Nat) : Int) := by simp [nesting]
      rw [if_neg (fun h => by simp at h), e1]
      exact seek_fwd_bal (e + 1) src _ (by simpa [balB] using h)
    | I =>
      rw [if_neg (fun h => by simp at h), show (e : Int) + nesting J I = e by simp [nesting]]
      exact seek_fwd_bal e src _ (by simpa [balB] using h)
    | D =>
      rw [if_neg (fun h => by simp at h), show (e : Int) + nesting J D = e by simp [nesting]]
      exact seek_fwd_bal e src _ (by simpa [balB] using h)
    | N =>
      rw [if_neg (fun h => by simp at h), show (e : Int) + nesting J N = e by simp [nesting]]
      exact seek_fwd_bal e src _ (by simpa [balB] using h)
    | Out =>
      rw [if_neg (fun h => by simp at h), show (e : Int) + nesting J Out = e by simp [nesting]]
      exact seek_fwd_bal e src _ (by simpa [balB] using h)
    | In =>
      rw [if_neg (fun h => by simp at h), show (e : Int) + nesting J In = e by simp [nesting]]
      exact seek_fwd_bal e src _ (by simpa [balB] using h)

/-- Bracket depth along a list, `none` if it ever goes negative. -/
def pv : Nat → List Cmd → Option Nat
  | d, [] => some d
  | d, T :: r => pv (d + 1) r
  | d, J :: r => if d = 0 then none else pv (d - 1) r
  | d, _ :: r => pv d r

theorem balB_append : ∀ (d : Nat) (a b : List Cmd), balB d (a ++ b) = true →
    ∃ D, pv d a = some D ∧ balB D b = true
  | d, [], b, h => ⟨d, rfl, h⟩
  | d, x :: a, b, h => by
    cases x with
    | T => exact balB_append (d + 1) a b (by simpa [balB] using h)
    | J =>
      simp only [List.cons_append, balB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨D, h1, h2⟩ := balB_append (d - 1) a b h.2
      exact ⟨D, by simp [pv, h.1, h1], h2⟩
    | I | D | N | Out | In => exact balB_append d a b (by simpa [balB] using h)

theorem pv_snoc : ∀ (d : Nat) (a : List Cmd) (x : Cmd),
    pv d (a ++ [x]) = (pv d a).bind (fun D => pv D [x])
  | d, [], x => by simp [pv]
  | d, y :: a, x => by
    cases y with
    | T => simp only [List.cons_append, pv]; exact pv_snoc (d + 1) a x
    | J =>
      simp only [List.cons_append, pv]
      split
      · rfl
      · exact pv_snoc (d - 1) a x
    | I | D | N | Out | In => simp only [List.cons_append, pv]; exact pv_snoc d a x

/-- Backward: scanning `l` (a reversed prefix of depth `D`) from depth `e < D` finds a `[`. -/
theorem found_back : ∀ (l : List Cmd) (d Dp e : Nat), pv d l.reverse = some Dp → e + d < Dp →
    FoundIn T (e : Int) l
  | [], d, Dp, e, h, he => by simp [pv] at h; omega
  | x :: l, d, Dp, e, h, he => by
    rw [List.reverse_cons, pv_snoc] at h
    cases hp : pv d l.reverse with
    | none => rw [hp] at h; simp at h
    | some D' =>
      rw [hp] at h
      cases x with
      | T =>
        simp [pv] at h
        by_cases he0 : e = 0
        · left; simp [he0]
        · right
          refine ⟨by simp [he0], ?_⟩
          have e1 : (e : Int) + nesting T T = ((e - 1 : Nat) : Int) := by simp [nesting]; omega
          rw [e1]; exact found_back l d D' (e - 1) hp (by omega)
      | J =>
        simp [pv] at h
        right
        refine ⟨by simp, ?_⟩
        have e1 : (e : Int) + nesting T J = ((e + 1 : Nat) : Int) := by simp [nesting]
        rw [e1]; exact found_back l d D' (e + 1) hp (by omega)
      | I | D | N | Out | In =>
        simp [pv] at h
        right
        refine ⟨by simp, ?_⟩
        rw [show ∀ y : Cmd, y ≠ T → y ≠ J → (e : Int) + nesting T y = e by
          intro y h1 h2; simp [nesting, h1, h2]] <;> (try decide)
        exact found_back l d D' e hp (by omega)

theorem found_of_inv {q : List Cmd} (hb : balB 0 q = true) {c : Config} (hinv : Inv q c)
    {rest : List Cmd} (hn : c.new = J :: rest) : FoundIn T 0 c.old := by
  unfold Inv at hinv
  rw [hn] at hinv
  rw [← hinv] at hb
  obtain ⟨D, h1, h2⟩ := balB_append 0 _ _ hb
  have hD : D ≠ 0 := by simp [balB] at h2; exact h2.1
  have := found_back c.old 0 D 0 (by simpa using h1) (by omega)
  simpa using this

def oext (X : List Cmd) (c : Config) : Config := { c with old := c.old ++ X }

theorem step_oext (X : List Cmd) (c : Config)
    (hf : ∀ rest, c.new = J :: rest → FoundIn T 0 c.old) :
    step (oext X c) = oext X (step c) := by
  unfold step oext
  match hn : c.new with
  | [] => simp [hn]
  | I :: _ => simp [hn]
  | D :: _ => simp [hn]
  | N :: _ => simp [hn]
  | Out :: _ => simp [hn]
  | In :: _ => simp only [hn]; split <;> simp
  | T :: rest =>
    simp only [hn]
    by_cases hz : c.r1 = 0
    · simp only [hz, ite_true]
      have := seek_dst_append J X 0 rest (T :: c.old)
      simp only [List.cons_append] at this
      rw [this]
    · simp [hz]
  | J :: rest =>
    simp only [hn]
    by_cases hz : c.r1 = 0
    · simp [hz]
    · simp only [hz, ite_false]
      rw [seek_found_append T X 0 c.old (J :: rest) (hf rest hn)]

theorem lockstep_oext {q : List Cmd} (hb : balB 0 q = true) (X : List Cmd) :
    ∀ (k : Nat) (c : Config), Inv q c → iter k (oext X c) = oext X (iter k c)
  | 0, c, _ => rfl
  | k + 1, c, hinv => by
    show iter k (step (oext X c)) = oext X (iter k (step c))
    rw [step_oext X c (fun rest hn => found_of_inv hb hinv hn)]
    exact lockstep_oext hb X k (step c) (inv_step hinv)

theorem haltsAt_of_lockstep {p q : List Cmd} {X : List Cmd} (hb : balB 0 q = true)
    (h1 : step (init p) = oext X (init q)) (hp : p ≠ []) {k : Nat} (hk : HaltsAt p k) :
    1 ≤ k ∧ HaltsAt q (k - 1) := by
  have key : ∀ j, iter (j + 1) (init p) = oext X (iter j (init q)) := by
    intro j
    show iter j (step (init p)) = _
    rw [h1]; exact lockstep_oext hb X j _ (inv_init q [])
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; have := hk.1; simp [iter, halted, init] at this; exact absurd this hp
    · exact h0
  refine ⟨hk1, ?_, ?_⟩
  · have := hk.1
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [key] at this
    simpa [halted, oext] using this
  · intro j hj hh
    apply hk.2 (j + 1) (by omega)
    rw [key]; simpa [halted, oext] using hh

/-- `-q` and `>q` run one step longer than `q`. -/
theorem lead_DN {c : Cmd} (hc : c = D ∨ c = N) {q : List Cmd} (hb : balB 0 q = true)
    {k : Nat} (hk : HaltsAt (c :: q) k) : HaltsAt q (k - 1) := by
  have h1 : step (init (c :: q)) = oext [c] (init q) := by
    rcases hc with rfl | rfl <;> simp [step, init, oext, dec]
  exact (haltsAt_of_lockstep hb h1 (by simp) hk).2

/-- `[a]r` runs one step longer than `r`, a balanced program no longer than `q`. -/
theorem seek_snd_len (close : Cmd) : ∀ (d : Int) (src dst : List Cmd),
    dst.length ≤ (seek close d src dst).2.length
  | _, [], dst => by simp [seek]
  | d, x :: src, dst => by
    unfold seek
    split
    · simp
    · have := seek_snd_len close (d + nesting close x) src (x :: dst); simp at this ⊢; omega

theorem lead_T {q : List Cmd} (hb : balB 1 q = true) {k : Nat} (hk : HaltsAt (T :: q) k) :
    ∃ r : List Cmd, r.length ≤ q.length ∧ (∀ x ∈ r, x ∈ T :: q) ∧ balB 0 r = true ∧
      HaltsAt r (k - 1) := by
  let res := seek J 0 q [T]
  have hrb : balB 0 res.1 = true := by simpa using seek_fwd_bal 0 q [T] (by simpa using hb)
  have hfwd := seek_fwd J 0 q [T]
  have h1 : step (init (T :: q)) = oext res.2 (init res.1) := by
    simp [step, init, oext, res]
  -- `res.1` is a suffix of `T :: q`
  have hsuf : res.2.reverse ++ res.1 = T :: q := by simpa using hfwd
  refine ⟨res.1, ?_, ?_, hrb, (haltsAt_of_lockstep hrb h1 (by simp) hk).2⟩
  · have := congrArg List.length hsuf
    simp at this
    -- `res.2` contains at least the `[`
    have hne : 1 ≤ res.2.length := by
      have := seek_snd_len J 0 q [T]
      simpa using this
    omega
  · intro x hx
    rw [← hsuf]; exact List.mem_append_right _ hx

end C4
