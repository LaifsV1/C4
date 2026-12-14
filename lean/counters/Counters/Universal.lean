import Counters.Johansen
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Nat.Prime.Basic

/-!
# C4 on a ring of `k ≥ 3` counters simulates every two-counter Minsky machine

`compile k prog a b` is a C4 program, using three of the `k` counters, that halts exactly
when the Minsky machine `prog` halts from registers `a, b`. Since two-counter Minsky
machines are universal (Minsky 1967), so is C4 with three counters.

Route: the configuration `(q, a, b)` is encoded as `n = K * 2^a * 3^b + q`; one machine step
is one step of a Collatz-style map `n ↦ A * (n / m) + B` (with `A, B` read from a table
row `n % m`), and Johansen's construction iterates such maps with three cells.
-/

namespace Counters
open Cmd

variable {k : Nat}

/-! ## Passes of the outer loop on the flat machine -/

theorem riter_halted {c : RConfig} (h : c.new = []) : ∀ n, riter n c = c := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [riter]; rw [show rstep c = c by simp [rstep, h]]; exact ih

theorem pass_cont {B : Prog} {l l' : List Nat} {O : List Cmd} (h0 : l.headD 0 ≠ 0)
    (hB : ExecR B l l') (h1 : l'.headD 0 ≠ 0) :
    ∃ n, 1 ≤ n ∧ riter n (rcfg l (lp B).flat O) = rcfg l' (lp B).flat O := by
  obtain ⟨n1, hn1⟩ := forwardR hB [J] (T :: O)
  refine ⟨1 + n1 + 1, by omega, ?_⟩
  have e1 : rstep (rcfg l (lp B).flat O) = rcfg l (B.flat ++ [J]) (T :: O) := by
    simp only [rstep, rcfg, lp, Prog.flat, List.cons_append, h0, if_false]
  have e2 : rstep (rcfg l' [J] (B.flat.reverse ++ T :: O)) = rcfg l' (lp B).flat O := by
    simp only [rstep, rcfg, h1, if_false]
    rw [seek_T B _ _ _ (by omega), seek_hit]; simp [lp, Prog.flat]
  rw [riter_add, riter_add]
  simp only [riter]; rw [e1, hn1, e2]

theorem pass_exit {B : Prog} {l l' : List Nat} {O : List Cmd} (h0 : l.headD 0 ≠ 0)
    (hB : ExecR B l l') (h1 : l'.headD 0 = 0) :
    ∃ n, (riter n (rcfg l (lp B).flat O)).new = [] := by
  obtain ⟨n, hn⟩ := forwardR (ExecR.loop_step h0 hB (ExecR.loop_zero h1)) [] O
  exact ⟨n, by simp only [List.append_nil] at hn; rw [show lp B = .loop B .nil from rfl, hn]; rfl⟩

/-! ## One step of the map, in passes -/

section
variable (hk : 3 ≤ k) (tbl : List (Nat × Nat × Nat)) (hpos : ∀ e ∈ tbl, 1 ≤ e.1)
  (hc : ∀ e ∈ tbl, e.2.2 ≤ 1) (O : List Cmd)
include hk hpos hc

theorem macro_aux : ∀ q v r (hr : r < tbl.length),
    (tbl[r].2.2 = 0 →
      ∃ t, (riter t (rcfg (V2 k (q * tbl.length + r) 0 (v + 1)) (lp (body k tbl)).flat O)).new = []) ∧
    (tbl[r].2.2 = 1 → ∃ t, 1 ≤ t ∧
      riter t (rcfg (V2 k (q * tbl.length + r) 0 (v + 1)) (lp (body k tbl)).flat O) =
        rcfg (V2 k (tbl[r].1 * (v + q) + tbl[r].2.1) 0 1) (lp (body k tbl)).flat O) := by
  intro q
  induction q with
  | zero =>
    intro v r hr
    have hb := body_exec hk tbl hpos r v
    simp only [hr, dite_true] at hb
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    constructor
    · intro h0; rw [h0] at hb; exact pass_exit (by rw [head_V2]; omega) hb (by rw [head_V2])
    · intro h1; rw [h1] at hb; exact pass_cont (by rw [head_V2]; omega) hb (by rw [head_V2]; omega)
  | succ q ih =>
    intro v r hr
    have hb := body_exec hk tbl hpos ((q + 1) * tbl.length + r) v
    have hnot : ¬ (q + 1) * tbl.length + r < tbl.length := by rw [Nat.succ_mul]; omega
    simp only [hnot, dite_false] at hb
    rw [show (q + 1) * tbl.length + r - tbl.length = q * tbl.length + r by rw [Nat.succ_mul]; omega] at hb
    obtain ⟨n1, hn1, e1⟩ := pass_cont (O := O) (by rw [head_V2]; omega) hb (by rw [head_V2]; omega)
    obtain ⟨ih0, ih1⟩ := ih (v + 1) r hr
    constructor
    · intro h0
      obtain ⟨t, ht⟩ := ih0 h0
      exact ⟨n1 + t, by rw [riter_add, e1]; exact ht⟩
    · intro h1
      obtain ⟨t, ht, e2⟩ := ih1 h1
      refine ⟨n1 + t, by omega, ?_⟩
      rw [riter_add, e1, e2, show v + 1 + q = v + (q + 1) by omega]

end

/-! ## Minsky machines as tables -/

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

/-- The C4 program for machine `prog` started with registers `a, b`. -/
def compile (k : Nat) (prog : List Ins) (a b : Nat) : List Cmd :=
  (incs (enc prog.length (0, a, b)) ⬝ Rt ⬝ Rt ⬝ incs 1 ⬝ lp (body k (table prog))).flat

theorem table_pos (prog : List Ins) : ∀ e ∈ table prog, 1 ≤ e.1 ∧ e.2.2 ≤ 1 := by
  intro e he
  simp only [table, List.mem_map, List.mem_range] at he
  obtain ⟨i, -, rfl⟩ := he
  simp only [entry]
  split
  · simp; omega
  · simp [pr]; split <;> omega
  · split
    · simp [pr]; split <;> omega
    · simp; omega

theorem code_even (a b : Nat) : code a b % 2 = 0 ↔ a ≠ 0 := by
  simp only [code]
  constructor
  · intro h ha; subst ha
    have : Odd (3 ^ b) := Odd.pow (by decide)
    simp at h; exact absurd (Nat.even_iff.mpr h) (Nat.not_even_iff_odd.mpr this)
  · intro ha
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    rw [pow_succ]; rw [Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]; simp

theorem code_three (a b : Nat) : code a b % 3 = 0 ↔ b ≠ 0 := by
  simp only [code]
  constructor
  · intro h hb; subst hb
    simp only [pow_zero, Nat.mul_one] at h
    have h3 : 3 ∣ 2 ^ a := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_three.dvd_of_dvd_pow h3)
    omega
  · intro hb
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
    rw [pow_succ, ← Nat.mul_assoc]; simp

theorem code_succ_left (a b : Nat) : code (a + 1) b = 2 * code a b := by simp [code, pow_succ]; ring
theorem code_succ_right (a b : Nat) : code a (b + 1) = 3 * code a b := by simp [code, pow_succ]; ring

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
      _ = _ := by ring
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
        · simp only [enc, reg, setReg, pr, Bool.false_eq_true, if_false, code_succ_left, hx, hxuw]
          ring
        · simp only [enc, reg, setReg, pr, if_true, code_succ_right, hx, hxuw]
          ring
      | dec r q' z =>
        cases r
        · simp only [reg, setReg, pr, Bool.false_eq_true, if_false]
          by_cases ha : a = 0
          · have hodd : x % 2 ≠ 0 := by rw [← hx]; intro h; exact (code_even a b).mp h ha
            rw [if_neg (by omega), if_pos ha]
            simp only [enc, hx, hxuw]
            ring
          · have hev : x % 2 = 0 := by rw [← hx]; exact (code_even a b).mpr ha
            rw [if_pos (by omega), if_neg ha]
            obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
            simp only [enc, Nat.succ_sub_one]
            have hx2 : x = 2 * code a' b := by rw [← hx, code_succ_left]
            have hcode : code a' b = 3 * u + w / 2 := by omega
            rw [hcode, show 6 * (prog.length + 1) / 2 = 3 * (prog.length + 1) by omega]; ring
        · simp only [reg, setReg, pr, if_true]
          by_cases hb : b = 0
          · have hodd : x % 3 ≠ 0 := by rw [← hx]; intro h; exact (code_three a b).mp h hb
            rw [if_neg (by omega), if_pos hb]
            simp only [enc, hx, hxuw]
            ring
          · have hev : x % 3 = 0 := by rw [← hx]; exact (code_three a b).mpr hb
            rw [if_pos (by omega), if_neg hb]
            obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
            simp only [enc, Nat.succ_sub_one]
            have hx3 : x = 3 * code a b' := by rw [← hx, code_succ_right]
            have hcode : code a b' = 2 * u + w / 3 := by omega
            rw [hcode, show 6 * (prog.length + 1) / 3 = 2 * (prog.length + 1) by omega]; ring
  · rw [show min q prog.length = prog.length by omega, List.getElem?_eq_none (by omega)]
    simp; omega

/-! ## The theorem -/

theorem universal (hk : 3 ≤ k) (prog : List Ins) (a b : Nat) :
    RHalts k (compile k prog a b) ↔ MHalts prog a b := by
  have hpos : ∀ e ∈ table prog, 1 ≤ e.1 := fun e he => (table_pos prog e he).1
  have hc : ∀ e ∈ table prog, e.2.2 ≤ 1 := fun e he => (table_pos prog e he).2
  let pre := incs (enc prog.length (0, a, b)) ⬝ Rt ⬝ Rt ⬝ incs 1
  let outer := lp (body k (table prog))
  let H : List Nat → RConfig := fun l => rcfg l outer.flat pre.flat.reverse
  let σ : Nat → MState := fun j => (mstep prog)^[j] (0, a, b)
  have hσ : ∀ j, σ (j + 1) = mstep prog (σ j) := fun j => Function.iterate_succ_apply' _ _ _
  have hHnew : ∀ l, (H l).new ≠ [] := by intro l; simp [H, rcfg, outer, lp, Prog.flat]
  -- reaching the outer loop
  have start : ∃ t, riter t ⟨List.replicate k 0, compile k prog a b, []⟩ =
      H (V2 k (enc prog.length (σ 0)) 0 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hrep : List.replicate (j + 3) 0 = V0 (j + 3) 0 0 0 := by
      simp [V0, Zs, List.replicate_succ]
    have hpre : ExecR pre (V0 (j + 3) 0 0 0) (V2 (j + 3) (enc prog.length (0, a, b)) 0 1) := by
      have := (incs_V0 (k := j + 3) (enc prog.length (0, a, b)) 0 0 0).app ((Rt01 hk _ _ _).app
        ((Rt12 hk _ _ _).app (incs_V2 1 _ _ _)))
      simpa using this
    obtain ⟨t, ht⟩ := forwardR hpre outer.flat []
    refine ⟨t, ?_⟩
    have hflat : compile (j + 3) prog a b = pre.flat ++ outer.flat := by
      simp [compile, pre, outer, Prog.flat_app]
    rw [hflat, hrep]
    rw [List.append_nil] at ht; exact ht
  -- one machine step
  have stepH : ∀ j, (σ j).1 < prog.length →
      ∃ t, 1 ≤ t ∧ riter t (H (V2 k (enc prog.length (σ j)) 0 1)) =
        H (V2 k (enc prog.length (σ (j + 1))) 0 1) := by
    intro j hj
    obtain ⟨hlt, hc0, hst⟩ := enc_row prog (σ j)
    have h1 : (table prog)[enc prog.length (σ j) % (table prog).length].2.2 = 1 := by
      have := hc _ (List.getElem_mem hlt); have := hc0.not.mpr (by omega); omega
    obtain ⟨-, h⟩ := macro_aux hk (table prog) hpos hc pre.flat.reverse
      (enc prog.length (σ j) / (table prog).length) 0 _ hlt
    obtain ⟨t, ht, e⟩ := h h1
    refine ⟨t, ht, ?_⟩
    rw [Nat.div_add_mod' (enc prog.length (σ j)) (table prog).length] at e
    simp only [Nat.zero_add] at e
    rw [hσ, ← hst hj]
    exact e
  have stopH : ∀ j, prog.length ≤ (σ j).1 →
      ∃ t, (riter t (H (V2 k (enc prog.length (σ j)) 0 1))).new = [] := by
    intro j hj
    obtain ⟨hlt, hc0, -⟩ := enc_row prog (σ j)
    obtain ⟨h, -⟩ := macro_aux hk (table prog) hpos hc pre.flat.reverse
      (enc prog.length (σ j) / (table prog).length) 0 _ hlt
    obtain ⟨t, ht⟩ := h (hc0.mpr hj)
    rw [Nat.div_add_mod' (enc prog.length (σ j)) (table prog).length] at ht
    exact ⟨t, ht⟩
  obtain ⟨t0, ht0⟩ := start
  constructor
  · rintro ⟨T0, hT0⟩
    by_contra hM
    have hall : ∀ j, (σ j).1 < prog.length := fun j => by
      by_contra h; exact hM ⟨j, by simpa [σ] using h⟩
    have reach : ∀ j, ∃ t, j ≤ t ∧
        riter t ⟨List.replicate k 0, compile k prog a b, []⟩ = H (V2 k (enc prog.length (σ j)) 0 1) := by
      intro j
      induction j with
      | zero => exact ⟨t0, by omega, ht0⟩
      | succ j ih =>
        obtain ⟨t, htj, e⟩ := ih
        obtain ⟨t', ht', e'⟩ := stepH j (hall j)
        exact ⟨t + t', by omega, by rw [riter_add, e, e']⟩
    obtain ⟨t, ht, e⟩ := reach T0
    have : riter t ⟨List.replicate k 0, compile k prog a b, []⟩ =
        riter T0 ⟨List.replicate k 0, compile k prog a b, []⟩ := by
      rw [show t = T0 + (t - T0) by omega, riter_add, riter_halted hT0]
    rw [this] at e
    exact hHnew _ (e ▸ hT0)
  · rintro hM
    have hex : ∃ j, prog.length ≤ (σ j).1 := by obtain ⟨j, hj⟩ := hM; exact ⟨j, hj⟩
    have hlt : ∀ j < Nat.find hex, (σ j).1 < prog.length := fun j hj => by
      have := Nat.find_min hex hj; omega
    have reach : ∀ j ≤ Nat.find hex, ∃ t,
        riter t ⟨List.replicate k 0, compile k prog a b, []⟩ = H (V2 k (enc prog.length (σ j)) 0 1) := by
      intro j
      induction j with
      | zero => exact fun _ => ⟨t0, ht0⟩
      | succ j ih =>
        intro hj
        obtain ⟨t, e⟩ := ih (by omega)
        obtain ⟨t', -, e'⟩ := stepH j (hlt j (by omega))
        exact ⟨t + t', by rw [riter_add, e, e']⟩
    obtain ⟨t, e⟩ := reach _ (Nat.le_refl _)
    obtain ⟨t', e'⟩ := stopH _ (Nat.find_spec hex)
    exact ⟨t + t', by rw [riter_add, e]; exact e'⟩

end Counters
