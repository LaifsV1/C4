import Counters.Bridge
import Counters.Complete

/-!
# Halting is decidable for C4 on a ring of two counters

`decide2 p c o` runs the machine of `Spec.lean` symbolically: it searches for the least
fuel `n` at which either the fuel-bounded interpreter halts or the checker certifies that
the program never halts, and answers accordingly. `decide2_spec` says it is correct for
every balanced program and every start state.
-/

namespace Counters
open Cmd

/-! ## Parsing a balanced command list back into a syntax tree -/

def parseAux : Nat → List Cmd → Option (Prog × List Cmd)
  | 0, _ => none
  | _ + 1, [] => some (.nil, [])
  | n + 1, I :: xs => (parseAux n xs).map fun r => (.inc r.1, r.2)
  | n + 1, D :: xs => (parseAux n xs).map fun r => (.dec r.1, r.2)
  | n + 1, N :: xs => (parseAux n xs).map fun r => (.swap r.1, r.2)
  | _ + 1, J :: xs => some (.nil, J :: xs)
  | n + 1, T :: xs =>
    match parseAux n xs with
    | some (b, J :: r) => (parseAux n r).map fun q => (.loop b q.1, q.2)
    | _ => none

def parse (l : List Cmd) : Option Prog :=
  match parseAux (l.length + 1) l with
  | some (t, []) => some t
  | _ => none

theorem parseAux_flat : ∀ (t : Prog) (r : List Cmd) (n : Nat), (r = [] ∨ ∃ r', r = J :: r') →
    (t.flat ++ r).length < n → parseAux n (t.flat ++ r) = some (t, r)
  | .nil, r, n, hr, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rcases hr with rfl | ⟨r', rfl⟩ <;> rfl
  | .inc p, r, n, hr, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [Prog.flat] at hn; omega⟩
    simp only [Prog.flat, List.cons_append, parseAux]
    rw [parseAux_flat p r n hr (by simp [Prog.flat] at hn ⊢; omega)]; rfl
  | .dec p, r, n, hr, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [Prog.flat] at hn; omega⟩
    simp only [Prog.flat, List.cons_append, parseAux]
    rw [parseAux_flat p r n hr (by simp [Prog.flat] at hn ⊢; omega)]; rfl
  | .swap p, r, n, hr, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [Prog.flat] at hn; omega⟩
    simp only [Prog.flat, List.cons_append, parseAux]
    rw [parseAux_flat p r n hr (by simp [Prog.flat] at hn ⊢; omega)]; rfl
  | .loop b p, r, n, hr, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [Prog.flat] at hn; omega⟩
    simp only [Prog.flat, List.cons_append, List.append_assoc, parseAux]
    rw [parseAux_flat b (J :: (p.flat ++ r)) n (Or.inr ⟨_, rfl⟩)
      (by simp [Prog.flat] at hn ⊢; omega)]
    simp only
    rw [parseAux_flat p r n hr (by simp [Prog.flat] at hn ⊢; omega)]; rfl

theorem parse_flat (t : Prog) : parse t.flat = some t := by
  have := parseAux_flat t [] (t.flat.length + 1) (Or.inl rfl) (by simp)
  simp only [List.append_nil] at this
  simp [parse, this]

/-! ## The decider -/

theorem exists_fuel (t : Prog) (s : State) :
    ∃ n, (evalN n t s).isSome = true ∨ checkDiv n t s = true := by
  by_cases h : ∃ s', Exec t s s'
  · obtain ⟨s', h⟩ := h
    obtain ⟨n, hn⟩ := evalN_complete h
    exact ⟨n, Or.inl (by simp [hn])⟩
  · obtain ⟨N, hN⟩ := checkDiv_complete t s (fun s' h' => h ⟨s', h'⟩)
    exact ⟨N, Or.inr (hN N (Nat.le_refl _))⟩

def decTree (t : Prog) (s : State) : Bool :=
  (evalN (Nat.find (exists_fuel t s)) t s).isSome

theorem decTree_spec (t : Prog) (s : State) : decTree t s = true ↔ ∃ s', Exec t s s' := by
  have hspec := Nat.find_spec (exists_fuel t s)
  constructor
  · intro h
    simp only [decTree, Option.isSome_iff_exists] at h
    obtain ⟨s', hs'⟩ := h
    exact ⟨s', evalN_sound hs'⟩
  · rintro ⟨s', h⟩
    rcases hspec with h1 | h1
    · exact h1
    · exact absurd h (checkDiv_sound _ t s h1 s')

/-- The decision procedure for halting of balanced 2-counter C4 programs. -/
def decide2 (p : List Cmd) (c o : Nat) : Bool :=
  match parse p with
  | some t => decTree t (c, o)
  | none => false

theorem decide2_spec (p : List Cmd) (hp : Balanced p) (c o : Nat) :
    decide2 p c o = true ↔ Halts p c o := by
  obtain ⟨t, rfl⟩ := hp
  rw [decide2, parse_flat, halts_iff]
  exact decTree_spec t (c, o)

end Counters
