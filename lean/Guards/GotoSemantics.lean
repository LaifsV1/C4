import Guards.Goto

/-! A direct instruction-by-instruction account of halting. The first
code parameter is the entire program, the second is the unread suffix. -/
namespace Jump
open Op

inductive Finishes (m : Mode) (p : Code) : Code → Cells → Prop where
  | endOfCode : Finishes m p [] xs
  | inc : Finishes m p r ((x+1)::xs) → Finishes m p (.inc::r) (x::xs)
  | dec : Finishes m p r ((x-1)::xs) → Finishes m p (.dec::r) (x::xs)
  | turn : Finishes m p r (xs ++ [x]) → Finishes m p (.turn::r) (x::xs)
  | taken : test m x = true → Finishes m p (p.drop q) (x::xs) → Finishes m p (go q::r) (x::xs)
  | fall : test m x = false → Finishes m p r (x::xs) → Finishes m p (go q::r) (x::xs)

variable {m : Mode} {p r : Code} {xs : Cells}

private def resume (m : Mode) (p : Code) : Option State → Prop
  | none => True
  | some (q,d) => Stops (step m p) (min q p.length,d)

private theorem restart {q d} :
    resume m p (scan m (p.drop q) d) ↔ Stops (step m p) (min q p.length,d) := by
  let s := (min q p.length,d)
  have he : step m p s = (scan m (p.drop q) d).map (fun t => (min t.1 p.length,t.2)) :=
    readAt m p q d
  cases h : scan m (p.drop q) d with
  | none => exact ⟨fun _ => ⟨0,by rw [h] at he; exact he⟩,fun _ => trivial⟩
  | some t =>
    have e : step m p s = some (min t.1 p.length,t.2) := by rw [h] at he; exact he
    change Stops (step m p) (min t.1 p.length,t.2) ↔ Stops (step m p) s
    constructor
    · rintro ⟨n,h⟩
      exact ⟨n+1,by rw [afterStep e,h]⟩
    · rintro ⟨_|n,h⟩
      · rw [run,e] at h; contradiction
      · exact ⟨n,by rwa [afterStep e] at h⟩

private theorem sound (h : Finishes m p r xs) : resume m p (scan m r xs) := by
  induction h with
  | endOfCode => trivial
  | taken ht _ ih => rw [scan,ite_eq_left ht]; exact restart.mp ih
  | fall ht _ ih => simpa [scan,ht] using ih
  | _ => assumption

private theorem expandScan (pos : 0 < xs.length)
    (h : ∀ q d, scan m r xs = some (q,d) → Finishes m p (p.drop q) d) :
    Finishes m p r xs := by
  induction r generalizing xs with
  | nil => exact .endOfCode
  | cons op r ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases op with
      | inc => exact .inc (ih (by simp) h)
      | dec => exact .dec (ih (by simp) h)
      | turn => exact .turn (ih (by simp) h)
      | go q =>
        cases e : test m x with
        | true => exact .taken e (h q _ (by simp [scan,e]))
        | false => exact .fall e (ih pos (by simpa [scan,e] using h))

theorem halts_iff (m p xs) (pos : 0 < List.length xs) :
    Halts m p xs ↔ Finishes m p p xs := by
  constructor
  · rintro ⟨n,h⟩
    suffices ∀ (pc : Nat) (d : Cells), 0 < d.length →
        step m p (run (step m p) (pc,d) n) = none → Finishes m p (p.drop pc) d from
      this 0 xs pos h
    clear h
    induction n with
    | zero =>
      intro pc d hd he
      apply expandScan hd
      intro q u hu
      rw [run,step,hu] at he
      contradiction
    | succ n ih =>
      intro pc d hd he
      apply expandScan hd
      intro q u hu
      have e : step m p (pc,d) = some (min q p.length,u) := by rw [step,hu]; rfl
      rw [afterStep e] at he
      have len : u.length = d.length := scanLen (t := (q,u)) hu
      have hh := ih _ _ (by omega) he
      by_cases hq : q ≤ p.length
      · rwa [Nat.min_eq_left hq] at hh
      · rw [List.drop_eq_nil_of_le (by omega)]
        exact .endOfCode
  · intro h
    exact (restart (q := 0)).mp (sound h)

end Jump
