import Guards.GotoSemantics
import Guards.GotoCompile
import Guards.GotoOne

/-! Public decision procedures and halting reductions, stated using the
individual instruction rules. Nonempty lists are rings, current cell first. -/
namespace Jump

def always (p : Code) (xs : Cells) : Bool := decideSimple .always p xs (.inl rfl)
def oneNZ (p : Code) (xs : Cells) (h : jumps p ≤ 1 := by decide) : Bool :=
  decideSimple .nz p xs (.inr ⟨rfl,h⟩)
def oneZ (p : Code) (xs : Cells) (h : jumps p ≤ 1 := by decide) : Bool :=
  One.decideOne p xs h
def nz1 (p : Code) (x : Nat) : Bool := decideThin .nz p [x] (.one x)
def z2 (p : Code) (x y : Nat) : Bool := decideThin .z p [x,y] (.two x y)

variable (p : Code) (xs : Cells)

theorem always_spec (pos : 0 < xs.length) :
    always p xs = true ↔ Finishes .always p p xs :=
  (decideSimple_spec _).trans (halts_iff _ _ _ pos)

theorem oneNZ_spec (pos : 0 < xs.length) (h : jumps p ≤ 1) :
    oneNZ p xs h = true ↔ Finishes .nz p p xs :=
  (decideSimple_spec _).trans (halts_iff _ _ _ pos)

theorem oneZ_spec (pos : 0 < xs.length) (h : jumps p ≤ 1) :
    oneZ p xs h = true ↔ Finishes .z p p xs :=
  (One.decideOne_spec h).trans (halts_iff _ _ _ pos)

theorem nz1_spec (x : Nat) : nz1 p x = true ↔ Finishes .nz p p [x] :=
  (decideThin_spec (.one x)).trans (halts_iff _ _ _ (by simp))

theorem z2_spec (x y : Nat) : z2 p x y = true ↔ Finishes .z p p [x,y] :=
  (decideThin_spec (.two x y)).trans (halts_iff _ _ _ (by simp))

theorem z1_spec (x : Nat) : z1 p x = true ↔ Finishes .z p p [x] :=
  (z1_halts p x).trans (halts_iff _ _ _ (by simp))

open Compiler

theorem universal (v : Target) (prog : List Mixed.Ins) (x y : Nat) :
    let code := compile v prog x y
    Finishes (mode v) code code (zeros v) ↔ Mixed.Halts prog (0,x,y) :=
  (halts_iff _ _ _ (by cases v <;> decide)).symm.trans (Compiler.universal v prog x y)

end Jump
