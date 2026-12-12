import C4.BusyBeaver

/-!
# Proved busy beaver values

Each upper bound is checked by running the verified checker over every program
(`native_decide`: the check is compiled and run, trusting Lean's compiler).
Each champion's run is checked the same way.
-/

namespace C4

theorem bb1 : IsBB 1 1 :=
  ⟨bbUpper_of_check (Kmax := 4) (fuel := 100000) (by native_decide),
   parse "+", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 100) (by native_decide)⟩
theorem bb2 : IsBB 2 2 :=
  ⟨bbUpper_of_check (Kmax := 4) (fuel := 100000) (by native_decide),
   parse "++", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 100) (by native_decide)⟩
theorem bb3 : IsBB 3 3 :=
  ⟨bbUpper_of_check (Kmax := 4) (fuel := 100000) (by native_decide),
   parse "+++", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 100) (by native_decide)⟩
theorem bb4 : IsBB 4 4 :=
  ⟨bbUpper_of_check (Kmax := 4) (fuel := 100000) (by native_decide),
   parse "++++", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 100) (by native_decide)⟩
theorem bb5 : IsBB 5 8 :=
  ⟨bbUpper_of_check (Kmax := 4) (fuel := 100000) (by native_decide),
   parse "++[-]", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 100) (by native_decide)⟩
theorem bb6 : IsBB 6 12 :=
  ⟨bbUpper_of_check (Kmax := 4) (fuel := 100000) (by native_decide),
   parse "+++[-]", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 100) (by native_decide)⟩
theorem bb7 : IsBB 7 16 :=
  ⟨bbUpper_of_check (Kmax := 4) (fuel := 100000) (by native_decide),
   parse "++++[-]", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 100) (by native_decide)⟩
theorem bb8 : IsBB 8 20 :=
  ⟨bbUpper_of_check (Kmax := 4) (fuel := 100000) (by native_decide),
   parse "+++++[-]", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 100) (by native_decide)⟩
theorem bb9 : IsBB 9 24 :=
  ⟨bbUpper_of_check (Kmax := 4) (fuel := 100000) (by native_decide),
   parse "++++++[-]", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 100) (by native_decide)⟩
theorem bb10 : IsBB 10 30 :=
  ⟨bbUpper_of_check (Kmax := 4) (fuel := 100000) (by native_decide),
   parse "+++++[+--]", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 100) (by native_decide)⟩

end C4
