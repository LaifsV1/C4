import C4.BusyBeaver

/-!
# A lower bound for BB(18)

`+[>++[->+++>-]+>>]` halts after 5,983,244 steps, so BB(18) is at least that. The upper
bound is open: some programs of size 18 are not yet known to halt or run forever.
-/

namespace C4

theorem bb18_champion : HaltsAt (parse "+[>++[->+++>-]+>>]") 5983244 :=
  haltsAt_of_firstHalt (fuel := 6000000) (by native_decide)

theorem bb18_lower {B : Nat} (h : IsBB 18 B) : 5983244 ≤ B :=
  h.1 (parse "+[>++[->+++>-]+>>]") (by native_decide) (by native_decide) (by native_decide)
    _ bb18_champion

end C4
