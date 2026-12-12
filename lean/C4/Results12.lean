import C4.BusyBeaver

set_option maxHeartbeats 0

namespace C4

theorem bb12 : IsBB 12 42 :=
  ⟨bbUpper_of_check (Kmax := 8) (fuel := 100000) (by native_decide),
   parse "+++++++[+--]", by native_decide, by native_decide, by native_decide,
   haltsAt_of_firstHalt (fuel := 1000) (by native_decide)⟩

end C4
