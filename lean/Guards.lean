import Guards.VirtualResults
import Guards.Modulo
import Guards.Indirect
import Guards.GotoResults
import Guards.FlatMixed
import Guards.ZeroOnly

#print axioms Mixed.universal
#print axioms Mixed.depthBound
#print axioms Mixed.transferDecision
#print axioms Mixed.decideZero_spec

open Mixed Mixed.P

-- Reject ordinary loops even in a zero guard that would be skipped.
#guard !onlyZero (loop skip)
#guard !onlyZero (zero (inc ;; loop skip))

-- A skipped loop, a loop that immediately exits, and a loop that repeats forever.
#guard evalZero (zero skip) (1, 7) == some (1, 7)
#guard evalZero (zero inc) (0, 7) == some (1, 7)
#guard !decideZero (zero skip) (0, 7)

-- Decrement the other counter until it hits zero, then set both to one.
#guard evalZero (zero (swap ;; dec ;; zero (swap ;; inc ;; swap ;; inc) ;; swap))
    (0, 100) == some (1, 1)

#print axioms Rings.universal
#print axioms Rings.syntaxBound
#print axioms Rings.evalFlat_spec
#print axioms Rings.evalMixed_spec

open Rings

#guard evalFlat (loop (dec ;; swap ;; inc ;; swap ;; swap)) [5,0,0] == some [0,5,0]
#guard evalFlat (loop inc) [1] == none
#guard evalFlat (loop swap) [1,2,3,0] == some [0,1,2,3]
#guard evalMixed true (loop dec ;; zero inc) (3,7) == some (1,7)
#guard evalMixed true (loop dec ;; zero skip) (3,7) == none
#guard evalMixed false (loop dec ;; zero skip) (3,7) == some (0,7)

#print axioms Jump.halts_iff
#print axioms Jump.always_spec
#print axioms Jump.oneNZ_spec
#print axioms Jump.oneZ_spec
#print axioms Jump.nz1_spec
#print axioms Jump.z1_spec
#print axioms Jump.z2_spec
#print axioms Jump.universal

#guard Jump.always [.go 2, .go 1] [0,0]
#guard !Jump.always [.inc, .go 0] [0]
#guard Jump.oneNZ [.dec, .go 0] [4,1,2]
#guard !Jump.oneNZ [.inc, .go 0] [0,0]
#guard !Jump.oneZ [.turn, .go 0] [0,0,0]
#guard Jump.oneZ [.turn, .go 0] [0,0,1]
#guard Jump.oneZ [.go 1, .inc] [0,0]
#guard !Jump.z1 [.go 1, .go 0] 0
#guard Jump.nz1 [.dec, .go 0, .go 0] 5
#guard !Jump.nz1 [.inc, .go 0, .go 1] 0
-- One counter grows forever. In the second program it counts down to zero.
#guard !Jump.z2 [.turn, .inc, .turn, .go 0] 0 0
#guard Jump.z2 [.turn, .dec, .go 5, .turn, .go 0] 0 12

#print axioms Indirect.periodic
#print axioms Indirect.cycle_of_live
#print axioms Indirect.time_bound
#print axioms Indirect.decideHalt_spec

section
open Indirect
private def blank (k : Nat) [NeZero k] : State k := ⟨0,0,fun _ => 0⟩
private def table : Code := [.inc,.dec,.inc,.turn,.dec,.dec,.turn,.inc,.jump]
#guard [9,16,21,29].map (fun n => (run table (blank 2) n).pc) == [2,4,1,2]
#guard !decideHalt table (blank 2)
#guard !decideHalt [.turn,.inc,.turn,.jump] (blank 2)
#guard !decideHalt [.inc,.inc,.jump] (blank 1)
#guard decideHalt [.jump] (⟨0,0,fun _ => 1⟩ : State 3)
#guard decideHalt [.turn,.dec,.inc] (blank 4)
end

#print axioms Modulo.branch
#print axioms Modulo.stride
#print axioms Modulo.route
#print axioms Modulo.One.decideHalt_spec

#guard Modulo.One.decideHalt [.dec, .jump, .inc] 3
#guard !Modulo.One.decideHalt [.dec, .jump, .inc] 0
#guard !Modulo.One.decideHalt [.jump] 25
#guard Modulo.One.decideHalt [.jump, .turn] 5
#guard Modulo.One.decideHalt [] 0

#print axioms Virtual.layout
#print axioms Virtual.startup
#print axioms Virtual.timer
#print axioms Virtual.simulation
#print axioms Virtual.universal
#print axioms Virtual.direct
#print axioms Virtual.two_counters

-- Small checks without materialising the exponentially padded translation.
#guard Virtual.size 1 == 12289
#guard Virtual.step [.turn, .inc, .jump] (0,7,3) == some (1,4,7)
#guard Virtual.step [.dec, .turn, .jump] (0,0,6) == some (0,6,0)
#guard Virtual.step [.inc, .dec] (0,3,7) == none
#guard Virtual.step (Virtual.ramp 3 false 4 ++ List.replicate 8 .inc)
  (6,6,0) == some (4,4,4)

-- The 25-instruction example in docs/modulo_jumps.md.
section
private def exampleTimer := Virtual.ramp 5 false 3 ++ List.replicate 7 .inc
private def visits (n : Nat) : Option Virtual.St :=
  Nat.rec (some (10,35,13)) (fun _ s => s.bind (Virtual.step exampleTimer)) n
#guard exampleTimer.length == 25
#guard visits 5 == some (0,25,28)
#guard visits 6 == some (3,28,25)
end
