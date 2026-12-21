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
