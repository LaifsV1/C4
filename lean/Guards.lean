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
