# How many counters C4 needs

Two Lean theorems about C4 on a ring of `k` counters:

- **Two counters are not enough.** Halting is decidable for balanced programs on two
  counters, from any start state (`Counters/Main.lean`, explained in
  [docs/two_counter_decidability.md](../../docs/two_counter_decidability.md)):

  ```lean
  theorem decide2_spec (p : List Cmd) (hp : Balanced p) (c o : Nat) :
      decide2 p c o = true ↔ Halts p c o
  ```

- **Three are enough.** For `k ≥ 3`, every two-counter Minsky machine compiles to a C4
  program that halts exactly when the machine does (`Counters/Universal.lean`):

  ```lean
  theorem universal (hk : 3 ≤ k) (prog : List Ins) (a b : Nat) :
      RHalts k (compile k prog a b) ↔ MHalts prog a b
  ```

The machines and the definitions used in the statements are in `Counters/Spec.lean`
(two counters) and `Counters/Ring.lean` (`k` counters, and Minsky machines).
Everything else is proof.

This project depends on Mathlib, unlike the busy beaver proofs in `../`. To check it:

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

`Counters/Checks.lean` makes the build print the axioms the theorem uses (only `propext`,
`Classical.choice` and `Quot.sound`) and run the decider on a few programs. To confirm
nothing is assumed or bypassed:

```sh
grep -rnE 'sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|partial|noncomputable' Counters Counters.lean
```

The only hits should be the `#print axioms` commands in `Checks.lean` and the comment above them.
