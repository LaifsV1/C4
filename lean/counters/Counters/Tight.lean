import Counters.Time
import Counters.BB2

/-! Exact command count for the quadratic tail from docs/turing_completeness.md. -/
namespace Counters.Growth
open Cmd

/-- `[-[->+>]>]` -/
def exampleProgram : Prog :=
  .loop (.dec (.loop (.dec (.swap (.inc (.swap .nil)))) (.swap .nil))) .nil

private def inner (x y : Nat) : Config := ⟨x,y,[D,N,I,N,J,N,J],[T,D,T]⟩
private def outer (x : Nat) : Config := ⟨x,0,[D,T,D,N,I,N,J,N,J],[T]⟩

private theorem transfer (x y : Nat) :
    iter (6*x+5) (inner (x+1) y) = ⟨0,y+x+1,[N,J],[J,N,I,N,D,T,D,T]⟩ := by
  induction x generalizing y with
  | zero => rfl
  | succ x ih =>
    rw [show 6*(x+1)+5 = 6+(6*x+5) by omega,iter_add]
    rw [show iter 6 (inner (x+1+1) y) = inner (x+1) (y+1) by simp [iter,inner,step,seek,nesting],ih]
    rw [show y+1+x+1 = y+(x+1)+1 by omega]

private theorem round (n : Nat) :
    iter (6*(n+1)+4) (outer (n+2)) = outer (n+1) := by
  rw [show 6*(n+1)+4 = 2+(6*n+5)+3 by omega,iter_add,iter_add]
  rw [show iter 2 (outer (n+2)) = inner (n+1) 0 by rfl,transfer,Nat.zero_add]
  simp [iter,step,outer,seek,nesting]

private theorem beforeLast (n : Nat) :
    ∃ k, iter k (outer (n+1)) = outer 1 ∧ 2*(k+5) = 6*(n+1)^2 + 2*(n+1) + 2 := by
  induction n with
  | zero => exact ⟨0,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨k,hk,h⟩ := ih
    refine ⟨6*(n+1)+4+k,by rw [iter_add,round,hk],?_⟩
    have e : 6*(n+1+1)^2 + 2*(n+1+1) + 2 =
        6*(n+1)^2 + 2*(n+1) + 2 + 2*(6*(n+1)+4) := by ring
    rw [e]; omega

/-- For input (n,0) the first halt occurs at 3n² + n + 1. -/
theorem tight (n : Nat) :
    ∃ k, First (initial exampleProgram n 0) k ∧ k = 3*n^2+n+1 ∧ n^2 ≤ k := by
  cases n with
  | zero =>
    refine ⟨1,⟨rfl,?_⟩,rfl,by decide⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    exact fun h => nomatch h
  | succ n =>
    obtain ⟨k,hk,he⟩ := beforeLast n
    have last : iter (1+k) (initial exampleProgram (n+1) 0) = outer 1 := by
      rw [iter_add]; exact hk
    refine ⟨k+5,⟨?_,?_⟩,by omega,by omega⟩
    · rw [show k+5 = 1+k+4 by omega,iter_add,last]; rfl
    · intro j hj h
      have hh := halted_mono h (show j ≤ 1+k+3 by omega)
      rw [iter_add,last] at hh
      exact (by decide : ¬ halted (iter 3 (outer 1))) hh

end Counters.Growth
