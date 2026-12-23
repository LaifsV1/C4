import Init

/-! A computed jump reads the current counter as an absolute instruction
address. A finite program on a finite ring has a uniform time bound on
all halting runs, independent of the initial counter values. -/
namespace Indirect

inductive Op | inc | dec | turn | jump
  deriving Repr, DecidableEq

abbrev Code := List Op

structure State (k : Nat) where
  pc : Nat
  ptr : Fin k
  cell : Fin k → Nat

variable {k : Nat} [NeZero k]

def step (p : Code) (s : State k) : State k :=
  match p[s.pc]? with
  | none => s
  | some .inc => ⟨s.pc+1,s.ptr,fun i => if i = s.ptr then s.cell i + 1 else s.cell i⟩
  | some .dec => ⟨s.pc+1,s.ptr,fun i => if i = s.ptr then s.cell i - 1 else s.cell i⟩
  | some .turn => ⟨s.pc+1,s.ptr+1,s.cell⟩
  | some .jump => ⟨s.cell s.ptr,s.ptr,s.cell⟩

def run (p : Code) (s : State k) : Nat → State k
  | 0 => s
  | n+1 => step p (run p s n)

def Halts (p : Code) (s : State k) := ∃ n, p.length ≤ (run p s n).pc

-- Only a jump can make control depend on a counter.
def Reads (p : Code) (s : State k) (i : Fin k) :=
  p[s.pc]? = some .jump ∧ s.ptr = i

def Agree (a : List (Fin k)) (s t : State k) :=
  s.pc = t.pc ∧ s.ptr = t.ptr ∧ ∀ i ∈ a, s.cell i = t.cell i

variable (p : Code) (s : State k)

private theorem next {a : List (Fin k)} {u v : State k}
    (h : Agree a u v) (r : ∀ i, Reads p u i → i ∈ a) :
    Agree a (step p u) (step p v) := by
  obtain ⟨e,f,g⟩ := h
  have j : p[u.pc]? = some .jump → u.cell u.ptr = v.cell u.ptr :=
    fun hj => g _ (r _ ⟨hj,rfl⟩)
  unfold step Agree
  rw [← e, ← f]
  cases h : p[u.pc]? with
  | none => exact ⟨e,f,g⟩
  | some op =>
    cases op <;> simp only [true_and, j, h] <;>
      first | exact g | (intro i hi; rw [g i hi]) | exact ⟨j h,g⟩

private theorem dropBound (t d : Nat) (i : Fin k) :
    (run p s t).cell i ≤ (run p s (t+d)).cell i + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h (u : State k) : u.cell i ≤ (step p u).cell i + 1 := by
      unfold step
      split <;> (try dsimp) <;> (try split) <;> omega
    have := h (run p s (t+d))
    rw [Nat.add_succ t d,run.eq_2]
    omega

-- A repeated control state need only agree on cells used as addresses
-- between the two visits. The other cells are free to drift.
def Cycle (i j : Nat) : Prop :=
  i < j ∧ ∃ a : List (Fin k), Agree a (run p s i) (run p s j) ∧
    ∀ t, i ≤ t → t < j → ∀ x, Reads p (run p s t) x → x ∈ a


theorem periodic {i j : Nat} (c : Cycle p s i j) :
    ∀ n, (run p s (i+n)).pc = (run p s (j+n)).pc ∧
         (run p s (i+n)).ptr = (run p s (j+n)).ptr := by
  obtain ⟨lt,a,eq,r⟩ := c
  suffices ∀ n, ∃ t, i ≤ t ∧ t < j ∧ Agree a (run p s t) (run p s (i+n)) ∧
      Agree a (run p s t) (run p s (j+n)) by
    intro n
    obtain ⟨_,_,_,u,v⟩ := this n
    exact ⟨u.1.symm.trans v.1,u.2.1.symm.trans v.2.1⟩
  intro n
  induction n with
  | zero => exact ⟨i,by omega,lt,⟨rfl,rfl,fun _ _ => rfl⟩,eq⟩
  | succ n ih =>
    obtain ⟨t,l,h,u,v⟩ := ih
    rw [Nat.add_succ,Nat.add_succ j,run.eq_2,run.eq_2]
    have u' := next p u (r t l h)
    have v' := next p v (r t l h)
    by_cases e : t+1 = j
    · have join {w : State k} (hw : Agree a (run p s (t+1)) w) :
          Agree a (run p s i) w := by
        rw [e] at hw
        exact ⟨eq.1.trans hw.1,eq.2.1.trans hw.2.1,
          fun x hx => (eq.2.2 x hx).trans (hw.2.2 x hx)⟩
      exact ⟨i,by omega,lt,join u',join v'⟩
    · exact ⟨t+1,by omega,by omega,u',v'⟩

-- Pack a projection into a natural number for a finite pigeonhole argument.
def pack (b : Nat) (v : Fin k → Nat) : List (Fin k) → Nat
  | [] => 0
  | i::a => b * pack b v a + v i

omit [NeZero k] in
private theorem pack_lt {b : Nat} (v : Fin k → Nat) (a : List (Fin k))
    (h : ∀ i ∈ a, v i < b) : pack b v a < b ^ a.length := by
  induction a with
  | nil => simp [pack]
  | cons i a ih =>
    have hi := h i (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    have := Nat.mul_le_mul_left b ht
    rw [Nat.mul_succ] at this
    rw [pack,List.length_cons,Nat.pow_succ',Nat.add_comm]
    omega


private theorem digits {b x y u v : Nat} (hx : x < b) (hy : y < b)
    (e : b*u + x = b*v + y) : x = y ∧ u = v := by
  have h := congrArg (· % b) e
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h
  exact ⟨h,Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (by omega)⟩

omit [NeZero k] in
private theorem unpack {b : Nat} {u v : Fin k → Nat} (a : List (Fin k))
    (hu : ∀ i ∈ a, u i < b) (hv : ∀ i ∈ a, v i < b)
    (e : pack b u a = pack b v a) : ∀ i ∈ a, u i = v i := by
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [pack,pack] at e
    obtain ⟨hi,ht⟩ := digits (hu i (by simp)) (hv i (by simp)) e
    have := ih (fun x hx => hu x (by simp [hx])) (fun x hx => hv x (by simp [hx])) ht
    simpa using And.intro hi this

def tag (l b : Nat) (a : List (Fin k)) (u : State k) :=
  l * (k * pack b u.cell a + u.ptr.val) + u.pc

private theorem pigeon (a : List (Fin k)) (b start count : Nat)
    (live : ∀ t, start ≤ t → t < start + count → (run p s t).pc < p.length)
    (small : ∀ t, start ≤ t → t < start + count → ∀ i ∈ a, (run p s t).cell i < b)
    (large : p.length * (k * b ^ a.length) < count) :
    ∃ i j, start ≤ i ∧ i < j ∧ j < start + count ∧ Agree a (run p s i) (run p s j) := by
  let f := fun t => tag p.length b a (run p s (start+t))
  apply Classical.byContradiction; intro no
  have nd : ((List.range count).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.pairwise_lt_range.imp_of_mem
    intro i j hi hj lt eq
    simp only [List.mem_range] at hi hj
    obtain ⟨ep,et⟩ := digits (live (start+i) (by omega) (by omega))
      (live (start+j) (by omega) (by omega)) eq
    obtain ⟨ef,ec⟩ := digits (Fin.isLt _) (Fin.isLt _) et
    exact no ⟨start+i,start+j,by omega,by omega,by omega,ep,Fin.ext ef,
      unpack a (small _ (by omega) (by omega)) (small _ (by omega) (by omega)) ec⟩
  have sub : (List.range count).map f ⊆ List.range (p.length * (k * b ^ a.length)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hi ⊢
    have hp := live (start+i) (by omega) (by omega)
    have ht := pack_lt _ a (small (start+i) (by omega) (by omega))
    have aux {x y m z : Nat} (h : x < y) (hz : z < m) : m*x+z < m*y := by
      have hh := Nat.mul_le_mul_left m h
      rw [Nat.mul_succ] at hh
      omega
    exact aux (aux ht (Fin.isLt _)) hp
  have := nd.length_le_of_subset sub
  simp at this
  omega


-- A window with no cycle and m possible address cells has at most B(m)
-- steps. Otherwise every B(m-1)+1 steps must read every one of them.
def bound (l k : Nat) : Nat → Nat
  | 0 => l * k
  | m+1 => let d := bound l k m
           d + l * (k * (l+d) ^ (m+1))

private theorem window (m : Nat) (a : List (Fin k)) (len : a.length = m)
    (lo hi : Nat) (long : lo + bound p.length k m < hi)
    (live : ∀ t, lo ≤ t → t ≤ hi → (run p s t).pc < p.length)
    (uses : ∀ t, lo ≤ t → t < hi → ∀ x, Reads p (run p s t) x → x ∈ a) :
    ∃ i j, lo ≤ i ∧ j ≤ hi ∧ Cycle p s i j := by
  induction m generalizing a lo hi with
  | zero =>
    rw [bound] at long
    obtain ⟨i,j,l,lt,h,eq⟩ := pigeon p s a 1 lo (hi-lo)
      (fun t tl th => live t tl (by omega))
      (by simp [List.eq_nil_of_length_eq_zero len]) (by simp [len]; omega)
    exact ⟨i,j,l,by omega,lt,a,eq,fun t tl th => uses t (by omega) (by omega)⟩
  | succ m ih =>
    let d := bound p.length k m
    change lo + (d + p.length * (k * (p.length+d) ^ (m+1))) < hi at long
    apply Classical.byContradiction; intro no
    have small : ∀ t, lo ≤ t → t < lo + (hi-lo-d) →
        ∀ x ∈ a, (run p s t).cell x < p.length+d := by
      intro t tl th x hx
      have read : ∃ u, t ≤ u ∧ u ≤ t+d ∧ Reads p (run p s u) x := by
        apply Classical.byContradiction; intro never
        have sub : ∀ u, t ≤ u → u < t+d+1 → ∀ y, Reads p (run p s u) y →
            y ∈ a.erase x := by
          intro u ul uh y hy
          have ne : y ≠ x := by
            intro eq; subst y; exact never ⟨u,ul,by omega,hy⟩
          exact (List.mem_erase_of_ne ne).mpr (uses u (by omega) (by omega) y hy)
        obtain ⟨i,j,l,h,c⟩ := ih (a.erase x) (by rw [List.length_erase_of_mem hx,len]; simp)
          t (t+d+1) (by exact Nat.lt_succ_self _) (fun u ul uh => live u (by omega) (by omega)) sub
        exact no ⟨i,j,by omega,by omega,c⟩
      obtain ⟨u,ul,uh,hj,hx'⟩ := read
      have hu := live (u+1) (by omega) (by omega)
      rw [run.eq_2,step,hj] at hu
      change (run p s u).cell (run p s u).ptr < p.length at hu
      rw [hx'] at hu
      have hd := dropBound p s t (u-t) x
      rw [Nat.add_sub_of_le ul] at hd
      omega
    obtain ⟨i,j,l,lt,h,eq⟩ := pigeon p s a (p.length+d) lo (hi-lo-d)
      (fun t tl th => live t tl (by omega)) small (by rw [len]; omega)
    exact no ⟨i,j,l,by omega,lt,a,eq,fun t tl th => uses t (by omega) (by omega)⟩


def cutoff (p : Code) (k : Nat) := bound p.length k k + 1

private theorem later {i : Nat} (h : p.length ≤ (run p s i).pc) (n : Nat) :
    p.length ≤ (run p s (i+n)).pc := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Nat.add_succ,run.eq_2,step,List.getElem?_eq_none ih]
    exact ih

theorem cycle_of_live (h : (run p s (cutoff p k)).pc < p.length) :
    ∃ i j, j ≤ cutoff p k ∧ Cycle p s i j := by
  have live : ∀ t, 0 ≤ t → t ≤ cutoff p k → (run p s t).pc < p.length := by
    intro t _ ht
    apply Nat.lt_of_not_ge
    intro e
    have := later p s e (cutoff p k - t)
    rw [Nat.add_sub_of_le ht] at this
    omega
  obtain ⟨i,j,_,hj,c⟩ := window p s k (List.finRange k) (by simp) 0 (cutoff p k)
    (by simp [cutoff]) live (fun _ _ _ x _ => List.mem_finRange x)
  exact ⟨i,j,hj,c⟩

theorem diverges {i j t : Nat} (c : Cycle p s i j) (hj : j ≤ t)
    (h : (run p s t).pc < p.length) : ¬ Halts p s := by
  intro halt
  have lt := c.1
  obtain ⟨n,hn⟩ := halt
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n ≤ t
    · have := later p s hn (t - n)
      rw [Nat.add_sub_of_le small] at this
      omega
    · have e := (periodic p s c (n-j)).1
      rw [Nat.add_sub_of_le (by omega : j ≤ n)] at e
      exact ih (i+(n-j)) (by omega) (by rwa [e])

theorem time_bound : Halts p s ↔ p.length ≤ (run p s (cutoff p k)).pc := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  intro halt
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨i,j,hj,c⟩ := cycle_of_live p s h
  exact diverges p s c hj h halt

-- Early exit on a cycle. Compare only the cells used at jumps.
def repeatAt (j : Nat) : Bool :=
  let v := run p s j
  (List.range j).any fun i =>
    let u := run p s i
    u.pc == v.pc && u.ptr == v.ptr && (List.range j).all fun t =>
      let w := run p s t
      decide (t < i) || p[w.pc]? != some .jump || u.cell w.ptr == v.cell w.ptr

theorem repeatAt_sound {j : Nat} (h : repeatAt p s j = true) :
    ∃ i, Cycle p s i j := by
  simp only [repeatAt,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq,
    List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at h
  obtain ⟨i,lt,⟨ep,ef⟩,eq⟩ := h
  refine ⟨i,lt,(List.finRange k).filter (fun x => (run p s i).cell x == (run p s j).cell x),
    ⟨ep,ef,?_⟩,?_⟩
  · intro x hx; exact beq_iff_eq.mp (List.mem_filter.mp hx).2
  · rintro t tl th x ⟨op,rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange _,beq_iff_eq.mpr
      ((eq t th).resolve_left (by simp [op,Nat.not_lt.mpr tl]))⟩

def check : Nat → Nat → Bool
  | 0, j => decide (p.length ≤ (run p s j).pc)
  | n+1, j =>
    if p.length ≤ (run p s j).pc then true
    else if repeatAt p s j then false else check n (j+1)

def decideHalt := check p s (cutoff p k) 0

theorem decideHalt_spec : decideHalt p s = true ↔ Halts p s := by
  suffices ∀ n j, j+n = cutoff p k → (check p s n j = true ↔ Halts p s) from
    this _ 0 (Nat.zero_add _)
  intro n
  induction n with
  | zero =>
    intro j e
    simp only [Nat.add_zero] at e
    simp [check,e,time_bound]
  | succ n ih =>
    intro j e
    rw [check]
    split
    · rename_i h; exact iff_of_true rfl ⟨j,h⟩
    · rename_i h
      split
      · rename_i rep
        obtain ⟨_,c⟩ := repeatAt_sound p s rep
        exact iff_of_false (by decide) (diverges p s c (Nat.le_refl j) (by omega))
      · exact ih _ (by omega)

end Indirect
