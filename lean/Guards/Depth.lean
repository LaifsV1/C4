import Guards.MixedLoops

/-! Ordinary C4 on finite rings. The current cell comes first in the list.
    The compiler uses a fourth cell fixed at 1 on a four-cell ring. -/
namespace Rings
open Mixed P

inductive Runs : P → List Nat → List Nat → Prop where
  | nop : Runs skip s s
  | up : Runs inc (x::xs) ((x+1)::xs)
  | down : Runs dec (x::xs) ((x-1)::xs)
  | turn : Runs swap (x::xs) (xs ++ [x])
  | both : Runs p s t → Runs q t u → Runs (p ;; q) s u
  | stop : Runs (loop p) (0::xs) (0::xs)
  | more : Runs p ((x+1)::xs) t → Runs (loop p) t u → Runs (loop p) ((x+1)::xs) u

variable {p : P} {s t : List Nat}

theorem unique (h : Runs p s t) : ∀ {u}, Runs p s u → t = u := by
  induction h <;> intro u hu <;> cases hu <;> grind

def minus : Nat → P
  | 0 => skip
  | n+1 => dec ;; minus n

theorem add (n x : Nat) (xs : List Nat) : Runs (plus n) (x::xs) ((x+n)::xs) := by
  induction n generalizing x with
  | zero => exact .nop
  | succ n ih =>
    rw [show x+(n+1)=x+1+n by omega]
    exact .both .up (ih _)

theorem sub (n x : Nat) (xs : List Nat) : Runs (minus n) (x::xs) ((x-n)::xs) := by
  induction n generalizing x with
  | zero => exact .nop
  | succ n ih =>
    rw [show x-(n+1)=x-1-n by omega]
    exact .both .down (ih _)

-- false = three cells, true = four. Layout S, scratch, X, [1].
def pad (k : Bool) : List Nat := if k then [1] else []
def back (k : Bool) := if k then swap ;; swap ;; swap else swap ;; swap
def across (k : Bool) := if k then swap ;; swap else swap

-- Copy X into S and scratch.
def copy (k : Bool) := loop (dec ;; across k ;; inc ;; swap ;; inc ;; swap)
theorem copyRun (k : Bool) (x s y : Nat) :
    Runs (copy k) (x :: pad k ++ [s,y]) (0 :: pad k ++ [s+x,y+x]) := by
  induction x generalizing s y with
  | zero => simp [copy]; exact .stop
  | succ x ih =>
    rw [show s+(x+1)=s+1+x by omega, show y+(x+1)=y+1+x by omega]
    refine .more ?_ (ih _ _)
    cases k
    · exact .both .down (.both .turn (.both .up (.both .turn (.both .up .turn))))
    · exact .both .down (.both (.both .turn .turn) (.both .up (.both .turn (.both .up .turn))))

-- Drain scratch into X in chunks of m. The initial subtraction rounds down.
def divide (k : Bool) (m : Nat) := loop (minus m ;; swap ;; inc ;; back k)
theorem divRun (k : Bool) (m : Nat) (hm : 0 < m) (q r x s : Nat) (hr : r < m) :
    Runs (divide k m) ((m*q+r-(m-1)) :: x :: pad k ++ [s])
      (0 :: (x+q) :: pad k ++ [s]) := by
  induction q generalizing x with
  | zero =>
    rw [show m*0+r-(m-1)=0 by simp; omega, Nat.add_zero]
    exact .stop
  | succ q ih =>
    rw [Nat.mul_succ, show m*q+m+r-(m-1)=m*q+r+1 by omega,
        show x+(q+1)=x+1+q by omega]
    refine .more ?_ (ih _)
    rw [show m*q+r-(m-1)=m*q+r+1-m by omega]
    refine .both (sub ..) (.both .turn (.both .up ?_))
    cases k
    · exact .both .turn .turn
    · exact .both .turn (.both .turn .turn)


def collect (k : Bool) (m : Nat) :=
  loop (dec ;; across k ;; minus m ;; swap ;; inc ;; swap)

theorem collectRun (k : Bool) (m q r y : Nat) :
    Runs (collect k m) (q :: pad k ++ [m*q+r,y]) (0 :: pad k ++ [r,y+q]) := by
  induction q generalizing y with
  | zero => simp [collect]; exact .stop
  | succ q ih =>
    rw [Nat.mul_succ, show y+(q+1)=y+1+q by omega]
    refine .more ?_ (ih _)
    have h := sub m (m*q+m+r) [y, q]
    rw [show m*q+m+r-m=m*q+r by omega] at h
    cases k
    · exact .both .down (.both .turn (.both h (.both .turn (.both .up .turn))))
    · have h' := sub m (m*q+m+r) [y,q,1]
      rw [show m*q+m+r-m=m*q+r by omega] at h'
      exact .both .down (.both (.both .turn .turn) (.both h' (.both .turn (.both .up .turn))))

def splitNum (k : Bool) (m : Nat) :=
  swap ;; swap ;; copy k ;; back k ;; minus (m-1) ;; divide k m ;;
  swap ;; collect k m ;; back k

theorem splitRun (k : Bool) (m : Nat) (hm : 0 < m) (q r : Nat) (hr : r < m) :
    Runs (splitNum k m) (0::0::(m*q+r)::pad k) (q::0::pad k ++ [r]) := by
  have hc := copyRun k (m*q+r) 0 0
  have hd := divRun k m hm q r 0 (m*q+r) hr
  have he := collectRun k m q r 0
  simp only [Nat.zero_add] at hc hd he
  cases k <;> refine .both .turn (.both .turn (.both hc (.both ?_
    (.both (sub ..) (.both hd (.both .turn (.both he ?_)))))))
  all_goals first | exact .both .turn .turn | exact .both .turn (.both .turn .turn)

-- Transfer every a units (rounding up) to c units in the preceding cell.
def scale (k : Bool) (a c : Nat) := loop (minus a ;; back k ;; plus c ;; swap)


theorem revTurn (k : Bool) (x b : Nat) (u : List Nat)
    (hu : u.length = (pad k).length+1) :
    Runs (back k) (x::u ++ [b]) (b::x::u) := by
  cases k <;> cases u <;> simp [pad] at hu
  · subst_vars; exact .both .turn .turn
  · rename_i h t
    cases t <;> simp at hu
    subst_vars; exact .both .turn (.both .turn .turn)

theorem scaleRun (k : Bool) (a c : Nat) (ha : 0 < a) (q x : Nat) (u : List Nat)
    (hu : u.length = (pad k).length+1) :
    Runs (scale k a c) ((a*q+1)::u ++ [x]) (0::u ++ [x+c*(q+1)]) := by
  induction q generalizing x with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    have h := sub a 1 (u ++ [x])
    rw [show 1-a=0 by omega] at h
    exact .more (.both h (.both (revTurn k 0 x u hu) (.both (add ..) .turn))) .stop
  | succ q ih =>
    rw [Nat.mul_succ a, show x+c*(q+1+1)=x+c+c*(q+1) by rw [Nat.mul_succ c (q+1)]; omega]
    have h := sub a (a*q+a+1) (u ++ [x])
    rw [show a*q+a+1-a=a*q+1 by omega] at h
    exact .more (.both h (.both (revTurn k _ _ u hu) (.both (add ..) .turn))) (ih _)

def push (k : Bool) (c : Nat) := loop (dec ;; swap ;; plus c ;; back k)

theorem pushRun (k : Bool) (c q x : Nat) (u : List Nat)
    (hu : u.length = (pad k).length+1) :
    Runs (push k c) (q::x::u) (0::(x+c*q)::u) := by
  induction q generalizing x with
  | zero => simp [push]; exact .stop
  | succ q ih =>
    rw [show x+c*(q+1)=x+c+c*q by rw [Nat.mul_succ]; omega]
    exact .more (.both .down (.both .turn (.both (add ..) (revTurn k _ _ u hu)))) (ih _)


-- Inactive visits see zero as the source, so no work is done.
def changeScale (k : Bool) (a b c : Nat) :=
  swap ;; minus b ;; scale k a c ;; back k ;; push k 1 ;; swap ;; minus (c-1) ;; back k

theorem changeRun (k : Bool) (a b c q : Nat) (ha : 0 < a) (hc : 0 < c)
    (u : List Nat) (hu : u.length = (pad k).length+1) :
    Runs (changeScale k a b c) (0::(a*q+b+1)::u) (0::(c*q+1)::u) := by
  have h := sub b (a*q+b+1) (u ++ [0])
  rw [show a*q+b+1-b=a*q+1 by omega] at h
  have h' := sub (c-1) (c*(q+1)) (u ++ [0])
  rw [show c*(q+1)-(c-1)=c*q+1 by rw [Nat.mul_succ]; omega] at h'
  have hs := scaleRun k a c ha q 0 u hu
  have hp := pushRun k 1 (c*(q+1)) 0 u hu
  simp only [Nat.zero_add,Nat.one_mul] at hs hp
  exact .both .turn (.both h (.both hs (.both (revTurn k _ _ u hu)
    (.both hp (.both .turn (.both h' (revTurn k _ _ u hu)))))))

theorem idleRun (k : Bool) (a b c : Nat) (u : List Nat)
    (hu : u.length = (pad k).length+1) :
    Runs (changeScale k a b c) (0::0::u) (0::0::u) := by
  have h := sub b 0 (u ++ [0])
  have h' := sub (c-1) 0 (u ++ [0])
  simp only [Nat.zero_sub] at h h'
  exact .both .turn (.both h (.both .stop (.both (revTurn k _ _ u hu)
    (.both .stop (.both .turn (.both h' (revTurn k _ _ u hu)))))))

-- Locate scratch again. The active path scans past the positive payload,
-- padding and selector. The inactive path reaches scratch immediately.
def align (k : Bool) := swap ;; loop swap ;; back k

theorem alignActive (k : Bool) (s x : Nat) :
    Runs (align k) (0::(x+1)::pad k ++ [s+1]) ((s+1)::0::(x+1)::pad k) := by
  cases k
  · exact .both .turn (.both (.more .turn (.more .turn .stop)) (.both .turn .turn))
  · exact .both .turn (.both (.more .turn (.more .turn (.more .turn .stop)))
      (.both .turn (.both .turn .turn)))

theorem alignIdle (k : Bool) (x : Nat) :
    Runs (align k) (0::0::x::pad k) (0::0::x::pad k) :=
  .both .turn (.both .stop (revTurn k _ _ (x::pad k) rfl))

def update (k : Bool) (a b c d : Nat) :=
  loop swap ;; changeScale k a b c ;; align k ;;
  loop (swap ;; swap ;; plus d ;; across k ;; swap) ;; align k ;; dec

theorem updateActive (k : Bool) (a b c d q s : Nat) (ha : 0 < a) (hc : 0 < c) :
    Runs (update k a b c d) ((s+1)::0::(a*q+b+1)::pad k)
      (s::0::(c*q+d+1)::pad k) := by
  have h := changeRun k a b c q ha hc (pad k ++ [s+1]) (by simp)
  have last := alignActive k s (c*q+d)
  rw [show c*q+d+1=c*q+1+d by omega] at last ⊢
  refine .both (.more .turn .stop) (.both h (.both (alignActive k s (c*q))
    (.both ?_ (.both last .down))))
  cases k
  · exact .more (.both .turn (.both .turn (.both (add ..) (.both .turn .turn)))) .stop
  · exact .more (.both .turn (.both .turn (.both (add ..) (.both (.both .turn .turn) .turn)))) .stop

theorem updateIdle (k : Bool) (a b c d x : Nat) :
    Runs (update k a b c d) (0::0::x::pad k) (0::0::x::pad k) :=
  .both .stop (.both (idleRun k a b c (x::pad k) rfl) (.both (alignIdle k x)
    (.both .stop (.both (alignIdle k x) .down))))


-- Keep every slope positive, even on a halting row. The low bit controls
-- the outer loop, so the quotient on a halting row can be discarded.
def slope (e : Row) := if e.2.2 = 0 then 2 else 2 * max 1 e.1
def offset (e : Row) := if e.2.2 = 0 then 0 else 2 * e.2.1 + 1
def out (e : Row) (q : Nat) := slope e * q + offset e

theorem positive (e : Row) : 0 < slope e := by unfold slope; split <;> omega

def walk (k : Bool) (a b : Nat) : List Row → P
  | [] => skip
  | e::es => update k a b (slope e) (offset e) ;; walk k (slope e) (offset e) es

theorem idleWalk (k : Bool) (a b x : Nat) (es : List Row) :
    Runs (walk k a b es) (0::0::x::pad k) (0::0::x::pad k) := by
  induction es generalizing a b with
  | nil => exact .nop
  | cons e es ih => exact .both (updateIdle ..) (ih ..)

theorem walkRun (k : Bool) (a b q r : Nat) (ha : 0 < a) (es : List Row) (hr : r < es.length) :
    Runs (walk k a b es) ((r+1)::0::(a*q+b+1)::pad k) (0::0::(out es[r] q+1)::pad k) := by
  induction es generalizing a b r with
  | nil => simp at hr
  | cons e es ih =>
    refine .both (updateActive k a b _ _ q r ha (positive e)) ?_
    cases r with
    | zero => exact idleWalk ..
    | succ r => exact ih _ _ _ (positive e) (by simpa using hr)

-- splitNum leaves q in the scratch position, immediately after S.
-- Move q to X, put the selector at r+1 and the payload at q+1.
def prepare (k : Bool) :=
  push k 1 ;; swap ;; inc ;; across k ;; inc

theorem prepareRun (k : Bool) (q r : Nat) :
    Runs (prepare k) (q::0::pad k ++ [r]) ((r+1)::0::(q+1)::pad k) := by
  have hp := pushRun k 1 q 0 (pad k ++ [r]) (by simp)
  simp only [Nat.one_mul,Nat.zero_add] at hp
  cases k
  · exact .both hp (.both .turn (.both .up (.both .turn .up)))
  · exact .both hp (.both .turn (.both .up (.both (.both .turn .turn) .up)))

def finish (k : Bool) :=
  swap ;; swap ;; dec ;; across k ;; splitNum k 2 ;; push k 1 ;; back k

theorem finishRun (k : Bool) (v flag : Nat) (hf : flag < 2) :
    Runs (finish k) (0::0::(2*v+flag+1)::pad k) (flag::0::v::pad k) := by
  have hp := pushRun k 1 v 0 (pad k ++ [flag]) (by simp)
  simp only [Nat.one_mul,Nat.zero_add] at hp
  have hs := splitRun k 2 (by decide) v flag hf
  cases k
  · exact .both .turn (.both .turn (.both .down (.both .turn
      (.both hs (.both hp (.both .turn .turn))))))
  · exact .both .turn (.both .turn (.both .down (.both (.both .turn .turn)
      (.both hs (.both hp (.both .turn (.both .turn .turn)))))))

def pass (k : Bool) (es : List Row) :=
  dec ;; splitNum k es.length ;; prepare k ;; walk k 1 0 es ;; finish k

theorem passRun (k : Bool) (es : List Row) (n v flag : Nat)
    (hr : n % es.length < es.length) (hf : flag < 2)
    (he : out es[n % es.length] (n / es.length) = 2*v+flag) :
    Runs (pass k es) (1::0::n::pad k) (flag::0::v::pad k) := by
  have h := splitRun k es.length (by omega) (n / es.length) (n % es.length) hr
  rw [Nat.div_add_mod] at h
  have w := walkRun k 1 0 (n / es.length) (n % es.length) (by decide) es hr
  rw [he,Nat.one_mul,Nat.add_zero] at w
  exact .both .down (.both h (.both (prepareRun ..) (.both w (finishRun k v flag hf))))


def repr (k : Bool) (prog : List Ins) (v : MState) :=
  1::0::enc prog.length v::pad k

theorem nextPass (k : Bool) (prog : List Ins) (v : MState) (h : v.1 < prog.length) :
    Runs (pass k (table prog)) (repr k prog v) (repr k prog (mstep prog v)) := by
  obtain ⟨hr,halt,next⟩ := enc_row prog v
  have pos : ∀ e ∈ table prog, 1 ≤ e.1 := by
    intro e he
    simp only [table,List.mem_map] at he
    obtain ⟨i,_,rfl⟩ := he
    simp only [entry]
    split
    · simp; omega
    · simp [pr]; split <;> omega
    · simp [pr]; split <;> split <;> omega
  apply passRun k _ _ _ 1 hr (by decide)
  have hc := mt halt.mp (Nat.not_le.mpr h)
  simp only [out,slope,offset,ite_eq_right hc, Nat.max_eq_right (pos _ (List.getElem_mem ..))]
  rw [← next h]
  grind

theorem lastPass (k : Bool) (prog : List Ins) (v : MState) (h : prog.length ≤ v.1) :
    ∃ xs, Runs (pass k (table prog)) (repr k prog v) (0::xs) := by
  obtain ⟨hr,halt,_⟩ := enc_row prog v
  refine ⟨_,passRun k _ _ (enc prog.length v / (table prog).length) 0 hr (by decide) ?_⟩
  simp [out,slope,offset,halt.mpr h]

theorem forward (k : Bool) (prog : List Ins) (v : MState) (h : Halts prog v) :
    ∃ t, Runs (loop (pass k (table prog))) (repr k prog v) t := by
  obtain ⟨n,hn⟩ := h
  induction n generalizing v with
  | zero =>
    obtain ⟨_,last⟩ := lastPass k prog v hn
    exact ⟨_,.more last .stop⟩
  | succ n ih =>
    by_cases h : v.1 < prog.length
    · obtain ⟨_,tail⟩ := ih _ hn
      exact ⟨_,.more (nextPass k prog v h) tail⟩
    · obtain ⟨_,last⟩ := lastPass k prog v (by omega)
      exact ⟨_,.more last .stop⟩

theorem backward (k : Bool) (prog : List Ins) (h : Runs p s t) :
    p = loop (pass k (table prog)) → ∀ v, s = repr k prog v → Halts prog v := by
  induction h with
  | stop => simp [repr]
  | more b tail _ ih =>
    intro he v hv
    cases he
    by_cases halt : prog.length ≤ v.1
    · exact ⟨0,halt⟩
    have d := nextPass k prog v (by omega)
    rw [← hv] at d
    obtain ⟨n,hn⟩ := ih rfl (mstep prog v) (unique b d)
    exact ⟨n+1,hn⟩
  | _ => intro he; cases he

def init (k : Bool) (n : Nat) :=
  inc ;; swap ;; swap ;; plus n ;; (if k then swap ;; inc ;; swap else swap)

def start (k : Bool) := List.replicate (if k then 4 else 3) 0

theorem initRun (k : Bool) (n : Nat) : Runs (init k n) (start k) (1::0::n::pad k) := by
  cases k
  · have h := add n 0 [1,0]
    rw [Nat.zero_add] at h
    exact .both .up (.both .turn (.both .turn (.both h .turn)))
  · have h := add n 0 [0,1,0]
    rw [Nat.zero_add] at h
    exact .both .up (.both .turn (.both .turn (.both h (.both .turn (.both .up .turn)))))

def compile (k : Bool) (prog : List Ins) (a b : Nat) :=
  init k (enc prog.length (0,a,b)) ;; loop (pass k (table prog))

theorem universal (k : Bool) (prog : List Ins) (a b : Nat) :
    (∃ t, Runs (compile k prog a b) (start k) t) ↔ Halts prog (0,a,b) := by
  have h := initRun k (enc prog.length (0,a,b))
  constructor
  · rintro ⟨t,run⟩
    cases run with
    | both pre rest => exact backward k prog rest rfl _ (unique pre h)
  · intro hm
    obtain ⟨_,tail⟩ := forward k prog _ hm
    exact ⟨_,.both h tail⟩


-- This syntactic predicate excludes zero guards, including unreachable ones.
def ordinary : P → Bool
  | .seq a b => ordinary a && ordinary b
  | .loop b => ordinary b
  | .zero _ => false
  | _ => true

@[simp] theorem plusOrd (n : Nat) : ordinary (plus n) = true := by
  induction n <;> simp_all [plus,ordinary]

@[simp] theorem minusOrd (n : Nat) : ordinary (minus n) = true := by
  induction n <;> simp_all [minus,ordinary]

@[simp] theorem minusDepth (n : Nat) : depth (minus n) = 0 := by
  induction n <;> simp_all [minus,depth]

theorem walkFlat (k : Bool) (a b : Nat) (es : List Row) :
    ordinary (walk k a b es) = true ∧ depth (walk k a b es) ≤ 1 := by
  induction es generalizing a b with
  | nil => simp [walk,ordinary,depth]
  | cons e es ih =>
    obtain ⟨ho,hd⟩ := ih (slope e) (offset e)
    cases k <;> simp [walk,update,align,changeScale,scale,push,back,across,ordinary,depth,ho,hd]

theorem syntaxBound (k : Bool) (prog : List Ins) (a b : Nat) :
    ordinary (compile k prog a b) = true ∧ depth (compile k prog a b) = 2 := by
  obtain ⟨ho,hd⟩ := walkFlat k 1 0 (table prog)
  cases k <;> simp [compile,init,pass,prepare,finish,splitNum,copy,divide,collect,
    push,back,across,ordinary,depth,ho] <;> omega
end Rings
