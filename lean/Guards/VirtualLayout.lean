import Guards.Virtual

namespace Virtual
open Indirect (Code)
open Indirect.Op
open Plan
abbrev Prog := List Mixed.Ins

def reg : Mixed.Ins → Bool
  | .inc r _ | .dec r _ _ => r

def orient (g : Prog) (i : Nat) : Bool :=
  (g[i]?.map reg).getD false

def dest (a : Mixed.Ins) (z : Bool) : Nat :=
  match a with
  | .inc _ q => q
  | .dec _ q r => if z then r else q

def rounds (n : Nat) := (n+2)*64
def port (n : Nat) : Nat → Nat
  | 0 => 4*rounds n
  | i+1 => 4*port n i

def size (n : Nat) := port n (2*n) + 1
def site (m i : Nat) := (i+2)*(64*m)
def off (z : Bool) (m : Nat) := if z then 12*m else 24*m
def low (m i : Nat) (z : Bool) := site m i - off z m - 6*m

def gate (m : Nat) : Code := [turn,dec] ++ plus (26*m) ++ [jump]
def zeroGate (m : Nat) : Code := [turn] ++ minus (12*m) ++ [jump]
def testGate (m : Nat) : Code := [turn] ++ minus (24*m) ++ [jump]

-- Three ways to deliver the operand to a private continuation.
-- At the positive entry the extra + first restores the missing unit.
def lane (m u d k : Nat) (sub : Bool) : Plan :=
  seq (put u (ramp m sub d)) (put (u+6*m) (enter m k))

def body (m i f g : Nat) (a : Mixed.Ins) : Plan :=
  match a with
  | .inc .. => seq (lane m (low m i true) (m+f) 0 false) (put (site m i) (minus (12*m) ++ [jump]))
  | .dec .. =>
    seq (lane m (low m i false) (m+26-f) 1 true)
      (seq (lane m (low m i true) (g-2) 0 false) (put (site m i) (gate m)))

def ret (v u target : Nat) (flip : Bool) : Code :=
  if flip then minus (v-target) ++ [turn] ++ minus u ++ [turn,jump]
  else minus v ++ [turn] ++ change (decide (target < u)) (target-u+(u-target)) ++ [jump]

def chosen (n j q : Nat) := if q < n then port n j else port n (2*n)

def block (m n i : Nat) (a : Mixed.Ins) :=
  body m i (chosen n (2*i) (dest a false)) (chosen n (2*i+1) (dest a true)) a

def edge (m : Nat) (g : Prog) (i : Nat) (a : Mixed.Ins) (z : Bool) :=
  let v := port g.length (2*i+z.toNat)*m
  let q := dest a z
  let u := low m i (match a with | .inc .. => true | .dec .. => z)
  put v (ret v u (site m (min q g.length)) (reg a != orient g q))

def pair (m : Nat) (g : Prog) (i : Nat) (a : Mixed.Ins) :=
  seq (edge m g i a false) (edge m g i a true)

def many (f : Nat → Mixed.Ins → Plan) : Nat → Prog → Plan
  | _, [] => empty
  | i, a::as => seq (f i a) (many f (i+1) as)

def boot (n m : Nat) : Code :=
  turns (2*rounds n-1) ++ plus m ++ [turn] ++ plus 2 ++ [jump]

def start (n m : Nat) := rounds n*m+2
def init (n m : Nat) : Code :=
  minus (start n m-site m 0) ++ [turn] ++ minus (2*rounds n + m - 1) ++ [turn,jump]

def plan (m : Nat) (g : Prog) :=
  let n := g.length
  seq (put 0 (boot n m)) <|
  seq (put (2*m) (zeroGate m)) <|
  seq (put (26*m-1) (testGate m)) <|
  seq (many (block m n) 0 g) <|
  seq (put (start n m) (init n m)) <|
  seq (many (pair m g) 0 g) (put (port n (2*n)*m) (plus m))

def compile (g : Prog) : Code :=
  if g.isEmpty then [] else let m := size g.length; fill (m*m) (plan m g)

theorem portMono {n i j : Nat} (h : i ≤ j) : port n i ≤ port n j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]; exact Nat.le_refl _
    have := ih (by omega)
    rw [port.eq_2 n j]; omega

structure Large (n m : Nat) : Prop where
  eq : m = port n (2*n)+1
  big : 4*rounds n < m
  pos : 256 < m

theorem large (n : Nat) : Large n (size n) := by
  have h := portMono (n := n) (Nat.zero_le (2*n))
  rw [port] at h
  unfold size
  constructor <;> unfold rounds at * <;> omega

variable {n m i : Nat}
theorem Large.range (h : Large n m) {j : Nat} (hj : j ≤ 2*n) :
    4*rounds n ≤ port n j ∧ port n j < m := by
  have e := h.eq
  have := portMono (n := n) (Nat.zero_le j)
  rw [port] at this
  have := portMono (n := n) hj
  omega

theorem Large.choose (h : Large n m) {j : Nat} (hj : j ≤ 2*n) (q : Nat) :
    4*rounds n ≤ chosen n j q ∧ chosen n j q < m := by
  unfold chosen
  split
  · exact h.range hj
  · exact h.range (Nat.le_refl _)

theorem siteBounds (hi : i ≤ n) : 64*m ≤ site m i ∧ site m i ≤ rounds n*m := by
  unfold site rounds
  rw [Nat.mul_assoc]
  exact ⟨by simpa using Nat.mul_le_mul_right (64*m) (show 1 ≤ i+2 by omega),Nat.mul_le_mul_right _ (by omega)⟩

theorem laneFits {u d k : Nat} {sub : Bool} (hm : 256 < m) (hd : d ≤ 2*m)
    (hk : k ≤ 1) : Fits u (u+11*m) (lane m u d k sub) := by
  refine ⟨u+6*m,?_,?_⟩
  · cases sub <;> simp [Fits,ramp,minus,turns,change,plus] <;> omega
  · simp [Fits,enter,minus,plus]; omega


theorem weaken {a b c d : Nat} {t : Plan} (l : a ≤ b) (r : c ≤ d)
    (h : Fits b c t) : Fits a d t := by
  induction t generalizing a b c d with
  | empty => exact Nat.le_trans l (Nat.le_trans h r)
  | put i w => simp only [Fits] at *; omega
  | seq u v iu iv =>
    obtain ⟨mid,f,g⟩ := h
    exact ⟨mid,iu l (Nat.le_refl _) f,iv (Nat.le_refl _) r g⟩

def border (m i : Nat) := site m i - 32*m

theorem blockFits (h : Large n m) (hi : i < n) (a : Mixed.Ins) :
    Fits (border m i) (border m (i+1)) (block m n i a) := by
  have pm := h.pos
  have s := (siteBounds (m := m) (n := i) (Nat.le_refl i)).1
  have eq : border m (i+1) = site m i + 32*m := by
    unfold border site
    rw [show i+1+2 = i+2+1 by omega,Nat.succ_mul (i+2)]
    omega
  have e1 := h.choose (j := 2*i) (by omega) (dest a false)
  have e2 := h.choose (j := 2*i+1) (by omega) (dest a true)
  rw [eq]
  unfold block
  generalize chosen n (2*i) (dest a false) = f at *
  generalize chosen n (2*i+1) (dest a true) = g at *
  cases a with
  | inc =>
    refine ⟨site m i,?_,?_⟩
    · apply weaken _ _ (laneFits (d := m+f) pm (by omega) (by decide : 0 ≤ 1) (sub := false)
        (u := low m i true))
      all_goals simp [low,border,off]; omega
    · simp [Fits,minus]; omega
  | dec =>
    refine ⟨low m i true,?_,site m i,?_,?_⟩
    · apply weaken _ _ (laneFits (d := m+26-f) pm (by omega) (by decide : 1 ≤ 1)
        (sub := true) (u := low m i false))
      all_goals simp [low,border,off]; omega
    · apply weaken (Nat.le_refl _) _ (laneFits (d := g-2) pm (by omega) (by decide : 0 ≤ 1)
        (sub := false) (u := low m i true))
      simp [low,off]; omega
    · simp [Fits,gate,plus]; omega

theorem edgeFits {g : Prog} (h : Large g.length m) (a : Mixed.Ins) (z : Bool)
    (hi : i < g.length) :
    let j := 2*i+z.toNat
    Fits (port g.length j*m) (port g.length (j+1)*m) (edge m g i a z) := by
  let j := 2*i+z.toNat
  have b := h.range (j := j) (by unfold j; cases z <;> simp <;> omega)
  have lb := Nat.mul_le_mul_right m b.1
  rw [Nat.mul_assoc] at lb
  have s := (siteBounds (m := m) (Nat.le_of_lt hi)).2
  have r := (siteBounds (m := m) (Nat.min_le_right (dest a z) g.length)).2
  have pm := h.pos
  have big := Nat.mul_le_mul_right m (show 1 ≤ rounds g.length by unfold rounds; omega)
  rw [Nat.one_mul] at big
  dsimp only [edge,Fits]
  rw [port.eq_2 g.length (2*i+z.toNat),Nat.mul_assoc]
  unfold j at lb
  have aux (v u t : Nat) (f : Bool) : (ret v u t f).length ≤ v+u+t+3 := by
    cases f <;> simp [ret,change,minus,plus] <;> (try split) <;> (try simp) <;> omega
  exact ⟨Nat.le_refl _,Nat.le_trans (Nat.add_le_add_left (aux ..) _) (by unfold low; omega)⟩

def boundary (n m i : Nat) := port n (2*i)*m

theorem manyFits {f : Nat → Mixed.Ins → Plan} {b : Nat → Nat}
    (h : ∀ i, i < n → ∀ a, Fits (b i) (b (i+1)) (f i a))
    (as : Prog) (eq : i+as.length = n) : Fits (b i) (b n) (many f i as) := by
  induction as generalizing i with
  | nil => simp at eq; rw [eq]; exact Nat.le_refl _
  | cons a t ih =>
    simp only [List.length_cons] at eq
    exact ⟨_,h i (by omega) a,ih (by omega)⟩

theorem layout (g : Prog) (h : Large g.length m) : Fits 0 (m*m) (plan m g) := by
  let n := g.length
  have pm := h.pos
  have big := h.big
  have mn : 128*m ≤ rounds g.length*m :=
    Nat.mul_le_mul_right _ (by unfold rounds; omega)
  have last : port g.length (2*g.length)*m + m = m*m := by
    rw [← Nat.succ_mul,show (port g.length (2*g.length)).succ = m from h.eq.symm]
  have hp (i) (hi : i < g.length) (a : Mixed.Ins) :
      Fits (boundary g.length m i) (boundary g.length m (i+1)) (pair m g i a) := by
    unfold boundary
    rw [Nat.mul_succ]
    exact ⟨_,edgeFits h a false hi,edgeFits h a true hi⟩
  refine ⟨2*m,?_,26*m-1,?_,border m 0,?_,border m n,?_,boundary n m 0,?_,
    boundary n m n,?_,?_⟩
  · simp [Fits,boot,turns,plus]; omega
  · simp [Fits,zeroGate,minus]; omega
  · simp [Fits,testGate,minus,border,site,Nat.succ_mul]; omega
  · exact manyFits (fun _ => blockFits h) g (by omega)
  · simp only [Fits,init,start,site,border,boundary,port,n,minus,
      List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    rw [← Nat.mul_assoc (g.length+2),Nat.mul_assoc 4]
    unfold rounds at *; omega
  · exact manyFits hp g (by omega)
  · simp [Fits,plus,boundary,n]; omega


theorem getMany {g : Prog} {f : Nat → Mixed.Ins → Plan} {p : Code} {a : Mixed.Ins}
    (h : In p (many f 0 g)) (e : g[i]? = some a) : In p (f i a) := by
  suffices ∀ j, In p (many f j g) → In p (f (j+i) a) by simpa using this 0 h
  clear h
  induction g generalizing i with
  | nil => simp at e
  | cons b g ih =>
    intro j h
    cases i with
    | zero =>
      simp at e
      subst b
      exact h.1
    | succ i =>
      rw [show j+i.succ = j+1+i by omega]
      exact ih (by simpa using e) (j+1) h.2

structure Built (p : Code) (m : Nat) (g : Prog) : Prop where
  scale : Large g.length m
  len : p.length = m*m
  code : In p (plan m g)

theorem built (g : Prog) (ne : g ≠ []) : Built (compile g) (size g.length) g := by
  have h := large g.length
  have e := sound (layout g h)
  simp [compile,ne]
  exact ⟨h,e.1,e.2⟩

end Virtual
