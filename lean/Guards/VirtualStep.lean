import Guards.VirtualLayout

namespace Virtual
open Indirect (Code)
open Indirect.Op
open Plan

variable {m n i : Nat} {g : Prog} {p : Code}

def entry (m i x y : Nat) : St := (site m i,val m y (site m i),x*(m*m))
def out (m j u x y : Nat) : St := (j*m,val m x (j*m),val m y u)
def landing (m i : Nat) (z : Bool) (x y : Nat) : St :=
  (low m i z + 6*m,val m y (low m i z + 6*m),x*(m*m) + if z then 2*m else 26*m-1)

theorem space (h : Large n m) : 128*m ≤ rounds n*m ∧ rounds n*m+2 < m*m := by
  have pm := h.pos
  have b := h.big
  have r : 128 ≤ rounds n := by unfold rounds; omega
  have := Nat.mul_le_mul_right m r
  have e := Nat.mul_le_mul_right m (show rounds n+1 ≤ m by omega)
  rw [Nat.succ_mul] at e
  omega

theorem siteOK (h : Large n m) (hi : i ≤ n) :
    64*m ≤ site m i ∧ site m i < m*m := by
  have := space h
  have := siteBounds (m := m) hi
  omega

theorem lowEq (hi : 64*m ≤ site m i) (z : Bool) :
    low m i z + 6*m = site m i - off z m := by
  unfold low off; split <;> omega

theorem test (h : Built p m g) (hi : i < g.length) (hg : Has p (site m i) (gate m))
    (x y : Nat) : Path p (entry m i x y) (landing m i (decide (x = 0)) x y) := by
  have hs := siteOK h.scale (Nat.le_of_lt hi)
  have pm := h.scale.pos
  have code := h.code
  obtain ⟨r,e⟩ := hg
  have first : Path p (entry m i x y)
      ((x*(m*m)-1+26*m)%(m*m),x*(m*m)-1+26*m,val m y (site m i)) := by
    apply Path.one
    simp [entry,step,e,h.len,gate,scan]
  have br := (Modulo.branch x (m*m) (26*m) (by omega) (by omega)).1
  rw [br] at first
  by_cases hx : x = 0
  · subst x
    have e1 : Has p (26*m) (minus (24*m) ++ [jump]) := by
      have hh : Has p (26*m-1) (testGate m) := code.2.2.1
      have := hh.skip (n := 1)
      rw [show 26*m-1+1 = 26*m by omega] at this
      exact this
    obtain ⟨r1,h1⟩ := e1
    have e0 : Has p (2*m) (zeroGate m) := code.2.1
    obtain ⟨r0,h0⟩ := e0
    simp only [↓reduceIte,Nat.zero_mul,Nat.zero_sub,Nat.zero_add] at first
    refine first.trans (Path.trans (v := (2*m,2*m,val m y (site m i))) (.one ?_) (.one ?_))
    · simp [step,h1,h.len,show 26*m-24*m = 2*m by omega,
        Nat.mod_eq_of_lt (by omega : 2*m < m*m),scan]
    · have eq : val m y (site m i) - 12*m = val m y (site m i-12*m) := by unfold val; omega
      simp [step,h0,h.len,zeroGate,scan,eq,addr y (show site m i-12*m < m*m by omega),
        landing,lowEq hs.1,off]
  · have e1 : Has p (26*m-1) (testGate m) := code.2.2.1
    obtain ⟨r1,h1⟩ := e1
    rw [ite_eq_right hx] at first
    have eq : val m y (site m i) - 24*m = val m y (site m i-24*m) := by unfold val; omega
    have pos := Nat.mul_pos (Nat.pos_of_ne_zero hx) (show 0 < m*m by omega)
    refine first.trans (.one ?_)
    simp [step,h1,h.len,testGate,scan,eq,addr y (show site m i-24*m < m*m by omega),
      landing,lowEq hs.1,off,hx]
    omega


theorem deliver {u d k j b x : Nat} {sub : Bool} (h : Built p m g)
    (code : In p (lane m u d k sub)) (hi : u+6*m < m*m) (hj : j < m)
    (eq : adjust sub (b+k) (m*d) = val m x (j*m)) (y : Nat) :
    Path p (u+6*m,val m y (u+6*m),b) (out m j u x y) := by
  have pm := h.scale.pos
  have ht := timer code.1 code.2 h.len hi y b
  dsimp only at ht
  rw [eq,addr x (Nat.mul_lt_mul_of_pos_right hj (by omega))] at ht
  exact ht

def changed (a : Mixed.Ins) (x : Nat) :=
  match a with
  | .inc .. => x+1
  | .dec .. => x-1

def branch (a : Mixed.Ins) (x : Nat) :=
  match a with
  | .inc .. => false
  | .dec .. => decide (x = 0)

def exitPC (m i : Nat) (a : Mixed.Ins) (z : Bool) :=
  low m i (match a with | .inc .. => true | .dec .. => z)

theorem dispatch (h : Built p m g) {a : Mixed.Ins} (ha : g[i]? = some a)
    (x y : Nat) :
    let z := branch a x
    let j := chosen g.length (2*i+z.toNat) (dest a z)
    Path p (entry m i x y) (out m j (exitPC m i a z) (changed a x) y) := by
  have hi := (List.getElem?_eq_some_iff.mp ha).choose
  have hs := siteOK h.scale (Nat.le_of_lt hi)
  have pm := h.scale.pos
  have hc : In p (block m g.length i a) := getMany h.code.2.2.2.1 ha
  have rt : 128 ≤ rounds g.length := by unfold rounds; omega
  cases a with
  | inc r q =>
    -- An increment uses the upper lane. Shift the controlling counter
    -- down to its entry using the instruction site.
    have e : Has p (site m i) (minus (12*m) ++ [jump]) := hc.2
    obtain ⟨_,he⟩ := e
    let j := chosen g.length (2*i) q
    have hj : j < m := (h.scale.choose (j := 2*i) (by omega) q).2
    refine Path.trans (.one ?_) (deliver (b := x*(m*m)) (j := j) (x := x+1) h hc.1 ?_ hj ?_ y)
    · have eq : val m y (site m i)-12*m = val m y (site m i-12*m) := by unfold val; omega
      simp [step,entry,he,h.len,scan,eq,addr y (show site m i-12*m < m*m by omega),lowEq hs.1,off]
    · rw [lowEq hs.1]; omega
    · change adjust false (x*(m*m)+0) (m*(m+j)) = val m (x+1) (j*m)
      simp [adjust,val,Nat.mul_add,Nat.add_mul,Nat.mul_comm j m,Nat.add_assoc]
  | dec r q z =>
    have t := test h hi hc.2.2 x y
    cases x with
    | zero =>
      let j := chosen g.length (2*i+1) z
      have hj : 4*rounds g.length ≤ j ∧ j < m := h.scale.choose (by omega) z
      refine t.trans (deliver (j := j) (x := 0) h hc.2.1 ?_ hj.2 ?_ y)
      · rw [lowEq hs.1]; omega
      · change adjust false (0*(m*m) + 2*m+0) (m*(j-2)) = val m 0 (j*m)
        have eq : m*2 ≤ m*j := Nat.mul_le_mul_left _ (by omega)
        simp [adjust,val,Nat.mul_sub,Nat.mul_comm j m]
        omega
    | succ x =>
      let j := chosen g.length (2*i) q
      have hj : 4*rounds g.length ≤ j ∧ j < m := h.scale.choose (by omega) q
      refine t.trans (deliver (j := j) (x := x) h hc.1 ?_ hj.2 ?_ y)
      · rw [lowEq hs.1]; omega
      · change adjust true ((x+1)*(m*m)+(26*m-1)+1) (m*(m+26-j)) = val m x (j*m)
        have := Nat.mul_le_mul_left m (show j ≤ m by omega)
        simp only [adjust,↓reduceIte,val,Nat.succ_mul,Nat.mul_sub,Nat.mul_add,Nat.mul_comm j m]
        omega


theorem resumeCode {v u t x y : Nat} {f : Bool} (hr : Has p v (ret v u t f))
    (hl : p.length = m*m) (ht : t < m*m) (hv : t ≤ v) :
    Path p (v,val m x v,val m y u)
      (if f then (t,val m x t,y*(m*m)) else (t,val m y t,x*(m*m))) := by
  obtain ⟨_,e⟩ := hr
  apply Path.one
  have ea : val m x v - (v-t) = val m x t := by unfold val; omega
  have eb : val m x v - v = x*(m*m) := by unfold val; omega
  have ec : val m y u - u = y*(m*m) := by unfold val; omega
  cases f with
  | true => simp [step,hl,e,ret,scan,ea,ec,addr x ht]
  | false =>
    by_cases h : t < u
    · have eq : val m y u - (t-u+(u-t)) = val m y t := by unfold val; omega
      simp only [step,e,hl,ret,Bool.false_eq_true,↓reduceIte,List.append_assoc,subs,eb,
        List.cons_append,List.nil_append,scan,change,decide_eq_true h,eq,addr y ht]
    · have eq : val m y u + (t-u+(u-t)) = val m y t := by unfold val; omega
      simp only [step,e,hl,ret,Bool.false_eq_true,↓reduceIte,List.append_assoc,subs,eb,
        List.cons_append,List.nil_append,scan,change,decide_eq_false h,adds,eq,addr y ht]

theorem resume (h : Built p m g) {a : Mixed.Ins} (ha : g[i]? = some a)
    (z : Bool) (x y : Nat) (hq : dest a z < g.length) :
    let j := chosen g.length (2*i+z.toNat) (dest a z)
    Path p (out m j (exitPC m i a z) x y)
      (if reg a != orient g (dest a z) then entry m (dest a z) y x
       else entry m (dest a z) x y) := by
  have hi := (List.getElem?_eq_some_iff.mp ha).choose
  have hc : In p (pair m g i a) := getMany h.code.2.2.2.2.2.1 ha
  have he : In p (edge m g i a z) := by cases z; exact hc.1; exact hc.2
  have hr := h.scale.range (j := 2*i+z.toNat) (by cases z <;> simp <;> omega)
  have bound := Nat.mul_le_mul_right m hr.1
  rw [Nat.mul_assoc] at bound
  have e := (siteBounds (m := m) (Nat.le_of_lt hq)).2
  dsimp only [edge,In] at he
  rw [Nat.min_eq_left (Nat.le_of_lt hq)] at he
  dsimp only [chosen]
  rw [ite_eq_left hq]
  have r := resumeCode (x := x) (y := y) he h.len
    (siteOK h.scale (Nat.le_of_lt hq)).2 (by omega)
  cases hf : reg a != orient g (dest a z) <;> simp [hf] at r ⊢ <;> exact r

theorem finish (h : Built p m g) (j u x y : Nat) (hj : j = port g.length (2*g.length)) :
    Halts p (out m j u x y) := by
  subst j
  have he : Has p (port g.length (2*g.length)*m) (plus m) := h.code.2.2.2.2.2.2
  obtain ⟨r,e⟩ := he
  have len := congrArg List.length e
  have eq : port g.length (2*g.length)*m + m = m*m := by
    rw [← Nat.succ_mul,show (port g.length (2*g.length)).succ = m from h.scale.eq.symm]
  simp [plus,h.len] at len
  have nil : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst r
  refine ⟨0,.done ?_⟩
  simp only [step,out,e,adds,scan]

end Virtual
