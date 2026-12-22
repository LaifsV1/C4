import Counters.FlatCost
import Counters.Orbits

/-! A linear bound on all states in a terminating execution. -/
namespace Counters.Growth

variable {b p : Prog} {s u v t : State} {a M N : Nat}

private theorem firstPass (ht : tailInfo b = some (false,a)) (r : Visit b s u) :
    u = s ∨ ∃ x, Exec b s (x,a) ∧ Visit b s (x,a) ∧ Route b a x u.1 ∧ u.2 = a := by
  induction r with
  | start => exact .inl rfl
  | @next w v r hw he ih =>
    obtain ⟨y,z⟩ := v
    have hz : z = a := tailInfo_sound ht he
    subst z
    right
    rcases ih with rfl | ⟨x,hx,hv,hr,ha⟩
    · exact ⟨y,he,.next r hw he,.start,rfl⟩
    · obtain ⟨m,n⟩ := w
      change n = a at ha
      subst n
      exact ⟨x,hx,hv,.next hr hw he,rfl⟩

private theorem visits (b : Prog)
    (hb : ∀ s t, Exec b s t → size t ≤ size s * M) :
    ∃ C, ∀ s u t, Visit b s u → Exec (.loop b .nil) s t → size u ≤ size s * C := by
  cases ht : tailInfo b with
  | none => exact flatVisits (tailInfo_none ht)
  | some info =>
    obtain ⟨cur,a⟩ := info
    cases cur with
    | true =>
      refine ⟨M+1,fun s u t r hl => ?_⟩
      rw [Nat.mul_succ]
      cases r with
      | start => omega
      | @next w v r hw he =>
        cases r with
        | start => exact (hb _ _ he).trans (by omega)
        | next _ _ hprev =>
          have ha : w.1 = a := tailInfo_sound ht hprev
          exact False.elim (loop_alpha_pos ht (by omega) hw
            ((Visit.next (by assumption) (by assumption) hprev).finishes hl))
    | false =>
      obtain ⟨C,hC⟩ := limited ht
      refine ⟨M+C+1,fun s u t r hl => ?_⟩
      rw [Nat.mul_succ,Nat.mul_add]
      rcases firstPass ht r with rfl | ⟨x,he,hv,hr,ha⟩
      · omega
      have := hC x u.1 t hr (hv.finishes hl)
      have h := hb _ _ he
      have k := Nat.mul_le_mul_right C (show 1 ≤ size s by unfold size; omega)
      rw [Nat.one_mul] at k
      simp only [size] at *
      omega

/-- As in Exec, with an explicit bound at every command boundary. -/
inductive Safe (n : Nat) : Prog → State → State → Prop
  | nil {s : State} : size s ≤ n → Safe n .nil s s
  | inc {p : Prog} {c o : Nat} {t : State} : size (c,o) ≤ n →
      Safe n p (c+1,o) t → Safe n (.inc p) (c,o) t
  | dec {p : Prog} {c o : Nat} {t : State} : size (c,o) ≤ n →
      Safe n p (c-1,o) t → Safe n (.dec p) (c,o) t
  | swap {p : Prog} {c o : Nat} {t : State} : size (c,o) ≤ n →
      Safe n p (o,c) t → Safe n (.swap p) (c,o) t
  | skip {b p : Prog} {o : Nat} {t : State} : Safe n p (0,o) t → Safe n (.loop b p) (0,o) t
  | iter {b p : Prog} {c o : Nat} {s u t : State} : c ≠ 0 →
      Safe n b (c,o) s → Safe n (.loop b .nil) s u → Safe n p u t →
      Safe n (.loop b p) (c,o) t

theorem Safe.exec (h : Safe N p s t) : Exec p s t := by
  induction h <;> constructor! <;> assumption

theorem Safe.ends (h : Safe N p s t) : size s ≤ N ∧ size t ≤ N := by
  induction h <;> grind

private theorem safeLoop (h : Exec (.loop b .nil) u v) (hv : Safe N p v t)
    (r : Visit b s u) (hb : ∀ x y, Visit b s x → Exec b x y → Safe N b x y) :
    Safe N (.loop b p) u t := by
  generalize eq : Prog.loop b .nil = q at h
  induction h generalizing p t with
  | skip hn _ =>
    cases eq; cases hn; exact .skip hv
  | iter hc he hl hn _ ih _ =>
    cases eq; cases hn
    exact .iter hc (hb _ _ r he) (ih (.nil hv.ends.1) (.next r hc he) rfl) hv
  | _ => contradiction

theorem peak (p : Prog) : ∃ C, ∀ s t N, Exec p s t → size s * C ≤ N → Safe N p s t := by
  induction p with
  | nil =>
    refine ⟨1,fun s t N h hn => ?_⟩
    cases h; exact .nil (by omega)
  | loop b p ib ip =>
    obtain ⟨B,hB⟩ := ib
    obtain ⟨P,hP⟩ := ip
    obtain ⟨C,hC⟩ := visits (M := B) b (fun s t h => (hB s t _ h (le_refl _)).ends.2)
    refine ⟨C*(B+1)*(P+1),fun s t N h hn => ?_⟩
    obtain ⟨u,hl,hp⟩ := Exec.loop_split.mp h
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_succ,Nat.mul_succ] at hn
    have atEnd : Visit b s u := by
      suffices ∀ x y, Exec (.loop b .nil) x y → Visit b s x → Visit b s y from
        this _ _ hl .start
      intro x y he
      generalize eq : Prog.loop b .nil = q at he
      induction he with
      | skip hn _ => cases eq; cases hn; exact id
      | iter hc hb _ hn _ ih _ =>
        cases eq; cases hn; exact fun r => ih rfl (.next r hc hb)
      | _ => contradiction
    have le := hC s u u atEnd hl
    apply safeLoop hl (hP _ _ N hp (by
      apply (Nat.mul_le_mul_right P (show size u ≤ size s*C*B+size s*C by omega)).trans
      omega)) .start
    intro x y r he
    exact hB _ _ _ he ((Nat.mul_le_mul_right B (hC s x u r hl)).trans (by omega))
  | inc p ih | dec p ih | swap p ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨2*C+1,fun s t N he hn => ?_⟩
    rw [Nat.mul_succ,← Nat.mul_assoc] at hn
    cases he
    rename_i c o h
    constructor
    · omega
    apply hC _ _ _ h
    exact (Nat.mul_le_mul_right C (by simp [size]; omega : _ ≤ size (c,o) * 2)).trans (by omega)

end Counters.Growth
