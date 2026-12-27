import ForbiddenGaps.EndTrace

/-!
# Insertion of a left guard, Paper II, Lemma 4.3
-/
namespace Collar
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

/-- Insert L followed by p vacancies after the initial run of vacancies.
For an empty skeleton the insertion goes at the right edge. -/
def protect (p : ℕ) : Word → Word
  | [] => L :: copies o p
  | o :: t => o :: protect p t
  | x :: t => L :: (copies o p ++ x :: t)

/-- An exterior with an optional guard. -/
def arm (p : ℕ) (useGuard : Bool) (a w : Word) : Word :=
  a ++ if useGuard then protect p w else w

/-- An unprotected cut on the left has no exterior L facing the factor. -/
def Fits (K : Set ℕ) (useGuard : Bool) (a : Word) :=
  Admissible K a ∧ (useGuard = false → last a ≠ some L)

variable {g : Bool} {x : Letter}

/-- No letter of an exterior prefix can disturb the inserted L. -/
theorem first_guard (p : ℕ) (w : Word) : first (protect p w) = some L := by
  induction w with
  | nil => rfl
  | cons x t ih => cases x <;> simp [protect,ih]

/-- On a nonempty skeleton the guard has the prescribed position. -/
theorem guard_eq (h : first a = none) (hx : x ≠ o) (p : ℕ) (t : Word) :
    protect p (a ++ x :: t) = a ++ L :: (copies o p ++ x :: t) := by
  induction a with
  | nil => cases x <;> first | rfl | contradiction
  | cons y a ih =>
    have eq := first_eq_none_iff.mp h y (by simp)
    subst y
    simp only [List.cons_append,protect,ih (by simpa using h)]

/-- A change beyond the first particle leaves the insertion position fixed. -/
theorem guard_append (h : first a ≠ none) (p : ℕ) (t : Word) :
    protect p (a ++ t) = protect p a ++ t := by
  induction a with
  | nil => exact (h rfl).elim
  | cons y a ih => cases y <;> simp [protect,List.append_assoc]; exact ih h

/-- A string of initial vacancies contributes exactly its length. -/
theorem initial_pad (p : ℕ) (w : Word) :
    lead (copies o p ++ w) = lead w + p := by
  induction p with
  | zero => simp [copies]
  | succ p ih => rw [copies,List.replicate_succ,List.cons_append,lead_o,ih,add_assoc]

/-- The only possible new bond has gap p. -/
theorem guard_good (hp : p ∉ K) (hw : Admissible K w) : Admissible K (protect p w) := by
  induction w with
  | nil => exact admissible_of_R_not_mem (by simp [protect,copies])
  | cons x w ih =>
    cases x with
    | o =>
      simp only [protect,admissible_cons,reduceCtorEq,false_implies,true_and] at hw ⊢
      exact ih hw
    | L | R =>
      rw [protect,admissible_cons] <;> try decide
      refine ⟨fun _ _ => ?_,(admissible_append _ _).mpr
        ⟨admissible_of_L_not_mem (by simp [copies]),hw,?_⟩⟩
      · simpa [initial_pad] using hp
      · have z : last (copies o p) = none := by simpa using last_pad [] p
        simp [z]

/-- Either a free cut or the guard permits any admissible factor. -/
theorem arm_good (hp : p ∉ K) (fit : Fits K g a) (hw : Admissible K w) :
    Admissible K (arm p g a w) := by
  unfold arm
  rw [admissible_append]
  cases g with
  | false => exact ⟨fit.1,hw,fun h => (fit.2 rfl h).elim⟩
  | true =>
    refine ⟨fit.1,guard_good hp hw,fun _ h => ?_⟩
    simp [first_guard] at h

/-- Left insertion does not disturb the trailing gap if a particle exists. -/
theorem arm_trail (h : first w ≠ none) (p : ℕ) (g : Bool) (a : Word) :
    trail (arm p g a w) = trail w := by
  have d : ∃ x, first w = some x := Option.ne_none_iff_exists'.mp h
  obtain ⟨x,eq⟩ := d
  have hx : x ≠ o := fun e => first_ne_o (eq.trans (congrArg some e))
  obtain ⟨i,t,rfl⟩ := first_split eq
  have l : last (x :: t) ≠ none := by
    apply mt last_eq_none_iff.mp
    cases x <;> simp_all
  have z : first (copies o i) = none := by simpa using first_pad [] i
  cases g with
  | false =>
    simp only [arm,Bool.false_eq_true,↓reduceIte,trail_append,last_eq_none_iff,h]
  | true =>
    rw [arm,if_pos rfl,guard_eq z hx]
    have m (b : Word) : trail (b ++ x :: t) = trail (x :: t) := by rw [trail_append,if_neg l]
    simpa only [List.append_assoc,List.singleton_append,m (copies o i)] using
      m (a ++ copies o i ++ [L] ++ copies o p)

/-- A fixed prefix preserves a swap. -/
theorem prepend_swap (a : Word) (s : Swap u v) : Swap (a ++ u) (a ++ v) := by
  cases s with
  | mk b t x y ne =>
    rw [← List.append_assoc,← List.append_assoc]
    exact .mk _ _ _ _ ne

/-- Both words of a nontrivial swap have a particle. -/
theorem particle (s : Swap u v) : first u ≠ none := by
  cases s with
  | mk b t x y ne =>
    intro h
    have d := first_eq_none_iff.mp h
    exact ne ((d x (by simp)).trans (d y (by simp)).symm)

/-- All edges away from the leading gap lift at unit cost. -/
theorem single (hp : p ∉ K) (fit : Fits K g a) (h : edges K u v)
    (s : Swap (arm p g a u) (arm p g a v)) :
    ∃ i, Trace K (arm p g a u) (arm p g a v) 1 i (gap (trail u) (trail v)) := by
  have e := Trace.one (K := K) ⟨arm_good hp fit h.1,arm_good hp fit h.2.1,s⟩
  rw [arm_trail (particle h.2.2),arm_trail (particle h.2.2.symm)] at e
  exact ⟨_,e⟩

end Collar
