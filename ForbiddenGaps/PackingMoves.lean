import ForbiddenGaps.Reduction
import ForbiddenGaps.Symmetry

/-!
# Local paths used for packing

A contact LR seeds a mixed block. The lemmas here move vacancies past a
descending block and sort a packed block. All paths are in the original
induced word graph. These are qualitative moves, without a claimed budget.
-/
namespace Packing
open Words Words.Letter

abbrev copies (p : Letter) (n : ℕ) := List.replicate n p
abbrev Path (K : Set ℕ) := Reach (Admissible K)

variable {K : Set ℕ} {a b u v w : Word} {p : Letter} {k q t : ℕ}

/-- Arbitrary permutations of a segment are reachable if every such
permutation is legal in the given exterior context. -/
theorem reorder_general {α : Type*} {P : List α → Prop} {a b u v : List α} (perm : u.Perm v)
    (legal : ∀ x, u.Perm x → P (a ++ x ++ b)) :
    Reach P (a ++ u ++ b) (a ++ v ++ b) := by
  induction perm generalizing a with
  | nil => exact .refl
  | cons p _ ih =>
    have h := ih (a := a ++ [p]) (fun x hx => by
      simpa using legal (p :: x) (.cons p hx))
    simpa using h
  | swap x y z =>
    by_cases e : y = x
    · subst y; exact .refl
    apply Reach.single
    refine ⟨legal _ (.refl _),legal _ (.swap _ _ _),?_⟩
    simpa using Swap.mk a (z ++ b) y x e
  | trans h _ ih ig =>
    exact (ih legal).trans (ig fun x p => legal x (h.trans p))

/-- Specialize arbitrary legal segment permutations to the L/R model. -/
theorem reorder (perm : u.Perm v)
    (legal : ∀ x, u.Perm x → Admissible K (a ++ x ++ b)) :
    Path K (a ++ u ++ b) (a ++ v ++ b) := reorder_general perm legal

/-- The first particle, when present, is a letter of the word. -/
theorem first_mem (h : first u = some p) : p ∈ u := by
  induction u with
  | nil => contradiction
  | cons x u ih =>
    cases x <;> simp_all

/-- A segment without L can be permuted freely after a cut whose preceding
particle is not L. This includes a segment made entirely of vacancies. -/
theorem right_only (ha : Admissible K a) (hb : Admissible K b)
    (cut : last a ≠ some L) (no : L ∉ u) (perm : u.Perm v) :
    Path K (a ++ u ++ b) (a ++ v ++ b) := by
  apply reorder perm
  intro x px
  have nx : L ∉ x := fun e => no (px.mem_iff.mpr e)
  have lx : last x ≠ some L := by
    intro e
    exact nx (List.mem_reverse.mp (first_mem e))
  apply (admissible_append _ _).mpr
  refine ⟨(admissible_append _ _).mpr
    ⟨ha,admissible_of_L_not_mem nx,fun h => absurd h cut⟩,hb,?_⟩
  rw [last_append]
  cases e : last x <;> simp_all

/-- A segment without R can be permuted freely before a cut whose following
particle is not R. -/
theorem left_only (ha : Admissible K a) (hb : Admissible K b)
    (cut : first b ≠ some R) (no : R ∉ u) (perm : u.Perm v) :
    Path K (a ++ u ++ b) (a ++ v ++ b) := by
  apply reorder perm
  intro x px
  have nx : R ∉ x := fun e => no (px.mem_iff.mpr e)
  have fx : first x ≠ some R := fun e => nx (first_mem e)
  rw [List.append_assoc]
  apply (admissible_append _ _).mpr
  refine ⟨ha,(admissible_append _ _).mpr
    ⟨admissible_of_R_not_mem nx,hb,fun _ h => absurd h cut⟩,?_⟩
  rw [first_append]
  cases e : first x <;> simp_all

/-- Any particle-only block can be permuted between two free exterior
cuts because each internal bond then has gap zero. -/
theorem packed (h0 : 0 ∉ K) (ha : Admissible K a) (hb : Admissible K b)
    (ca : last a ≠ some L) (cb : first b ≠ some R) (no : o ∉ u) (perm : u.Perm v) :
    Path K (a ++ u ++ b) (a ++ v ++ b) := by
  apply reorder perm
  intro x px
  have nx : o ∉ x := fun e => no (px.mem_iff.mpr e)
  have hx := (admissible_of_o_not_mem (K := K) nx).mpr (fun h => absurd h h0)
  exact (admissible_append _ _).mpr ⟨(admissible_append _ _).mpr
    ⟨ha,hx,fun h => absurd h ca⟩,hb,fun _ h => absurd h cb⟩

/-- A descending block translates across any number of vacancies. The
first segment moved contains only R and vacancies, the second only L
and vacancies. No restriction on gap one is needed. -/
theorem translate (ha : Admissible K a) (hb : Admissible K b)
    (ca : last a ≠ some L) (cb : first b ≠ some R) (k q t : ℕ) :
    Path K (a ++ copies o t ++ copies R q ++ copies L k ++ b)
      (a ++ copies R q ++ copies L k ++ copies o t ++ b) := by
  have r : Admissible K (a ++ copies R q) :=
    (admissible_append _ _).mpr ⟨ha,admissible_of_L_not_mem (by simp [copies]),
      fun h => absurd h ca⟩
  have l : Admissible K (copies L k ++ b) :=
    (admissible_append _ _).mpr ⟨admissible_of_R_not_mem (by simp [copies]),hb,
      fun _ h => absurd h cb⟩
  have p := right_only ha l ca (u := copies o t ++ copies R q)
    (by simp [copies]) List.perm_append_comm
  have z := left_only r hb cb (u := copies o t ++ copies L k)
    (by simp [copies]) List.perm_append_comm
  simp only [List.append_assoc] at p z ⊢
  exact p.trans z

/-- Move one L leftward across q copies of R using only decreasing flips. -/
theorem bubble (h0 : 0 ∉ K) (q : ℕ)
    (h : Admissible K (a ++ copies R q ++ L :: b)) :
    Path K (a ++ copies R q ++ L :: b) (a ++ L :: (copies R q ++ b)) := by
  induction q generalizing b with
  | zero => simp [copies]; exact .refl
  | succ q ih =>
    have eq : copies R (q+1) = copies R q ++ [R] := List.replicate_succ'
    have start : a ++ copies R (q+1) ++ L :: b = (a ++ copies R q) ++ R :: L :: b := by
      simp [eq]
    rw [start] at h ⊢
    have e := Flip.edge_RL_LR h0 h
    apply (Reach.single e).trans
    simpa [eq] using ih (b := R :: b) e.2.1

/-- Sort a packed descending block into ascending order. The exterior
gaps can be constrained, because each RL to LR flip is always legal. -/
theorem sort (h0 : 0 ∉ K) (k q : ℕ)
    (h : Admissible K (a ++ copies R q ++ copies L k ++ b)) :
    Path K (a ++ copies R q ++ copies L k ++ b) (a ++ copies L k ++ copies R q ++ b) := by
  induction k generalizing a with
  | zero => simp [copies]; exact .refl
  | succ k ih =>
    have eq : copies L (k+1) = L :: copies L k := List.replicate_succ
    rw [eq,List.append_assoc (a ++ copies R q),List.cons_append] at h ⊢
    have p := bubble h0 q h
    apply p.trans
    have start : Admissible K ((a ++ [L]) ++ copies R q ++ copies L k ++ b) := by
      simpa using p.prop h
    simpa using ih start

end Packing
