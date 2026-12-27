import ForbiddenGaps.BatchCoordinates
import ForbiddenGaps.MirrorCost

/-!
# Charging slides of the first particle, Paper II, Lemma 4.3
-/
namespace Collar
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

variable {A X : Letter}

/-- Count vacancies before each L in the projection without R. -/
theorem left_roles : Roles R L o :=
  ⟨by decide,by decide,by decide,fun x => by cases x <;> simp⟩

/-- Count vacancies before each R in the projection without L. -/
theorem right_roles : Roles L R o :=
  ⟨by decide,by decide,by decide,fun x => by cases x <;> simp⟩

/-- Displacement in the vacancy coordinate of the first X, zero if absent. -/
def initial (A X : Letter) (u v : Word) : ℕ :=
  if u.count X = 0 then 0 else gap (coord A X o u 0) (coord A X o v 0)

/-- Combined displacement for the two first occurrences. -/
def front (u v : Word) := initial R L u v + initial L R u v

/-- This coordinate never exceeds the number of vacancies. -/
theorem coordinate_le (h : Roles A X o) (hx : i < w.count X) :
    coord A X o w i ≤ w.count o := by
  obtain ⟨s,t,rfl,rfl⟩ := Batch.occurrence hx
  rw [read_coord h,List.count_append]
  omega

/-- Any two positions of the first X differ by at most b vacancies. -/
theorem initial_le (h : Roles A X o) (q : u.Perm v) : initial A X u v ≤ u.count o := by
  unfold initial
  split
  · exact Nat.zero_le _
  · rename_i ne
    have x := coordinate_le h (i := 0) (w := u) (by omega)
    have y := coordinate_le h (i := 0) (w := v) (by rw [← q.count_eq]; omega)
    rw [← q.count_eq] at y
    unfold gap
    omega

/-- The sum of the two endpoint charges is at most twice the vacancy count. -/
theorem front_le (q : u.Perm v) : front u v ≤ 2*u.count o := by
  unfold front
  rw [two_mul]
  exact Nat.add_le_add (initial_le left_roles q) (initial_le right_roles q)

/-- Drop the term for the first X from a sum of absolute differences.
The remaining coordinates still satisfy the triangle inequality. -/
theorem drop_first (A X : Letter) (q : u.Perm v) :
    total A X o u w + initial A X u v + initial A X v w ≤
    total A X o u v + total A X o v w + initial A X u w := by
  unfold total initial
  rw [← q.count_eq]
  cases u.count X with
  | zero => simp
  | succ m =>
    simp only [Finset.sum_range_succ',Nat.succ_ne_zero,↓reduceIte]
    have tri :
        ∑ i ∈ Finset.range m, gap (coord A X o u (i+1)) (coord A X o w (i+1)) ≤
        ∑ i ∈ Finset.range m, gap (coord A X o u (i+1)) (coord A X o v (i+1)) +
        ∑ i ∈ Finset.range m, gap (coord A X o v (i+1)) (coord A X o w (i+1)) := by
      rw [← Finset.sum_add_distrib]
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ,Finset.sum_range_succ]
        apply Nat.add_le_add ih
        unfold gap
        omega
    omega

/-- The ambient distance with these two terms removed is subadditive. -/
theorem front_triangle (q : u.Perm v) (s : v.Perm w) :
    distance Swap u w + front u v + front v w ≤
    distance Swap u v + distance Swap v w + front u w := by
  rw [split_distance (q.trans s),split_distance q,split_distance s]
  simp only [binary_sum left_roles (q.trans s),binary_sum left_roles q,binary_sum left_roles s,
    binary_sum right_roles (q.trans s),binary_sum right_roles q,binary_sum right_roles s,front]
  have x := drop_first (w := w) R L q
  have y := drop_first (w := w) L R q
  have z : binary o u w ≤ binary o u v + binary o v w :=
    triangle (q.filter _) (s.filter _)
  omega

/-- A vacancy crossing the first particle changes its species' first
coordinate by exactly one. The prefix contains only vacancies. -/
theorem first_cross (h : Roles A X o) (no : first a = none) :
    initial A X (a ++ X :: o :: t) (a ++ o :: X :: t) = 1 ∧
    initial A X (a ++ o :: X :: t) (a ++ X :: o :: t) = 1 := by
  have miss : a.count X = 0 := List.count_eq_zero.mpr
    (fun m => h.xy (first_eq_none_iff.mp no X m))
  have d := read_coord h a (o :: t)
  have f := read_coord h (a ++ [o]) t
  rw [miss] at d
  simp [miss,h.xy.symm] at f
  have x : (a ++ X :: o :: t).count X ≠ 0 := by simp
  have y : (a ++ o :: X :: t).count X ≠ 0 := by simp [List.count_cons]
  simp only [initial,if_neg x,if_neg y,d,f,gap]
  omega

/-- The variation of the leading gap on any swap is charged to one of
the two first occurrences, including words missing a species. -/
theorem leading_charge (q : Swap u v) : gap (lead u) (lead v) ≤ front u v := by
  cases q with
  | mk a t x y ne =>
    by_cases h : first a = none
    · have l := first_cross (t := t) left_roles h
      have r := first_cross (t := t) right_roles h
      cases x <;> cases y <;> simp only [lead_append,h,↓reduceIte,lead_L,lead_R,lead_o,front,
        gap] <;> omega
    · simp [lead_append,h,gap]

end Collar
