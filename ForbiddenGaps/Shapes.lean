import ForbiddenGaps.Families

/-!
# Skeletons with a prescribed number of LR bonds, Paper I 1.5

A second boundary state counts bonds after an L just outside the left end.
The two first-letter recurrences give the two Pascal identities directly.
-/
namespace Counting
open Words Words.Letter
variable {a c i j k n : ℕ} {w : Word}

/-- Number of adjacent LR pairs in the displayed skeleton. -/
def tally : Word → ℕ
  | [] => 0
  | x :: w => tally w + if x = L ∧ w[0]? = some R then 1 else 0

/-- Particle skeletons of content (a,c) with j bonds. -/
def Shapes (a c j : ℕ) (w : Word) :=
  o ∉ w ∧ w.count L = a ∧ w.count R = c ∧ tally w = j

/-- The unconsumed suffix has c+1 right particles. An L immediately to
the left of the suffix is included in the bond count only. -/
def AfterL (a c j : ℕ) (w : Word) :=
  o ∉ w ∧ w.count L = a ∧ w.count R = c+1 ∧ tally (L::w) = j

/-- Words obtained by adding one specified first letter to a family. -/
def Prepend (p : Letter) (P : Word → Prop) (w : Word) := ∃ t, P t ∧ w = p::t

/-- Prefixing one letter preserves finite counts. -/
theorem prepend_size (p : Letter) {P : Word → Prop} (cnt : Sized P n) :
    Sized (Prepend p P) n := by
  apply cnt.via (List.cons p)
  · exact fun t h => ⟨t,h,rfl⟩
  · exact fun _ _ _ _ e => (List.cons.inj e).2
  · exact fun _ ⟨t,h,e⟩ => ⟨t,h,e.symm⟩

/-- Two choices of leading species give disjoint families. -/
theorem split_size {P Q : Word → Prop} (left : Sized P i) (right : Sized Q k) :
    Sized (fun w => Prepend L P w ∨ Prepend R Q w) (i+k) := by
  apply (prepend_size L left).add (prepend_size R right)
  rintro _ ⟨_,_,rfl⟩ ⟨_,_,e⟩
  cases e

/-- Without a right particle no bonds occur, and the skeleton is unique. -/
theorem shapes_no_R (a j : ℕ) : Sized (Shapes a 0 j) (a.choose j * Nat.choose 0 j) := by
  induction a with
  | zero =>
    cases j with
    | zero =>
      simp only [Nat.choose_zero_right,one_mul]
      apply Sized.one []
      rintro (_|⟨p,w⟩)
      · simp [Shapes,tally]
      · cases p <;> simp [Shapes]
    | succ j =>
      rw [Nat.choose_eq_zero_of_lt (Nat.succ_pos j),zero_mul]
      apply Sized.empty
      rintro (_|⟨p,w⟩)
      · simp [Shapes,tally]
      · cases p <;> simp [Shapes]
  | succ a ih =>
    have e : (a+1).choose j * Nat.choose 0 j = a.choose j * Nat.choose 0 j := by
      cases j <;> simp
    rw [e]
    apply (prepend_size L ih).congr
    rintro (_|⟨p,w⟩)
    · simp [Prepend,Shapes]
    cases p
    · have none (h : w.count R = 0) : w[0]? ≠ some R := by
        rintro g
        have mem := List.mem_of_getElem? g
        exact (List.count_eq_zero.mp h) mem
      simp only [Prepend,Shapes,tally]
      simp
      grind
    · simp [Prepend,Shapes]
    · simp [Prepend,Shapes]

/-- Without a left particle the only skeleton is the constant R word. -/
theorem shapes_no_L (c j : ℕ) : Sized (Shapes 0 c j) (Nat.choose 0 j * c.choose j) := by
  induction c with
  | zero => exact shapes_no_R 0 j
  | succ c ih =>
    have e : Nat.choose 0 j * (c+1).choose j = Nat.choose 0 j * c.choose j := by
      cases j <;> simp
    rw [e]
    apply (prepend_size R ih).congr
    rintro (_|⟨p,w⟩)
    · simp [Prepend,Shapes]
    cases p <;> simp [Prepend,Shapes,tally]

/-- With a preceding L and a remaining R, there is at least one bond. -/
theorem after_positive (a c : ℕ) : Sized (AfterL a c 0) 0 := by
  apply Sized.empty
  intro w
  induction w generalizing a with
  | nil => simp [AfterL]
  | cons p w ih =>
    cases p
    · rintro ⟨ok,_,r,h⟩
      apply ih (w.count L)
      exact ⟨by simpa using ok,rfl,by simpa using r,by simpa [tally] using h⟩
    · simp [AfterL]
    · simp [AfterL,tally]

/-- The two counting formulas for one fixed number of left particles. -/
def ShapeRow (a : ℕ) :=
  (∀ c j, Sized (Shapes a c j) (a.choose j * c.choose j)) ∧
  (∀ c j, Sized (AfterL a c (j+1)) ((a+1).choose (j+1) * c.choose j))

/-- The empty left population supplies the base row. -/
theorem base_row : ShapeRow 0 := by
  refine ⟨shapes_no_L,fun c j => ?_⟩
  have eq : Nat.choose (0+1) (j+1) = Nat.choose 0 j := by
    rw [Nat.choose_succ_succ]; simp
  rw [eq]
  apply (prepend_size R (shapes_no_L c j)).congr
  rintro (_|⟨p,w⟩)
  · simp [Prepend,AfterL]
  cases p <;> simp [Prepend,AfterL,Shapes,tally]

/-- From the preceding row, count all skeletons in the next row by
conditioning on the first particle. -/
theorem next_shapes (row : ShapeRow a) (c j : ℕ) :
    Sized (Shapes (a+1) c j) ((a+1).choose j * c.choose j) := by
  induction c with
  | zero => exact shapes_no_R _ _
  | succ c ih =>
    have left : Sized (AfterL a c j) ((a+1).choose j * (c+1).choose j -
        (a+1).choose j * c.choose j) := by
      cases j with
      | zero => simpa using after_positive a c
      | succ j =>
        rw [Nat.choose_succ_succ c j,Nat.mul_add,Nat.add_sub_cancel]
        exact row.2 c j
    have le := Nat.mul_le_mul_left ((a+1).choose j) (Nat.choose_le_choose j (Nat.le_succ c))
    have count := split_size left ih
    rw [Nat.sub_add_cancel le] at count
    apply count.congr
    rintro (_|⟨p,w⟩)
    · simp [Prepend,Shapes]
    cases p <;> simp [Prepend,Shapes,AfterL,tally]

/-- The boundary state satisfies Pascal's identity in the left count.
A leading R consumes a bond and leaves an ordinary suffix. -/
theorem next_row (row : ShapeRow a) : ShapeRow (a+1) := by
  refine ⟨next_shapes row,fun c j => ?_⟩
  rw [Nat.choose_succ_succ (a+1) j,Nat.add_mul,Nat.add_comm (_ * _) (_ * _)]
  apply (split_size (row.2 c j) (next_shapes row c j)).congr
  rintro (_|⟨p,w⟩)
  · simp [Prepend,AfterL]
  cases p <;> simp [Prepend,AfterL,Shapes,tally]

/-- The number F_j of actual L,R skeletons with j bonds, including j=0. -/
theorem shapes_size (a c j : ℕ) : Sized (Shapes a c j) (a.choose j * c.choose j) := by
  have row : ShapeRow a := Nat.rec base_row (fun _ => next_row) a
  exact row.1 c j

/-- In particular every skeleton counted by F_j has j ≤ min(a,c). -/
theorem tally_le (h : Shapes a c j w) : j ≤ min a c := by
  have pos := (shapes_size a c j).positive.mpr ⟨w,h⟩
  apply le_min
  · by_contra e
    rw [Nat.choose_eq_zero_of_lt (by omega : a < j),zero_mul] at pos
    omega
  · by_contra e
    rw [Nat.choose_eq_zero_of_lt (by omega : c < j),mul_zero] at pos
    omega

end Counting
