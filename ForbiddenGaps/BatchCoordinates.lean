import ForbiddenGaps.MarkedDistance

/-!
# Adding a common offset to the vacancy and L coordinates, Paper II C.2
-/
namespace Batch
open Words Words.Letter Metrics Passage
variable {u v w p q t : Word} {i j k n : ℕ} {x y : Letter}

variable {A X : Letter}

/-- Isolate an occurrence with the prescribed zero-based index. -/
theorem occurrence (h : i < w.count x) : ∃ a t, w = a ++ x :: t ∧ a.count x = i := by
  induction w generalizing i with
  | nil => simp at h
  | cons y w ih =>
    by_cases e : y = x
    · subst y
      cases i with
      | zero => exact ⟨[],w,rfl,rfl⟩
      | succ i =>
        obtain ⟨a,t,rfl,d⟩ := ih (i := i) (by simpa using h)
        exact ⟨x::a,t,rfl,by simp [d]⟩
    · obtain ⟨a,t,rfl,d⟩ := ih (i := i) (by simpa [List.count_cons,e,Ne.symm e] using h)
      exact ⟨y::a,t,rfl,by simp [e,d]⟩

/-- Appending extra letters does not change any coordinate inside a prefix. -/
theorem coord_before (r : Roles A X R) (h : i < p.count X) (q : Word) :
    coord A X R (p ++ q) i = coord A X R p i := by
  obtain ⟨a,t,rfl,rfl⟩ := occurrence h
  rw [List.append_assoc,List.cons_append,read_coord r,read_coord r]

/-- Prepending a word shifts every later ordinate by its R count. -/
theorem coord_after (r : Roles A X R) (p : Word) (h : i < q.count X) :
    coord A X R (p ++ q) (p.count X + i) = p.count R + coord A X R q i := by
  obtain ⟨a,t,rfl,rfl⟩ := occurrence h
  rw [← List.append_assoc,← List.count_append,read_coord r,read_coord r,List.count_append]

/-- The cost for the X occurrences in paired prefixes plus the cost of
the remaining occurrences, with the two independent height offsets. -/
theorem split_cost (r : Roles A X R) (hp : p.count X = q.count X) (hu : u.count X = v.count X) :
    total A X R (p ++ u) (q ++ v) = total A X R p q +
      ∑ i ∈ Finset.range (u.count X),
        gap (p.count R + coord A X R u i) (q.count R + coord A X R v i) := by
  unfold total
  rw [List.count_append,Finset.sum_range_add]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i hi
    have a := Finset.mem_range.mp hi
    rw [coord_before r a,coord_before r (show i < q.count X by omega)]
  · apply Finset.sum_congr rfl
    intro i hi
    have a := Finset.mem_range.mp hi
    rw [coord_after r p a,hp,coord_after r q (show i < v.count X by omega)]

/-- Cost is symmetric whenever both words have the same number of Xs. -/
theorem total_symm (A X : Letter) (h : u.count X = v.count X) :
    total A X R u v = total A X R v u := by
  unfold total
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  unfold gap
  omega

end Batch
