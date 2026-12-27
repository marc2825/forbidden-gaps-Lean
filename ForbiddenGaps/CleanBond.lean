import ForbiddenGaps.Factorization
import ForbiddenGaps.LowAccess

/-!
# Moving the vacancies of one LR bond past its R, Paper II §4 and Appendix C
-/
namespace Cleaning
open Words Words.Letter Gaps Packing Sweep Compartments Symmetry Metrics Passage
open TwoRight (pad pad_succ pad_last pad_zero)
variable {K : Set ℕ} {a b p u v w : Word} {i j k : ℕ}

/-- The bond separates its prefix and suffix from one another. -/
theorem bond (p b : Word) (i j : ℕ) :
    Admissible K (p ++ L :: pad i (R :: pad j b)) ↔
      Admissible K p ∧ i ∉ K ∧ Admissible K b := by
  simp [admissible_append,admissible_cons,lead]

/-- Sliding the bond's R one step to the left is legal whenever the
current positive gap is allowed and the allowed set is an initial interval. -/
theorem shrink (g : InitialInterval K) (h : Admissible K (p ++ L :: pad (i+1) (R :: pad j b))) :
    Route K (p ++ L :: pad (i+1) (R :: pad j b)) (p ++ L :: pad i (R :: pad (j+1) b)) 1 0 := by
  obtain ⟨a,r,t⟩ := (bond _ _ _ _).mp h
  refine .slide ⟨h,(bond _ _ _ _).mpr ⟨a,g.2.2 _ r,t⟩,
    p ++ L :: List.replicate i o,pad j b,R,by decide,.inl ⟨?_,?_⟩⟩
  · rw [pad_last i]
    simp [pad]
  · rw [pad_succ j]
    simp [pad]

/-- Clean a single LR bond, leaving exactly i+j vacancies after its R. -/
theorem clear_gap (g : InitialInterval K) (h : Admissible K (p ++ L :: pad i (R :: pad j b))) :
    Route K (p ++ L :: pad i (R :: pad j b)) (p ++ L :: R :: pad (i+j) b) i 0 := by
  induction i generalizing j with
  | zero => simp; exact .nil _
  | succ i ih =>
    have q := shrink g h
    have t := ih (q.good h)
    rw [show i+1+j = i+(j+1) by omega]
    exact (q.join t).weaken (by omega) le_rfl

/-- The right cleaning of u gives a packed-bond representative, preserving
the skeleton and the projection without R. It works behind any prefix for
which the starting word is legal, with at most one slide per vacancy. -/
structure Right (u v : Word) : Prop where
  packed : Admissible Scan.positive v
  sk : skeleton u = skeleton v
  fixed : erase R u = erase R v
  path : ∀ {K : Set ℕ}, InitialInterval K → ∀ p : Word, Admissible K (p++u) →
    Route K (p++u) (p++v) (u.count o) 0

/-- Leave a leading letter in place if it does not begin a bond. -/
theorem keep_head {x : Letter} (h : Right u v) (free : x = L → first u ≠ some R) :
    Right (x::u) (x::v) := by
  have e : first u = first v := by rw [first_eq,first_eq,h.sk]
  refine ⟨(admissible_cons _ _).mpr ⟨fun eq r => (free eq (e.trans r)).elim,h.packed⟩,
    ?_,?_,?_⟩
  · cases x <;> simp [h.sk]
  · have k := h.fixed
    unfold erase at k ⊢
    simp only [List.filter_cons,k]
  · intro K g p s
    have q := h.path g (p++[x]) (by simpa using s)
    simp only [List.append_assoc,List.singleton_append] at q
    exact q.weaken (by cases x <;> simp) le_rfl

end Cleaning
