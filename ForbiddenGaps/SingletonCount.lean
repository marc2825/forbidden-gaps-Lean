import ForbiddenGaps.CountFormula

/-!
# A single isolated value and the lower bound in Corollary 1.3(b)
-/
namespace Counting
open Finset
variable {K : Set ℕ} {a b c h l n t : ℕ}

/-- Repetition of one positive isolated value gives a legal ordered tuple. -/
theorem repeat_iso (iso : Iso K l) (h : ℕ) :
    IsoList K h (h*l) (List.replicate h l) := by
  refine ⟨⟨List.length_replicate,by simp⟩,fun i hi => ?_⟩
  simpa [entry,hi] using iso

/-- With only one positive isolated value, every tuple is constant. -/
theorem constant_iso (unique : ∀ k, Iso K k ↔ k = l) {x : List ℕ}
    (hx : IsoList K h t x) : x = List.replicate h l := by
  apply entries_eq (by rw [hx.1.1,List.length_replicate])
  intro i hi
  rw [hx.1.1] at hi
  have eq := (unique _).mp (hx.2 i hi)
  simpa [entry,hi] using eq

/-- A monomial to the h-th power is supported only in degree h*l. -/
theorem ell_singleton (unique : ∀ k, Iso K k ↔ k = l) (h t : ℕ) :
    ellCoeff K h t = if t = h*l then 1 else 0 := by
  apply (iso_size K h t).unique
  split_ifs with e
  · subst t
    apply Sized.one (List.replicate h l)
    exact fun x => ⟨constant_iso unique,fun e => e.symm ▸ repeat_iso ((unique l).mpr rfl) h⟩
  · apply Sized.empty
    intro x hx
    have eq := hx.1.2
    rw [constant_iso unique hx] at eq
    exact e (eq.symm.trans (repeat_iso ((unique l).mpr rfl) h).1.2)

/-- With h=n+1, the residual simplex count is the paper's binomial.
Subtracting h*l from b+1 avoids an erroneous contribution when b<h*l. -/
theorem residual_choose (n t b : ℕ) :
    tailCount (n+1) b (t+n) = (b+1-t).choose (n+1) := by
  unfold tailCount
  split_ifs with h
  · rw [show b-(t+n)+(n+1) = b+1-t by omega]
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- One isolated value yields the binomial formula at each block count. -/
theorem jam_singleton (unique : ∀ k, Iso K k ↔ k = l) (n b : ℕ) :
    jamCoeff K n b = (b+1-(n+1)*l).choose (n+1) := by
  unfold jamCoeff
  rw [sum_eq_single ((n+1)*l)]
  · simp [ell_singleton unique,residual_choose]
  · intro t _ ne
    simp [ell_singleton unique,ne]
  · intro bad
    rw [mem_range] at bad
    simp [tailCount,show ¬ (n+1)*l + n ≤ b by omega]

/-- Paper I, Corollary 1.2, the singleton closed form for the number of components. -/
theorem count_singleton (h0 : 0 ∉ K) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (unique : ∀ k, Iso K k ↔ k = l) (b : ℕ) :
    Sized (IsComponent K a b c) (1 + beta K b +
      ∑ n ∈ range (min a c), (b+1-(n+1)*l).choose (n+1)) := by
  simpa only [jam_singleton unique] using count_components h0 ha hc b

/-- Retaining one nonnegative summand is a lower bound. -/
theorem summand (f : ℕ → ℕ) (lt : t < n) : f t ≤ ∑ k ∈ range n, f k := by
  rw [← add_sum_erase _ f (mem_range.mpr lt)]
  exact Nat.le_add_right _ _

/-- Even if other isolated values occur, constant choices still contribute
at least the singleton binomial. -/
theorem jam_lower (iso : Iso K l) (n b : ℕ) :
    (b+1-(n+1)*l).choose (n+1) ≤ jamCoeff K n b := by
  rw [← residual_choose]
  by_cases le : (n+1)*l ≤ b
  · have pos := (iso_size K (n+1) ((n+1)*l)).positive.mpr ⟨_,repeat_iso iso _⟩
    exact (Nat.le_mul_of_pos_left _ pos).trans
      (summand (fun t => ellCoeff K (n+1) t * tailCount (n+1) b (t+n))
        (show (n+1)*l < b+1 by omega))
  · rw [tailCount,if_neg (by omega)]
    exact Nat.zero_le _

/-- Paper I, Corollary 1.3(b), the central-binomial lower bound on actual
component sets for each h ≥ 1. No uniqueness assumption is made on l. -/
theorem count_lower (h0 : 0 ∉ K) (iso : Iso K l) (hh : 1 ≤ h) :
    ∃ N, Sized (IsComponent K h ((l+2)*h-1) h) N ∧ (2*h).choose h ≤ N := by
  let r := (l+2)*h-1
  refine ⟨_,count_components h0 hh hh r,?_⟩
  have u := jam_lower iso (h-1) r
  rw [Nat.sub_add_cancel hh] at u
  have e : r+1-h*l = 2*h := by
    unfold r
    rw [Nat.add_mul,Nat.mul_comm l h]
    omega
  rw [e] at u
  exact (u.trans (summand (fun i => jamCoeff K i r) (show h-1 < min h h by omega))).trans
    (Nat.le_add_left _ _)

end Counting
