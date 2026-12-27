import ForbiddenGaps.Counting

/-!
# One bounded slot in a weak composition

A lower bound is removed by subtracting it in the distinguished slot.
The explicit zero branch matters when the budget is insufficient.
-/
namespace Counting
open Finset

variable {α : Type*} {P Q : α → Prop} {m n b i t : ℕ}

/-- Subtract the size of a subfamily from a finite count. -/
theorem Sized.diff (h : Sized P n) (g : Sized Q m) (sub : ∀ x, Q x → P x) :
    Sized (fun x => P x ∧ ¬ Q x) (n-m) := by
  classical
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  refine ⟨u \ v,fun x => by rw [mem_sdiff,hu,hv],card_sdiff_of_subset ?_⟩
  exact fun x hx => (hu x).mpr (sub x ((hv x).mp hx))

/-- Gap entry with the same zero padding as gz. -/
def entry (z : List ℕ) (i : ℕ) := (z[i]?).getD 0

/-- Weak compositions with a distinguished entry at least t. -/
def Above (m b i t : ℕ) (z : List ℕ) := Parts (m+1) b z ∧ t ≤ entry z i

/-- Binomial count, extended by zero if t exceeds the budget. -/
def tailCount (m b t : ℕ) := if t ≤ b then (b-t+m).choose m else 0

/-- Add t only at the slot j. -/
def bump {n : ℕ} (j : Fin n) (t : ℕ) (x : Fin n → ℕ) (k : Fin n) :=
  x k + if k = j then t else 0

/-- Shifting one coordinate adds t to the total. -/
theorem bump_total (j : Fin n) (t : ℕ) (x : Fin n → ℕ) :
    ∑ k, bump j t x k = (∑ k, x k) + t := by simp [bump,sum_add_distrib]

/-- All tuples meeting the threshold are obtained by shifting. -/
theorem bump_onto (j : Fin n) (x : Fin n → ℕ) (h : t ≤ x j) :
    ∃ y, bump j t y = x := by
  refine ⟨fun k => if k = j then x k-t else x k,?_⟩
  funext k
  by_cases e : k = j
  · subst k; simp [bump,Nat.sub_add_cancel h]
  · simp [bump,e]

/-- Read a finite tuple through the gap-list representation. -/
theorem entry_tuple {n : ℕ} (x : Fin n → ℕ) (j : Fin n) :
    entry (List.ofFn x) j.val = x j := by simp [entry,j.isLt]

/-- The tuple of residual vacancies has total b-t, or cannot exist if b<t. -/
theorem residual (m b t : ℕ) :
    Sized (fun x : Fin (m+1) → ℕ => (∑ k, x k) + t = b) (tailCount m b t) := by
  unfold tailCount
  split_ifs with h
  · refine ⟨tuples _ (b-t),?_,?_⟩
    · intro x; rw [tuples,Finset.Nat.mem_antidiagonalTuple]; omega
    · rw [tuples,MassCount.card_antidiagonalTuple]
  · exact ⟨∅,fun x => by simp; omega,rfl⟩

/-- Stars and bars for the full simplex with a lower bound at any one slot. -/
theorem above_size (idx : i ≤ m) (b t : ℕ) :
    Sized (Above m b i t) (tailCount m b t) := by
  let j : Fin (m+1) := ⟨i,by omega⟩
  apply (residual m b t).via (fun x => List.ofFn (bump j t x))
  · intro x hx
    refine ⟨⟨List.length_ofFn,by rw [List.sum_ofFn,bump_total]; exact hx⟩,?_⟩
    change t ≤ entry (List.ofFn (bump j t x)) j.val
    rw [entry_tuple]; simp [bump]
  · intro x y _ _ e
    have eq := List.ofFn_injective e
    funext k
    exact Nat.add_right_cancel (congrFun eq k)
  · rintro z ⟨⟨len,sum⟩,bound⟩
    obtain ⟨x,rfl⟩ := as_tuple len
    change t ≤ entry (List.ofFn x) j.val at bound
    rw [entry_tuple] at bound
    obtain ⟨y,rfl⟩ := bump_onto j x bound
    rw [List.sum_ofFn,bump_total] at sum
    exact ⟨y,sum,rfl⟩

/-- The threshold is feasible exactly when it does not exceed the budget. -/
theorem above_nonempty (idx : i ≤ m) :
    (∃ z, Above m b i t z) ↔ t ≤ b := by
  rw [← (above_size idx b t).positive,tailCount]
  split_ifs with h
  · exact iff_of_true (Nat.choose_pos (by omega)) h
  · simp [h]

end Counting
