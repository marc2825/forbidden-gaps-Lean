import ForbiddenGaps.Counting

/-!
# Counting disjoint families by an integer label
-/
namespace Counting
open Finset

variable {α : Type*} {P Q : α → Prop} {n m : ℕ}

/-- Monotonicity for exact finite counts. -/
theorem Sized.mono (h : Sized P n) (k : Sized Q m) (sub : ∀ x, P x → Q x) : n ≤ m := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact card_le_card fun x hx => (hv x).mpr (sub x ((hu x).mp hx))

/-- A family without any objects has count zero. -/
theorem Sized.empty (no : ∀ x, ¬ P x) : Sized P 0 :=
  ⟨∅,fun x => by simp [no x],rfl⟩

/-- A family consisting of just one specified object. -/
theorem Sized.one (a : α) (eq : ∀ x, P x ↔ x = a) : Sized P 1 := by
  classical
  exact ⟨{a},fun x => by simp [eq x],card_singleton _⟩

/-- Addition of disjoint finite counts. -/
theorem Sized.add (h : Sized P n) (k : Sized Q m) (dis : ∀ x, P x → Q x → False) :
    Sized (fun x => P x ∨ Q x) (n+m) := by
  classical
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  refine ⟨u ∪ v,fun x => by rw [mem_union,hu,hv],card_union_of_disjoint ?_⟩
  exact Finset.disjoint_left.mpr fun {x} hx hy => dis x ((hu x).mp hx) ((hv x).mp hy)

/-- Disjoint sum over the first n labels. Only inhabited labels contribute. -/
theorem Sized.range (F : ℕ → α → Prop) (f : ℕ → ℕ)
    (counts : ∀ k < n, Sized (F k) (f k))
    (dis : ∀ i j x, F i x → F j x → i = j) :
    Sized (fun x => ∃ k < n, F k x) (∑ k ∈ Finset.range n, f k) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    exact Sized.empty fun _ => by simp
  | succ n ih =>
    have prev := ih fun k hk => counts k (by omega)
    rw [Finset.sum_range_succ]
    have exclude : ∀ x, (∃ k < n, F k x) → F n x → False := by
      rintro x ⟨k,lt,mem⟩ hn
      exact (Nat.ne_of_lt lt) (dis k n x mem hn)
    apply (prev.add (counts n (by omega)) exclude).congr
    intro x
    constructor
    · rintro (⟨k,lt,hk⟩|h)
      · exact ⟨k,by omega,hk⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨k,lt,hk⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l|rfl
      · exact .inl ⟨k,l,hk⟩
      · exact .inr hk

/-- Count a family by the values of a bounded integer statistic. -/
theorem Sized.fibers (label : α → ℕ) (f : ℕ → ℕ)
    (bound : ∀ x, P x → label x < n)
    (counts : ∀ k < n, Sized (fun x => P x ∧ label x = k) (f k)) :
    Sized P (∑ k ∈ Finset.range n, f k) := by
  apply (Sized.range (fun k x => P x ∧ label x = k) f counts
    (fun _ _ _ p q => p.2.symm.trans q.2)).congr
  exact fun x => ⟨fun ⟨_,_,p,_⟩ => p,fun h => ⟨label x,bound x h,h,rfl⟩⟩

end Counting
