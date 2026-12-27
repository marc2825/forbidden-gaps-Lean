import ForbiddenGaps.Families

/-!
# Finite families of equal size and reindexing constrained slots
-/
namespace Counting
open Finset
variable {α β : Type*} {P Q : α → Prop} {T : β → Prop} {n m : ℕ}

/-- Every subfamily of an explicitly finite family has an exact count. -/
theorem Sized.subfamily (h : Sized P n) (inc : ∀ x, Q x → P x) : ∃ m, Sized Q m := by
  classical
  obtain ⟨s,hs,_⟩ := h
  refine ⟨_,s.filter Q,fun x => ?_,rfl⟩
  rw [mem_filter,hs]
  exact ⟨And.right,fun q => ⟨inc x q,q⟩⟩

/-- Image of an explicitly finite family under a map injective on it. -/
theorem Sized.image (h : Sized P n) (f : α → β)
    (inj : ∀ x y, P x → P y → f x = f y → x = y) :
    Sized (fun y => ∃ x, P x ∧ f x = y) n :=
  h.via f (fun x p => ⟨x,p,rfl⟩) inj (fun _ h => h)

/-- Multiply by a uniform fiber size without any finiteness assumption on
the ambient types. -/
theorem Sized.uniform (h : Sized P n) (f : β → α)
    (inc : ∀ x, T x → P (f x))
    (fib : ∀ y, P y → Sized (fun x => T x ∧ f x = y) m) : Sized T (n*m) := by
  classical
  obtain ⟨s,hs,rfl⟩ := h
  have aux (t : Finset α) (le : t ⊆ s) :
      Sized (fun x => T x ∧ f x ∈ t) (t.card*m) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [card_empty,zero_mul]
      exact Sized.empty (fun _ => by simp)
    | @insert i t ni ih =>
      have g := fib i ((hs i).mp (le (mem_insert_self _ _)))
      have q := ih (fun _ hx => le (mem_insert_of_mem hx))
      have both := q.add g (by rintro x ⟨_,mem⟩ ⟨_,eq⟩; exact ni (eq ▸ mem))
      rw [card_insert_of_notMem ni,Nat.succ_mul]
      apply both.congr
      intro x
      rw [mem_insert]
      tauto
  exact (aux s (by exact Finset.Subset.refl s)).congr
    (fun x => ⟨And.left,fun tx => ⟨tx,(hs _).mpr (inc x tx)⟩⟩)

/-- Equal finite cardinalities allow a permutation carrying the distinguished
subset onto another. The two complements have equal sizes as well. -/
theorem perm_slots {ι : Type*} [Fintype ι] (s t : Finset ι) (h : s.card = t.card) :
    ∃ e : Equiv.Perm ι, ∀ x, x ∈ s ↔ e x ∈ t := by
  classical
  have hc : (sᶜ).card = (tᶜ).card := by rw [card_compl,card_compl,h]
  let a := Finset.equivOfCardEq h
  let b := Finset.equivOfCardEq hc
  let c (u : Finset ι) : {i // i ∈ uᶜ} ≃ {i // i ∉ u} :=
    Equiv.subtypeEquivRight (fun i => mem_compl)
  let d := ((c s).symm.trans b).trans (c t)
  let e := ((Equiv.sumCompl (fun i => i ∈ s)).symm.trans
    (Equiv.sumCongr a d)).trans (Equiv.sumCompl (fun i => i ∈ t))
  refine ⟨e,fun x => ?_⟩
  by_cases p : x ∈ s
  · have eq : e x = (a ⟨x,p⟩).val := by simp [e,Equiv.sumCompl,p]
    rw [eq]
    exact iff_of_true p (a _).property
  · have eq : e x = (d ⟨x,p⟩).val := by simp [e,Equiv.sumCompl,p]
    rw [eq]
    exact iff_of_false p (d _).property

end Counting
