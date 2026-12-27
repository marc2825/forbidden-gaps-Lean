import ForbiddenGaps.Sharpness

/-!
# Counts at a distinguished gap (Paper I, Corollary 4.1)

The uniform distribution on the whole simplex is expressed by finite
counts. The layer at t is the difference of the tails at t and t+1.
-/
namespace Counting
open Finset
variable {i m b k t : ℕ} {S : Finset ℕ}

/-- The number of gap lists with a fixed value in one slot, for m ≥ 1. -/
def layer (m b t : ℕ) := (b-t+(m-1)).choose (m-1)

/-- The mass of a set of slot values, before dividing by the total. -/
def amount (m b : ℕ) (S : Finset ℕ) := ∑ t ∈ S, layer m b t

/-- All gap lists meeting a set constraint in coordinate i. -/
def Restricted (m b i : ℕ) (S : Finset ℕ) (z : List ℕ) :=
  Parts (m+1) b z ∧ entry z i ∈ S

/-- A difference of two adjacent tails equals the point mass. -/
theorem tail_diff (hm : 1 ≤ m) (le : t ≤ b) :
    tailCount m b t - tailCount m b (t+1) = layer m b t := by
  cases m with
  | zero => omega
  | succ k =>
    unfold layer tailCount
    rw [Nat.add_sub_cancel,if_pos le]
    by_cases h : t+1 ≤ b
    · rw [if_pos h,show b-t+(k+1) = (b-t+k)+1 by omega,
        show b-(t+1)+(k+1) = b-t+k by omega,Nat.choose_succ_succ,Nat.add_sub_cancel]
    · have e : b-t = 0 := by omega
      simp [h,e]

/-- Fixing the t-th value in a slot gives the lower-dimensional simplex count. -/
theorem point_size (hm : 1 ≤ m) (idx : i ≤ m) (le : t ≤ b) :
    Sized (fun z => Parts (m+1) b z ∧ entry z i = t) (layer m b t) := by
  rw [← tail_diff hm le]
  apply ((above_size idx b t).diff (above_size idx b (t+1))
    (fun _ p => ⟨p.1,Nat.le_of_succ_le p.2⟩)).congr
  intro z
  unfold Above
  constructor
  · rintro ⟨⟨a,h⟩,no⟩
    exact ⟨a,by by_contra e; exact no ⟨a,by omega⟩⟩
  · rintro ⟨a,h⟩
    exact ⟨⟨a,h.ge⟩,fun e => by have := e.2; omega⟩

/-- Distinct values give disjoint layers at the same coordinate. -/
theorem restricted_size (hm : 1 ≤ m) (idx : i ≤ m) (sub : ∀ t ∈ S, t ≤ b) :
    Sized (Restricted m b i S) (amount m b S) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [amount,sum_empty]
    exact Sized.empty (fun _ => by simp [Restricted])
  | @insert t S ne ih =>
    have p := point_size hm idx (sub t (mem_insert_self _ _))
    have g := ih (fun j h => sub _ (mem_insert_of_mem h))
    rw [amount,sum_insert ne]
    apply (p.add g (by rintro z ⟨_,rfl⟩ ⟨_,h⟩; exact ne h)).congr
    intro z
    simp only [Restricted,mem_insert]
    tauto

/-- There are at most b+1−x possible entries of S when x is its minimum. -/
theorem remaining_slots (h : S.Nonempty) (sub : ∀ t ∈ S, t ≤ b) :
    S.card ≤ b+1-S.min' h := by
  let x := S.min' h
  rw [← card_range (b+1-S.min' h)]
  apply card_le_card_of_injOn (fun i => i-x)
  · intro i hi
    have l : x ≤ i := S.min'_le i hi
    have e := sub i hi
    apply mem_range.mpr
    change i-x < b+1-x
    omega
  · intro i hi j hj eq
    have a : x ≤ i := S.min'_le i hi
    have c : x ≤ j := S.min'_le j hj
    change i-x = j-x at eq
    omega

/-- The r largest values have least possible mass. Removing the minimum
of the chosen set proves the bound by Pascal's identity. -/
theorem amount_lower (sub : ∀ t ∈ S, t ≤ b) (k : ℕ) :
    (S.card+k).choose (k+1) ≤ amount (k+1) b S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : S = ∅
    · subst S; simp [amount]
    have h := Finset.nonempty_iff_ne_empty.mpr empty
    let x := S.min' h
    have mem : x ∈ S := S.min'_mem h
    have smaller := ih (S.erase x) (Finset.erase_ssubset mem)
      (fun i hi => sub i (mem_of_mem_erase hi))
    have card := card_erase_add_one mem
    have le : S.card ≤ b+1-x := remaining_slots h sub
    have point : ((S.erase x).card+k).choose k ≤ layer (k+1) b x := by
      rw [layer,Nat.add_sub_cancel]
      apply Nat.choose_le_choose
      omega
    rw [show S.card+k = (S.erase x).card+k+1 by omega,Nat.choose_succ_succ,
      amount,← add_sum_erase S _ mem]
    exact Nat.add_le_add point smaller

/-- The zero layer dominates every term. -/
theorem amount_upper (S : Finset ℕ) (k b : ℕ) :
    amount (k+1) b S ≤ S.card * (b+k).choose k := by
  induction S using Finset.induction_on with
  | empty => simp [amount]
  | @insert t S ne ih =>
    rw [amount,sum_insert ne,card_insert_of_notMem ne,Nat.succ_mul,Nat.add_comm (_ * _)]
    apply Nat.add_le_add _ ih
    rw [layer,Nat.add_sub_cancel]
    exact Nat.choose_le_choose _ (by omega)

end Counting
