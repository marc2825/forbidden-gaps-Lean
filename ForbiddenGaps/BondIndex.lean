import ForbiddenGaps.Shapes
import ForbiddenGaps.LengthCount

/-!
# Matching the LR count to the actual constrained slots
-/
namespace Counting
open scoped Classical
open Words Words.Letter Gaps Slides Finset
variable {w s : Word} {a b c j m i : ℕ}

/-- LR test at one-based gap i in a skeleton. -/
def pairAt (s : Word) : ℕ → Prop
  | 0 => False
  | i+1 => s[i]? = some L ∧ s[i+1]? = some R

/-- The constrained slots of a skeleton as a subset of all m+1 gap indices. -/
noncomputable def slots (m : ℕ) (s : Word) : Finset (Fin (m+1)) := by
  classical
  exact univ.filter (fun k => pairAt s k.val)

/-- The LR test and the paper's bond predicate agree on actual words. -/
theorem pair_iff : pairAt (skeleton w) i ↔ IsBond w i := by
  cases i <;> simp [IsBond,pairAt]

/-- Membership in the slot set is exactly the LR test. -/
theorem slot_mem (s : Word) (k : Fin (m+1)) : k ∈ slots m s ↔ pairAt s k.val := by
  classical
  simp [slots]

/-- Sum the local LR indicators, including the last (always free) gap. -/
theorem tally_sum (s : Word) :
    (∑ k ∈ range s.length, if pairAt s (k+1) then 1 else 0) = tally s := by
  classical
  induction s with
  | nil => simp [tally]
  | cons x s ih =>
    rw [List.length_cons,sum_range_succ',tally]
    apply congrArg₂ Nat.add
    · rw [← ih]
      apply sum_congr rfl
      intro k _
      simp [pairAt]
    · simp [pairAt]

/-- The card of the constrained set is precisely the skeleton statistic. -/
theorem slots_card (len : s.length = m) : (slots m s).card = tally s := by
  classical
  subst m
  rw [slots,card_filter]
  rw [Fin.sum_univ_eq_sum_range (fun k => if pairAt s k then 1 else 0),sum_range_succ',
    tally_sum]
  simp [pairAt]

/-- Shape constraints imply the required total skeleton length. -/
theorem Shapes.length (h : Shapes a c j s) : s.length = a+c := by
  have e := three_counts s
  rw [h.2.1,List.count_eq_zero.mpr h.1,h.2.2.1] at e
  omega

/-- The skeleton of a word with fixed counts belongs to the indicated family. -/
theorem Content.shape (con : Content a b c w) :
    Shapes a c (tally (skeleton w)) (skeleton w) :=
  ⟨o_not_mem_skeleton _,(count_skeleton w L (by decide)).trans con.1,
    (count_skeleton w R (by decide)).trans con.2.2,rfl⟩

/-- The reference constrained set consists of the first j coordinates. -/
def standardSlots (m j : ℕ) :=
  (univ : Finset (Fin (m+1))).filter (fun k => k.val < j)

/-- Embed the first j indices in a vector of length m+1. -/
def leading (le : j ≤ m) (k : Fin j) : Fin (m+1) := ⟨k.val,by omega⟩

/-- The reference set has exactly j elements whenever used. -/
theorem standard_card (le : j ≤ m) : (standardSlots m j).card = j := by
  have e : standardSlots m j = univ.image (leading le) := by
    ext k
    simp only [standardSlots,mem_filter,mem_univ,true_and,mem_image]
    exact ⟨fun h => ⟨⟨k.val,h⟩,rfl⟩,fun ⟨i,h⟩ => h ▸ (show (leading le i).val < j from i.isLt)⟩
  have inj : Function.Injective (leading le) := fun _ _ eq => Fin.ext (congrArg (fun k : Fin (m+1) => k.val) eq)
  rw [e,card_image_of_injective _ inj,card_fin]

end Counting
