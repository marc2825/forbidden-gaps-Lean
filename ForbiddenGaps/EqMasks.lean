import ForbiddenGaps.EqLevels

/-!
# Counting binary masks

An explicit duplicate-free list of band choices is counted by Pascal's
recursion, keeping this result independent of external libraries.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- Binomial coefficients by Pascal's recursion, including entries
above the diagonal. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

/-- Sum of the binomial coefficients from index zero through k inclusive. -/
def partialSum (n : Nat) : Nat → Nat
  | 0 => choose n 0
  | k+1 => partialSum n k + choose n (k+1)

/-- The recursive upper limit is the usual sum over the range 0,...,k. -/
theorem partial_sum_range (n k : Nat) :
    partialSum n k = ((List.range (k+1)).map (choose n)).sum := by
  induction k with
  | zero => simp [partialSum,List.range_succ]
  | succ k ih =>
    rw [partialSum,ih,List.range_succ (n := k+1),List.map_append]
    have aux (l : List Nat) (m : Nat) : (l ++ [m]).sum = l.sum + m := by
      induction l <;> simp [List.sum_cons, *,Nat.add_assoc]
    exact (aux _ _).symm

/-- Splitting according to one bit gives the two smaller partial sums. -/
theorem partial_pascal (n k : Nat) :
    partialSum (n+1) (k+1) = partialSum n (k+1) + partialSum n k := by
  induction k with
  | zero => simp [partialSum,choose]; omega
  | succ k ih =>
    rw [partialSum,ih,choose]
    simp only [partialSum]
    omega

/-- All bit strings of length n with at most k upper-band choices. -/
def choices : Nat → Nat → List (List Bool)
  | 0, _ => [[]]
  | n+1, 0 => [List.replicate (n+1) false]
  | n+1, k+1 => (choices n (k+1)).map (List.cons false) ++
      (choices n k).map (List.cons true)

/-- Zero upper-band entries force the all-false string. -/
theorem noTrue (l : List Bool) (z : l.count true = 0) :
    l = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b with
    | true => simp at z
    | false =>
      rw [List.length_cons,List.replicate_succ]
      exact congrArg (List.cons false) (ih (by simpa using z))

/-- Membership in the list is exactly the length and budget condition. -/
theorem choices_iff (n k : Nat) (l : List Bool) :
    l ∈ choices n k ↔ l.length = n ∧ l.count true ≤ k := by
  induction n generalizing k l with
  | zero => cases l <;> simp [choices]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [choices,List.mem_singleton,Nat.le_zero]
      constructor
      · rintro rfl
        have no (i : Nat) : (List.replicate i false).count true = 0 := by
          induction i <;> simp [List.replicate_succ, *]
        simp [no]
      · rintro ⟨e,z⟩
        simpa only [e] using noTrue l z
    | succ k =>
      cases l with
      | nil => simp [choices]
      | cons b l => cases b <;> simp [choices,ih]

/-- Adding a common bit to distinct strings preserves distinctness. -/
theorem nodup_prepend (b : Bool) {l : List (List Bool)} (h : l.Nodup) :
    (l.map (List.cons b)).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    simp [h.1,ih h.2]

/-- The enumeration contains no duplicate masks. -/
theorem choices_nodup (n k : Nat) : (choices n k).Nodup := by
  induction n generalizing k with
  | zero => simp [choices]
  | succ n ih =>
    cases k with
    | zero => simp [choices]
    | succ k =>
      rw [choices,List.nodup_append]
      refine ⟨nodup_prepend _ (ih _),nodup_prepend _ (ih _),?_⟩
      intro a h b g eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
      simp at eq

/-- Exact count of the masks, including n = 0 and k = 0. -/
theorem choices_length (n k : Nat) : (choices n k).length = partialSum n k := by
  induction n generalizing k with
  | zero =>
    induction k with
    | zero => rfl
    | succ k ih => simpa [partialSum,choose,choices] using ih
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp [choices,ih,partial_pascal]

/-- Once the budget can cover every bit, all 2^n masks occur. -/
theorem full_sum (n k : Nat) (h : n ≤ k) : partialSum n k = 2^n := by
  induction n generalizing k with
  | zero => rw [← choices_length]; rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [partial_pascal,ih (k+1) (by omega),ih k (by omega),Nat.pow_succ]
      omega

end EqualEnds
