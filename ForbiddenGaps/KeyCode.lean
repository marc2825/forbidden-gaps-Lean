import ForbiddenGaps.JamCount
import ForbiddenGaps.Threshold

/-!
# Separating the isolated entries and free parameters of a jam

With h=n+1 bonds, a key consists of an ordered list of n+1 isolated
values and a weak composition in n+2 slots. The free entries are the
n separators minus one, then r and s. All conversions are reversible.
-/
namespace Counting
open Classification Compartments Finset

variable {K : Set ℕ} {d : JamKey} {x y : List ℕ} {n b i t : ℕ}

/-- The positive isolated values of the allowed set, excluding zero. -/
def Iso (K : Set ℕ) (k : ℕ) := 0 < k ∧ Isolated K k

/-- The ordered isolated entries of a jam, at a prescribed total. -/
def IsoList (K : Set ℕ) (h t : ℕ) (x : List ℕ) :=
  Parts h t x ∧ ∀ j < h, Iso K (entry x j)

/-- The interleaved tuple for h=n+1, extended by zeros. -/
def interleave (n : ℕ) (x y : List ℕ) (k : ℕ) :=
  if k < 2*n+1 then
    if k%2 = 0 then entry x (k/2) else entry y (k/2) + 1
  else 0

/-- Encode an ordered list of isolated gaps and the free vector as a key. -/
def encodeKey (n : ℕ) (x y : List ℕ) : JamKey :=
  ⟨n+1,interleave n x y,entry y n,entry y (n+1)⟩

/-- Extract the ordered isolated coordinates at even offsets. -/
def blocks (d : JamKey) (n : ℕ) := segment (fun i => d.middle (2*i)) 0 (n+1)

/-- Free coordinates in the order used in the counting argument. -/
def freeAt (d : JamKey) (n i : ℕ) :=
  if i < n then d.middle (2*i+1) - 1 else if i = n then d.r else d.s

/-- Extract the free vector, including both outer loads. -/
def freeVector (d : JamKey) (n : ℕ) := segment (freeAt d n) 0 (n+2)

/-- A list is determined by its length and its entries within that length. -/
theorem entries_eq (len : x.length = y.length)
    (e : ∀ i < x.length, entry x i = entry y i) : x = y := by
  apply List.ext_getElem?; intro k
  by_cases h : k < x.length
  · have l : k < y.length := by omega
    have eq := e k h
    rw [entry,entry,List.getElem?_eq_getElem h,List.getElem?_eq_getElem l] at eq
    rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem l]
    exact congrArg some eq
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

/-- Lookup in a segment starting at zero. -/
theorem entry_segment (f : ℕ → ℕ) (hi : i < n) : entry (segment f 0 n) i = f i := by
  rw [entry,segment_get _ _ hi,zero_add]; rfl

/-- The even positions reproduce exactly the chosen isolated entries. -/
theorem interleave_even (hi : i < n+1) :
    interleave n x y (2*i) = entry x i := by
  unfold interleave
  rw [if_pos (by omega),if_pos (by omega),show 2*i/2 = i by omega]

/-- The odd positions restore the mandatory one vacancy per separator. -/
theorem interleave_odd (hi : i < n) :
    interleave n x y (2*i+1) = entry y i + 1 := by
  unfold interleave
  rw [if_pos (by omega),if_neg (by omega),show (2*i+1)/2 = i by omega]

/-- The ordered isolated list is a left inverse on its full length domain. -/
theorem encode_blocks (len : x.length = n+1) (y : List ℕ) :
    blocks (encodeKey n x y) n = x := by
  unfold blocks
  apply entries_eq (by rw [length_segment,len])
  intro j hj
  rw [length_segment] at hj
  rw [entry_segment _ hj]
  exact interleave_even hj

/-- All residual parameters, including the exterior ones, can be read back. -/
theorem encode_free (len : y.length = n+2) (x : List ℕ) :
    freeVector (encodeKey n x y) n = y := by
  unfold freeVector
  apply entries_eq (by rw [length_segment,len])
  intro j hj
  rw [length_segment] at hj
  rw [entry_segment _ hj,freeAt]
  by_cases h : j < n
  · simp [h,encodeKey,interleave_odd h]
  · rcases show j = n ∨ j = n+1 by omega with rfl|rfl <;> simp [encodeKey]

/-- Every valid key yields an ordered list of positive isolated values. -/
theorem blocks_iso (ok : ValidKey K d) (h : d.h = n+1) :
    IsoList K (n+1) (blocks d n).sum (blocks d n) := by
  refine ⟨⟨length_segment _ _ _,rfl⟩,?_⟩
  intro k hk
  rw [blocks,entry_segment _ hk]
  have p := ok.body (2*k) (by unfold width; omega)
  exact ⟨p.1,p.2 (by omega)⟩

/-- Any list of suitable isolated entries gives a valid parameter tuple. -/
theorem encode_valid (hx : IsoList K (n+1) t x) (y : List ℕ) :
    ValidKey K (encodeKey n x y) := by
  refine ⟨Nat.succ_pos _,?_,?_⟩
  · intro k hk
    change k < 2*n+1 at hk
    simp only [encodeKey,interleave,if_pos hk]
    by_cases even : k%2 = 0
    · rw [if_pos even]
      have p := hx.2 (k/2) (by omega)
      exact ⟨p.1,fun _ => p.2⟩
    · rw [if_neg even]
      exact ⟨Nat.succ_pos _,fun e => (even e).elim⟩
  · intro k hk
    change 2*n+1 ≤ k at hk
    simp [encodeKey,interleave,Nat.not_lt.mpr hk]

/-- The extraction also has a right inverse on valid keys. -/
theorem recover_key (ok : ValidKey K d) (h : d.h = n+1) :
    encodeKey n (blocks d n) (freeVector d n) = d := by
  refine key_ext h.symm ?_ ?_ ?_
  · intro k
    change interleave _ _ _ _ = _
    by_cases hk : k < 2*n+1
    · rw [interleave,if_pos hk]
      split_ifs with e
      · rw [blocks,entry_segment _ (by omega : k/2 < n+1),show 2*(k/2) = k by omega]
      · rw [freeVector,entry_segment _ (by omega : k/2 < n+2),freeAt,
          if_pos (by omega : k/2 < n),show 2*(k/2)+1 = k by omega]
        exact Nat.sub_add_cancel (ok.body k (by unfold width; omega)).1
    · rw [interleave,if_neg hk,ok.pad k (by unfold width; omega)]
  · simp only [encodeKey,freeVector,entry_segment _ (by omega : n < n+2)]
    simp [freeAt]
  · simp only [encodeKey,freeVector,entry_segment _ (by omega : n+1 < n+2)]
    simp [freeAt]

end Counting
