import ForbiddenGaps.Weave

/-!
# Jam parameters and the two exterior compositions, Paper I 3.1

The parameter in the classification stores h positive isolated gaps and
h-1 positive separators interleaved. A key alone specifies neither the
particle counts nor the allocation of the two exterior totals.
-/
namespace Counting
open Words Words.Letter Gaps Slides Classification Reduction Compartments

variable {K : Set ℕ} {w : Word} {d : JamKey} {a b c f l i : ℕ} {x y : List ℕ}

/-- The number of internal entries in the interleaved tuple. -/
def width (h : ℕ) := 2*(h-1)+1

/-- Validity of a parameter in the sense of the definition of a jam.
The zero padding is part of the representation of JamKey. -/
structure ValidKey (K : Set ℕ) (d : JamKey) : Prop where
  pos : 1 ≤ d.h
  body : ∀ k, k < width d.h → 0 < d.middle k ∧
    (k%2 = 0 → Isolated K (d.middle k))
  pad : ∀ k, width d.h ≤ k → d.middle k = 0

/-- The internal gaps in order, omitting the padding. -/
def center (d : JamKey) := segment d.middle 0 (width d.h)

/-- The exact vacancy budget, including both exterior loads. -/
def weight (d : JamKey) := d.r + (center d).sum + d.s

/-- Gap lists for a given key have the prescribed interior and exterior totals. -/
def Exterior (a c : ℕ) (d : JamKey) (p : List ℕ × List ℕ) :=
  Parts (a-d.h+1) d.r p.1 ∧ Parts (c-d.h+1) d.s p.2

/-- Concatenate the two freely chosen parts with the fixed interior. -/
def joinGaps (d : JamKey) (p : List ℕ × List ℕ) := p.1 ++ center d ++ p.2

/-- The actual admissible words of the given content and jam parameter. -/
def JamWord (K : Set ℕ) (a b c : ℕ) (d : JamKey) (w : Word) :=
  Content a b c w ∧ Admissible K w ∧ Jam K d w

/-- Every parameter obtained from an actual jam satisfies the tuple restrictions. -/
theorem valid_key (fr : Frame K w f l) : ValidKey K (key w f l) := by
  have le := fr.order
  have span := fr.counts.2.2.2
  refine ⟨fr.counts.1,?_,?_⟩
  · intro k hk
    unfold width at hk
    have bound : k ≤ l-f := by omega
    have eq : (key w f l).middle k = gz w (f+k) := by simp [key,bound]
    rw [eq]
    obtain ⟨pos,⟨t,_⟩|⟨_,odd⟩⟩ := fr.middle (f+k) (by omega) (by omega)
    · exact ⟨pos,fun _ => t.2⟩
    · exact ⟨pos,fun _ => by omega⟩
  · intro k hk
    unfold width at hk
    have h : ¬ k ≤ l-f := by omega
    simp [key,h]

/-- Reading the middle of a key recovers the bounded segment of the source gaps. -/
theorem center_eq (fr : Frame K w f l) :
    center (key w f l) = segment (gz w) f (l-f+1) := by
  unfold center width
  rw [← fr.counts.2.2.2]
  apply List.ext_getElem?
  intro k
  by_cases h : k < l-f+1
  · rw [segment_get _ _ h,segment_get _ _ h,zero_add]
    simp [key,show k ≤ l-f by omega]
  · simp [segment, h]

/-- Every jam word splits into exactly the indicated outer lengths and sums. -/
theorem decompose (con : Content a b c w) (fr : Frame K w f l) :
    let d := key w f l
    Fits a c d.h ∧ Chain a c d.h w ∧ weight d = b ∧
      ∃ p, Exterior a c d p ∧ gaps w = joinGaps d p := by
  let d := key w f l
  obtain ⟨pos,lc,rc,span⟩ := fr.counts
  rw [con.1] at lc
  rw [con.2.2,con.size] at rc
  have first := (bond_iff.mpr fr.start.1).1
  have last := (bond_iff.mpr fr.finish.1).2.1
  rw [con.size] at last
  have le := fr.order
  have e1 : f = a-d.h+1 := by unfold d; omega
  have e2 : l = a+d.h-1 := by unfold d; omega
  let x := segment (gz w) 0 f
  let y := segment (gz w) (l+1) (a+c-l)
  have split : gaps w = x ++ center d ++ y := by
    unfold x y d
    rw [center_eq fr,← all_gaps w,con.size]
    rw [show a+c+1 = f+(l-f+1)+(a+c-l) by omega,
      ← segment_append,← segment_append,zero_add,zero_add,
      show f+(l-f+1) = l+1 by omega]
  have front : x.sum = d.r := prefix_sum _ _
  have endpre : pre w (l+1) = x.sum + (center d).sum := by
    rw [← prefix_sum,← List.sum_append]
    unfold x d
    rw [center_eq fr]
    have h := segment_append (gz w) 0 f (l-f+1)
    rw [zero_add,show f+(l-f+1) = l+1 by omega] at h
    rw [h]
  have total := sum_gaps w
  rw [split,List.sum_append,List.sum_append] at total
  have rear : y.sum = d.s := by
    change y.sum = w.count o - pre w (l+1)
    omega
  refine ⟨⟨pos,by omega,by omega⟩,?_,?_,⟨(x,y),⟨⟨?_,front⟩,⟨?_,rear⟩⟩,split⟩⟩
  · change Pattern w (a-d.h+1) (a+d.h-1)
    rw [← e1,← e2]; exact fr.pattern
  · change d.r + (center d).sum + d.s = b
    rw [← front,← rear,total,con.2.1]
  · change x.length = a-d.h+1
    rw [← e1]; exact length_segment _ _ _
  · change y.length = c-d.h+1
    rw [show y.length = a+c-l from length_segment _ _ _]
    unfold d
    omega

end Counting
