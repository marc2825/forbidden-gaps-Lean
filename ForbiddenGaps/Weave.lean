import ForbiddenGaps.Counting

/-!
# Constructing the exceptional skeleton from its number of blocks

For h ≥ 1 its first and last LR bonds have indices a-h+1 and a+h-1.
The same construction covers sorted walls at h=1. Gap entries are arbitrary
until the band or jam restrictions are imposed.
-/
namespace Counting
open Words Words.Letter Gaps Slides Classification Reduction

variable {K : Set ℕ} {w u v : Word} {a b c h f l i : ℕ} {z : List ℕ}

/-- A feasible number of LR blocks. -/
def Fits (a c h : ℕ) := 1 ≤ h ∧ h ≤ a ∧ h ≤ c

/-- A one-based alternating particle pattern of the given content. -/
def Chain (a _c h : ℕ) (w : Word) := Pattern w (a-h+1) (a+h-1)

/-- The skeleton encoded by the one-based bit rule of Pattern. -/
def weave (m f l : ℕ) : Word := List.ofFn fun j : Fin m =>
  if j.val+1 ≤ f ∨ (j.val+1 ≤ l ∧ (j.val+1-f)%2 = 0) then L else R

/-- Read the unique word of this skeleton with prescribed gaps. -/
def build (a c h : ℕ) (z : List ℕ) := decode (weave (a+c) (a-h+1) (a+h-1)) z

/-- The constructed skeleton contains only particles. -/
theorem weave_clean (m f l : ℕ) : o ∉ weave m f l := by
  intro e
  obtain ⟨j,eq⟩ := List.getElem?_of_mem e
  have hj : j < m := by
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp eq
    simpa [weave] using lt
  simp [weave,hj] at eq
  split_ifs at eq

/-- Both coordinates of the constructed word are exactly as prescribed. -/
theorem build_coords (hz : z.length = a+c+1) (h : ℕ) :
    skeleton (build a c h z) = weave (a+c) (a-h+1) (a+h-1) ∧
    gaps (build a c h z) = z :=
  coords_decode ⟨weave_clean _ _ _,by simp [weave,hz]⟩

/-- The particle bit rule holds at every valid index, with no condition on gaps. -/
theorem build_chain (fit : Fits a c h) (hz : z.length = a+c+1) :
    Chain a c h (build a c h z) := by
  obtain ⟨hp,ha,hc⟩ := fit
  have hs := (build_coords hz h).1
  have len : (skeleton (build a c h z)).length = a+c := by simp [hs,weave]
  refine ⟨by omega,by omega,?_⟩
  intro j pos le
  cases j with
  | zero => omega
  | succ j =>
    rw [Reduction.true_iff,hs]
    simp [weave,show j < a+c by omega]
    omega

/-- The gaps control the vacancy count and the pattern fixes both particle counts. -/
theorem build_content (fit : Fits a c h) (hz : Parts (a+c+1) b z) :
    Content a b c (build a c h z) := by
  have p := build_chain fit hz.1
  have l := pattern_count p
  obtain ⟨s,g⟩ := build_coords hz.1 h
  have len := length_skeleton (build a c h z)
  rw [s,weave,List.length_ofFn] at len
  obtain ⟨hp,ha,hc⟩ := fit
  exact ⟨by omega,by rw [← sum_gaps,g,hz.2],by omega⟩

/-- A word with the desired content and particle pattern is recovered
by building from its own gap list. -/
theorem build_recover (fit : Fits a c h) (con : Content a b c w) (p : Chain a c h w) :
    build a c h (gaps w) = w := by
  have new := build_content fit con.parts
  have s := same_skeleton (new.perm con) (build_chain fit con.parts.1) p
  have g := (build_coords con.parts.1 h).2
  have e := decode_coords (build a c h (gaps w))
  rw [s,g,decode_coords] at e
  exact e.symm

/-- A pattern has a bond precisely at each even offset in the chain.
The two exterior slots are always free. -/
theorem pattern_bonds (p : Pattern w f l) (pos : 0 < f) :
    IsBond w i ↔ f ≤ i ∧ i ≤ l ∧ (i-f)%2 = 0 := by
  have lt := p.2.1
  have ord := p.1
  rw [← bond_iff,Terminal.Bond]
  constructor
  · rintro ⟨hi,le,x,y⟩
    have a := (p.2.2 _ hi le.le).mp x
    have b : ¬ (i+1 ≤ f ∨ (i+1 ≤ l ∧ (i+1-f)%2 = 0)) := by
      intro e
      have e' := (p.2.2 _ (by omega) le).mpr e
      simp [y] at e'
    omega
  · rintro ⟨lo,hi,even⟩
    refine ⟨by omega,by omega,(p.2.2 _ (by omega) (by omega)).mpr (.inr ⟨hi,even⟩),?_⟩
    cases y : bits w (i+1)
    · rfl
    · have := (p.2.2 _ (by omega) (by omega)).mp y
      omega

/-- A pattern has a descent precisely at its odd internal offsets. -/
theorem pattern_descents (p : Pattern w f l) (pos : 0 < f) (par : (l-f)%2 = 0) :
    Down w i ↔ f ≤ i ∧ i ≤ l ∧ (i-f)%2 = 1 := by
  have lt := p.2.1
  rw [← down_iff,Terminal.Descent]
  constructor
  · rintro ⟨hi,le,x,y⟩
    have a := (p.2.2 _ (by omega) le).mp y
    have b : ¬ (i ≤ f ∨ (i ≤ l ∧ (i-f)%2 = 0)) := by
      intro e
      have e' := (p.2.2 _ hi le.le).mpr e
      simp [x] at e'
    omega
  · rintro ⟨lo,hi,odd⟩
    refine ⟨by omega,by omega,?_,(p.2.2 _ (by omega) (by omega)).mpr (by omega)⟩
    cases x : bits w i
    · rfl
    · have := (p.2.2 _ (by omega) (by omega)).mp x
      omega

end Counting
