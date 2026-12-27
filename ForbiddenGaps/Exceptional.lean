import ForbiddenGaps.Fibers
import ForbiddenGaps.WallCount
import ForbiddenGaps.JamCount

/-!
# Exceptional words in a fixed LR layer
-/
namespace Counting
open Words Words.Letter Gaps Slides Classification Finset
variable {K : Set ℕ} {a b c j : ℕ} {u v w : Word}

/-- Actual vertices outside the main component. -/
def Outside (K : Set ℕ) (a b c : ℕ) (w : Word) :=
  Vertex K a b c w ∧ ¬ Main K w

/-- The outside vertices in one LR layer. -/
def Exceptional (K : Set ℕ) (a b c j : ℕ) (w : Word) :=
  Outside K a b c w ∧ tally (skeleton w) = j

/-- The ordered positions of the j LR gaps in the alternating skeleton. -/
def tau (fit : Fits a c j) (i : Fin j) : Fin (a+c+1) :=
  ⟨a-j+1+2*i.val,by obtain ⟨hp,ha,hc⟩ := fit; omega⟩

/-- No two blocks occupy the same gap. -/
theorem tau_inj (fit : Fits a c j) : Function.Injective (tau fit) := by
  intro x y eq
  have e := congrArg (fun k : Fin (a+c+1) => k.val) eq
  apply Fin.ext
  simp only [tau] at e
  omega

/-- Index zero remains available for the released vacancies. -/
theorem tau_ne (fit : Fits a c j) (i : Fin j) : tau fit i ≠ 0 := by
  intro e
  have := congrArg (fun k : Fin (a+c+1) => k.val) e
  simp [tau] at this

/-- Every listed gap is an LR gap of the original word. -/
theorem tau_bond (fit : Fits a c j) (pat : Chain a c j w) (i : Fin j) :
    IsBond w (tau fit i).val := by
  rw [pattern_bonds pat (Nat.succ_pos _)]
  obtain ⟨hp,ha,hc⟩ := fit
  simp only [tau]
  omega

/-- This parameterization exhausts all the LR positions. -/
theorem chain_slots (fit : Fits a c j) (pat : Chain a c j w) :
    slots (a+c) (skeleton w) = univ.image (tau fit) := by
  ext k
  rw [slot_mem,pair_iff,mem_image]
  constructor
  · intro hb
    obtain ⟨lo,hi,even⟩ := (pattern_bonds pat (Nat.succ_pos _)).mp hb
    obtain ⟨_,ha,hc⟩ := fit
    refine ⟨⟨(k.val-(a-j+1))/2,by omega⟩,mem_univ _,Fin.ext ?_⟩
    simp only [tau]
    omega
  · rintro ⟨i,_,rfl⟩
    exact tau_bond fit pat i

/-- The number of alternating blocks is the word's actual LR statistic. -/
theorem chain_tally (fit : Fits a c j) (con : Content a b c w) (pat : Chain a c j w) :
    tally (skeleton w) = j := by
  rw [← slots_card con.size,chain_slots fit pat,card_image_of_injective _ (tau_inj fit),card_fin]

/-- Exclusion from the main class forces membership in a wall or a jam. -/
theorem Outside.cases (h : Outside K a b c w) :
    (∃ B, Wall K B w) ∨ ∃ d, Jam K d w := by
  by_contra no
  exact h.2 ⟨h.1.2,no⟩

/-- All exceptional words in a layer have the same alternating pattern,
including the sorted walls in the first layer. -/
theorem outside_chain (h : Outside K a b c w) :
    Fits a c (tally (skeleton w)) ∧ Chain a c (tally (skeleton w)) w := by
  rcases h.cases with ⟨B,wall⟩|⟨d,f,l,fr,_⟩
  · obtain ⟨fit,pat,_⟩ := read_wall (K := K) (B := B) ⟨h.1.1,h.1.2,wall⟩
    rw [chain_tally fit h.1.1 pat]
    exact ⟨fit,pat⟩
  · obtain ⟨fit,pat,_⟩ := decompose h.1.1 fr
    rw [chain_tally fit h.1.1 pat]
    exact ⟨fit,pat⟩

/-- The skeleton is unique at fixed content and layer. -/
theorem exceptional_skeleton (x : Exceptional K a b c j u) (y : Exceptional K a b c j v) :
    skeleton u = skeleton v := by
  have p := (outside_chain x.1).2
  have q := (outside_chain y.1).2
  rw [x.2] at p
  rw [y.2] at q
  exact same_skeleton (x.1.1.1.perm y.1.1.1) p q

/-- In every layer j ≥ 2, walls are impossible and each LR gap has a
forbidden predecessor. This supplies the hypothesis of the mass injection. -/
theorem exceptional_slot (x : Exceptional K a b c j w) (hj : 2 ≤ j)
    (fit : Fits a c j) (i : Fin j) :
    gz w (tau fit i).val ∉ K ∧ gz w (tau fit i).val - 1 ∈ K := by
  have p := (outside_chain x.1).2
  rw [x.2] at p
  have bond := tau_bond fit p i
  rcases x.1.cases with ⟨B,wall⟩|⟨d,f,l,fr,_⟩
  · obtain ⟨one,pat,_⟩ := read_wall (K := K) (B := B) ⟨x.1.1.1,x.1.1.2,wall⟩
    have e := x.2.symm.trans (chain_tally one x.1.1.1 pat)
    omega
  · obtain ⟨t,pos⟩ := fr.bond bond
    exact ⟨t.2.1,t.2.2.1.resolve_left pos.ne'⟩

/-- One full skeleton fiber bounds the exceptional portion of the layer. -/
theorem exceptional_le {n : ℕ} (h : Sized (Exceptional K a b c j) n) :
    n ≤ W K (a+c) b j := by
  by_cases p : 0 < n
  · obtain ⟨u,x⟩ := h.positive.mp p
    have shape := x.1.1.1.shape
    rw [x.2] at shape
    exact h.mono (fiber_size shape K b) fun _ y => ⟨y.1.1,exceptional_skeleton y x⟩
  · omega

end Counting
