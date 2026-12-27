import ForbiddenGaps.Coordinates

/-!
# Reflection of the exceptional classes

The original involution exchanges L and R and reverses the whole word.
A wall keeps its band. A jam reverses the isolated and separator gaps and
exchanges its two exterior loads. Bounds include the two exterior slots.
-/
namespace Classification
open Words Words.Letter Gaps Slides Reduction Symmetry

variable {K : Set ℕ} {w : Word} {i f l : ℕ} {B : Set ℕ} {d : JamKey}

/-- Reflection preserves the number of particles. -/
theorem size_sigma (w : Word) : (skeleton (sigma w)).length = (skeleton w).length := by
  rw [skeleton_sigma]; simp [sigma]

/-- The gap at index i moves to m-i. -/
theorem gap_sigma (hi : i ≤ (skeleton w).length) :
    gz (sigma w) ((skeleton w).length-i) = gz w i := by
  rw [gz,gz,gaps_sigma,List.getElem?_reverse (by rw [length_gaps]; omega),length_gaps]
  rw [show (skeleton w).length+1-1-((skeleton w).length-i) = i by omega]

/-- A particle in position i changes species and moves to position m+1-i. -/
theorem bit_sigma (pos : 1 ≤ i) (le : i ≤ (skeleton w).length) :
    bits (sigma w) ((skeleton w).length+1-i) = !(bits w i) := by
  cases i with
  | zero => omega
  | succ i =>
    have get : (skeleton (sigma w))[(skeleton w).length+1-(i+1)-1]? =
        ((skeleton w)[i]?).map swapLR := by
      rw [skeleton_sigma,sigma,List.getElem?_reverse (by simp; omega),List.length_map,
        show (skeleton w).length-1-((skeleton w).length+1-(i+1)-1) = i by omega,
        List.getElem?_map]
    cases h : bits w (i+1)
    · have e := (false_iff le).mp h
      simp only [bits,get,e,Option.map_some,swapLR_R]
      decide
    · have e := (true_iff _ _).mp h
      simp only [bits,get,e,Option.map_some,swapLR_L]
      decide

/-- An LR bond reflects to an LR bond. -/
theorem bond_sigma (h : IsBond w i) : IsBond (sigma w) ((skeleton w).length-i) := by
  obtain ⟨pos,lt,x,y⟩ := bond_iff.mpr h
  apply bond_iff.mp
  refine ⟨by omega,by rw [size_sigma]; omega,?_,?_⟩
  · rw [show (skeleton w).length-i = (skeleton w).length+1-(i+1) by omega,
        bit_sigma (by omega) lt,y]; rfl
  · rw [show (skeleton w).length-i+1 = (skeleton w).length+1-i by omega,
        bit_sigma pos lt.le,x]; rfl

/-- A descent reflects to a descent. -/
theorem down_sigma (h : Down w i) : Down (sigma w) ((skeleton w).length-i) := by
  obtain ⟨pos,lt,x,y⟩ := down_iff.mpr h
  apply down_iff.mp
  refine ⟨by omega,by rw [size_sigma]; omega,?_,?_⟩
  · rw [show (skeleton w).length-i = (skeleton w).length+1-(i+1) by omega,
        bit_sigma (by omega) lt,y]; rfl
  · rw [show (skeleton w).length-i+1 = (skeleton w).length+1-i by omega,
        bit_sigma pos lt.le,x]; rfl

/-- Reflection preserves the entire singleton condition at a bond. -/
theorem tight_sigma (h : IsTight K w i) : IsTight K (sigma w) ((skeleton w).length-i) := by
  refine ⟨bond_sigma h.1,?_⟩
  rw [gap_sigma (bond_iff.mpr h.1).2.1.le]
  exact h.2

/-- A wall reflects to a wall with the very same band parameter. -/
theorem wall_sigma (h : Wall K B w) : Wall K B (sigma w) := by
  obtain ⟨flat,i,b,nt,z,a⟩ := h
  have le := (bond_iff.mpr b).2.1.le
  refine ⟨?_,_,bond_sigma b,?_,z,by rw [gap_sigma le]; exact a⟩
  · intro j d
    have e := down_sigma d
    rw [sigma_sigma] at e
    exact flat _ e
  · intro t
    have e := tight_sigma t
    rw [size_sigma,sigma_sigma,Nat.sub_sub_self le] at e
    exact nt e

/-- A reflected prefix is the corresponding suffix load of the source. -/
theorem pre_sigma (hi : i ≤ (skeleton w).length+1) :
    pre (sigma w) i + pre w ((skeleton w).length+1-i) = w.count o := by
  induction i with
  | zero => simp [show pre (sigma w) 0 = 0 by simp [pre],pre_length]
  | succ i ih =>
    have eq := ih (by omega)
    have le : i ≤ (skeleton w).length := by omega
    have g := gap_sigma (w := w) (i := (skeleton w).length-i) (by omega)
    rw [Nat.sub_sub_self le] at g
    rw [show (skeleton w).length+1-i = (skeleton w).length-i+1 by omega] at eq
    rw [show (skeleton w).length+1-i.succ = (skeleton w).length-i by omega]
    simp only [pre,Finset.sum_range_succ] at eq ⊢
    rw [g]
    omega

/-- The alternating middle reverses between the reflected endpoints. -/
theorem Frame.reflect (h : Frame K w f l) :
    Frame K (sigma w) ((skeleton w).length-l) ((skeleton w).length-f) := by
  have pos := (bond_iff.mpr h.start.1).1
  have lt := (bond_iff.mpr h.finish.1).2.1
  have le := h.order
  refine ⟨tight_sigma h.finish,tight_sigma h.start,by omega,?_,?_,?_⟩
  · intro j hj lo
    have eq := bit_sigma (w := w) (i := (skeleton w).length+1-j) (by omega) (by omega)
    rw [Nat.sub_sub_self (by omega),h.right _ (by omega) (by omega)] at eq
    exact eq
  · intro j lo hj
    rw [size_sigma] at hj
    have eq := bit_sigma (w := w) (i := (skeleton w).length+1-j) (by omega) (by omega)
    rw [Nat.sub_sub_self (by omega),h.left _ (by omega) (by omega)] at eq
    exact eq
  · intro j lo hi
    have span := h.span
    have bound : j ≤ (skeleton w).length := by omega
    have gap := gap_sigma (w := w) (i := (skeleton w).length-j) (by omega)
    rw [Nat.sub_sub_self bound] at gap
    rw [gap]
    have mid := h.middle ((skeleton w).length-j) (by omega) (by omega)
    refine ⟨mid.1,?_⟩
    rcases mid.2 with ⟨ti,e⟩|⟨di,e⟩
    · have t := tight_sigma ti
      rw [Nat.sub_sub_self bound] at t
      exact .inl ⟨t,by omega⟩
    · have t := down_sigma di
      rw [Nat.sub_sub_self bound] at t
      exact .inr ⟨t,by omega⟩

/-- Reverse both lists of interior data and exchange the two outside loads. -/
def JamKey.reflect (d : JamKey) : JamKey where
  h := d.h
  middle := fun k => if k ≤ 2*(d.h-1) then d.middle (2*(d.h-1)-k) else 0
  r := d.s
  s := d.r

/-- A jam reflects to the jam with the specified reversed parameters. -/
theorem jam_sigma (h : Jam K d w) : Jam K d.reflect (sigma w) := by
  obtain ⟨f,l,a,rfl⟩ := h
  refine ⟨_,_,a.reflect,?_⟩
  have lt := (bond_iff.mpr a.finish.1).2.1
  have le := a.order
  have span := a.counts.2.2.2
  have dif : (skeleton w).length-f-((skeleton w).length-l) = l-f := by omega
  have front := pre_sigma (w := w) (i := (skeleton w).length-l) (by omega)
  have rear := pre_sigma (w := w) (i := (skeleton w).length-f+1) (by omega)
  rw [show (skeleton w).length+1-((skeleton w).length-l) = l+1 by omega] at front
  rw [show (skeleton w).length+1-((skeleton w).length-f+1) = f by omega] at rear
  have eq : (key w f l).reflect.middle =
      (key (sigma w) ((skeleton w).length-l) ((skeleton w).length-f)).middle := by
    funext k
    simp only [JamKey.reflect,← span]
    simp only [key,dif]
    by_cases b : k ≤ l-f
    · rw [if_pos b,if_pos b,if_pos (by omega)]
      have g := gap_sigma (w := w) (i := f+(l-f-k)) (by omega)
      rw [show (skeleton w).length-(f+(l-f-k)) = (skeleton w).length-l+k by omega] at g
      exact g.symm
    · rw [if_neg b,if_neg b]
  simp only [JamKey.reflect,key,dif,count_sigma_o] at eq ⊢
  rw [eq,show w.count o - pre w (l+1) = pre (sigma w) ((skeleton w).length-l) by omega,
    show w.count o - pre (sigma w) ((skeleton w).length-f+1) = pre w f by omega]

end Classification
