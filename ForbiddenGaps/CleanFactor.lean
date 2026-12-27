import ForbiddenGaps.PackedMiddle
import ForbiddenGaps.ProjectedLength

/-!
# Cleaned intermediate words in the proof of Paper II, Theorem 4.7
-/
namespace Cleaning
open Words Words.Letter Gaps Packing Sweep Compartments Symmetry Metrics Passage
open TwoRight (pad pad_succ pad_last pad_zero)
variable {K : Set ℕ} {a b p u v w : Word} {i j k : ℕ}

variable {q x y : Word}

/-- Replacing the two intermediate words by the right and left checkpoints
increases the total ambient length by at most four times the vacancy count. -/
theorem extra_cost (h : Factor u v p q) (r : Checkpoint R p x) (l : Checkpoint L q y) :
    distance Swap u x + distance Swap x y + distance Swap y v ≤ distance Swap u v + 4*u.count o := by
  obtain ⟨f,g,k,d⟩ := h
  have a := (pass_invariants f).1
  have b := (pass_invariants g).1
  have c := (pass_invariants k).1
  have i := triangle a r.perm
  have j := triangle r.perm.symm (b.trans l.perm)
  have z := triangle b l.perm
  have e := triangle l.perm.symm c
  rw [← Passage.symmetric r.perm] at j
  rw [← Passage.symmetric l.perm] at e
  have t := r.cost
  have s := l.cost
  have m := a.count_eq o
  have n := b.count_eq o
  omega

/-- The cleaned checkpoints retain all three passive projections, the
outer flip-distance sum, and an exact legal middle leg for gap one.
The bound on the total of the three ambient lengths holds for all contents. -/
theorem cleaned_factorization (perm : u.Perm v) :
    ∃ x y, u.Perm x ∧ u.Perm y ∧
      Admissible Scan.positive x ∧ Admissible Scan.positive y ∧
      erase R u = erase R x ∧ skeleton x = skeleton y ∧ erase L y = erase L v ∧
      Passage.binary o u v = Passage.binary o u x + Passage.binary o y v ∧
      distance Swap u x + distance Swap x y + distance Swap y v ≤ distance Swap u v + 4*u.count o ∧
      ∀ K : Set ℕ, 0 ∉ K → 1 ∉ K → Steps (Zero.SlideEdge K) x y (distance Swap x y) := by
  obtain ⟨p,q,h⟩ := factor_routes perm
  obtain ⟨x,s⟩ := clean_R p
  obtain ⟨y,l⟩ := clean_L q
  have r := s.checkpoint
  obtain ⟨a,e⟩ := pass_invariants h.1
  obtain ⟨b,f⟩ := pass_invariants h.2.1
  obtain ⟨_,g⟩ := pass_invariants h.2.2.1
  rw [erase_o,erase_o] at f
  have sk := r.sk.symm.trans (f.trans l.sk)
  have px := a.trans r.perm
  have py := (a.trans b).trans l.perm
  refine ⟨x,y,px,py,r.packed,l.packed,e.trans r.fixed,sk,l.fixed.symm.trans g,
    ?_,extra_cost h r l,fun _ h0 h1 => middle_exact h0 h1 r.packed l.packed (px.symm.trans py) sk⟩
  have u' := h.skeleton_sum
  simp only [Passage.binary,erase_o,r.sk,l.sk] at u' ⊢
  exact u'

end Cleaning
