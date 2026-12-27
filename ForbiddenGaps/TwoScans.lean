import ForbiddenGaps.ScanSuffix
import ForbiddenGaps.PackCost
import ForbiddenGaps.LowDiameter

/-!
# Two scans to a packed-bond word, Paper II Proposition C.1 and Theorem C.3
-/
namespace Scan
open Words Words.Letter Compartments Symmetry Packing Sweep
variable {K J : Set ℕ} {a b u v w : Word} {i j n : ℕ}

open Classification Metrics

/-- Every positive gap is forbidden. Admissibility for this rule means
precisely that each LR bond has gap zero. -/
def positive : Set ℕ := {k | 0 < k}

/-- A zero gap meets the packed-bond rule. -/
theorem zero : 0 ∉ positive := by simp [positive]

/-- Characterize the packed words by their actual bond coordinates. -/
theorem packed_iff : Admissible positive w ↔ ∀ i, Slides.IsBond w i → Slides.gz w i = 0 := by
  constructor
  · intro g i h
    exact Nat.eq_zero_of_not_pos (Slides.gz_not_mem g h)
  · intro h
    apply Counting.legal
    intro i b
    rw [h i b]
    exact zero

/-- A packed-bond word is low whenever zero is allowed. -/
theorem packed_low (h0 : 0 ∉ K) (h : Admissible positive w) : LowWord K w := by
  intro i e
  rw [packed_iff.mp h i e]
  exact Slides.SameBand.refl h0

/-- A reflected contact is a contact with the reflected exterior words
in exchanged order. -/
theorem reflect_contact (a b : Word) :
    sigma (a ++ L :: R :: b) = sigma b ++ L :: R :: sigma a := by
  simp [sigma_append,sigma_cons]

/-- Sweep back from the surviving contact. The input suffix has no L,
so it already satisfies the packed-bond rule after reflection. -/
theorem scan_back (h0 : 0 ∉ K) (h1 : 1 ∉ K) (no : L ∉ b)
    (g : Admissible K (a ++ L :: R :: b)) :
    ∃ w, Admissible positive w ∧
      Route K (a ++ L :: R :: b) w (2*a.count o) (a.count R) := by
  have left : Admissible positive (sigma b) :=
    admissible_sigma.mpr (admissible_of_L_not_mem no)
  have gm := admissible_sigma.mpr g
  rw [reflect_contact] at gm
  obtain ⟨x,y,h,n,p⟩ := from_contact h0 h1 zero left gm
  have ok : Admissible positive (x ++ L :: R :: y) :=
    (Flip.admissible_LR _ _).mpr ⟨h,zero,admissible_of_L_not_mem n⟩
  have r := p.mirror
  rw [← reflect_contact,sigma_sigma,count_sigma_o,count_sigma_L] at r
  exact ⟨_,admissible_sigma.mpr ok,r⟩

/-- Two scans from a contact suffice. All initial bonds are destroyed
or packed, and the bound keeps the two types of moves separate. -/
theorem clean_contact (h0 : 0 ∉ K) (h1 : 1 ∉ K) (g : Admissible K w) (seed : Contact w) :
    ∃ v, Admissible positive v ∧
      Route K w v (4*w.count o) (w.count L+w.count R) := by
  obtain ⟨a,b,rfl⟩ := seed
  have ha := ((Flip.admissible_LR _ _).mp g).1
  obtain ⟨x,y,_,no,p⟩ := from_contact h0 h1 h0 ha g
  obtain ⟨v,h,d⟩ := scan_back h0 h1 no (p.good g)
  have c := p.perm.count_eq o
  have r := p.perm.count_eq R
  refine ⟨v,h,(p.join d).weaken ?_ ?_⟩ <;> simp at c r ⊢ <;> omega

/-- After the first contact and both scans, every bond is packed. -/
theorem packed_access (h0 : 0 ∉ K) (h1 : 1 ∉ K) (m : Main K w) :
    ∃ v, Admissible positive v ∧
      Route K w v (6*w.count o) (w.count L+w.count R+1) := by
  by_cases mix : Mixed w
  · obtain ⟨u,c,p⟩ := seed_route h0 m mix
    obtain ⟨v,h,d⟩ := clean_contact h0 h1 (p.good m.1) c
    rw [← p.perm.count_eq,← p.perm.count_eq,← p.perm.count_eq] at d
    exact ⟨v,h,(p.join d).weaken (by omega) (by omega)⟩
  · have miss : w.count L = 0 ∨ w.count R = 0 := by unfold Mixed at mix; omega
    refine ⟨w,?_,(Route.nil w).weaken (Nat.zero_le _) (Nat.zero_le _)⟩
    exact miss.elim (fun l => admissible_of_L_not_mem (List.count_eq_zero.mp l))
      (fun r => admissible_of_R_not_mem (List.count_eq_zero.mp r))

end Scan
