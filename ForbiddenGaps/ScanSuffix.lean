import ForbiddenGaps.ScanMove

/-!
# Scanning the suffix one letter at a time, Paper II C.1
-/
namespace Scan
open Words Words.Letter Compartments Symmetry Packing Sweep
variable {K J : Set ℕ} {a b u v w : Word} {i j n : ℕ}

/-- On meeting an L, flip RL. The new contact ends at the same marked R. -/
theorem over_L (h0 : 0 ∉ K) (g : Admissible K (a ++ R :: L :: b)) :
    Route K (a ++ R :: L :: b) ((a ++ [L]) ++ R :: b) 0 1 := by
  have p := Route.flip (Flip.edge_RL_LR h0 g) ⟨a,b,.inr ⟨rfl,rfl⟩⟩
  simpa using p

/-- The rightward scan crosses each vacancy at most twice and each L once.
The stricter rule J applies to everything before the final contact. -/
theorem suffix (h0 : 0 ∉ K) (h1 : 1 ∉ K) (z : 0 ∉ J) (m : Mark J a)
    (g : Admissible K (a ++ R :: b)) :
    ∃ x y, Admissible J x ∧ L ∉ y ∧
      Route K (a ++ R :: b) (x ++ L :: R :: y) (2*b.count o) (b.count L) := by
  induction b generalizing a with
  | nil =>
    obtain ⟨x,y,e,h,no⟩ := m.finish
    refine ⟨x,y,h,no,?_⟩
    rw [e]
    exact .nil _
  | cons t b ih =>
    cases t with
    | o =>
      obtain ⟨p,k,s⟩ := advance h0 h1 m g
      obtain ⟨x,y,h,no,d⟩ := ih k (s.good g)
      refine ⟨x,y,h,no,(s.join d).weaken ?_ ?_⟩ <;> simp
      omega
    | R =>
      have p := ih m.transfer (by simpa using g)
      simpa using p
    | L =>
      have r := over_L h0 g
      obtain ⟨x,y,h,no,d⟩ := ih (.here (m.good z)) (r.good g)
      refine ⟨x,y,h,no,(r.join d).weaken ?_ ?_⟩ <;> simp
      omega

/-- A contact initializes the scan. The returned prefix and suffix are
separated by another contact, even if there was no L to cross. -/
theorem from_contact (h0 : 0 ∉ K) (h1 : 1 ∉ K) (z : 0 ∉ J) (left : Admissible J a)
    (g : Admissible K (a ++ L :: R :: b)) :
    ∃ x y, Admissible J x ∧ L ∉ y ∧
      Route K (a ++ L :: R :: b) (x ++ L :: R :: y) (2*b.count o) (b.count L) := by
  simpa using suffix (b := b) h0 h1 z (.here left) (by simpa using g)

end Scan
