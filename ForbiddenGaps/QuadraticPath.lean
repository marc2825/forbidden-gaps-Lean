import ForbiddenGaps.PackCost
import ForbiddenGaps.CornerRoutes

/-!
# The path assertion of Paper II, Theorem 3.2
-/
namespace Sweep
open Words Words.Letter Symmetry Compartments Packing
variable {K : Set ℕ} {a b u v w : Word} {i j k q t : ℕ}

open Classification Metrics Counting

/-- If a species is absent, every word on an ambient path is admissible
and every step is a slide. -/
theorem binary_path (p : Steps Swap u v i) (absent : L ∉ u ∨ R ∉ u) :
    Route K u v i 0 := by
  have ok (x : Word) (h : L ∉ x ∨ R ∉ x) : Admissible K x :=
    h.elim admissible_of_L_not_mem admissible_of_R_not_mem
  induction p with
  | nil => exact .nil _
  | @cons x y z n e p ih =>
    have a : L ∉ y ∨ R ∉ y := by simpa only [← e.perm.mem_iff] using absent
    have s : Slide x y := by
      rcases swap_iff.mp e with s|⟨l,r,⟨rfl,_⟩|⟨rfl,_⟩⟩
      · exact s
      all_goals simp at absent
    have t := Route.slide (K := K) ⟨ok _ absent,ok _ a,s⟩
    exact (t.join (ih a)).weaken (by omega) le_rfl

/-- Paper II 3.2. Every main word reaches m₀ with the stated separate
budgets of 5bm slides and 9ac flips, including empty and binary content. -/
theorem quadratic_path (h0 : 0 ∉ K) (hw : Main K u) :
    Route K u (normal u) (5*u.count o*(u.count L+u.count R)) (9*u.count L*u.count R) := by
  by_cases mix : Mixed u
  · exact mixed_route h0 hw mix
  have miss : u.count L = 0 ∨ u.count R = 0 := by unfold Mixed at mix; omega
  have absent := miss.imp List.count_eq_zero.mp List.count_eq_zero.mp
  have h : Content (u.count L) (u.count o) (u.count R) u := ⟨rfl,rfl,rfl⟩
  obtain ⟨x,_,e⟩ := routes unrestricted h (fun _ f => f.elim)
  apply (binary_path (x.mono (F := Swap) (fun _ _ a => a.2.2)) absent).weaken _ (Nat.zero_le _)
  unfold B at e
  rcases miss with l | r
  · simp only [l,Nat.zero_mul,Nat.mul_zero,zero_add,add_zero] at e ⊢
    rw [Nat.mul_assoc]
    omega
  · simp only [r,Nat.zero_mul,Nat.mul_zero,add_zero] at e ⊢
    rw [Nat.mul_assoc,Nat.mul_comm (u.count o)]
    omega

/-- The same bound stated with the manuscript's content parameters. -/
theorem cost {A B C : ℕ} (h0 : 0 ∉ K) (hw : Main K u) (h : Content A B C u) :
    Route K u (normal u) (5*B*(A+C)) (9*A*C) := by
  have z := quadratic_path h0 hw
  rwa [h.1,h.2.1,h.2.2] at z

end Sweep
