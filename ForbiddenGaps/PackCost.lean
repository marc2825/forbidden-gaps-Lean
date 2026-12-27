import ForbiddenGaps.BothSweeps

/-!
# Packing a main word of mixed content
-/
namespace Sweep
open Words Words.Letter Symmetry Compartments Packing
variable {K : Set ℕ} {a b u v w : Word} {i j k q t : ℕ}

open Classification

/-- Starting at a contact, first pack both runs, sweep in each direction,
and sort the remaining descending block. -/
theorem packing (h0 : 0 ∉ K) (good : Admissible K u) (seed : Contact u) :
    Route K u (normal u) (4*((u.count L+u.count R)*u.count o)) (8*(u.count L*u.count R)) := by
  obtain ⟨x,y,k,q,hk,hq,cy,p⟩ := prepare h0 good seed
  obtain ⟨l,r,z⟩ := desc_counts x y k q
  have d := both h0 hk hq cy (p.good good) (l.symm.trans (p.perm.count_eq L).symm)
    (r.symm.trans (p.perm.count_eq R).symm) (z.symm.trans (p.perm.count_eq o).symm)
  have g := (p.join d).good good
  have f := order h0 (u.count L) (u.count R) (a := copies o (u.count o)) (b := []) g
  have eq : block (copies o (u.count o)) (u.count L) (u.count R) [] = normal u := by
    simp [block,normal]
  rw [eq] at f
  exact ((p.join d).join f).weaken (by omega) (by omega)

/-- A mixed main word admits a first contact within Lemma 3.1's budget. -/
theorem seed_route (h0 : 0 ∉ K) (hw : Main K u) (mix : Mixed u) :
    ∃ v, Contact v ∧ Route K u v (2*u.count o) 1 := by
  obtain ⟨v,n,p,le,a|⟨z,e,f,c⟩⟩ := short_contact h0 hw.1 mix ((main_iff h0 hw.1).mp hw)
  · exact ⟨v,a,(from_slides p).weaken le (by decide)⟩
  · exact ⟨z,c,((from_slides p).join (.flip e f)).weaken le le_rfl⟩

/-- Theorem 3.2 for mixed particle content, including zero vacancies. -/
theorem mixed_route (h0 : 0 ∉ K) (hw : Main K u) (mix : Mixed u) :
    Route K u (normal u) (5*u.count o*(u.count L+u.count R)) (9*u.count L*u.count R) := by
  obtain ⟨v,c,p⟩ := seed_route h0 hw mix
  have y := packing h0 (p.good hw.1) c
  rw [← normal_eq p.perm,← p.perm.count_eq,← p.perm.count_eq,← p.perm.count_eq] at y
  have l := Nat.mul_le_mul_right (u.count o) (show 2 ≤ u.count L + u.count R by
    unfold Mixed at mix; omega)
  have r := Nat.mul_pos mix.1 mix.2
  rw [Nat.mul_assoc,Nat.mul_comm (u.count o),Nat.mul_assoc]
  exact (p.join y).weaken (by omega) (by omega)

end Sweep
