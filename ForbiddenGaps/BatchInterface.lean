import ForbiddenGaps.MirrorCost

/-!
# The batch hypothesis from Lemma C.2, Paper II

The hypothesis below is explicit in each conditional theorem in this file.
Batch.right_batch in BatchTheorem supplies the proof of RightBatch.
-/
namespace Cleaning
open Words Words.Letter Compartments Gaps Metrics Symmetry Sweep Passage
variable {J : Set ℕ} {u v : Word}

/-- The right-moving case needed from Lemma C.2. The two outputs must
admit the right cleanings and be joined in the auxiliary graph. A flip
budget of f is exact by Route.tight. This is a proposition, not an axiom. -/
def RightBatch : Prop :=
  ∀ {u v : Word}, u.Perm v → erase R u = erase R v →
    ∃ x y, Right u x ∧ Right v y ∧
      Route star x y (distance Swap u v - binary o u v + 8*u.count o) (binary o u v)

/-- Conditional on the right batch, attach the initial cleaning in one
low band. Only the starting word must be admissible in that band. -/
theorem right_leg (batch : RightBatch) (g : InitialInterval J)
    (ok : Admissible J u) (p : u.Perm v) (eq : erase R u = erase R v) :
    ∃ y, Checkpoint R v y ∧
      Route J u y (distance Swap u v - binary o u v + 9*u.count o) (binary o u v) := by
  obtain ⟨x,y,r,s,t⟩ := batch p eq
  have a : Route J u x (u.count o) 0 := r.path g [] ok
  have b := t.relax (K := J) (star_good g.1 g.2.1)
  exact ⟨y,s.checkpoint,(a.join b).weaken (by omega) (by omega)⟩

/-- The reflected right checkpoint meets all left checkpoint requirements. -/
theorem mirror_checkpoint (h : Checkpoint R (sigma u) v) : Checkpoint L u (sigma v) := by
  have p := reflect_perm h.perm
  have d := (reflect_distance h.perm).trans_le h.cost
  have sk := congrArg sigma h.sk
  have fixed := congrArg sigma h.fixed
  simp only [sigma_sigma,skeleton_sigma,count_sigma_o,← erase_mirror] at p d sk fixed
  exact ⟨p,admissible_sigma.mpr h.packed,sk.trans (skeleton_sigma v).symm,fixed,d⟩

/-- A single input for R also suffices on the L leg. Here v is the
admissible endpoint and the path runs from a cleaned u to v. -/
theorem left_leg (batch : RightBatch) (g : InitialInterval J)
    (ok : Admissible J v) (p : u.Perm v) (eq : erase L u = erase L v) :
    ∃ x, Checkpoint L u x ∧
      Route J x v (distance Swap u v - binary o u v + 9*u.count o) (binary o u v) := by
  obtain ⟨x,h,t⟩ := right_leg batch g (admissible_sigma.mpr ok) (reflect_perm p.symm)
    (by rw [mirror_L,mirror_L,eq])
  have q := t.mirror.symm
  have proj : (erase o u).Perm (erase o v) := p.filter _
  have flip : binary o v u = binary o u v := symmetric proj.symm
  rw [sigma_sigma,reflect_distance p.symm,reflect_flips p.symm,flip,
    symmetric p.symm,count_sigma_o,← p.count_eq] at q
  exact ⟨sigma x,mirror_checkpoint h,q⟩

end Cleaning
