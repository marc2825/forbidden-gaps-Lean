import ForbiddenGaps.GraphMass

/-!
# Total population bounds, Paper I, Corollary 4.1
-/
namespace Counting
open Words Words.Letter Gaps
variable {K : Set ℕ} {a b c m V : ℕ}

/-- Skeletons without separating them by their LR count. -/
def Bare (a c : ℕ) (w : Word) := o ∉ w ∧ w.count L = a ∧ w.count R = c

/-- Pascal's identity counts all skeletons by their first letter. -/
theorem bare_size (a c : ℕ) : Sized (Bare a c) ((a+c).choose a) := by
  induction a generalizing c with
  | zero =>
    induction c with
    | zero =>
      rw [Nat.choose_zero_right]
      apply Sized.one []
      rintro (_|⟨z,t⟩)
      · simp [Bare]
      · cases z <;> simp [Bare]
    | succ c ih =>
      rw [Nat.choose_zero_right] at ih ⊢
      apply (prepend_size R ih).congr
      rintro (_|⟨z,t⟩)
      · simp [Prepend,Bare]
      · cases z <;> simp [Prepend,Bare]
  | succ a ih =>
    induction c with
    | zero =>
      have h := ih 0
      simp only [Nat.add_zero,Nat.choose_self] at h ⊢
      apply (prepend_size L h).congr
      rintro (_|⟨z,t⟩)
      · simp [Prepend,Bare]
      · cases z <;> simp [Prepend,Bare]
    | succ c ic =>
      rw [show a.succ+c.succ = (a+c.succ)+1 by omega,Nat.choose_succ_succ,
        show a+c.succ = a.succ+c by omega]
      have left := ih c.succ
      rw [show a+c.succ = a.succ+c by omega] at left
      apply (split_size left ic).congr
      rintro (_|⟨z,t⟩)
      · simp [Prepend,Bare]
      · cases z <;> simp [Prepend,Bare]

/-- Unrestricted words have a free choice of skeleton and weak composition. -/
theorem all_content (a b c : ℕ) :
    Sized (Content a b c) ((a+c).choose a * (b+(a+c)).choose (a+c)) := by
  have gap := parts (a+c) b
  rw [Nat.add_comm (a+c) b,Nat.choose_symm_add] at gap
  have valid (s z) (hs : Bare a c s) (hz : Parts (a+c+1) b z) :
      Valid s z := by
    have len := Shapes.length (j := tally s) ⟨hs.1,hs.2.1,hs.2.2,rfl⟩
    exact ⟨hs.1,by rw [len,hz.1]⟩
  apply ((bare_size a c).prod gap).via (fun p => decode p.1 p.2)
  · rintro ⟨s,z⟩ ⟨hs,hz⟩
    obtain ⟨e,g⟩ := coords_decode (valid s z hs hz)
    unfold Content
    rw [← count_skeleton _ L (by decide),← count_skeleton _ R (by decide),← sum_gaps,
      e,g,hs.2.1,hs.2.2,hz.2]
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨s,z⟩ ⟨t,y⟩ ⟨hs,hz⟩ ⟨ht,hy⟩ eq
    obtain ⟨e,g⟩ := coords_decode (valid s z hs hz)
    obtain ⟨f,r⟩ := coords_decode (valid t y ht hy)
    change decode s z = decode t y at eq
    rw [eq,f] at e
    rw [eq,r] at g
    exact Prod.ext e.symm g.symm
  · intro w h
    have s := h.shape
    exact ⟨(skeleton w,gaps w),⟨⟨s.1,s.2.1,s.2.2.1⟩,h.parts⟩,decode_coords w⟩

/-- At least the unconstrained zero-bond skeleton survives and no more than
the full ambient population can survive. -/
theorem vertex_sandwich (cnt : Sized (Vertex K a b c) V) :
    (b+(a+c)).choose (a+c) ≤ V ∧ V ≤ (a+c).choose a * (b+(a+c)).choose (a+c) := by
  refine ⟨?_,cnt.mono (all_content a b c) (fun _ p => p.1)⟩
  rw [cnt.unique (vertex_size K a b c),W_zero]
  exact Nat.le_add_right _ _

end Counting
