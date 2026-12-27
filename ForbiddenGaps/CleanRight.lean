import ForbiddenGaps.CleanBond

/-!
# Right cleaning of a whole word, Paper II
-/
namespace Cleaning
open Words Words.Letter Gaps Packing Sweep Compartments Symmetry Metrics Passage
open TwoRight (pad pad_succ pad_last pad_zero)
variable {K : Set ℕ} {a b p u v w : Word} {i j k : ℕ}

/-- Clean a first bond and the suffix beyond it. Its vacancies are parked
just past the R, where they cannot belong to a new LR gap. -/
theorem keep_bond (h : Right u v) (k : ℕ) :
    Right (L :: pad k (R :: u)) (L :: R :: pad k v) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [admissible_cons,lead,h.packed,Scan.zero]
  · simp [pad,skeleton_replicate_append,h.sk]
  · have eq := h.fixed
    unfold erase at eq ⊢
    simp [pad,eq]
  · intro K g p s
    have d : Route K (p ++ L :: pad k (R :: u)) (p ++ L :: R :: pad k u) k 0 :=
      clear_gap (i := k) (j := 0) (b := u) g s
    have t := h.path g (p ++ L :: R :: List.replicate k o) (by
      simpa [pad] using d.good s)
    simp only [List.append_assoc,List.cons_append] at t
    have q := d.join t
    simpa [pad] using q

/-- Existence of a simultaneous right cleaning for every ambient word.
No admissibility hypothesis is needed on the word itself. -/
theorem clean_R (w : Word) : ∃ v, Right w v := by
  induction n : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    cases w with
    | nil =>
      refine ⟨[],admissible_nil,rfl,rfl,fun _ _ _ => .nil _⟩
    | cons x w =>
      by_cases k : x = L ∧ first w = some R
      · obtain ⟨rfl,f⟩ := k
        obtain ⟨i,t,rfl⟩ := first_split f
        obtain ⟨v,s⟩ := ih t.length (by simp at n; omega) t rfl
        exact ⟨_,keep_bond s i⟩
      · obtain ⟨v,s⟩ := ih w.length (by simp at n; omega) w rfl
        exact ⟨_,keep_head (x := x) s (fun e f => k ⟨e,f⟩)⟩

/-- Reflection converts the projection without R to the one without L. -/
theorem erase_mirror (w : Word) : erase L (sigma w) = sigma (erase R w) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    unfold erase at ih ⊢
    cases x <;> simp [sigma_cons,ih]

/-- With the empty forbidden set, the uniform right cleaning supplies
its ambient distance bound and content equality. -/
theorem Right.ambient (h : Right u v) :
    u.Perm v ∧ distance Swap u v ≤ u.count o := by
  have p : Route ∅ u v (u.count o) 0 := h.path unrestricted [] (fun _ k => k.elim)
  obtain ⟨i,le,s⟩ := p.path
  exact ⟨p.perm,((Passage.shortest p.perm).2 _ (s.mono (fun _ _ e => e.2.2))).trans le⟩

end Cleaning
