import ForbiddenGaps.PairOne

/-!
# Moving vacancies past a contact

An LR gap of length zero can be isolated. A slide across it may fail.
A temporary flip moves the contact past the next R and shortens the
remaining run. The original particle order is restored at the end.
-/
namespace TwoRules
open Gap
variable {F : Rules} {a b c d : Gap} {l r u v w s t : Row} {p q x y : Bool}
variable {i j k m n : Nat} {f : Bool} {P Q : Option Bool}

variable {A : Nat → Prop}


/-- A free gap following a descent absorbs its entire load. -/
theorem immediate (f : free (one A) a) (h : Good (one A) r) (n : Nat) :
    Route (one A) (D n :: a :: r) (D 0 :: a.put (a.z+n) :: r) :=
  ((emptyLeft (startsR A false n) f good_nil (by simp)).post h).full

/-- If a descent is followed by LR contact and the next gap does not
end at R, a single temporary reversal permits evacuation. -/
theorem bypass_end (z : A 0) (k : Q ≠ some true) (h : Good (one A) r) (n j : Nat) :
    Route (one A) (D n :: B 0 :: g true Q j :: r)
      (D 0 :: B 0 :: g true Q (j+n) :: r) := by
  have f (j : Nat) : free (one A) (g false Q j) := nonbond (by simp [Bond,k]) _
  have a (n : Nat) := (startsR A true n).good
  have s := emptyLeft (startsR A true n) (f j)
    (l := [D 0]) (by simp [(startsR A false 0).good])
    (by simp [(startsR A false 0).flexible])
  exact .join (sortRL z (a n) (f j).good h).back
    (.join (s.post h).full (sortRL z (a 0) (f (j+n)).good h))

/-- Discharge a descent across a zero LR slot. All endpoints of every
gap are restored, even when 1 is forbidden and the R run is long. -/
theorem bypass (z : A 0) (n : Nat) (k : Linked true r) (h : Good (one A) r) :
    ∃ s, Route (one A) (D n :: B 0 :: r) (D 0 :: B 0 :: s) ∧ shape r = shape s := by
  suffices ∀ m (r : Row), r.length ≤ m → Linked true r → Good (one A) r →
      ∃ s, Route (one A) (D n :: B 0 :: r) (D 0 :: B 0 :: s) ∧ shape r = shape s from
    this _ r (Nat.le_refl _) k h
  intro m
  induction m with
  | zero => intro r t a; simp at t; simp [t] at a
  | succ m ih =>
    intro r len link legal
    obtain ⟨Q,j,t,rfl⟩ := link.uncons
    have gt := (good_cons.mp legal).2
    by_cases b : Q = some true
    · subst Q
      have kt := (linked_more.mp link).2
      obtain ⟨P,i,u,rfl⟩ := kt.uncons
      have gu := (good_cons.mp gt).2
      have el := (emptyLeft (startsR A true j) (startsR A P i) good_nil (by simp)).post gu
      let v := g true P (i+j) :: u
      have e : Slides (one A) (mid true true j :: g true P i :: u) (mid true true 0 :: v) := el
      have lv := (linked_more.mp (e.linked (P := true) (by simp [kt]))).2
      have gv := (good_cons.mp e.ends.2).2
      obtain ⟨s,p,sh⟩ := ih v (by simp [v]; simp at len; omega) lv gv
      have d (n : Nat) := (startsR A false n).good
      have a (n : Nat) := (startsR A true n).good
      have b0 : ok (one A) (B 0) := z
      have first := ((e.full.keep b0).keep (d n)).join (sortRL z (a n) b0 gv).back
      have p₁ := (emptyLeft (startsR A true n) (startsR A false 0) good_nil (by simp)).post
        (good_cons.mpr ⟨b0,gv⟩)
      have p₂ : Slides (one A) (mid true true n :: D 0 :: B 0 :: v)
          (mid true true 0 :: D n :: B 0 :: v) := by
        simpa [put] using p₁
      have gs := (good_cons.mp (good_cons.mp p.ends.2).2).2
      refine ⟨mid true true 0 :: s,
        ((first.join p₂.full).join (p.keep (a 0))).join (sortRL z (a 0) b0 gs),?_⟩
      change _ :: shape (g true P i :: u) = _ :: shape s
      rw [← sh]
      rfl
    · exact ⟨_,bypass_end z b gt n j,rfl⟩

end TwoRules
