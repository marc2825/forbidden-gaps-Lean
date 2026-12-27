import ForbiddenGaps.EqAttain

/-!
# Checking all compartments

The recursive decomposition cuts at rigid positions until each remaining
piece is one compartment or empty. The criterion depends only on the
original loads and bands, and quantifies over no paths.
-/
namespace EqualEnds
open Bin hiding x
variable {A : Nat → Prop} {u v w l r : Row} {a b c d : Bin} {f : Bool} {i j k n p q e : Nat}

/-- Test the interval on every compartment, dropping the rigid bins. -/
inductive Checks (A : Nat → Prop) : Row → Prop where
  | run {w} : Good A w → (∀ c ∈ w, Loose A c) → IntervalTest A w → Checks A w
  | split {l a r} : ok A a → ¬ Loose A a → Checks A l → Checks A r → Checks A (l ++ a :: r)

/-- A successful decomposition implies trapping. -/
theorem Checks.trapped (h : Checks A w) : Trapped A w := by
  induction h with
  | run g f t => exact (interval_test g f).mpr t
  | @split l a r g n _ _ hl hr =>
    have z : a.x = 0 := Nat.eq_zero_of_not_pos fun x => n (.inl (.inl (.inr x)))
    exact lockJoin hl hr g z n

/-- A trapped row passes the tests after splitting at rigid bins. -/
theorem checks_of_trapped (h : Trapped A w) : Checks A w := by
  generalize e : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    subst n
    by_cases t : ∃ c ∈ w, ¬ Loose A c
    · obtain ⟨c,m,y⟩ := t
      obtain ⟨l,r,rfl,_⟩ := List.eq_append_cons_of_mem m
      have a : Trapped A l := Trapped.part (l := []) (r := c :: r) h
      have b : Trapped A r := by
        apply Trapped.part (l := l ++ [c]) (r := [])
        simpa using h
      exact Checks.split (h.1 _ m) y (ih l.length (by simp) a rfl)
        (ih r.length (by simp; omega) b rfl)
    · have f : ∀ c ∈ w, Loose A c := fun c m =>
        Classical.byContradiction fun n => t ⟨c,m,n⟩
      exact .run h.1 f ((interval_test h.1 f).mp h)

/-- The trapping test of Section 6 for whole words, in both directions. -/
theorem word_checks {W : Text} : WordTrap A W ↔ Checks A (code W) :=
  trap_code.trans ⟨checks_of_trapped,Checks.trapped⟩

/-- The first example following Theorem 6.4, for all positive e and
all p,q. The first isolated load is three and the first forbidden load is two. -/
theorem example_two_four (pos : 0 < e) :
    Separated (fun n => n ≠ 2 ∧ n ≠ 4) p q e ↔ 2*e+2 ≤ p ∧ 5*e+3 ≤ q := by
  let B := fun n : Nat => n ≠ 2 ∧ n ≠ 4
  have zero : B 0 := by unfold B; decide
  rw [separated_iff,bin_criterion zero pos]
  constructor
  · rintro (⟨h,i,k,l,t,b⟩ | ⟨_,_,_,s⟩)
    · have il : 3 ≤ i := by unfold Iso B at l; omega
      have kl : 2 ≤ k := by unfold B at t; omega
      have := Nat.mul_le_mul_left (e+1) il
      have := Nat.mul_le_mul_left e kl
      exact ⟨h,by omega⟩
    · have := s 0 ⟨zero,by unfold B; decide⟩
      omega
  · rintro ⟨h,t⟩
    exact .inl ⟨h,3,2,by unfold Iso B; decide,by unfold B; decide,by omega⟩

/-- The second example following Theorem 6.4 uses the strict upper
threshold four. -/
theorem example_one (q : Nat) :
    Separated (fun n => n ≠ 1) 3 q 1 ↔ 1 ≤ q ∧ q ≤ 3 := by
  rw [separated_iff,four_cut (by decide)]
  constructor
  · rintro ⟨h,t⟩
    have := t 2 ⟨by decide,by decide⟩
    omega
  · rintro ⟨h,t⟩
    exact ⟨h,fun i m => by unfold Pair at m; omega⟩

end EqualEnds
