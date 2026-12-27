import ForbiddenGaps.Corners

/-!
# Moving the first or last vacancy one step on a low word (Paper II)
-/
namespace Metrics
open Words Words.Letter Counting Compartments Symmetry Packing
open TwoRight (pad)
variable {K : Set ℕ} {u v w p t : Word} {a b c n : ℕ} {x : Letter}

/-- All smaller gaps are allowed and the first two are available.
This includes the unrestricted graph. -/
def InitialInterval (K : Set ℕ) :=
  0 ∉ K ∧ 1 ∉ K ∧ ∀ i, i+1 ∉ K → i ∉ K

/-- One vacancy moves one place to the left. -/
def Drift (u v : Word) := ∃ p t x, x ≠ o ∧ u = p ++ x :: o :: t ∧ v = p ++ o :: x :: t

/-- A drift is a swap and removes exactly one inversion. -/
theorem Drift.effect (d : Drift u v) : Swap u v ∧ up u = up v+1 := by
  obtain ⟨p,t,x,ne,rfl,rfl⟩ := d
  obtain ⟨k,e,g⟩ := up_prefix p (List.Perm.swap o x t)
  refine ⟨Swap.mk p t x o ne,?_⟩
  rw [e,g]
  cases x <;> simp [up] at ne ⊢ <;> omega

/-- Reflection reverses the direction of vacancy movement. -/
theorem Drift.reflect (d : Drift u v) : Drift (sigma v) (sigma u) := by
  obtain ⟨p,t,x,ne,rfl,rfl⟩ := d
  refine ⟨sigma t,sigma p,swapLR x,by cases x <;> simp_all,?_,?_⟩ <;>
    simp [sigma_append,sigma_cons]

/-- Immediately before the first vacancy in a nonempty particle prefix
there is a particle, with no earlier vacancy. -/
theorem first_hole (ne : x ≠ o) (mem : o ∈ t) :
    ∃ p y r, o ∉ p ∧ y ≠ o ∧ x::t = p ++ y :: o :: r := by
  induction t generalizing x with
  | nil => simp at mem
  | cons y t ih =>
    by_cases e : y = o
    · subst y; exact ⟨[],x,t,by simp,ne,rfl⟩
    obtain ⟨p,z,r,ok,h,g⟩ := ih e ((List.mem_cons.mp mem).resolve_left (Ne.symm e))
    exact ⟨x::p,z,r,by simp [Ne.symm ne,ok],h,by rw [g,List.cons_append]⟩

/-- The new left bond, if any, has gap one. The right gap only decreases. -/
theorem first_legal (interval : InitialInterval K) (clean : o ∉ p) (ne : x ≠ o)
    (g : Admissible K (p ++ x :: o :: t)) : Admissible K (p ++ o :: x :: t) := by
  obtain ⟨left,right,_⟩ := (admissible_append _ _).mp g
  have tail := ((admissible_cons _ _).mp ((admissible_cons _ _).mp right).2).2
  have right' : Admissible K (x::t) := by
    refine (admissible_cons _ _).mpr ⟨?_,tail⟩
    intro lx r
    have h := ((admissible_cons x _).mp right).1 lx r
    rw [lead] at h
    exact interval.2.2 _ h
  refine (admissible_append _ _).mpr ⟨left,by simpa [admissible_cons] using right',?_⟩
  have ht : trail p = 0 := by
    have t0 := lead_le_count (w := p.reverse)
    rw [List.count_reverse,List.count_eq_zero.mpr clean] at t0
    exact Nat.eq_zero_of_le_zero t0
  have hl : lead (x::t) = 0 := by cases x <;> simp_all [lead]
  intro _ _
  rw [ht,lead,hl]
  exact interval.2.1

/-- Either all vacancies are already at the left boundary or one legal
left drift is available, even when an LR gap is saturated. -/
theorem left_or_drift (interval : InitialInterval K) (h : Admissible K w) :
    (∃ n t, o ∉ t ∧ w = pad n t) ∨ ∃ v, Drift w v ∧ Admissible K v := by
  induction w with
  | nil => exact .inl ⟨0,[],by simp,rfl⟩
  | cons x w ih =>
    by_cases e : x = o
    · subst x
      rcases ih ((admissible_cons _ _).mp h).2 with ⟨n,t,ok,rfl⟩|⟨v,d,g⟩
      · exact .inl ⟨n+1,t,ok,(TwoRight.pad_succ _ _).symm⟩
      · obtain ⟨p,t,x,ne,rfl,rfl⟩ := d
        exact .inr ⟨o::_,⟨o::p,t,x,ne,rfl,rfl⟩,by simpa [admissible_cons] using g⟩
    by_cases mem : o ∈ w
    · obtain ⟨p,y,t,clean,ne,eq⟩ := first_hole e mem
      rw [eq] at h ⊢
      exact .inr ⟨_,⟨p,t,y,ne,rfl,rfl⟩,first_legal interval clean ne h⟩
    exact .inl ⟨0,_,by simp [Ne.symm e,mem],rfl⟩

/-- The rightward assertion follows for the same forbidden set by symmetry. -/
theorem right_or_drift (interval : InitialInterval K) (h : Admissible K w) :
    (∃ n t, o ∉ t ∧ w = t ++ copies o n) ∨ ∃ v, Drift v w ∧ Admissible K v := by
  rcases left_or_drift interval (admissible_sigma.mpr h) with ⟨n,t,ok,e⟩|⟨v,d,g⟩
  · have eq := congrArg sigma e
    rw [sigma_sigma,TwoRight.pad,sigma_append,sigma_replicate_o] at eq
    have clean := (List.count_eq_zero.mp ((count_sigma_o t).trans (List.count_eq_zero.mpr ok)))
    exact .inl ⟨n,sigma t,clean,eq⟩
  · exact .inr ⟨sigma v,by simpa using d.reflect,admissible_sigma.mpr g⟩

end Metrics
