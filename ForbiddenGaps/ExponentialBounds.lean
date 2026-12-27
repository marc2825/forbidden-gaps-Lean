import ForbiddenGaps.LengthMaximum

/-!
# Explicit exponential bounds in Paper I, Corollary 1.3

For any positive isolated allowed gap l, the central-binomial witness has
length (l+4)h-1. Surplus positions are assigned to left particles, so the
lower bound holds at every length. The upper bound counts all words.
-/
namespace ContentGrowth
open Counting Words Words.Letter Finset
variable {K : Set ℕ} {a b c n m h j t l : ℕ}

/-- There are three choices for the first letter. -/
theorem alphabet_size : Sized (fun _ : Letter => True) 3 := by
  refine ⟨{L,o,R}, fun x => ?_, by decide⟩
  cases x <;> simp

/-- The unrestricted length-n word set has size 3^n. -/
theorem words_size (n : ℕ) : Sized (fun w : Word => w.length = n) (3 ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Sized.one [] (fun w => List.length_eq_zero_iff)
  | succ n ih =>
    rw [pow_succ']
    apply (alphabet_size.prod ih).via (fun p => p.1 :: p.2)
    · intro p hp
      exact congrArg Nat.succ hp.2
    · intro x y _ _ e
      exact Prod.ext (List.cons.inj e).1 (List.cons.inj e).2
    · rintro (_|⟨x,w⟩) e
      · simp at e
      · exact ⟨(x,w),⟨trivial, Nat.succ.inj e⟩,rfl⟩

/-- Every component of the length graph is the reachable set of some
word, so the total cannot exceed the size of the unrestricted word set. -/
theorem total_upper (h0 : 0 ∉ K) (n : ℕ) : total K n ≤ 3 ^ n := by
  classical
  obtain ⟨s,hs,cs⟩ := words_size n
  obtain ⟨t,ht,ct⟩ := total_correct h0 n
  let region := fun w : Word => {v : Word | v.length = n ∧ Admissible K v ∧ Reach (Admissible K) w v}
  have sub : t ⊆ s.image region := by
    intro S h
    obtain ⟨u,len,_,eq⟩ := (ht S).mp h
    exact mem_image.mpr ⟨u,(hs u).mpr len,Set.ext fun v => (eq v).symm⟩
  rw [← ct, ← cs]
  exact (card_le_card sub).trans card_image_le

/-- Each step at least doubles the central binomial coefficient. -/
theorem central_lower (h : ℕ) : 2 ^ h ≤ (2*h).choose h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e := ih.trans (Nat.choose_le_choose h (Nat.le_succ (2*h)))
    rw [show 2*(h+1) = 2*h+1+1 by omega, Nat.choose_succ_succ',
      Nat.choose_symm_half, pow_succ, Nat.mul_two]
    exact Nat.add_le_add e e

/-- Adding left particles preserves the witness term indexed by h-1. -/
theorem padded_lower (iso : Iso K l) (hh : 1 ≤ h) (ha : h ≤ a) :
    (2*h).choose h ≤ number K a ((l+2)*h-1) h := by
  let r := (l+2)*h-1
  have u := jam_lower iso (h-1) r
  rw [Nat.sub_add_cancel hh] at u
  have e : r+1-h*l = 2*h := by
    unfold r
    rw [Nat.add_mul, Nat.mul_comm l h]
    omega
  rw [e] at u
  have nz : a*h ≠ 0 := fun z => by have := Nat.mul_eq_zero.mp z; omega
  rw [number, if_neg nz]
  exact (u.trans (summand (fun i => jamCoeff K i r) (show h-1 < min a h by omega))).trans
    (Nat.le_add_left _ _)

/-- Any h that fits at length n yields a central-binomial lower bound. -/
theorem peak_central (iso : Iso K l) (fit : (l+4)*h ≤ n+1) :
    (2*h).choose h ≤ peak K n := by
  by_cases e : h = 0
  · subst h
    simpa using (at_least_one K 0 n 0).trans (le_peak K (n := n) (by omega))
  let r := (l+2)*h-1
  have ha : h ≤ n-r-h := by
    unfold r
    rw [Nat.add_mul] at fit ⊢
    omega
  have len : n-r-h+r+h = n := by omega
  exact (padded_lower iso (by omega) ha).trans (le_peak K len)

/-- Paper I, Corollary 1.3(c), an exponential lower and upper bound at every
length. Both bounds apply to infinite forbidden sets as well. -/
theorem exponential (h0 : 0 ∉ K) (iso : Iso K l) (n : ℕ) :
    2 ^ ((n+1)/(l+4)) ≤ peak K n ∧ peak K n ≤ total K n ∧ total K n ≤ 3 ^ n :=
  ⟨(central_lower _).trans (peak_central iso (Nat.mul_div_le _ _)),
    peak_le_total K n, total_upper h0 n⟩

/-- A positive isolated gap rules out any uniform bound on actual counts. -/
theorem unbounded (h0 : 0 ∉ K) (iso : Iso K l) : ¬ BoundedCounts K := by
  rintro ⟨C,upper⟩
  let n := (l+4)*C
  obtain ⟨a,b,c,_,s⟩ := (peak_correct h0 n).1
  obtain ⟨N,t,u⟩ := upper a b c
  have v := (central_lower C).trans (peak_central iso (n := n) (Nat.le_succ _))
  have e := s.unique t
  have lt := Nat.lt_two_pow_self (n := C)
  omega

end ContentGrowth
