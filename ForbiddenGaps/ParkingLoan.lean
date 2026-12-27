import ForbiddenGaps.ParkingSuffix

/-!
# Borrowing a parked right particle, Paper II, Theorem A.2
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

/-- A common parked prefix and two binary remainders give a legal
path at the full ambient distance of the endpoints. -/
theorem binary_join (h0 : 0 ∉ K) (a : Word) (free : Pile.Left K a)
    (perm : (a ++ u).Perm (a ++ v)) (none : R ∉ u) :
    Budget K (a ++ u) (a ++ v) (distance Swap (a ++ u) (a ++ v)) := by
  have e : u.Perm v := by
    apply List.perm_iff_count.mpr
    intro x
    have d := perm.count_eq x
    simp only [List.count_append] at d
    omega
  have g : Counting.Content (u.count L) (u.count o) 0 u :=
    ⟨rfl,rfl,List.count_eq_zero.mpr none⟩
  rw [Stocks.prepend a e]
  exact ⟨_,le_rfl,extend_left (binary_lift h0 g (by simp) (shortest e).1) free⟩

/-- In the unrestricted graph an R can cross a binary prefix in
exactly one swap per letter, giving the required upper bound. -/
theorem transpose (no : R ∉ a) : Steps Swap (R :: a) (a ++ [R]) a.length := by
  induction a with
  | nil => exact .nil _
  | cons x a ih =>
    have d : R ≠ x ∧ R ∉ a := by simpa using no
    have lift {u v : Word} {i : ℕ} (h : Steps Swap u v i) :
        Steps Swap (x :: u) (x :: v) i := by
      induction h with
      | nil => exact .nil _
      | cons g _ r => exact .cons (Collar.prepend_swap [x] g) r
    exact .cons (.mk [] a R x d.1) (lift (ih d.2))

/-- Move a previously parked R to the far side of a binary word
ending in L. The reverse parking construction has just one R, so
there is no dependence on a general minority estimate. -/
theorem loan (r : Rules K p) (no : R ∉ a) (sz : (a ++ [L,R]).length ≤ N) :
    Budget K (R :: (a ++ [L])) (a ++ [L,R]) ((4*p+25)*N) := by
  have h : (a ++ L :: (copies R 1 ++ [])).length ≤ N := sz
  obtain ⟨v,d⟩ := move_run r no (empty_right K) h
  change Budget K (a ++ [L,R]) (R :: v) ((4*1+2*p+8)*N) at d
  have g : R ∉ a ++ [L] := by simp [no]
  have s := transpose g
  rw [List.append_assoc] at s
  have e : (R :: (a ++ [L])).Perm (a ++ [L,R]) := by
    simpa using (List.perm_append_comm (l₁ := [R]) (l₂ := a ++ [L]))
  have y := binary_join (v := v) r.zero [R] (parked _ 1) (e.trans d.perm) g
  have le := (shortest e).2 _ s
  have t := triangle e d.perm
  have z := d.lower
  have m : (a ++ [L]).length ≤ N := by simp at sz ⊢; omega
  apply (y.join d.symm).weaken
  change distance Swap (R :: (a ++ [L])) (R :: v) + _ ≤ _
  rw [show 4*p+25 = 1+((4*1+2*p+8)+(4*1+2*p+8)) by omega,Nat.add_mul 1,
    Nat.one_mul,Nat.add_mul (4*1+2*p+8)]
  omega

/-- A binary prefix with at least two L's splits at its last two. -/
theorem helpers (ha : R ∉ a) (size : 2 ≤ a.count L) :
    ∃ u i j, R ∉ u ∧ a = u ++ [L] ++ copies o i ++ [L] ++ copies o j := by
  rcases binary_end ha with ⟨k,rfl⟩ | ⟨x,j,d,rfl⟩
  · simp [copies,List.count_replicate] at size
  rcases binary_end d with ⟨k,rfl⟩ | ⟨u,i,no,rfl⟩
  · simp [copies,List.count_replicate] at size
  exact ⟨u,i,j,no,rfl⟩

end Park
