import ForbiddenGaps.EndDistances

/-!
# Legal local replacements in the last sweep of Paper II, Lemma A.3
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

/-- Charge for a local change with minority at most two and ambient
cost at most four times the window length. -/
def price (p : ℕ) := 48*p+764

/-- The linear minority estimate pays for both local replacements. -/
theorem local_move (r : Rules K p) (gu : Main K u) (gv : Main K v)
    (rare : u.count L ≤ 2 ∨ u.count R ≤ 2) (d : Ambient u v (4*u.length)) :
    Budget K u v (price p*u.length) := by
  apply (minority_path r gu gv d.1).weaken
  rw [show price p = 4+4*((6*p+95)*2) by unfold price; omega,Nat.add_mul 4 _ u.length,
    Nat.mul_assoc 4 ((6*p+95)*2)]
  exact Nat.add_le_add d.2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (show min (u.count L) (u.count R) ≤ 2 by omega))))

/-- The block Q is admissible and supplies a free left exterior. -/
theorem Qleft (r : Rules K p) : Pile.Left K Q :=
  ⟨(admissible_of_o_not_mem (by decide)).mpr (fun h => (r.zero h).elim),by decide⟩

/-- Prepending Q preserves admissibility and supplies a contact. -/
theorem q_main (r : Rules K p) (g : Admissible K b) : Main K (Q ++ b) :=
  contact_main r.zero ((admissible_append _ _).mpr
    ⟨(Qleft r).1,g,fun z => ((Qleft r).2 z).elim⟩) ⟨[L],R :: b,rfl⟩

/-- A terminal Q gives main membership whenever the word is legal. -/
theorem main_q (r : Rules K p) (g : Admissible K (a ++ Q)) : Main K (a ++ Q) :=
  contact_main r.zero g ⟨a ++ [L],[R],by simp [Q]⟩

/-- Move two L's to the front of an R-only run, interleaved with
the two R's of Q as RLLR. The run may contain vacancies. -/
theorem block_right (r : Rules K p) (no : L ∉ b) :
    Budget K (b ++ Q) ([R,L,L,R] ++ b) (price p*(b ++ Q).length) := by
  have g : Admissible K b := admissible_of_L_not_mem no
  have s : Admissible K (b ++ Q) := (admissible_append _ _).mpr
    ⟨g,(Qleft r).1,fun z => (no (List.mem_reverse.mp (first_mem z))).elim⟩
  have t : Admissible K ([R,L,L,R] ++ b) := (admissible_append _ _).mpr
    ⟨(admissible_of_o_not_mem (by decide)).mpr (fun h => (r.zero h).elim),
      g,fun z => ((by decide : last [R,L,L,R] ≠ some L) z).elim⟩
  apply local_move r (main_q r s) (TwoLeft.leading_R t) _ (across_right b)
  left
  simp [Q,List.count_eq_zero.mpr no]

/-- Select the indicated L, and use the RRL ending to form Q.
Deleting the selected L leaves the binary remainder in order. -/
theorem block_left (r : Rules K p) (ha : R ∉ a) (ht : R ∉ t)
    (g : Admissible K (a ++ L :: (t ++ [R,R,L]))) :
    Budget K (a ++ L :: (t ++ [R,R,L])) (Q ++ (a ++ t))
      (price p*(a ++ L :: (t ++ [R,R,L])).length) := by
  have s : Main K (a ++ L :: (t ++ [R,R,L])) := by
    rw [show a ++ L :: (t ++ [R,R,L]) = (a ++ L :: (t ++ [R,R])) ++ [L] by simp] at g ⊢
    exact tail_main g
  apply local_move r s (q_main r (left_good (by simp [ha,ht]))) _ (across_left a t)
  right
  simp [List.count_eq_zero.mpr ha,List.count_eq_zero.mpr ht]

/-- An entire binary part can pass Q in a single bounded-minority move. -/
theorem pure_move (r : Rules K p) (no : L ∉ a ∨ R ∉ a)
    (g : Admissible K (a ++ Q)) :
    Budget K (a ++ Q) (Q ++ a) (price p*(a ++ Q).length) := by
  apply local_move r (main_q r g) (q_main r (prefix_good g))
  · rcases no with h|h
    · left; simp [Q,List.count_eq_zero.mpr h]
    · right; simp [Q,List.count_eq_zero.mpr h]
  · exact (exchange a Q).weaken (by simp [Q])

end Park
