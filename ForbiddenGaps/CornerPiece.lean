import ForbiddenGaps.CornerAmbient

/-!
# Packing a single piece

Cut the unprocessed suffix just before each L, after its first letter.
Each nonempty part contributes at most one L. A fixed LR contact gives
main membership at both ends of the local replacement.
-/
namespace Corners
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
open Packing hiding binary
open Stocks Sweep Classification Park Counting
variable {K : Set ℕ} {u v w a b t x y s : Word} {n p i j k m q d : ℕ}

/-- The two-letter block that travels to the right of the growing pile. -/
def key : Word := [L,R]

/-- The next piece ends just before the next L or at the end of the word. -/
theorem next_piece (ne : u ≠ []) :
    ∃ x y, u = x ++ y ∧ 0 < x.length ∧ x.count L ≤ 1 ∧ first y ≠ some R := by
  have split (v : Word) : ∃ s t, v = s ++ t ∧ L ∉ s ∧ first t ≠ some R := by
    induction v with
    | nil => exact ⟨[],[],rfl,by simp,by decide⟩
    | cons z v ih =>
      by_cases h : z = L
      · subst z; exact ⟨[],L :: v,rfl,by simp,by simp⟩
      obtain ⟨s,t,rfl,e,f⟩ := ih
      exact ⟨z :: s,t,rfl,by simp [Ne.symm h,e],f⟩
  cases u with
  | nil => contradiction
  | cons z v =>
    obtain ⟨s,t,rfl,e,f⟩ := split v
    exact ⟨z :: s,t,rfl,by simp,by simp [List.count_cons,List.count_eq_zero.mpr e]; split <;> decide,f⟩

/-- The contact ends in R and can precede any admissible suffix. -/
theorem key_left (h0 : 0 ∉ K) : Pile.Left K key :=
  ⟨(admissible_of_o_not_mem (by decide)).mpr (fun h => (h0 h).elim),by decide⟩
/-- The contact also gives a free cut immediately to its left. -/
theorem key_right (h0 : 0 ∉ K) (g : Admissible K y) : Pile.Right K (key ++ y) :=
  ⟨(admissible_append _ _).mpr ⟨(key_left h0).1,g,fun d => ((key_left h0).2 d).elim⟩,
    by simp [key]⟩

/-- The replacement LR X to skeleton(X) o^d LR has unrestricted
cost at most I(X) plus two steps per letter. -/
theorem piece_ambient (x : Word) :
    Ambient (key ++ x) (finish x ++ key) (ahead x + 2*x.length) := by
  have h := ((pack_ambient x).before key).join (Park.exchange key (finish x))
  simpa only [finish_length,show key.length = 2 from rfl,Nat.mul_comm x.length 2] using h

/-- The two endpoints are main because they retain a literal contact.
The minority bound uses at most two L particles in this window. -/
theorem piece_move (r : Rules K p) (g : Admissible K x) (few : x.count L ≤ 1) :
    Budget K (key ++ x) (finish x ++ key)
      (ahead x + price p * (key ++ x).length) := by
  have src := contact_main r.zero (key_right r.zero g).1 ⟨[],x,rfl⟩
  have dst : Main K (finish x ++ key) :=
    contact_main r.zero ((admissible_append _ _).mpr
      ⟨(finish_main r.zero x).1,(key_left r.zero).1,fun _ f => (by simp [key] at f)⟩)
      ⟨finish x,[],rfl⟩
  have d := piece_ambient x
  apply (minority_path r src dst d.1).weaken
  have m : min ((key ++ x).count L) ((key ++ x).count R) ≤ 2 := by
    apply min_le_of_left_le
    simp [key]
    omega
  have h := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (key ++ x).length
    (Nat.mul_le_mul_left (6*p+95) m))
  have a := d.2
  have b : 2*x.length ≤ 4*(key ++ x).length := by simp [key]; omega
  rw [show price p = 4+4*((6*p+95)*2) by unfold price; omega,
    Nat.add_mul 4 _ (key ++ x).length,Nat.mul_assoc 4 ((6*p+95)*2)]
  omega

end Corners
