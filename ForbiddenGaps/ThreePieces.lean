import ForbiddenGaps.SeedAccess

/-!
# Crossing a part while packing its bonds

Paper II, Proposition A.5. The leftward sweep from Lemma A.3 is
strengthened to retain an explicit invariant on the processed suffix.
The two local replacements are the existing bounded-minority paths.
-/
namespace Corners
open Words Words.Letter Compartments Gaps Metrics Passage Symmetry
open Packing hiding binary
open Stocks hiding Q
open Sweep Classification Park Counting
variable {K : Set ℕ} {u v w a b t x y s : Word} {n p i j k m q d : ℕ}

/-- A mixed ascending part passes Q. The emitted left and right runs
meet in a literal LR and contain no other LR bond. -/
theorem cross_mixed (r : Rules K p) (m : Park.Mixed u) (g : Admissible K (u ++ Q)) :
    ∃ v, Pile.Right K v ∧ Admissible Scan.positive v ∧
      Budget K (u ++ Q) (Q ++ v) (sweepRate p*u.length) := by
  obtain ⟨a,t,b,ha,ht,_,hb,rfl⟩ := m
  let left := a ++ L :: (t ++ [R])
  let middle := a ++ L :: (t ++ [R,R,L])
  let right := L :: R :: b
  have start : Admissible K (left ++ (b ++ Q)) := by simpa [left] using g
  have cut : Pile.Left K left := by
    refine ⟨prefix_good start,?_⟩
    rw [show left = (a ++ L :: t) ++ [R] by simp [left],last_append]
    simp [last]
  have first : Budget K (left ++ (b ++ Q)) (middle ++ right) (price p*(b ++ Q).length) := by
    simpa [left,middle,right] using (block_right r hb).left cut
  have d := first.good start
  have second := (block_left r ha ht (prefix_good d)).right (after_L (suffix_good d))
  have path : Budget K ((a ++ L :: (t ++ R :: b)) ++ Q) (Q ++ ((a ++ t) ++ right))
      (price p*(b ++ Q).length + price p*middle.length) := by
    simpa [left,middle,right] using first.join second
  have no : R ∉ a ++ t := by simp [ha,ht]
  have packed : Admissible Scan.positive ((a ++ t) ++ right) :=
    (Flip.admissible_LR _ _).mpr ⟨left_good no,Scan.zero,admissible_of_L_not_mem hb⟩
  refine ⟨_,⟨suffix_good (path.good g),front_free no⟩,packed,path.weaken ?_⟩
  rw [← Nat.mul_add,sweepRate,Nat.mul_comm 7,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by simp [middle,Q]; omega)

/-- The pure left case preserves every symbol in the part. -/
theorem cross_clean (r : Rules K p) (pos : 0 < u.length) (h : R ∉ u ∨ Park.Mixed u)
    (g : Admissible K (u ++ Q)) :
    ∃ v, Pile.Right K v ∧ Admissible Scan.positive v ∧
      Budget K (u ++ Q) (Q ++ v) (sweepRate p*u.length) := by
  rcases h with n | m
  · exact ⟨u,⟨left_good n,fun e => n (first_mem e)⟩,left_good n,pure_cost r (.inr n) pos g⟩
  exact cross_mixed r m g

/-- One complete sweep leaves no positive LR gap anywhere. Previously
processed pieces remain fixed at free right cuts. -/
theorem clean_sweep (r : Rules K p) (g : Admissible K (a ++ Q)) :
    ∃ v, Admissible Scan.positive (Q ++ v) ∧
      Budget K (a ++ Q) (Q ++ v) (sweepRate p*a.length) := by
  induction n : a.length using Nat.strong_induction_on generalizing a with
  | h n ih =>
    subst n
    by_cases pos : 0 < a.length
    · by_cases m : L ∈ a
      · obtain ⟨x,y,rfl,cut,yp,part⟩ := split_last m
        rw [List.append_assoc] at g
        obtain ⟨t,free,packed,d⟩ := cross_clean r yp part (suffix_good g)
        have left : Pile.Left K x := ⟨prefix_good g,cut⟩
        have move : Budget K (x ++ (y ++ Q)) ((x ++ Q) ++ t) (sweepRate p*y.length) := by
          simpa only [List.append_assoc] using d.left left
        obtain ⟨v,f,path⟩ := ih x.length (by simp [yp]) (a := x)
          (prefix_good (move.good g)) rfl
        refine ⟨v ++ t,?_,?_⟩
        · rw [← List.append_assoc]
          exact (admissible_append _ _).mpr ⟨f,packed,fun _ z => (free.2 z).elim⟩
        · rw [List.length_append,Nat.mul_add,Nat.add_comm (sweepRate p*x.length)]
          simpa only [List.append_assoc] using move.join (path.right free)
      refine ⟨a,?_,pure_cost r (.inl m) pos g⟩
      exact (admissible_append _ _).mpr
        ⟨(admissible_of_o_not_mem (by decide)).mpr (fun t => (Scan.zero t).elim),
          admissible_of_L_not_mem m,fun d => ((Qleft r).2 d).elim⟩
    have e : a = [] := List.length_eq_zero_iff.mp (by omega)
    subst a
    refine ⟨[],(admissible_of_o_not_mem (by decide)).mpr (fun t => (Scan.zero t).elim),?_⟩
    simpa using Budget.stay K Q

end Corners
