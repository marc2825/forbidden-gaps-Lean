import ForbiddenGaps.CellPacked
import ForbiddenGaps.FewVacancies

/-!
# Charging the local replacements in Lemma 4.5, Paper II
-/
namespace Partitioning
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
variable {X Y : Letter} {d f g : Word}

/-- A bounded number of vacancies gives the same linear allowance
as a bounded particle population. A main path witnesses finiteness. -/
theorem local_cost (rules : Rules K p) (gu : Main K u) (gv : Main K v)
    (low : min (u.count L) (u.count R) ≤ m ∨ u.count o ≤ m)
    (move : Ambient u v (2*m*u.length)) :
    Budget K u v (Convoy.bill p m u.length) := by
  rcases low with small|few
  · exact Convoy.local_path rules gu gv small le_rfl move
  unfold Convoy.bill
  rcases le_total (Convoy.fee p m*u.length) (15*u.length*u.length) with h|h
  · rw [min_eq_left h]
    refine ⟨_,?_,(pair_exact rules.zero gu gv move.1).1.1⟩
    apply (Few.bounded_vacancies rules.zero gu gv move.1 few).trans
    rw [Convoy.fee,Nat.add_mul (2*m)]
    exact Nat.add_le_add move.2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  rw [min_eq_right h]
  have l := word_length (u := u) (a := u.count L) (b := u.count o) (c := u.count R)
    ⟨rfl,rfl,rfl⟩
  exact (window rules.zero gu gv move.1).weaken
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))

/-- The overlap with the outgoing packet increases the bounded
passive population by at most p+9. -/
theorem small_window (mode : Mode X Y) (pay : Transfer Y p l r i j h q (erase X u)) :
    min ((stock Y p l r ++ u).count L) ((stock Y p l r ++ u).count R) ≤ limit p+1 ∨
    (stock Y p l r ++ u).count o ≤ limit p+1 := by
  obtain ⟨hl,hy,_⟩ := balance mode pay
  obtain ⟨el,ey,_,_⟩ := inventory mode pay.after
  have s := pay.small
  have b := pay.after
  unfold Reserve at b
  unfold limit
  rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at ey <;> omega

/-- One legal change starts and ends in L. Its packet supplies
a contact even when the raw piece has no particles. -/
theorem replacement (mode : Mode X Y) (rules : Rules K p) (hp : 2 ≤ p)
    (pay : Transfer Y p l r i j h q (erase X u)) (g : Admissible K u) :
    ∃ w, Block X Y p h q w ∧ Budget K (stock Y p l r ++ u) (w ++ stock Y p i j)
      (Convoy.bill p (limit p+1) (stock Y p l r ++ u).length) := by
  obtain ⟨w,e,f⟩ := target mode hp pay
  have m := carrier rules.zero pay.before Y
  have d := carrier rules.zero pay.after Y
  have a : Main K (stock Y p l r ++ u) :=
    contact_main rules.zero ((admissible_append _ _).mpr
      ⟨m.left.1,g,fun h => (m.left.2 h).elim⟩) (Convoy.suffix_contact m.contact _)
  have b : Main K (w ++ stock Y p i j) :=
    contact_main rules.zero ((admissible_append _ _).mpr
      ⟨low_good (Scan.packed_low rules.zero e.packed),d.right.1,fun _ h => (d.right.2 h).elim⟩)
        (Convoy.prefix_contact d.contact _)
  exact ⟨w,e,local_cost rules a b (small_window mode pay) f⟩

end Partitioning
