import ForbiddenGaps.CellSweep

/-!
# The aligned-factor lemma for both choices of X in Lemma 4.5, Paper II
-/
namespace Partitioning
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
variable {X Y : Letter} {d f g : Word}

/-- The fixed JH prefix is admissible and the contact leaves a
free left exterior for the first window. -/
theorem head_free (h0 : 0 ∉ K) (p : ℕ) : Pile.Left K (J p ++ H) :=
  ⟨prefix_good (Stocks.left h0 p).1,by simp [H,last]⟩

/-- The last packet begins with L and ends with R independently
of the raw contents, the moving counts and the number of cuts. -/
theorem final_carrier (h0 : 0 ∉ K) (Y : Letter) (p : ℕ) :
    Carrier K (residual Y p) :=
  carrier h0 (by unfold Reserve; omega : Reserve p (p+6) 8) Y

/-- Reattach the fixed right end and absorb the one extra unit. -/
theorem reattach (h0 : 0 ∉ K) (d : Budget K
    ((J p ++ H) ++ (stock Y p (p+8) (p+8) ++ u))
    ((J p ++ H) ++ (x ++ residual Y p)) (rate p*(u.length+1))) :
    Budget K (wrap p u) ((J p ++ H) ++ x ++ residual Y p ++ sigma (F p))
      (rate p*(wrap p u).length) := by
  have e : u.length+1 ≤ (wrap p u).length := by
    simp only [wrap,F,List.length_append,H,List.length_cons,List.length_nil]
    omega
  have t := (d.right (Stocks.right h0 p)).weaken (Nat.mul_le_mul_left (rate p) e)
  simpa only [initial,wrap,F,List.append_assoc] using t

/-- Paper II, Lemma 4.5. The packed cells have literal endpoints,
matching passive projections and the required two lower bounds.
The upper alternatives improve to h ≤ 3 or q < 2p. Even different
totals of X are allowed, with each cost using its own length. -/
theorem lemma_4_5 (mode : Mode X Y) (rules : Rules K p) (hp : 2 ≤ p)
    (gu : Admissible K u) (gv : Admissible K v) (e : erase X u = erase X v) :
    ∃ x y, Tandem X Y p x y ∧ Carrier K (residual Y p) ∧
      Budget K (wrap p u) ((J p ++ H) ++ x ++ residual Y p ++ sigma (F p))
        (rate p*(wrap p u).length) ∧
      Budget K (wrap p v) ((J p ++ H) ++ y ++ residual Y p ++ sigma (F p))
        (rate p*(wrap p v).length) := by
  have f : Exterior K p (J p ++ H) := .inl (head_free rules.zero p)
  obtain ⟨x,y,c,d,w⟩ := sweep mode rules hp (plan hp Y (erase X v)) f f gu gv e rfl
  exact ⟨x,y,c,final_carrier rules.zero Y p,reattach rules.zero d,reattach rules.zero w⟩

/-- Explicit quadratic dependence on p in the preparation estimate. -/
theorem polynomial (p : ℕ) :
    rate p = 14238*p^2 + 114158*p + 226102 := by
  unfold rate Convoy.charge Convoy.fee limit
  ring

end Partitioning
