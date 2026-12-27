import ForbiddenGaps.StockReduction

/-!
# Exterior cuts and path budgets for Paper II, Theorem A.2
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

/-- The allowed gaps needed in the parking argument. -/
structure Rules (K : Set ℕ) (p : ℕ) : Prop where
  zero : 0 ∉ K
  middle : p ∉ K
  high : p+1 ∉ K

/-- Turn separate slide and flip budgets into a single cost bound. -/
theorem cost (d : Route K u v i j) : Budget K u v (i+j) := d.path

/-- A one-edge path has cost one. -/
theorem edge (d : edges K u v) : Budget K u v 1 :=
  ⟨1,le_rfl,.cons d (.nil _)⟩

/-- Appending the same suffix preserves any adjacent transposition. -/
theorem swap_suffix (d : Swap u v) (b : Word) : Swap (u ++ b) (v ++ b) := by
  cases d with
  | mk x t l r h => simpa using Swap.mk x (t ++ b) l r h

/-- A free right cut stays free for the entire path. -/
theorem extend_right (d : Steps (edges K) u v n) (f : Pile.Right K b) :
    Steps (edges K) (u ++ b) (v ++ b) n := by
  have g {w : Word} (h : Admissible K w) : Admissible K (w ++ b) :=
    (admissible_append _ _).mpr ⟨h,f.1,fun _ z => (f.2 z).elim⟩
  induction d with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨g e.1,g e.2.1,swap_suffix e.2.2 b⟩ ih

/-- A free left cut stays free for the entire path. -/
theorem extend_left (d : Steps (edges K) u v n) (f : Pile.Left K a) :
    Steps (edges K) (a ++ u) (a ++ v) n := by
  have g {w : Word} (h : Admissible K w) : Admissible K (a ++ w) :=
    (admissible_append _ _).mpr ⟨f.1,h,fun z => (f.2 z).elim⟩
  induction d with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨g e.1,g e.2.1,Collar.prepend_swap a e.2.2⟩ ih

/-- A prefix without R is admissible. -/
theorem left_good (d : R ∉ u) : Admissible K u := admissible_of_R_not_mem d

/-- A factor beginning in L gives a free right cut immediately before it. -/
theorem after_L (g : Admissible K (L :: b)) : Pile.Right K (L :: b) := ⟨g,by simp⟩

/-- The empty word can be a right exterior. -/
theorem empty_right (K : Set ℕ) : Pile.Right K [] := ⟨admissible_nil,by decide⟩

/-- A block of right particles can be a left exterior. -/
theorem parked (K : Set ℕ) (h : ℕ) : Pile.Left K (copies R h) := by
  refine ⟨admissible_of_L_not_mem (by simp [copies]),?_⟩
  intro f
  have e := List.mem_reverse.mp (first_mem f)
  simp [copies] at e

end Park

namespace Stocks
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b : Word} {i j n : ℕ}

/-- A larger upper bound accepts the same path. -/
theorem Budget.weaken (h : Budget K u v i) (d : i ≤ j) : Budget K u v j := by
  obtain ⟨k,e,r⟩ := h
  exact ⟨k,e.trans d,r⟩

/-- Any word can be left in place for a zero budget. -/
theorem Budget.stay (K : Set ℕ) (u : Word) : Budget K u u 0 := ⟨0,le_rfl,.nil _⟩

/-- Extend a legal path to an admissible right exterior at a free cut. -/
theorem Budget.right (h : Budget K u v n) (f : Pile.Right K b) :
    Budget K (u ++ b) (v ++ b) n := by
  obtain ⟨k,e,r⟩ := h
  exact ⟨k,e,Park.extend_right r f⟩

/-- Extend a legal path to an admissible left exterior at a free cut. -/
theorem Budget.left (h : Budget K u v n) (f : Pile.Left K a) :
    Budget K (a ++ u) (a ++ v) n := by
  obtain ⟨k,e,r⟩ := h
  exact ⟨k,e,Park.extend_left r f⟩

/-- A previously parked R can be left in place throughout the path. -/
theorem Budget.keep (h : Budget K u v n) : Budget K (R :: u) (R :: v) n :=
  h.left (Park.parked K 1)

end Stocks
