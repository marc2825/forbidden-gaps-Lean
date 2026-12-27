import ForbiddenGaps.CommonEnds
import ForbiddenGaps.PileBlock

/-!
# The fixed end words of Paper II, Lemma 4.4
-/
namespace Stocks
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Gaps Classification

/-- The literal contact H. -/
def H : Word := [L,R]

/-- The first piece J, with three adjacent R's and a final R. -/
def J (p : ℕ) : Word := [L,R,R,R] ++ copies o p ++ [R]

/-- The packet Q₀ for δ=p+8. -/
def Q (p : ℕ) : Word :=
  copies L (p+8) ++ copies R (p+7) ++ copies o (2*p+2) ++ [R]

/-- The fixed left end word F. -/
def F (p : ℕ) := J p ++ H ++ Q p

/-- Insert the middle factor between F and its reflection F'. -/
def wrap (p : ℕ) (u : Word) : Word := F p ++ u ++ sigma (F p)

/-- Reflection of a wrapped word acts on the middle factor alone. -/
theorem reflect (p : ℕ) (u : Word) : sigma (wrap p u) = wrap p (sigma u) := by
  simp [wrap,sigma_append]

/-- Counts for the single left end. -/
theorem inventory (p : ℕ) :
    (F p).count L = p+10 ∧ (F p).count o = 3*p+2 ∧ (F p).count R = p+13 := by
  simp [F,J,H,Q,copies,List.count_replicate]
  omega

/-- Paper II, Lemma 4.4, inventory of the two prescribed ends.
The middle contributes its own counts without any further correction. -/
theorem counts (p : ℕ) (u : Word) :
    (wrap p u).count L = u.count L + (2*p+23) ∧
    (wrap p u).count o = u.count o + (6*p+4) ∧
    (wrap p u).count R = u.count R + (2*p+23) := by
  obtain ⟨l,z,r⟩ := inventory p
  simp only [wrap,List.count_append,count_sigma_L,count_sigma_R,count_sigma_o,l,z,r]
  omega

/-- The supply thresholds guarantee at least two particles of each
species in any middle factor obtained by the prescribed access path. -/
theorem reserve (q : w.Perm (wrap p u)) (l : 2*p+25 ≤ w.count L)
    (r : 2*p+25 ≤ w.count R) : 2 ≤ u.count L ∧ 2 ≤ u.count R := by
  rw [q.count_eq] at l r
  obtain ⟨x,_,y⟩ := counts p u
  omega

/-- For the initial packet, the only possible internal bond is a contact.
The final gap separates like particles. -/
theorem packet (h0 : 0 ∉ K) (p : ℕ) : Pile.Left K (Q p) := by
  let a := copies L (p+8) ++ copies R (p+6)
  have c : Pile.Left K [] := ⟨admissible_nil,by decide⟩
  have z := (c.seal h0 (u := a) (by simp [a,copies])).pad (2*p+2)
  have x := z.seal h0 (u := []) (by simp)
  have e : copies R (p+7) = copies R (p+6) ++ [R] := List.replicate_succ'
  simpa only [Q,a,e,List.nil_append,List.append_nil,List.append_assoc] using x

/-- The left stock is legal and ends in R. -/
theorem left (h0 : 0 ∉ K) (p : ℕ) : Pile.Left K (F p) := by
  have c : Pile.Left K [] := ⟨admissible_nil,by decide⟩
  have x := (c.seal h0 (u := [L,R,R]) (by simp)).pad p
  have j : Pile.Left K (J p) := by simpa [J] using x.seal h0 (u := []) (by simp)
  have k : Pile.Left K (J p ++ H) := by simpa [H] using j.seal h0 (u := [L]) (by simp)
  refine ⟨(admissible_append _ _).mpr ⟨k.1,(packet h0 p).1,fun h => (k.2 h).elim⟩,?_⟩
  have e : last (Q p) = some R := by simp [Q,last]
  simp [F,last_append,e]

/-- Reflection gives a legal right exterior with a free cut. -/
theorem right (h0 : 0 ∉ K) (p : ℕ) : Pile.Right K (sigma (F p)) := by
  refine ⟨admissible_sigma.mpr (left h0 p).1,?_⟩
  rw [first_sigma]
  have e := (left h0 p).2
  cases z : last (F p) with
  | none => simp
  | some x => cases x <;> simp_all

/-- Both cuts are free, so admissibility is exactly that of the factor. -/
theorem legal (h0 : 0 ∉ K) (p : ℕ) : Admissible K (wrap p u) ↔ Admissible K u := by
  have x := left h0 p
  have y := right h0 p
  constructor
  · intro h
    exact ((admissible_append _ _).mp ((admissible_append _ _).mp h).1).2.1
  · intro h
    exact (admissible_append _ _).mpr ⟨(admissible_append _ _).mpr
      ⟨x.1,h,fun e => (x.2 e).elim⟩,y.1,fun _ e => (y.2 e).elim⟩

end Stocks
