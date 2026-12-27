import ForbiddenGaps.CellLayout
import ForbiddenGaps.FlowReady

/-!
# Packet invariants for the two sweeps of Lemma 4.5, Paper II
-/
namespace Partitioning
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
variable {X Y : Letter} {d f g : Word}

/-- The supply of moving letters never changes. The normalized count
r = p+8 initially represents p+8 right particles or 2p+2 vacancies. -/
def stock (Y : Letter) (p l r : ℕ) : Word :=
  copies L l ++ copies R (if Y = R then r-1 else p+7) ++
  copies o (if Y = R then 2*p+2 else r+p-6) ++ [R]

/-- The original packet is the initial inventory for either sweep. -/
theorem initial (Y : Letter) (p : ℕ) :
    stock Y p (p+8) (p+8) = Stocks.Q p := by
  unfold stock Stocks.Q
  split
  · rfl
  rw [show p+8+p-6 = 2*p+2 by omega]

/-- Every permitted packet starts in L, ends in R and has a literal
contact. The vacancies separate two R's. -/
structure Carrier (K : Set ℕ) (w : Word) : Prop where
  begins : Begins w
  ends : ∃ z, w = z ++ [R]
  left : Pile.Left K w
  right : Pile.Right K w
  contact : Contact w

/-- The displayed layout supplies all five boundary properties. -/
theorem carrier (h0 : 0 ∉ K) (s : Reserve p l r) (Y : Letter) :
    Carrier K (stock Y p l r) := by
  obtain ⟨le,_,ge,_⟩ := s
  have a : 1 ≤ (if Y = R then r-1 else p+7) := by split <;> omega
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (show 1 ≤ l by omega)
  obtain ⟨j,f⟩ := Nat.exists_eq_add_of_le a
  rw [Nat.add_comm 1 i] at e
  rw [Nat.add_comm 1 j] at f
  let z := if Y = R then 2*p+2 else r+p-6
  unfold stock
  rw [e,f]
  have lft : Pile.Left K (copies L (i+1) ++ copies R (j+1) ++ copies o z ++ [R]) := by
    have c : Pile.Left K [] := ⟨admissible_nil,by decide⟩
    have d := (c.seal h0 (u := copies L (i+1) ++ copies R j)
      (by simp [copies])).pad z
    have k := d.seal h0 (u := []) (by simp)
    rw [show copies R (j+1) = copies R j ++ [R] from List.replicate_succ']
    simpa only [List.nil_append,List.append_nil,List.append_assoc] using k
  refine ⟨⟨copies L i ++ copies R (j+1) ++ copies o z ++ [R],?_⟩,⟨_,rfl⟩,lft,⟨lft.1,?_⟩,?_⟩
  · rw [show copies L (i+1) = L :: copies L i from List.replicate_succ]
    rfl
  · simp [copies,List.replicate_succ]
  refine ⟨copies L i,copies R j ++ copies o z ++ [R],?_⟩
  rw [show copies L (i+1) = copies L i ++ [L] from List.replicate_succ',
    show copies R (j+1) = R :: copies R j from List.replicate_succ]
  simp [z]

/-- Packet inventories, with the same moving population in every state. -/
theorem inventory (mode : Mode X Y) (s : Reserve p l r) :
    (stock Y p l r).count L = l ∧ (stock Y p l r).count Y = (if Y = R then r else r+p-6) ∧
    (stock Y p l r).count X = (if X = o then 2*p+2 else p+8) ∧
    (stock Y p l r).length ≤ 4*p+19 := by
  unfold Reserve at s
  rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [stock,copies,List.count_replicate] <;> omega

/-- Before processing a piece the window contains exactly the
desired output inventories and all the moving letters of that piece. -/
theorem balance (mode : Mode X Y) (pay : Transfer Y p l r i j h q (erase X u)) :
    (stock Y p l r ++ u).count L = h + (stock Y p i j).count L ∧
    (stock Y p l r ++ u).count Y = q + (stock Y p i j).count Y ∧
    (stock Y p i j).count X ≤ (stock Y p l r ++ u).count X := by
  obtain ⟨e,f,g,_⟩ := inventory mode pay.before
  obtain ⟨a,b,c,_⟩ := inventory mode pay.after
  have d := pay.left
  have z := pay.other
  rw [(counts mode u).1] at d
  rw [(counts mode u).2] at z
  have le := pay.before
  have ge := pay.after
  unfold Reserve at le ge
  simp only [List.count_append,e,f,g,a,b,c]
  split <;> omega

end Partitioning
