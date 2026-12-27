import ForbiddenGaps.CellGuard

/-!
# Summing the costs of disjoint pieces in Lemma 4.5, Paper II
-/
namespace Partitioning
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
variable {X Y : Letter} {d f g : Word}

/-- Coefficient for both types of preparation, including the guard. -/
def rate (p : ℕ) := 2*Convoy.charge p (limit p+1) + 2*(1+(limit p+1))

/-- A nonempty raw piece pays its own charge. The last piece may
add a single unit to handle the empty final donation. -/
theorem account (pos : 0 < n) (le : i ≤ n+(limit p+1)) :
    2*Convoy.bill p (limit p+1) i + 2*i ≤ rate p*n := by
  have m := Convoy.one_fee p pos le
  have f := Nat.mul_le_mul_left (limit p+1) pos
  rw [Nat.mul_one] at f
  rw [rate,Nat.add_mul, Nat.mul_assoc 2 (Convoy.charge _ _),
    Nat.mul_assoc 2 (1+_), Nat.add_mul 1,Nat.one_mul]
  omega

/-- The initial letter of a nonempty first factor is unchanged. -/
theorem Begins.append (h : Begins u) (w : Word) : Begins (u ++ w) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨_,rfl⟩

/-- A suffix at a designated cut is a free right exterior. -/
theorem Start.free (c : Start t) (g : Admissible K t) : Pile.Right K t := by
  rcases c with rfl|⟨z,rfl⟩
  · exact empty_right K
  exact after_L g

/-- Process one window behind an arbitrary suitable prefix, leaving
the unprocessed raw suffix unchanged. -/
theorem perform (mode : Mode X Y) (rules : Rules K p) (hp : 2 ≤ p)
    (pay : Transfer Y p l r i j h q (erase X u)) (x : Exterior K p a)
    (g : Admissible K u) (z : Pile.Right K t) (pos : 0 < n) (le : u.length ≤ n) :
    ∃ w, Block X Y p h q w ∧ Exterior K p (a ++ w) ∧
      Budget K (a ++ (stock Y p l r ++ (u ++ t)))
        ((a ++ w) ++ (stock Y p i j ++ t)) (rate p*n) := by
  obtain ⟨w,c,d⟩ := replacement mode rules hp pay g
  have f := (carrier rules.zero pay.before Y).begins
  have m := (lift rules x (f.append _) (c.begins.append _) d).right z
  have bound : (stock Y p l r ++ u).length ≤ n+(limit p+1) := by
    have := (inventory mode pay.before).2.2.2
    rw [List.length_append]
    unfold limit
    omega
  exact ⟨w,c,extend mode rules.zero x.good c,by
    simpa only [List.append_assoc] using m.weaken (account pos bound)⟩

/-- The last stage has no suffix. Its extra unit is spent only once. -/
theorem terminal (mode : Mode X Y) (rules : Rules K p) (hp : 2 ≤ p)
    (pay : Transfer Y p l r i j h q s) (x : Exterior K p a)
    (g : Admissible K u) (e : erase X u = s) :
    ∃ w, Block X Y p h q w ∧ Budget K (a ++ (stock Y p l r ++ u))
      (a ++ (w ++ stock Y p i j)) (rate p*(u.length+1)) := by
  subst s
  obtain ⟨w,b,_,d⟩ := perform mode rules hp pay x g (empty_right K)
    (n := u.length+1) (by omega) (by omega)
  exact ⟨w,b,by simpa only [List.append_nil,List.append_assoc] using d⟩

end Partitioning
