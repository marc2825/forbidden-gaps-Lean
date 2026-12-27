import ForbiddenGaps.CellPacket

/-!
# Constructing the targets for Lemma 4.5, Paper II
-/
namespace Partitioning
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
variable {X Y : Letter} {d f g : Word}

/-- A single passive projection determined by the two cell counts.
All L's and then all Y's precede the prescribed ending. -/
def shape (Y : Letter) (p h q : ℕ) :=
  copies L (h - (cap Y p).count L) ++ copies Y (q - (cap Y p).count Y) ++ cap Y p

/-- The cap contains only passive letters, a strict subset of
the required L's and no more than the required Y's. -/
theorem cap_info (mode : Mode X Y) (hp : 2 ≤ p) (big : 2 ≤ h ∧ p ≤ q) :
    (cap Y p).count L < h ∧ (cap Y p).count Y ≤ q ∧
    (cap Y p).count X = 0 ∧ (cap Y p).length ≤ p+1 ∧ erase X (cap Y p) = cap Y p := by
  rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [cap,erase,copies,List.count_replicate] <;> omega

/-- Number of letters selected per local window, including the packet. -/
def limit (p : ℕ) := 7*p+24

/-- Set aside the ending and the next packet. Arrange the remaining
passive letters canonically at linear ambient cost. -/
theorem arrange (mode : Mode X Y) (hp : 2 ≤ p)
    (pay : Transfer Y p l r i j h q (erase X u)) :
    ∃ w, Begins w ∧ erase X (w ++ cap Y p) = shape Y p h q ∧
      Ambient (stock Y p l r ++ u) ((w ++ cap Y p) ++ stock Y p i j)
        (2*limit p*(stock Y p l r ++ u).length) := by
  obtain ⟨hl,hy,hx⟩ := balance mode pay
  obtain ⟨a,b,c,d,eq⟩ := cap_info mode hp pay.large
  have e := (inventory mode pay.after).2.2.2
  have g := pay.small
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ h - (cap Y p).count L by omega)
  rw [Nat.add_comm] at hk
  have f : Supply X Y (k+1) (q-(cap Y p).count Y)
      (stock Y p l r ++ u) (cap Y p ++ stock Y p i j) := by
    unfold Supply
    simp only [List.count_append] at hl hy hx ⊢
    omega
  obtain ⟨w,lw,z,t⟩ := layout (n := limit p) mode f (by
    rw [List.length_append]
    unfold limit
    omega)
  exact ⟨w,lw,by rw [project,z,eq,shape,hk],by rwa [List.append_assoc]⟩

/-- The strong output conditions before the transport phase. -/
structure Block (X Y : Letter) (p h q : ℕ) (w : Word) : Prop where
  begins : Begins w
  ends : ∃ z, w = z ++ endWord Y p
  packed : Admissible Scan.positive w
  fixed : erase X w = shape Y p h q
  left : w.count L = h
  other : w.count Y = q
  large : 2 ≤ h ∧ p ≤ q
  small : h ≤ 3 ∨ q < 2*p

/-- Cleaning may displace vacancies, but cannot break the common
projection, the left endpoint or the required right ending. -/
theorem target (mode : Mode X Y) (hp : 2 ≤ p)
    (pay : Transfer Y p l r i j h q (erase X u)) :
    ∃ w, Block X Y p h q w ∧
      Ambient (stock Y p l r ++ u) (w ++ stock Y p i j)
        (2*(limit p+1)*(stock Y p l r ++ u).length) := by
  obtain ⟨w,f,z,t⟩ := arrange mode hp pay
  have x : Ambient (w ++ cap Y p) (Batch.clean (w ++ cap Y p))
      ((w ++ cap Y p).count o) := (Batch.right _).ambient
  have m := t.join (x.after (stock Y p i j))
  obtain ⟨start,finish⟩ := clean_ends mode f p
  obtain ⟨hl,hy,_⟩ := balance mode pay
  have l := (m.1.count_eq L).symm.trans hl
  have y := (m.1.count_eq Y).symm.trans hy
  rw [List.count_append] at l y
  refine ⟨_,⟨start,finish,(Batch.right _).packed,(clean_projection mode _).trans z,
    Nat.add_right_cancel l,Nat.add_right_cancel y,pay.large,pay.small⟩,m.weaken ?_⟩
  have le := t.1.length_eq
  simp only [List.length_append] at le ⊢
  have v := List.count_le_length (l := w ++ cap Y p) (a := o)
  rw [List.length_append] at v
  rw [Nat.mul_add 2,Nat.add_mul]
  omega

end Partitioning
