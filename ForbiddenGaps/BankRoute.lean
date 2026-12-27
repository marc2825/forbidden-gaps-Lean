import ForbiddenGaps.BankChange

/-!
# Composing across a change of direction in Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}

/-- In either sequence the unprocessed suffix has a free initial
cut. Corresponding concatenations agree after all R's are erased. -/
theorem info (h0 : 0 ∉ K) (s : Tandem R o p u v) :
    Pile.Right K u ∧ Pile.Right K v ∧ erase R u = erase R v := by
  have add {w t : Word} {h q : ℕ} (c : Cell p h q w)
      (r : Pile.Right K t) : Pile.Right K (w ++ t) := by
    have e := (admissible_append _ _).mpr ⟨(c.free h0).1,r.1,fun _ k => (r.2 k).elim⟩
    obtain ⟨b,rfl⟩ := c.begins
    exact after_L e
  induction s with
  | nil => exact ⟨empty_right _,empty_right _,rfl⟩
  | cons a b _ ih =>
    exact ⟨add a ih.1,add b ih.2.1,by rw [project,project,a.fixed,b.fixed,ih.2.2]⟩

/-- A rightward transfer emits the whole target cell, including
the target-side run j. Recurse behind this prefix, then use a
short reset to return the empty packet to the left of that cell. -/
theorem push (rules : Rules K p) (hp : 2 ≤ p) (big : Large K p C)
    (ext : Exterior K p a) (f : Cell p h q x) (g : Cell p h q y)
    (fu : Pile.Right K u) (fv : Pile.Right K v) (sk : erase R u = erase R v)
    (one : i = 0 ∨ j = 0) (bal : i+x.count R = j+y.count R+d)
    (rem : d+u.count R = v.count R)
    (tail : Route K p (a ++ (copies R j ++ y)) u v d 0 (rate p C*(u.length+v.length))) :
    Route K p a (x ++ u) (y ++ v) i j
      (rate p C*((x ++ u).length+(y ++ v).length)) := by
  have left := change rules hp big ext f g one bal
  unfold Change at left
  have le := List.count_le_length (a := R) (l := x)
  have hj : j ≤ x.length+y.length := by omega
  have back := reset rules hp ext g hj (Nat.le_add_left _ _)
  have p₁ := left.right fu
  have p₃ := back.right fv
  unfold Route at tail ⊢
  have s : erase R (copies R i ++ x) = erase R (copies R j ++ y) := by
    simp [project,blank,f.fixed,g.fixed]
  have eq := split s sk d (by simpa [copies,Nat.add_assoc] using bal) rem
  rw [List.append_assoc (copies R i) x,List.append_assoc (copies R j) y] at eq
  rw [eq]
  rw [show (x ++ u).length+(y ++ v).length =
    (x.length+y.length)+(u.length+v.length) by simp; omega,Nat.mul_add (rate p C)]
  rw [show rate p C * (x.length+y.length) =
    (C+shortRate p)*(x.length+y.length)+shortRate p*(x.length+y.length) from Nat.add_mul ..]
  rw [show copies R 0 = [] by rfl,List.nil_append] at tail
  simp only [List.append_assoc] at p₁ tail p₃ ⊢
  exact ((p₁.join tail).join p₃).weaken (by omega)

/-- Arbitrary sequences follow from the one-cell large-run estimate.
The argument reverses the local comparison for a deficit and works
even if successive transfers change direction repeatedly. -/
theorem route (rules : Rules K p) (hp : 2 ≤ p) (big : Large K p C)
    (h : Tandem R o p u v) (ext : Exterior K p a) (one : i = 0 ∨ j = 0)
    (bal : i+u.count R = j+v.count R) :
    Route K p a u v i j (rate p C*(u.length+v.length)) := by
  induction h generalizing i j a with
  | nil =>
    have e : i = j := by simpa using bal
    subst j
    unfold Route
    exact (Budget.stay _ _).weaken (Nat.zero_le _)
  | @cons h q x y u v f g rest ih =>
    obtain ⟨fu,fv,sk⟩ := info rules.zero rest
    simp only [List.count_append] at bal
    rcases le_total (j+y.count R) (i+x.count R) with l|l
    · let d := i+x.count R-(j+y.count R)
      have e := ih (i := d) (j := 0) (advance rules ext g j) (.inr rfl) (by unfold d; omega)
      exact push (d := d) rules hp big ext f g fu fv sk one (by unfold d; omega)
        (by unfold d; omega) e
    let d := j+y.count R-(i+x.count R)
    have e := (ih (i := 0) (j := d) (advance rules ext f i) (.inl rfl)
      (by unfold d; omega)).reverse
    rw [Nat.add_comm u.length] at e
    have t := (push (d := d) rules hp big ext g f fv fu sk.symm one.symm (by unfold d; omega)
      (by unfold d; omega) e).reverse
    rwa [Nat.add_comm (y ++ v).length] at t

end Bank
