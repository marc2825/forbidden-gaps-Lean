import ForbiddenGaps.FlowJoin

/-!
# Vacancy transport through any aligned sequence, Paper II, Lemma 4.6
-/
namespace Vacancy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting Gaps Slides
variable {x y z : Word} {M i₁ i₂ : ℕ}

/-- Compose a first cell and its tail when the surplus crosses to
the right. The charge excludes the incoming and outgoing piles. -/
theorem push {d : ℕ} (rules : Rules K p) (a : Cell K M x) (b : Cell K M y)
    (sk : skeleton x = skeleton y) (s : skeleton u = skeleton v)
    (f : Pile.Right K u) (one : i = 0 ∨ j = 0)
    (bal : i+x.count o = j+y.count o+d)
    (tail : Near K (copies o d ++ u) v (rate p M*(u.length+v.length))) :
    Near K (copies o i ++ (x ++ u)) (copies o j ++ (y ++ v))
      (rate p M*((x ++ u).length+(y ++ v).length)) := by
  have e : skeleton (copies o i ++ x) = skeleton (copies o j ++ y) := by
    simp [skeleton_append,sk]
  have h := join e s (b.front j).1 f (step rules a b sk one bal) tail
  rw [List.append_assoc,List.append_assoc (copies o j)] at h
  rw [show (x ++ u).length+(y ++ v).length =
    (x.length+y.length)+(u.length+v.length) by simp; omega,Nat.mul_add (rate p M)]
  exact h

/-- Route either sign of the imbalance. If the first cell needs
vacancies from the right, construct the path in reverse. Each
unaugmented cell length is charged once, in either orientation. -/
theorem Aligned.route (h : Aligned K M u v) (rules : Rules K p)
    (one : i = 0 ∨ j = 0) (bal : i+u.count o = j+v.count o) :
    Near K (copies o i ++ u) (copies o j ++ v) (rate p M*(u.length+v.length)) := by
  induction h generalizing i j with
  | nil =>
    have e : i = j := by simpa using bal
    subst j
    unfold Near
    exact (Budget.stay _ _).weaken (Nat.zero_le _)
  | @cons x y u v a b sk rest ih =>
    obtain ⟨s,fu,fv⟩ := rest.info
    simp only [List.count_append] at bal
    rcases le_total (j+y.count o) (i+x.count o) with l|l
    · let d := i+x.count o-(j+y.count o)
      have e := ih (i := d) (j := 0) (.inr rfl) (by unfold d; omega)
      exact push (d := d) rules a b sk s fu one (by unfold d; omega) e
    let d := j+y.count o-(i+x.count o)
    have e := (ih (i := 0) (j := d) (.inl rfl) (by unfold d; omega)).reverse
    rw [Nat.add_comm u.length] at e
    have q := (push (d := d) rules b a sk.symm s.symm fv one.symm (by unfold d; omega) e).reverse
    rwa [Nat.add_comm (y ++ v).length] at q

/-- The vacancy leg after alignment. The endpoints need only the
same vacancy count. The cost coefficient does not depend on the
number of cells, their lengths or any of the intermediate surpluses. -/
theorem transport (rules : Rules K p) (h : Aligned K M u v) (eq : u.count o = v.count o) :
    Budget K u v (distance Swap u v + (2*rate p M)*u.length) := by
  have q := h.route rules (i := 0) (j := 0) (.inl rfl) (by omega)
  rw [← (perm h.info.1 eq).length_eq,← Nat.two_mul,← Nat.mul_assoc,
    Nat.mul_comm (rate p M) 2] at q
  exact q

end Vacancy
