import ForbiddenGaps.SeedPacked

/-!
# Access from a contact at the first R in Paper II, Lemma A.3
-/
namespace Park
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

namespace Seed
variable {x y z : Word}

/-- Cut just before the second L, or use the entire word. -/
theorem one_more (h : L ∈ u) :
    ∃ v t, u = v ++ t ∧ v.count L = 1 ∧ first t ≠ some R := by
  obtain ⟨a,b,e,no⟩ := last_occ (List.mem_reverse.mpr h)
  have d : u = b.reverse ++ L :: a.reverse := by simpa using congrArg List.reverse e
  obtain ⟨c,t,f,hc,cut⟩ := run a.reverse
  have hb : L ∉ b.reverse := by simpa using no
  exact ⟨b.reverse ++ L :: c,t,by simp [d,f],by simp [List.count_eq_zero.mpr hb,
    List.count_eq_zero.mpr hc],cut⟩

/-- A prefix containing a contact, exactly two L's, and at least
two R's can supply Q directly. -/
theorem two_left (r : Rules K p) (g : Admissible K (u ++ t)) (cut : first t ≠ some R)
    (contact : Contact u) (l : u.count L = 2) (h : 2 ≤ u.count R) :
    Goal K p (u ++ t) 1 := by
  have fit : Fits Q u := by intro x; cases x <;> simp [Q,l,h]
  obtain ⟨v,d⟩ := front fit (by decide)
  have no : L ∉ v := spent d.1 (by simp [Q,l])
  have y := pay (local_move r (contact_main r.zero (prefix_good g) contact)
    (q_main r (admissible_of_L_not_mem no)) (.inl l.le) d)
  exact ⟨v ++ t,by simpa using y.right (b := t) ⟨suffix_good g,cut⟩⟩

/-- At the absolute left edge with a short first run, cut before
the third L. The prefix retains the contact and both R's. -/
theorem edge_short (r : Rules K p) (g : Admissible K (a ++ L :: R :: t))
    (h : first t = some R) (l : 2 ≤ (a ++ L :: R :: t).count L)
    (few : a.count L ≤ 1) : Goal K p (a ++ L :: R :: t) 1 := by
  obtain ⟨b,z,rfl,no,m,cut⟩ := right_run h
  have pos := List.count_pos_iff.mpr m
  have n := List.count_eq_zero.mpr no
  by_cases e : a.count L = 1
  · rw [show a ++ L :: R :: (b ++ z) = (a ++ L :: R :: b) ++ z by simp] at g ⊢
    exact two_left r g cut ⟨a,b,rfl⟩ (by simp [e,n]) (by simp; omega)
  have lz : L ∈ z := List.count_pos_iff.mp (by simp [n] at l; omega)
  obtain ⟨c,v,rfl,y,f⟩ := one_more lz
  rw [show a ++ L :: R :: (b ++ (c ++ v)) = (a ++ L :: R :: (b ++ c)) ++ v by simp] at g ⊢
  exact two_left r g f ⟨a,b ++ c,rfl⟩ (by simp [n,y]; omega) (by simp; omega)

/-- If the first particle of the suffix is R, a contact at the first
R of the whole word suffices for access. -/
theorem at_start (r : Rules K p) (ha : R ∉ a) (g : Admissible K (a ++ L :: R :: t))
    (h : first t = some R) (l : 2 ≤ (a ++ L :: R :: t).count L) :
    Goal K p (a ++ L :: R :: t) 10 := by
  by_cases many : 2 ≤ a.count L
  · exact long_runs (x := []) r ha many (by decide) g h
  exact (edge_short r g h l (by omega)).weaken (by decide)

end Seed

end Park
