import ForbiddenGaps.PileAccess
import ForbiddenGaps.QuadraticMetric
import ForbiddenGaps.BinaryAmbient

/-!
# A uniform bound for few vacancies, Paper II, Corollary A.8
-/
namespace Few
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Sweep Gaps Classification

/-- Adding a common trailing pile to a packed factor leaves its
skeleton unchanged. -/
theorem trailing (clean : o ∉ u) (n : ℕ) : skeleton (u ++ copies o n) = u := by
  induction u with
  | nil => simpa using skeleton_replicate_append n []
  | cons x t ih =>
    have c : o ∉ t := fun m => clean (List.mem_cons_of_mem _ m)
    cases x <;> simp [ih c] at clean ⊢

/-- Every swap of a packed word lifts with the same trailing vacancies. -/
theorem sort (h0 : 0 ∉ K) (clean : o ∉ u) (p : Steps Swap u v n) (k : ℕ) :
    Steps (edges K) (u ++ copies o k) (v ++ copies o k) n := by
  induction p with
  | nil => exact .nil _
  | @cons u v w n s _ ih =>
    have g : o ∉ v := fun h => clean (s.perm.mem_iff.mpr h)
    refine .cons ⟨packed_good h0 clean _,packed_good h0 g _,?_⟩ (ih g)
    cases s with
    | mk a b x y d => simpa using Swap.mk a (b ++ copies o k) x y d

/-- A flip budget also bounds the change in skeleton distance. -/
theorem flip_bound (r : Route K u v i j) : binary o u v ≤ j := by
  obtain ⟨_,_,_,le,q⟩ := r.realize
  exact q.lower.trans le

/-- For two one-sided packings, pay separately for access, changes
to the skeletons and the original skeleton distance f. -/
theorem bridge (h0 : 0 ∉ K) (perm : u.Perm v) (ca : o ∉ a) (cb : o ∉ b)
    (x : Route K u (a ++ copies o n) i j) (y : Route K v (b ++ copies o n) k l) :
    distance (edges K) u v ≤ binary o u v + (i+2*j) + (k+2*l) := by
  have q := (x.perm.symm.trans perm).trans y.perm
  have pa : a.Perm b := by
    have sk : (erase o (a ++ copies o n)).Perm (erase o (b ++ copies o n)) := q.filter _
    rwa [erase_o,erase_o,trailing ca,trailing cb] at sk
  have f := binary_triangle o x.perm.symm (perm.trans y.perm)
  have d := binary_triangle o perm y.perm
  have h := flip_bound x.symm
  have g := flip_bound y
  have bound : distance Swap a b ≤ j + (binary o u v + l) := by
    have e := f.trans (Nat.add_le_add h (d.trans (Nat.add_le_add_left g _)))
    rwa [Passage.binary,erase_o,erase_o,trailing ca,trailing cb] at e
  obtain ⟨s,r,t⟩ := x.path
  obtain ⟨m,z,w⟩ := y.symm.path
  have walk := (t.join (sort h0 ca (shortest pa).1 n)).join w
  exact ((exact_of_steps walk).2 _ walk).trans (by omega)

/-- Mixed main pairs with at least one vacancy. Neither a positive
allowed gap nor a consecutive pair is assumed. -/
theorem mixed_bound (h0 : 0 ∉ K) (hu : Main K u) (hv : Main K v) (perm : u.Perm v)
    (mix : Mixed u) (holes : 0 < u.count o) :
    distance (edges K) u v ≤ binary o u v + 42*(u.count o*u.length) := by
  obtain ⟨a,ca,x⟩ := access h0 hu mix
  obtain ⟨b,cb,y⟩ := access h0 hv (by
    unfold Mixed
    rw [← perm.count_eq,← perm.count_eq]
    exact mix)
  rw [← perm.count_eq,← perm.length_eq] at y
  have sz := List.count_le_length (a := o) (l := u)
  have le := Nat.mul_le_mul_left (u.count o) (show 1 ≤ u.length by omega)
  rw [Nat.mul_one] at le
  exact (bridge h0 perm ca.1 cb.1 x y).trans (by omega)

/-- A uniform form of the bounded-vacancy consequence of Corollary A.8.
For every rule allowing contact, d is at most f + 42bN, where f is
the ambient skeleton distance. This also handles all binary contents. -/
theorem few_vacancies (h0 : 0 ∉ K) (hu : Main K u) (hv : Main K v) (perm : u.Perm v) :
    distance (edges K) u v ≤ binary o u v + 42*(u.count o*u.length) := by
  by_cases mix : Mixed u
  · by_cases pos : 0 < u.count o
    · exact mixed_bound h0 hu hv perm mix pos
    have c : o ∉ u := List.count_eq_zero.mp (by omega)
    have e : o ∉ v := fun m => c (perm.mem_iff.mpr m)
    have sk {w : Word} (h : o ∉ w) : skeleton w = w := by simpa using trailing h 0
    have z := sort h0 c (shortest perm).1 0
    simp at z
    rw [Passage.binary,erase_o,erase_o,sk c,sk e]
    exact ((exact_of_steps z).2 _ z).trans (Nat.le_add_right _ _)
  have content : Counting.Content (u.count L) (u.count o) (u.count R) u := ⟨rfl,rfl,rfl⟩
  have d := Metrics.pair_bound (p := (u,v)) h0 ⟨content,hu,hv,perm⟩
  have z : u.count L = 0 ∨ u.count R = 0 := by unfold Mixed at mix; omega
  have zero : 18 * u.count L * u.count R = 0 := by rcases z with z|z <;> simp [z]
  have len := word_length content
  have le := Nat.mul_le_mul_left (u.count o) (show u.count L + u.count R ≤ u.length by omega)
  rw [zero,Nat.mul_assoc] at d
  exact d.trans (by omega)

/-- The part of Theorem 4.7 with at most B vacancies has the explicit
linear constant 42B, uniform in all other allowed gaps and populations. -/
theorem bounded_vacancies {B : ℕ} (h0 : 0 ∉ K) (hu : Main K u) (hv : Main K v)
    (perm : u.Perm v) (lim : u.count o ≤ B) :
    distance (edges K) u v ≤ distance Swap u v + (42*B)*u.length := by
  have h := few_vacancies h0 hu hv perm
  rw [split_distance perm,Nat.mul_assoc]
  have d := Nat.mul_le_mul_right u.length lim
  omega

end Few
