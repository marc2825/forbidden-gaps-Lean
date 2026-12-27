import ForbiddenGaps.AmbientMetric

/-!
# The three binary projections, Paper II §4

Each inverted pair survives in exactly one of the three projections.
Splitting the inversions this way also proves additivity on each
projection along any unrestricted shortest path.
-/
namespace Passage
open Words Words.Letter Compartments
variable {c : ℕ → Letter} {xs ys zs : List ℕ} {u v w : Word} {x y : ℕ}
  {A B C : Letter} {n : ℕ}

open Metrics

/-- Delete a letter at the level of stable labels. -/
def keep (c : ℕ → Letter) (A : Letter) (xs : List ℕ) := xs.filter (fun x => c x != A)

/-- The head's contribution to the projection that deletes A. -/
def part (c : ℕ → Letter) (A : Letter) (x : ℕ) (xs : List ℕ) :=
  if c x = A then 0 else below x (keep c A xs)

/-- The projected inversion number splits at the head. -/
theorem inv_cons (c : ℕ → Letter) (A : Letter) (x : ℕ) (xs : List ℕ) :
    inv (keep c A (x::xs)) = part c A x xs + inv (keep c A xs) := by
  by_cases e : c x = A <;> simp [keep,part,e,inv]

/-- The first label's inverted pairs are partitioned by the missing letter. -/
theorem part_sum (h : ∀ y ∈ xs, c x = c y → x ≤ y) :
    below x xs = part c o x xs + part c R x xs + part c L x xs := by
  induction xs with
  | nil => simp [part,keep,below]
  | cons y ys ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    have k := ih b
    by_cases lt : y < x
    · have ne : c x ≠ c y := fun eq => lt.not_ge (a eq)
      cases u : c x <;> cases v : c y <;>
        simp [part,keep,below,u,v,lt] at ne k ⊢ <;> omega
    · cases u : c x <;> cases v : c y <;>
        simp [part,keep,below,u,v,lt] at k ⊢ <;> omega

/-- The stable inversion count is the sum of its three binary counts. -/
theorem partition (s : Stable c xs) :
    inv xs = inv (keep c o xs) + inv (keep c R xs) + inv (keep c L xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp s
    rw [inv,part_sum a,ih b,inv_cons,inv_cons,inv_cons]
    omega

/-- Projecting a stable labeling gives the correct binary distance. -/
theorem projected (A : Letter) (s : Stable c xs) (p : xs.Perm ys) (ord : ys.Pairwise (· ≤ ·)) :
    distance Swap (erase A (xs.map c)) (erase A (ys.map c)) = inv (keep c A xs) := by
  unfold erase
  rw [List.filter_map,List.filter_map]
  exact distance_eq (exact_inversions (c := c) (List.Pairwise.filter _ s)
    (p.filter _) (ord.filter _))

/-- The distance of the binary words left after deleting A. -/
noncomputable def binary (A : Letter) (u v : Word) := distance Swap (erase A u) (erase A v)

/-- The general unrestricted distance is the sum of its binary projections. -/
theorem split_distance (p : u.Perm v) :
    distance Swap u v = binary o u v + binary R u v + binary L u v := by
  obtain ⟨xs,⟨perm,s,m⟩,_⟩ := labeling p
  have h (A) := projected A s perm (ordered_target v)
  have d := distance_eq (exact_inversions s perm (ordered_target v))
  rw [m,read_target,partition s] at d
  simp only [m,read_target] at h
  unfold binary
  rw [h,h,h,d]

end Passage
