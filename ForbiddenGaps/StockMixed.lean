import ForbiddenGaps.StockCharge

/-!
# The two changes across one mixed part, Paper II, Lemma 4.4
-/
namespace Convoy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting
variable {x y z d : Word} {j₁ j₂ l₁ r₁ m M : ℕ}

/-- Move the packet past a mixed part aRb. Collect i vacancies
from b and k from a. The fixed R and the retained LR give free cuts
for the first and second changes, respectively. -/
theorem mixed_change (rules : Rules K p) (s : Packet K (l+2) (r+1) j w)
    (out : Packet K (l+2) (r+1) (j+i+k) z) (size : z.length ≤ M)
    (na : R ∉ a) (has : L ∈ a) (nb : L ∉ b) (right : i ≤ b.count o)
    (left : k ≤ a.count o) (g : Admissible K ((a ++ R :: b) ++ w)) :
    ∃ v, Pile.Right K v ∧ Budget K ((a ++ R :: b) ++ w) (z ++ v)
      (charge p M*(a ++ R :: b).length) := by
  have g₀ : Admissible K ((a ++ [R]) ++ (b ++ w)) := by simpa using g
  have fx : Pile.Left K (a ++ [R]) := ⟨prefix_good g₀,by simp [last]⟩
  have mid := slot_spec rules.zero l r (j+i)
  have mid_size := (monotone mid out (by omega)).trans size
  obtain ⟨t,_,h⟩ := one_kind rules s mid mid_size (.inl nb) right (suffix_good g₀)
  let x := a ++ R :: spine l r (j+i)
  have d : Budget K ((a ++ R :: b) ++ w) (x ++ L :: R :: t)
      (bill p M (b ++ w).length) := by simpa [slot,x] using h.left fx
  have g₁ := d.good g
  obtain ⟨v,nv,f⟩ := take_left rules out size na has left (prefix_good g₁)
  have res : Budget K ((a ++ R :: b) ++ w) (z ++ (v ++ L :: R :: t))
      (bill p M (b ++ w).length + bill p M x.length) := by
    simpa only [List.append_assoc] using d.join (f.right (after_L (suffix_good g₁)))
  refine ⟨v ++ L :: R :: t,⟨suffix_good (res.good g),front_free nv⟩,res.weaken ?_⟩
  apply two_fees p (by simp)
  have first := (monotone s out (by omega)).trans size
  simp only [x,slot,List.length_append,List.length_cons,List.length_nil] at mid_size ⊢
  omega

/-- A part containing L then R in the skeleton splits into a left
run with a selected L and a right run without L. -/
theorem mixed_split (m : Park.Mixed u) :
    ∃ a b, R ∉ a ∧ L ∈ a ∧ L ∉ b ∧ u = a ++ R :: b := by
  obtain ⟨a,t,b,ha,ht,_,hb,rfl⟩ := m
  exact ⟨a ++ L :: t,b,by simp [ha,ht],by simp,hb,by simp⟩

/-- Cross any nonempty part that can occur while an L remains.
The residue has a free right cut for the next operation. -/
theorem change (rules : Rules K p) (s : Packet K (l+2) (r+1) j w)
    (out : Packet K (l+2) (r+1) (j+e) z) (size : z.length ≤ M)
    (pos : 0 < u.length) (piece : R ∉ u ∨ Park.Mixed u) (need : e ≤ u.count o)
    (g : Admissible K (u ++ w)) :
    ∃ v, Pile.Right K v ∧ Budget K (u ++ w) (z ++ v) (charge p M*u.length) := by
  rcases piece with no|mix
  · obtain ⟨v,x,d⟩ := one_kind rules s out size (.inr no) need g
    have nv := absent x no
    have le := (monotone s out (by omega)).trans size
    exact ⟨v,⟨left_good nv,fun h => nv (first_mem h)⟩,
      d.weaken (one_fee p pos (by rw [List.length_append]; omega))⟩
  obtain ⟨a,b,ha,m,hb,rfl⟩ := mixed_split mix
  simp only [List.count_append,List.count_cons] at need
  obtain ⟨i,k,hi,hk,rfl⟩ := divide (i := a.count o) (j := b.count o)
    (show e ≤ a.count o + b.count o by simpa using need)
  rw [← Nat.add_assoc] at out
  exact mixed_change rules s out size ha m hb hi hk g

end Convoy
