import ForbiddenGaps.HighFirst

/-!
# The exceptional fraction at every fixed content, Paper I, Corollary 4.1

For m=a+c, d=min(a,c), r=|high K b|, the two bounds are
(r/(b+1))^m / choose(m,a) ≤ E/V ≤ d*m*r/(b+1).
We keep the integer denominators explicit.
-/
namespace Counting
variable {K : Set ℕ} {a b c V E : ℕ}

/-- A certificate names both actual cardinalities and records positivity
of the two particle populations. -/
structure Population (K : Set ℕ) (a b c V E : ℕ) : Prop where
  left : 1 ≤ a
  right : 1 ≤ c
  vertices : Sized (Vertex K a b c) V
  outside : Sized (Outside K a b c) E

/-- Both counts exist independently of any estimated rates. -/
theorem population_exists (K : Set ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (b : ℕ) :
    ∃ V E, Population K a b c V E := by
  obtain ⟨f,hf⟩ := exceptional_sizes K a b c
  exact ⟨_,_,ha,hc,vertex_size K a b c,outside_size hf⟩

/-- The denominator V is strictly positive. -/
theorem Population.positive (p : Population K a b c V E) : 0 < V :=
  lt_of_lt_of_le (Nat.choose_pos (by omega)) (vertex_sandwich p.vertices).1

/-- Transfer the bound in I 1.5 to arbitrary certificates of the counts. -/
theorem Population.mass_le (p : Population K a b c V E) (h0 : 0 ∉ K) : (a+c)*E ≤ V := by
  obtain ⟨v,e,cv,ce,_,_,h⟩ := main_mass h0 p.left p.right b
  rw [p.vertices.unique cv,p.outside.unique ce]
  exact (Nat.mul_le_mul_right _ (le_max_left _ _)).trans h

/-- Paper I, Corollary 4.1, both sides of the graph inequality, with all
denominators positive and the original high set used on both sides. -/
theorem density_bounds (p : Population K a b c V E) :
    let r := (high K b).card
    let m := a+c
    0 < V ∧ 0 < m.choose a ∧
    r^m * V ≤ m.choose a * (b+1)^m * E ∧
    (b+1)*E ≤ min a c * m * r * V := by
  have hm := p.left.trans (Nat.le_add_right a c)
  let r := (high K b).card
  let H := amount (a+c) b (high K b)
  let T := (b+(a+c)).choose (a+c)
  have h := slot_lower (S := high K b) hm (fun t ht => (mem_high.mp ht).1)
  have k := slot_upper hm b (high K b)
  have small := outside_lower p.left p.right p.outside
  have big := outside_upper p.left p.right p.outside
  obtain ⟨lo,hi⟩ := vertex_sandwich p.vertices
  refine ⟨p.positive,Nat.choose_pos (by omega),?_,?_⟩
  · calc
      _ ≤ r^(a+c)*((a+c).choose a*T) := Nat.mul_le_mul_left _ hi
      _ = (a+c).choose a*(r^(a+c)*T) := by ring
      _ ≤ (a+c).choose a*((b+1)^(a+c)*H) := Nat.mul_le_mul_left _ h
      _ ≤ (a+c).choose a*((b+1)^(a+c)*E) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)
      _ = _ := by ring
  · calc
      _ ≤ (b+1)*(min a c*H) := Nat.mul_le_mul_left _ big
      _ = min a c*((b+1)*H) := by ring
      _ ≤ min a c*(r*(a+c)*T) := Nat.mul_le_mul_left _ k
      _ ≤ min a c*(r*(a+c)*V) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lo)
      _ = _ := by ring

end Counting
