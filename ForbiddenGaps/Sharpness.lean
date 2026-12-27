import ForbiddenGaps.GraphMass

/-!
# Sharpness of the exceptional fraction, Paper I, Theorem 1.5

Use the order on fractions by cross multiplication. For every p/q below
1/m, every b ≥ 2*m*q+2 in the indicated family gives p/q < E/V ≤ 1/m.
This is an explicit eventual bound for all rational cuts. No floating point
calculation or limit oracle is needed.
-/
namespace Counting
open Classification Slides
variable {m b c V E p q : ℕ}

/-- At K={1}, every value at least two lies in one unbounded wall band. -/
theorem high_two (x : ℕ) : x ∈ bandOf {1} 2 ↔ 2 ≤ x := by
  have h : WallBand {1} (bandOf {1} 2) 2 := ⟨by simp [Start],rfl⟩
  refine ⟨h.le,fun le k lo _ mem => ?_⟩
  have : k = 1 := mem
  omega

/-- The entire high band supplies outside vertices, so its count is a
lower bound even without identifying every exceptional vertex separately. -/
theorem many_outside (hc : 1 ≤ c) (hb : 2 ≤ b)
    (cnt : Sized (Outside {1} 1 b c) E) : (b-2+(1+c)).choose (1+c) ≤ E := by
  have band : WallBand {1} (bandOf {1} 2) 2 := ⟨by simp [Start],rfl⟩
  have hw : Sized (WallParts 1 b c (bandOf {1} 2)) (tailCount (1+c) b 2) := by
    apply (above_size (i := 1) (m := 1+c) (by omega) b 2).congr
    intro z; rw [WallParts,high_two]; rfl
  have s := wall_via band ⟨le_rfl,le_rfl,hc⟩ hw
  rw [tailCount,if_pos hb] at s
  apply s.mono cnt
  rintro w ⟨con,adm,wall⟩
  exact ⟨⟨con,adm⟩,fun main => main.2 (.inl ⟨_,wall⟩)⟩

/-- For one L, there are m choices of skeleton, each carrying at most W_0 words. -/
theorem one_L_upper (K : Set ℕ) (hc : 1 ≤ c) (cnt : Sized (Vertex K 1 b c) V) :
    V ≤ (1+c) * (b+(1+c)).choose (1+c) := by
  have eq := cnt.unique (vertex_size K 1 b c)
  rw [min_eq_left hc,max_eq_right hc] at eq
  simp [Mass.terms,Mass.weighted] at eq
  have le := W_le K (1+c) b 1
  rw [W_zero] at le eq
  rw [eq,Nat.add_mul,one_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left c le) _

/-- Two applications of Pascal's formula bound the two omitted layers where
the selected gap is zero or one. -/
theorem two_layers (hm : 1 ≤ m) (hb : 2 ≤ b) :
    (b+m).choose m ≤ (b-2+m).choose m + 2*(b+m-1).choose (m-1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let r := b-2+(d+1)
  have eq : b+(d+1) = r+1+1 := by unfold r; omega
  change (b+(d+1)).choose (d+1) ≤ r.choose (d+1) + 2*(b+(d+1)-1).choose (d+1-1)
  rw [eq,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.choose_succ_succ (r+1) d,
    Nat.choose_succ_succ r d]
  have := Nat.choose_le_choose d (Nat.le_succ r)
  simp only [Nat.succ_eq_add_one] at this ⊢
  omega

/-- The loss from omitting the two layers is less than one q-th of W_0. -/
theorem small_loss (hm : 1 ≤ m) (hb : 2*m*q+2 ≤ b) :
    q * (2*(b+m-1).choose (m-1)) < (b+m).choose m := by
  have z := Nat.succ_mul_choose_eq (b+m-1) (m-1)
  rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one,
    Nat.sub_add_cancel (by omega : 1 ≤ b+m),Nat.sub_add_cancel hm] at z
  apply Nat.lt_of_mul_lt_mul_left (a := b+m)
  calc
    _ = 2*q*((b+m)*(b+m-1).choose (m-1)) := by ring
    _ = 2*m*q*(b+m).choose m := by rw [z]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.choose_pos (by omega))

/-- The two binomial estimates give the desired strict comparison of fractions. -/
theorem sharp_compare (hm : 1 ≤ m) (hcut : m*p < q) (hb : 2*m*q+2 ≤ b)
    (upper : V ≤ m*(b+m).choose m) (lower : (b-2+m).choose m ≤ E) : p*V < q*E := by
  have le := two_layers hm (by omega : 2 ≤ b)
  have small := small_loss hm hb
  have near := Nat.mul_le_mul_left q le
  rw [Nat.mul_add] at near
  have cut := Nat.mul_le_mul_right ((b+m).choose m) (show m*p+1 ≤ q by omega)
  rw [Nat.add_mul,one_mul] at cut
  calc
    _ ≤ p*(m*(b+m).choose m) := Nat.mul_le_mul_left p upper
    _ = m*p*(b+m).choose m := by ring
    _ < q*(b-2+m).choose m := by omega
    _ ≤ _ := Nat.mul_le_mul_left q lower

/-- Paper I 1.5, second assertion in rational-cut form. For fixed m ≥ 2
and any rational p/q strictly below 1/m, the indicated family lies above
that rational for every b ≥ 2*m*q+2 and never exceeds 1/m. -/
theorem mass_sharp (hm : 2 ≤ m) (hcut : m*p < q) (hb : 2*m*q+2 ≤ b) :
    ∃ V E, Sized (Vertex {1} 1 b (m-1)) V ∧ Sized (Outside {1} 1 b (m-1)) E ∧
      0 < V ∧ p*V < q*E ∧ m*E ≤ V := by
  have h0 : 0 ∉ ({1} : Set ℕ) := by simp
  have hc : 1 ≤ m-1 := by omega
  obtain ⟨v,e,cv,ce,pos,_,le⟩ := main_mass h0 (a := 1) le_rfl hc b
  have upper := one_L_upper _ hc cv
  have lower := many_outside hc (by omega) ce
  rw [show 1+(m-1) = m by omega] at upper lower le
  rw [one_mul,max_eq_left (by omega : m-1 ≤ m)] at le
  exact ⟨v,e,cv,ce,pos,sharp_compare (by omega) hcut hb upper lower,le⟩

/-- An explicit epsilon estimate for convergence from below. The inequality
k*(V-m*E) < V gives relative error less than 1/k for every positive k,
eventually for all budgets, and uses only natural-number arithmetic. -/
theorem mass_convergence (hm : 2 ≤ m) (k : ℕ) :
    ∃ B, ∀ b ≥ B, ∃ V E, Sized (Vertex {1} 1 b (m-1)) V ∧
      Sized (Outside {1} 1 b (m-1)) E ∧ 0 < V ∧ m*E ≤ V ∧ k*(V-m*E) < V := by
  have lt : m*k < m*(k+1) := by rw [Nat.mul_succ]; omega
  refine ⟨2*m*(m*(k+1))+2,fun b hb => ?_⟩
  obtain ⟨v,e,cv,ce,pos,h,le⟩ := mass_sharp hm lt hb
  refine ⟨v,e,cv,ce,pos,le,?_⟩
  rw [show m*(k+1)*e = k*(m*e)+m*e by ring] at h
  rw [Nat.mul_sub_left_distrib]
  omega

end Counting
