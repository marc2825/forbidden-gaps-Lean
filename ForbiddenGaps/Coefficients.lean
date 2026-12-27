import ForbiddenGaps.KeyWeight

/-!
# Finite coefficient calculation for Paper I, Corollary 1.2

The coefficient of a product is the finite Cauchy convolution. The indicator
series L is supported on all positive isolated allowed gaps, with no
finiteness assumption. No analytic convergence or infinite interchange is used.
-/
namespace Counting
open Classification Finset

variable {K : Set ℕ} {x : List ℕ} {h n k b t : ℕ}

/-- Coefficients of L. -/
noncomputable def atom (K : Set ℕ) (i : ℕ) : ℕ := by
  classical
  exact if Iso K i then 1 else 0

/-- The finite coefficient rule for [y^t] L(y)^h, starting at the unit series. -/
noncomputable def ellCoeff (K : Set ℕ) : ℕ → ℕ → ℕ
  | 0, t => if t = 0 then 1 else 0
  | h+1, t => ∑ i ∈ range (t+1), atom K i * ellCoeff K h (t-i)

/-- The finite convolution for [y^b] L(y)^(n+1) y^n / (1-y)^(n+2).
Here n is the number of separators. -/
noncomputable def jamCoeff (K : Set ℕ) (n b : ℕ) :=
  ∑ t ∈ range (b+1), ellCoeff K (n+1) t * tailCount (n+1) b (t+n)

/-- A nonempty list splits into a single allowed value and its ordered tail. -/
theorem iso_cons {i : ℕ} (le : i ≤ t) :
    IsoList K (h+1) t (i :: x) ↔ Iso K i ∧ IsoList K h (t-i) x := by
  constructor
  · rintro ⟨⟨len,sum⟩,ok⟩
    rw [List.length_cons] at len
    rw [List.sum_cons] at sum
    exact ⟨ok 0 (Nat.succ_pos _),⟨by omega,by omega⟩,fun j hj => ok (j+1) (by omega)⟩
  · rintro ⟨first,⟨len,sum⟩,ok⟩
    refine ⟨⟨by simp [len],by rw [List.sum_cons,sum]; omega⟩,?_⟩
    rintro (_|j) hj
    · exact first
    · exact ok j (by omega)

/-- The Cauchy power counts ordered choices, including permutations of
distinct isolated values and repetitions. -/
theorem iso_size (K : Set ℕ) (h t : ℕ) :
    Sized (IsoList K h t) (ellCoeff K h t) := by
  classical
  induction h generalizing t with
  | zero =>
    rw [ellCoeff]
    split_ifs with e
    · subst t
      exact Sized.one [] (fun x => by cases x <;> simp [IsoList,Parts])
    · apply Sized.empty
      rintro x ⟨⟨len,sum⟩,_⟩
      simp [List.length_eq_zero_iff.mp len] at sum
      omega
  | succ h ih =>
    rw [ellCoeff]
    apply Sized.fibers (fun x => entry x 0)
    · rintro (_|⟨i,x⟩) ⟨⟨len,sum⟩,_⟩
      · simp at len
      · change i < t+1
        rw [List.sum_cons] at sum
        omega
    · intro i hi
      have le := Nat.le_of_lt_succ hi
      by_cases ok : Iso K i
      · rw [atom,if_pos ok,one_mul]
        apply (ih (t-i)).via (List.cons i)
        · exact fun x p => ⟨(iso_cons le).mpr ⟨ok,p⟩,rfl⟩
        · exact fun _ _ _ _ eq => (List.cons.inj eq).2
        · rintro (_|⟨j,x⟩) ⟨p,e⟩
          · have := p.1.1; simp at this
          · change j = i at e
            subst j
            exact ⟨x,((iso_cons le).mp p).2,rfl⟩
      · rw [atom,if_neg ok,zero_mul]
        apply Sized.empty
        rintro x ⟨p,rfl⟩
        exact ok (p.2 0 (Nat.succ_pos _))

/-- The jam coefficient is exactly the number of feasible keys with n+1 blocks. -/
theorem keys_size (K : Set ℕ) (n b : ℕ) :
    Sized (Keys K n b) (jamCoeff K n b) := by
  unfold jamCoeff
  apply Sized.fibers (fun d => (blocks d n).sum)
  · rintro d ⟨ok,h,e⟩
    have := weight_free ok h
    omega
  · exact fun t _ => keys_fiber (iso_size K (n+1) t) b

end Counting
