import ForbiddenGaps.CollarLeft

/-!
# Lifting one edge through a protected cut, Paper II, Lemma 4.3
-/
namespace Collar
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

variable {x y : Letter} {g : Bool}

/-- Two slides when the initial particle moves into a vacancy. The
intermediate word has a guard gap of p+1 and the same trailing gap as
the output. -/
theorem double (hp : p ∉ K) (hs : p+1 ∉ K) (fit : Fits K true a)
    (no : first b = none) (hx : x ≠ o)
    (h : edges K (b ++ x :: o :: t) (b ++ o :: x :: t)) :
    ∃ i, Trace K (arm p true a (b ++ x :: o :: t)) (arm p true a (b ++ o :: x :: t))
      2 i (gap (trail (b ++ x :: o :: t)) (trail (b ++ o :: x :: t))) := by
  have no' : first (b ++ [o]) = none := by simp [first_append,no]
  have right (k : ℕ) :
      protect k (b ++ o :: x :: t) = b ++ o :: L :: (copies o k ++ x :: t) := by
    simpa using guard_eq no' hx k t
  have mid : Admissible K (b ++ x :: t) := by
    have clean := (admissible_append _ _).mp h.2.1
    have z := (admissible_cons _ _).mp clean.2.1
    have bz := last_eq_none_iff.mpr no
    exact (admissible_append _ _).mpr ⟨clean.1,z.2,fun hb => by rw [bz] at hb; contradiction⟩
  have s : Swap (arm p true a (b ++ x :: o :: t)) (arm (p+1) true a (b ++ x :: t)) := by
    unfold arm
    apply prepend_swap
    simp only [↓reduceIte,guard_eq no hx]
    rw [show copies o (p+1) = copies o p ++ [o] from List.replicate_succ']
    simpa [List.append_assoc] using Swap.mk (b ++ [L] ++ copies o p) t x o hx
  have f : Swap (arm (p+1) true a (b ++ x :: t)) (arm p true a (b ++ o :: x :: t)) := by
    unfold arm
    apply prepend_swap
    simp only [↓reduceIte,guard_eq no hx,right]
    rw [show copies o (p+1) = o :: copies o p from List.replicate_succ,List.cons_append]
    exact .mk b _ L o (by decide)
  have m := arm_good hs fit mid
  have d := (Trace.one (K := K) ⟨arm_good hp fit h.1,m,s⟩).join
    (.one ⟨m,arm_good hp fit h.2.1,f⟩)
  have nz : first (x :: t) ≠ none := by cases x <;> simp_all
  have eq : trail (b ++ x :: t) = trail (b ++ o :: x :: t) := by
    simpa [List.append_assoc] using
      (show trail (b ++ x :: t) = trail ((b ++ [o]) ++ x :: t) by
        rw [trail_append,trail_append,if_neg (mt last_eq_none_iff.mp nz),if_neg (mt last_eq_none_iff.mp nz)])
  have nz' : first (b ++ x :: t) ≠ none := by simpa [first_append,no] using nz
  rw [arm_trail (particle h.2.2),arm_trail nz',arm_trail (particle h.2.2.symm),eq,
    show ∀ z, gap z z = 0 from fun z => by simp [gap],Nat.add_zero] at d
  exact ⟨_,d⟩

/-- One guarded edge lifts in one step, plus a second step precisely
when the initial gap changes. -/
theorem guarded_edge (hp : p ∉ K) (hs : p+1 ∉ K) (fit : Fits K true a)
    (h : edges K u v) : ∃ i, Trace K (arm p true a u) (arm p true a v)
      (1+gap (lead u) (lead v)) i (gap (trail u) (trail v)) := by
  obtain ⟨hu,hv,s⟩ := h
  cases s with
  | mk b t x y ne =>
    have h : edges K (b ++ x :: y :: t) (b ++ y :: x :: t) :=
      ⟨hu,hv,.mk _ _ _ _ ne⟩
    by_cases z : first b = none
    · by_cases hx : x = o
      · subst x
        obtain ⟨i,f⟩ := double hp hs fit z ne.symm h.symm
        have d : gap (lead (b ++ o :: y :: t)) (lead (b ++ y :: o :: t)) = 1 := by
          cases y <;> simp [lead_append,z,gap] at *
        rw [d]
        refine ⟨i,?_⟩
        rw [show ∀ m n, gap m n = gap n m from fun m n => by unfold gap; omega]
        exact f.symm
      by_cases hy : y = o
      · subst y
        have d : gap (lead (b ++ x :: o :: t)) (lead (b ++ o :: x :: t)) = 1 := by
          cases x <;> simp [lead_append,z,gap] at *
        rw [d]
        exact double hp hs fit z hx h
      have d : gap (lead (b ++ x :: y :: t)) (lead (b ++ y :: x :: t)) = 0 := by
        cases x <;> cases y <;> simp [lead_append,z,gap] at *
      rw [d]
      apply single hp fit h
      unfold arm
      apply prepend_swap
      simp only [↓reduceIte,guard_eq z hx,guard_eq z hy]
      simpa [List.append_assoc] using Swap.mk (b ++ [L] ++ copies o p) t x y ne
    · rw [lead_append,lead_append,if_neg z,if_neg z,show ∀ m, gap m m = 0 from
          fun m => by simp [gap]]
      apply single hp fit h
      unfold arm
      apply prepend_swap
      simp only [↓reduceIte,guard_append z]
      exact .mk _ _ _ _ ne

/-- A free cut also works, at no extra cost. In either case the
trailing variation is preserved exactly. -/
theorem lift_edge (hp : p ∉ K) (hs : p+1 ∉ K) (fit : Fits K g a)
    (h : edges K u v) : ∃ m i, m ≤ 1 + gap (lead u) (lead v) ∧
    Trace K (arm p g a u) (arm p g a v) m i (gap (trail u) (trail v)) := by
  cases g with
  | true =>
    obtain ⟨i,d⟩ := guarded_edge hp hs fit h
    exact ⟨_,_,le_rfl,d⟩
  | false =>
    obtain ⟨i,d⟩ := single hp fit h (prepend_swap a h.2.2)
    exact ⟨1,i,by omega,d⟩

end Collar
