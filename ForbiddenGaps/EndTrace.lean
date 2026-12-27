import ForbiddenGaps.FrontCost

/-!
# Exact variation of the two end gaps, Paper II, Lemma 4.3
-/
namespace Collar
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

/-- A walk of n edges with successive absolute changes summing to l at
the leading end and r at the trailing end. Repeated visits count again. -/
inductive Trace (K : Set ℕ) : Word → Word → ℕ → ℕ → ℕ → Prop
  | nil (u) : Trace K u u 0 0 0
  | one {u v} : edges K u v → Trace K u v 1 (gap (lead u) (lead v)) (gap (trail u) (trail v))
  | join {u v w n m i j l r} : Trace K u v n i j → Trace K v w m l r →
      Trace K u w (n+m) (i+l) (j+r)

/-- Forget both counters without changing the path length. -/
theorem Trace.steps (h : Trace K u v n l r) : Steps (edges K) u v n := by
  induction h with
  | nil => exact .nil _
  | one g => exact .cons g (.nil _)
  | join _ _ x y => exact x.join y

/-- Every path gives a trace. -/
theorem record (h : Steps (edges K) u v n) : ∃ l r, Trace K u v n l r := by
  induction h with
  | nil => exact ⟨0,0,.nil _⟩
  | @cons x y z m g _ ih =>
    obtain ⟨l,r,t⟩ := ih
    rw [Nat.add_comm m 1]
    exact ⟨_,_,(Trace.one g).join t⟩

/-- Traces conserve all letter counts. -/
theorem Trace.perm (h : Trace K u v n l r) : u.Perm v := by
  induction h with
  | nil => exact .refl _
  | one g => exact g.2.2.perm
  | join _ _ x y => exact x.trans y

/-- Reversing a walk preserves both variation counters. -/
theorem Trace.symm (h : Trace K u v n l r) : Trace K v u n l r := by
  induction h with
  | nil => exact .nil _
  | one g =>
    have eq (x y : ℕ) : gap x y = gap y x := by unfold gap; omega
    rw [eq (lead _) _,eq (trail _) _]
    exact .one g.symm
  | join _ _ x y => simpa only [Nat.add_comm] using y.join x

/-- Reflection exchanges the two end gaps. -/
theorem mirror_gaps (w : Word) : lead (sigma w) = trail w ∧ trail (sigma w) = lead w := by
  have h (a : Word) : lead (a.map swapLR) = lead a := by
    induction a with
    | nil => rfl
    | cons x a ih => cases x <;> simp [ih]
  simp only [sigma,trail,← List.map_reverse,List.reverse_reverse,h,and_self]

/-- Reflection exchanges the accumulated variations as well. -/
theorem Trace.mirror (h : Trace K u v n l r) :
    Trace K (sigma u) (sigma v) n r l := by
  induction h with
  | nil => exact .nil _
  | @one u v g =>
    have e := Trace.one (edge_sigma.mpr g)
    rwa [(mirror_gaps u).1,(mirror_gaps v).1,(mirror_gaps u).2,(mirror_gaps v).2] at e
  | join _ _ x y => exact x.join y

/-- Only the excess length and the two first-occurrence displacements
can pay for changes in the leading gap. -/
theorem Trace.charge (h : Trace K u v n l r) :
    distance Swap u v + l ≤ n + front u v := by
  induction h with
  | nil u =>
    have z := (shortest (List.Perm.refl u)).2 _ (.nil _)
    omega
  | one g =>
    have d := (shortest g.2.2.perm).2 _ (.cons g.2.2 (.nil _))
    exact Nat.add_le_add d (leading_charge g.2.2)
  | join x y a b =>
    have z := front_triangle x.perm y.perm
    omega

/-- Both end counters are bounded individually by the path excess plus
twice the number of vacancies. No particle count restriction is needed. -/
theorem Trace.variation (h : Trace K u v n l r) :
    distance Swap u v + l ≤ n + 2*u.count o ∧
    distance Swap u v + r ≤ n + 2*u.count o := by
  refine ⟨h.charge.trans (Nat.add_le_add_left (front_le h.perm) _),?_⟩
  have d := h.mirror.charge.trans (Nat.add_le_add_left (front_le h.mirror.perm) _)
  rwa [reflect_distance h.perm,count_sigma_o] at d

end Collar
