import ForbiddenGaps.HighDistance

/-!
# Exact metrics and attained maxima on main components (Paper II)

The metric is used on reachable pairs only. We prove existence of the two
maxima with the actual word graph and integer subtraction. In particular
a negative witness for the diameter excess is not silently truncated.
-/
namespace Metrics
open Words Words.Letter Compartments Classification Counting
variable {K : Set ℕ} {u v w : Word} {a b c n i : ℕ}
  {E : Word → Word → Prop}

/-- Least path length, extended by zero off the reachable pairs. -/
noncomputable def distance (E : Word → Word → Prop) (u v : Word) : ℕ := by
  classical
  exact if h : ∃ n, Steps E u v n then Nat.find h else 0

/-- The edge relation in the induced graph. -/
abbrev edges (K : Set ℕ) := Edge (Admissible K)

/-- On the domain of a supplied path the distance is attained and minimal. -/
theorem exact_of_steps (p : Steps E u v i) :
    OneRight.Exact E u v (distance E u v) := by
  classical
  have h : ∃ n, Steps E u v n := ⟨i,p⟩
  rw [distance,dif_pos h]
  exact ⟨Nat.find_spec h,fun _ t => Nat.find_min' h t⟩

/-- An exact distance certificate determines the metric uniquely. -/
theorem distance_eq (e : OneRight.Exact E u v i) : distance E u v = i := by
  have m := exact_of_steps e.1
  exact Nat.le_antisymm (m.2 _ e.1) (e.2 _ m.1)

/-- A reachability certificate has a finite path length. -/
theorem steps_exist (p : Relation.ReflTransGen E u v) : ∃ n, Steps E u v n := by
  induction p with
  | refl => exact ⟨0,.nil _⟩
  | tail _ e ih =>
    obtain ⟨k,h⟩ := ih
    exact ⟨k+1,h.join (.cons e (.nil _))⟩

/-- The fixed-content main pairs on which we measure the diameter. -/
def Pair (K : Set ℕ) (a b c : ℕ) (p : Word × Word) :=
  Content a b c p.1 ∧ Main K p.1 ∧ Main K p.2 ∧ p.1.Perm p.2

/-- Main pairs of length n over all contents. -/
def AtLength (K : Set ℕ) (n : ℕ) (p : Word × Word) :=
  p.1.length = n ∧ Main K p.1 ∧ Main K p.2 ∧ p.1.Perm p.2

/-- The number of pairs of unlike letters. -/
def B (a b c : ℕ) := a*b + b*c + c*a

/-- The two distances of a main pair are simultaneously attained. -/
theorem pair_exact (h0 : 0 ∉ K) (hu : Main K u) (hv : Main K v) (perm : u.Perm v) :
    OneRight.Exact (edges K) u v (distance (edges K) u v) ∧
    OneRight.Exact Swap u v (distance Swap u v) := by
  have p := (component (x := .main) h0 hu.1 hv.1 perm hu).mpr hv
  obtain ⟨_,s⟩ := steps_exist p
  exact ⟨exact_of_steps s,exact_of_steps (s.mono (fun _ _ e => e.2.2))⟩

/-- The length of a fixed-content word. -/
theorem word_length (con : Content a b c u) : u.length = a+b+c := by
  rw [← three_counts,con.1,con.2.1,con.2.2]

/-- All pairs of length n come from a finite alphabet, without any bound
on gaps assumed in advance. -/
theorem finite_pairs (n : ℕ) (P : Word × Word → Prop)
    (lengths : ∀ p, P p → p.1.length = n ∧ p.2.length = n) : {p | P p}.Finite := by
  have f : {w : Word | w.length = n}.Finite := by
    clear lengths
    induction n with
    | zero => simp
    | succ n ih =>
      apply (((ih.image (List.cons L)).union (ih.image (List.cons o))).union
        (ih.image (List.cons R))).subset
      rintro (_|⟨x,t⟩) h
      · simp at h
      · have len : t.length = n := Nat.succ.inj h
        cases x
        · exact .inl (.inl ⟨t,len,rfl⟩)
        · exact .inl (.inr ⟨t,len,rfl⟩)
        · exact .inr ⟨t,len,rfl⟩
  apply (f.toFinset ×ˢ f.toFinset).finite_toSet.subset
  intro p h
  simp only [Finset.mem_coe,Finset.mem_product,Set.Finite.mem_toFinset,Set.mem_setOf_eq]
  exact lengths p h

/-- A maximum over words is attained by an actual pair. -/
def Peak {α : Type} [LE α] (P : Word × Word → Prop) (f : Word × Word → α) (d : α) :=
  (∃ p, P p ∧ f p = d) ∧ ∀ p, P p → f p ≤ d

/-- Finite, inhabited domains admit a maximum. -/
theorem peak_exists {α : Type} [LinearOrder α] {P : Word × Word → Prop}
    (fin : {p | P p}.Finite) (wit : ∃ p, P p) (f : Word × Word → α) : ∃ d, Peak P f d := by
  classical
  obtain ⟨p,hp⟩ := wit
  have mem (x) : x ∈ fin.toFinset ↔ P x := fin.mem_toFinset
  obtain ⟨x,hx,maxi⟩ := Finset.exists_max_image fin.toFinset f ⟨p,(mem p).mpr hp⟩
  exact ⟨_,⟨x,(mem x).mp hx,rfl⟩,fun y hy => maxi y ((mem y).mpr hy)⟩

end Metrics
