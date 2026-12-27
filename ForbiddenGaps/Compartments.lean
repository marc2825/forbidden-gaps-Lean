import ForbiddenGaps.PrefixDistance
import ForbiddenGaps.Terminal

/-!
# Slot restrictions, singleton bands and compartment totals

Paper I, Proposition 2.2. Once the skeleton is fixed, the forbidden set J i
can be chosen independently for each slot. Free slots have the empty set.
We use half-open intervals [p,r), including the case p = r between consecutive
tight slots. A compartment contains no tight slot in its interior or at p.
-/
namespace Compartments
open Words Words.Letter Gaps Slides PrefixDistance

/-- A path of exactly n edges of relation E, including the zero-edge path. -/
inductive Steps {α : Type*} (E : α → α → Prop) : α → α → ℕ → Prop where
  | nil (u) : Steps E u u 0
  | cons {u v w n} : E u v → Steps E v w n → Steps E u w (n+1)

/-- Edge inclusion preserves the length of any path. -/
theorem Steps.mono {α : Type*} {E F : α → α → Prop} {u v : α} {n : ℕ}
    (h : Steps E u v n) (inc : ∀ a b, E a b → F a b) : Steps F u v n := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (inc _ _ e) ih

/-- Forgetting length gives ordinary reachability. -/
theorem Steps.reach {α : Type*} {E : α → α → Prop} {u v : α} {n : ℕ}
    (h : Steps E u v n) : Relation.ReflTransGen E u v := by
  induction h with
  | nil => exact .refl
  | cons e _ ih => exact .head e ih

/-- Every finite reachability witness has a length. -/
theorem steps_of_reach {α : Type*} {E : α → α → Prop} {u v : α}
    (h : Relation.ReflTransGen E u v) : ∃ n, Steps E u v n := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0,.nil _⟩
  | head e _ ih =>
    obtain ⟨n,t⟩ := ih
    exact ⟨_,.cons e t⟩

abbrev Rules := ℕ → Set ℕ

/-- The current gap must be allowed in each slot. Rules outside the skeleton
are empty in applications. -/
def Legal (J : Rules) (u : Word) := ∀ i, gz u i ∉ J i

/-- An isolated allowed value has neither a successor nor a predecessor
in its band, with no predecessor test at zero. -/
def Isolated (K : Set ℕ) (a : ℕ) :=
  a ∉ K ∧ (a = 0 ∨ a - 1 ∈ K) ∧ a + 1 ∈ K

/-- The singleton slots of u, evaluated with the rules of its skeleton. -/
def Tight (J : Rules) (u : Word) (i : ℕ) := Isolated (J i) (gz u i)

/-- [p,r) is a maximal run of nontight slots among 0,...,m. An empty run
has the tautological load equality and can be included without restriction. -/
def Block (T : ℕ → Prop) (m p r : ℕ) :=
  p ≤ r ∧ r ≤ m+1 ∧ (p = 0 ∨ ∃ i, p = i+1 ∧ T i) ∧
    (r = m+1 ∨ T r) ∧ ∀ i, p ≤ i → i < r → ¬ T i

/-- Equality of compartment loads, tested only on actual compartments. -/
def Totals (T : ℕ → Prop) (u v : Word) :=
  ∀ p r, Block T (skeleton u).length p r →
    ∑ i ∈ Finset.Ico p r, gz u i = ∑ i ∈ Finset.Ico p r, gz v i

/-- Band agreement is automatic on free slots. -/
def Bands (J : Rules) (u v : Word) := ∀ i, SameBand (J i) (gz u i) (gz v i)

/-- A slide with admissible endpoints under the fixed slot rules. -/
def EdgeJ (J : Rules) (u v : Word) := Legal J u ∧ Legal J v ∧ Slide u v

variable {J : Rules} {K : Set ℕ} {u v w : Word} {i j a b n : ℕ}

/-- An isolated gap has no distinct value in its band. -/
theorem pinned (h : Isolated K a) (hs : SameBand K a b) : a = b := by
  obtain ⟨_,hl,hr⟩ := h
  rcases lt_trichotomy a b with lt|eq|gt
  · exact absurd hr (hs (a+1) (by omega) (by omega))
  · exact eq
  · exact absurd (hl.resolve_left (by omega)) (hs (a-1) (by omega) (by omega))

/-- A compartment equality propagates a prefix equality to its other end. -/
theorem at_boundary (hb : Bands J u v) (ht : Totals (Tight J u) u v)
    (r : ℕ) (hr : r ≤ (skeleton u).length+1)
    (he : r = (skeleton u).length+1 ∨ Tight J u r) : pre u r = pre v r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have previous : ∃ p, p ≤ r ∧ (p = 0 ∨ ∃ i, p = i+1 ∧ Tight J u i) ∧
        (∀ i, p ≤ i → i < r → ¬ Tight J u i) ∧ pre u p = pre v p := by
      by_cases any : ∃ i, i ≤ r ∧ i < r ∧ Tight J u i
      · obtain ⟨_,l,_,⟨lt,tl⟩,last⟩ := Terminal.ends r any
        refine ⟨l+1,lt,.inr ⟨l,rfl,tl⟩,?_,?_⟩
        · intro k hk kt tk
          have := (last k kt.le ⟨kt,tk⟩).2
          omega
        · have hp := ih l lt (by omega) (.inr tl)
          simp only [pre,Finset.sum_range_succ] at hp ⊢
          rw [hp,pinned tl (hb l)]
      · exact ⟨0,by omega,.inl rfl,fun i _ hi h => any ⟨i,hi.le,hi,h⟩,by simp [pre]⟩
    obtain ⟨p,le,hp,inside,start⟩ := previous
    have eq := ht p r ⟨le,hr,hp,he,inside⟩
    unfold pre at start ⊢
    rw [← Finset.sum_range_add_sum_Ico (gz u) le,
      ← Finset.sum_range_add_sum_Ico (gz v) le,start,eq]

/-- Equality on all compartments already implies equality of total vacancy counts. -/
theorem vacancy_count (hs : skeleton u = skeleton v) (hb : Bands J u v)
    (ht : Totals (Tight J u) u v) : u.count o = v.count o := by
  have h := at_boundary hb ht _ le_rfl (.inl rfl)
  rwa [pre_length,hs,pre_length] at h

/-- Equal prefixes on both sides of the tight slots and at the end give
equal loads on each intervening compartment. -/
theorem totals_of_prefix {T : ℕ → Prop}
    (he : pre u ((skeleton u).length+1) = pre v ((skeleton u).length+1))
    (ht : ∀ i, T i → pre u i = pre v i ∧ pre u (i+1) = pre v (i+1)) :
    Totals T u v := by
  rintro p r ⟨le,_,hp,hr,_⟩
  have start : pre u p = pre v p := by
    rcases hp with rfl | ⟨i,rfl,ti⟩
    · simp [pre]
    · exact (ht i ti).2
  have finish : pre u r = pre v r := by
    rcases hr with rfl | tr
    · exact he
    · exact (ht r tr).1
  unfold pre at start finish
  rw [← Finset.sum_range_add_sum_Ico (gz u) le,
    ← Finset.sum_range_add_sum_Ico (gz v) le,start] at finish
  exact Nat.add_left_cancel finish

/-- A single legal slide cannot jump over a forbidden gap. -/
theorem edge_bands (e : EdgeJ J u v) : Bands J u v := by
  obtain ⟨a,b,s⟩ := e
  intro i
  apply SameBand.of_close (a i) (b i)
  obtain ⟨_,h|h⟩ := transfer_of_slide s
  · exact h.close i
  · exact (h.close i).symm

/-- At a singleton slot, a slide fixes the prefixes on both sides. -/
theorem transfer_stationary {f g : ℕ → ℕ} (h : Transfer f g j) (eq : f i = g i) :
    (∑ k ∈ Finset.range i, f k) = ∑ k ∈ Finset.range i, g k := by
  apply h.sum_range
  intro hi
  subst i
  have := h.at_right
  omega

/-- A legal path preserves bands and all prefixes before singleton slots. -/
theorem conserved (hu : Legal J u) (h : Steps (EdgeJ J) u v n) :
    skeleton u = skeleton v ∧ u.count o = v.count o ∧ Bands J u v ∧
      ∀ i, Tight J u i → pre u i = pre v i := by
  induction h with
  | nil => exact ⟨rfl,rfl,fun i => SameBand.refl (hu i),fun _ _ => rfl⟩
  | @cons u w v n e _ ih =>
    obtain ⟨s,c,band,fix⟩ := ih e.2.1
    have first := edge_bands e
    refine ⟨(Zero.skeleton_slide e.2.2).trans s,
      ((swap_iff.mpr (.inl e.2.2)).count_eq o).trans c,fun i => (first i).trans (band i),?_⟩
    intro i ti
    have eq := pinned ti (first i)
    have tw : Tight J w i := by unfold Tight; rw [← eq]; exact ti
    apply Eq.trans _ (fix i tw)
    obtain ⟨_,tr|tr⟩ := transfer_of_slide e.2.2
    · exact transfer_stationary tr eq
    · exact (transfer_stationary tr eq.symm).symm

/-- Necessity of all three invariants for independent slot rules. -/
theorem necessary (hu : Legal J u) (h : Steps (EdgeJ J) u v n) :
    skeleton u = skeleton v ∧ Bands J u v ∧ Totals (Tight J u) u v := by
  obtain ⟨s,c,band,fix⟩ := conserved hu h
  refine ⟨s,band,totals_of_prefix ?_ ?_⟩
  · rw [pre_length,s,pre_length,c]
  · intro i ti
    refine ⟨fix i ti,?_⟩
    have hp := fix i ti
    simp only [pre,Finset.sum_range_succ] at hp ⊢
    rw [hp,pinned ti (band i)]

end Compartments
