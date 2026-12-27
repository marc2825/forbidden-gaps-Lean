import ForbiddenGaps.Compartments

/-!
# Shortest slides with independent forbidden sets

Temporarily relax a singleton band to the nonnegative integers. Instead of
moving that load, fix its two adjacent prefixes to their target values.
Loads.progress moves only a prefix that differs from its target. This proves
that every intermediate word satisfies the original rules, even when there
are consecutive singleton slots or a band is unbounded.
-/
namespace Compartments
open Words Words.Letter Gaps Slides PrefixDistance

variable {J : Rules} {K : Set ℕ} {u v w : Word} {i j a b n : ℕ} {x y : Loads.Profile}

/-- The allowed interval of a loose slot. Tight slots are relaxed only
inside the auxiliary interval problem. -/
def interval (J : Rules) (u : Word) : Loads.Intervals :=
  fun i z => 0 ≤ z ∧ (¬ Tight J u i → SameBand (J i) (gz u i) z.toNat)

/-- Agreement at the two prefixes incident to every singleton slot. -/
def Fixed (T : ℕ → Prop) (x y : Loads.Profile) :=
  ∀ i, T i → x i = y i ∧ x (i+1) = y (i+1)

/-- Every loose band has room in at least one direction. -/
theorem room (ha : a ∉ K) (hl : ¬ Isolated K a) :
    a+1 ∉ K ∨ (0 < a ∧ a-1 ∉ K) := by
  by_cases h : a+1 ∈ K
  · right
    exact ⟨Nat.pos_of_ne_zero (fun e => hl ⟨ha,.inl e,h⟩),
      fun e => hl ⟨ha,.inr e,h⟩⟩
  · exact .inl h

/-- The auxiliary intervals meet all the hypotheses of the load lemma. -/
theorem interval_band (hu : Legal J u) (i : ℕ) : Loads.Band (interval J u i) := by
  have base : interval J u i (gz u i) :=
    ⟨by omega, fun _ => by simpa using SameBand.refl (hu i)⟩
  refine ⟨fun _ h => h.1,?_,?_⟩
  · by_cases ht : Tight J u i
    · exact ⟨0,1,⟨by decide,fun h => absurd ht h⟩,⟨by decide,fun h => absurd ht h⟩,by decide⟩
    rcases room (hu i) ht with up|⟨pos,dn⟩
    · exact ⟨_,↑(gz u i)+1,base,⟨by omega,fun _ =>
        SameBand.of_close (hu i) (by simpa using up) (by omega)⟩,by omega⟩
    · refine ⟨↑(gz u i)-1,_,⟨by omega,fun _ => ?_⟩,base,by omega⟩
      rw [show ((gz u i : ℤ)-1).toNat = gz u i-1 by omega]
      exact SameBand.of_close (hu i) dn (by omega)
  · rintro a b c ⟨ha,ba⟩ ⟨hb,bb⟩ ac cb
    refine ⟨by omega,?_⟩
    intro loose k lo hi
    by_cases h : k ≤ gz u i
    · exact ba loose k (by omega) (by omega)
    · exact bb loose k (by omega) (by omega)

/-- Replacing a profile by the word that it encodes recovers each of its
gap sizes, up to the last slot of the given skeleton. -/
theorem gap_render (s : Word) (hs : o ∉ s) (x : Loads.Profile) (j k : ℕ)
    (hk : k ≤ s.length) :
    gz (render s x j) k = (Loads.load x (j+k)).toNat := by
  induction s generalizing j k with
  | nil =>
    have : k = 0 := by simpa using hk
    simp [this,render,gz,gaps_replicate]
  | cons p s ih =>
    simp only [List.mem_cons,not_or] at hs
    simp only [gz,render,gaps_replicate_append _ p (Ne.symm hs.1)]
    cases k with
    | zero => simp
    | succ k =>
      rw [List.getElem?_cons_succ, show j+k.succ = j+1+k by omega]
      exact ih hs.2 _ _ (Nat.le_of_succ_le_succ hk)

/-- Reading a profile inserts only vacancies. -/
theorem skeleton_render (s : Word) (hs : o ∉ s) (x : Loads.Profile) (j : ℕ) :
    skeleton (render s x j) = s := by
  induction s generalizing j with
  | nil => simpa [render] using skeleton_replicate_append (Loads.load x j).toNat []
  | cons p s ih =>
    simp only [List.mem_cons,not_or] at hs
    rw [render,skeleton_replicate_append]
    cases p <;> simp_all

/-- All slots beyond the last one have gap zero by convention. -/
theorem gap_tail (h : (skeleton u).length < i) : gz u i = 0 := by
  simp [gz,List.getElem?_eq_none (by rw [length_gaps]; exact h : (gaps u).length ≤ i)]

/-- Membership in the relaxed intervals implies nonnegativity. -/
theorem forget_intervals {m : ℕ} (h : Loads.Valid (interval J u) m b x) :
    Loads.Valid free m b x :=
  ⟨h.zero,h.tail,fun i le => (h.mem i le).1⟩

/-- Every relaxed profile satisfying the fixed prefix conditions encodes
an admissible word with the original skeleton. -/
theorem legal_render (hu : Legal J u) (hv : Legal J v)
    (hx : Loads.Valid (interval J u) (skeleton u).length b x)
    (fix : Fixed (Tight J u) x (profile v)) : Legal J (render (skeleton u) x 0) := by
  intro i
  by_cases le : i ≤ (skeleton u).length
  · rw [gap_render _ (o_not_mem_skeleton u) _ _ _ le,zero_add]
    by_cases ti : Tight J u i
    · obtain ⟨a,c⟩ := fix i ti
      have eq : Loads.load x i = Loads.load (profile v) i := by simp [Loads.load,a,c]
      rw [eq,load_profile,Int.toNat_natCast]
      exact hv i
    · exact (hx.mem i le).2 ti _ (min_le_right _ _) (le_max_right _ _)
  · rw [gap_tail (by rw [skeleton_render _ (o_not_mem_skeleton u)]; omega),
      ← gap_tail (lt_of_not_ge le)]
    exact hu i

/-- A unit move toward a target cannot disturb an already correct prefix. -/
theorem fixed_after {T : ℕ → Prop} {s : ℤ} (hf : Fixed T x y)
    (d : Loads.nearer s (x j) (y j)) : Fixed T (Loads.change x j s) y := by
  have keep (k : ℕ) (eq : x k = y k) : Loads.change x j s k = y k := by
    have ne : k ≠ j := by
      intro e
      subst k
      unfold Loads.nearer at d
      omega
    simp [Loads.change,ne,eq]
  exact fun i hi => ⟨keep _ (hf i hi).1,keep _ (hf i hi).2⟩

/-- A change of either sign between valid profiles is exactly one slide. -/
theorem slide_change (s : Word) (hs : o ∉ s) {t : ℤ}
    (hx : Loads.Valid free s.length b x)
    (hy : Loads.Valid free s.length b (Loads.change x j t))
    (hp : 0 < j) (hj : j ≤ s.length) (step : Loads.unitStep t) :
    Slide (render s x 0) (render s (Loads.change x j t) 0) := by
  rcases step with rfl|rfl
  · have undo : Loads.change (Loads.change x j 1) j (-1) = x := by
      funext i
      by_cases h : i = j <;> simp [Loads.change,h]
    have back := down s hs hy (j := j) (by rw [undo]; exact hx) hp hj
    rw [undo] at back
    exact back.symm
  · exact down s hs hx hy hp hj

/-- Follow only discrepancy-decreasing steps. The induction invariant
enforces the singleton gaps at every intermediate word. -/
theorem shortest_aux (hu : Legal J u) (hv : Legal J v)
    (hy : Loads.Valid (interval J u) (skeleton u).length b (profile v))
    (n : ℕ) (x : Loads.Profile)
    (hx : Loads.Valid (interval J u) (skeleton u).length b x)
    (hf : Fixed (Tight J u) x (profile v))
    (cost : Loads.cost x (profile v) (skeleton u).length = n) :
    Steps (EdgeJ J) (render (skeleton u) x 0) (render (skeleton u) (profile v) 0) n := by
  have bands := fun i (_ : i ≤ (skeleton u).length) => interval_band hu i
  induction n generalizing x with
  | zero =>
    by_cases h : x = profile v
    · rw [h]; exact .nil _
    obtain ⟨j,t,hj,hm,d,_⟩ := Loads.progress bands hx hy h
    have := Loads.oneTerm x (profile v) t hj hm
    unfold Loads.nearer at d
    omega
  | succ n ih =>
    have ne : x ≠ profile v := by
      intro h
      subst x
      have := Loads.lower (Loads.Route.stay hy)
      omega
    obtain ⟨j,t,hj,hm,d,hz⟩ := Loads.progress bands hx hy ne
    have next := fixed_after hf d
    have dec := Loads.oneTerm x (profile v) t hj hm
    unfold Loads.nearer at d
    exact .cons ⟨legal_render hu hv hx hf,legal_render hu hv hz next,
      slide_change _ (o_not_mem_skeleton u) (forget_intervals hx) (forget_intervals hz)
        hj hm (by unfold Loads.unitStep; omega)⟩ (ih _ hz next (by omega))

/-- Sufficiency with attainment of the ambient lower bound. No count
assumption is needed because the last compartment gives the total. -/
theorem shortest (hu : Legal J u) (hv : Legal J v) (hs : skeleton u = skeleton v)
    (hb : Bands J u v) (ht : Totals (Tight J u) u v) :
    Steps (EdgeJ J) u v (discrepancy u v) := by
  have hx : Loads.Valid (interval J u) (skeleton u).length (u.count o) (profile u) := by
    refine ⟨(valid u).zero,(valid u).tail,fun i _ => ?_⟩
    rw [load_profile,interval]
    exact ⟨by omega,fun _ => by simpa using SameBand.refl (hu i)⟩
  have hy : Loads.Valid (interval J u) (skeleton u).length (u.count o) (profile v) := by
    refine ⟨(valid v).zero,?_,fun i _ => ?_⟩
    · rw [hs,vacancy_count hs hb ht]
      exact (valid v).tail
    · rw [load_profile,interval]
      exact ⟨by omega,fun _ => by simpa using hb i⟩
  have hf : Fixed (Tight J u) (profile u) (profile v) := by
    intro i ti
    by_cases h : i ≤ (skeleton u).length
    · have atI := at_boundary hb ht i (by omega) (.inr ti)
      have next : pre u (i+1) = pre v (i+1) := by
        simp only [pre,Finset.sum_range_succ] at atI ⊢
        rw [atI,pinned ti (hb i)]
      simp only [profile,atI,next, and_self]
    · exact ⟨(hx.tail i (by omega)).trans (hy.tail i (by omega)).symm,
        (hx.tail _ (by omega)).trans (hy.tail _ (by omega)).symm⟩
  have path := shortest_aux hu hv hy _ _ hx hf rfl
  rw [render_profile,hs,render_profile,← hs] at path
  exact path

end Compartments
