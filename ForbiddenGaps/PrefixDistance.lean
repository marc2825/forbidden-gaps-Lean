import ForbiddenGaps.Loads
import ForbiddenGaps.Slides

/-!
Paper I, equation (4), three-letter model, and Paper II, equation (2).
A fixed skeleton admits an unrestricted shortest path consisting
of slides alone. Intermediate words in the lower bound may have any skeleton.
Added in version 0.2.1, using the profiles and transfers of the 0.2.0 baseline.
-/
namespace PrefixDistance
open Words Words.Letter Gaps Slides

/-- An unrestricted path with exactly n adjacent exchanges of distinct letters. -/
inductive Walk : Word → Word → ℕ → Prop where
  | nil (w) : Walk w w 0
  | cons {u v w n} : Swap u v → Walk v w n → Walk u w (n+1)

/-- A path consisting entirely of particle-vacancy exchanges. -/
inductive BySlides : Word → Word → ℕ → Prop where
  | nil (w) : BySlides w w 0
  | cons {u v w n} : Slide u v → BySlides v w n → BySlides u w (n+1)

variable {u v w : Word} {n m b i j : ℕ} {x y : Loads.Profile}

/-- Forgetting the move types preserves path length. -/
theorem forget (h : BySlides u v n) : Walk u v n := by
  induction h with
  | nil => exact .nil _
  | cons s _ ih => exact .cons (swap_iff.mpr (.inl s)) ih

/-- Prefix i counts vacancies strictly before particle i for 1 ≤ i ≤ m. -/
def profile (w : Word) (i : ℕ) : ℤ := pre w i

/-- The discrepancy in the paper, summing the m interior prefix differences. -/
def discrepancy (u v : Word) := Loads.cost (profile u) (profile v) (skeleton u).length

/-- A transfer from slot j to j+1 decreases exactly prefix j+1. -/
theorem transferred (h : Transfer (gz u) (gz v) j) :
    profile v = Loads.change (profile u) (j+1) (-1) := by
  funext t
  by_cases eq : t = j+1
  · subst t
    have he := h.sum_range (show j ≠ j+1 by omega)
    have hj := h.at_left
    simp only [Loads.change, if_pos, profile, pre, Finset.sum_range_succ]
    omega
  · simp only [Loads.change, if_neg eq, profile, pre, h.sum_range eq]

/-- Either orientation of a transfer changes the cost to any target by at most one. -/
theorem one_change (m i : ℕ) (hi : 0 < i) (x y : Loads.Profile) :
    let a := Loads.cost x y m
    let b := Loads.cost (Loads.change x i (-1)) y m
    a ≤ b + 1 ∧ b ≤ a + 1 := by
  dsimp
  by_cases h : i ≤ m
  · have he := Loads.oneTerm x y (-1) hi h
    omega
  · rw [Loads.earlier x y (-1) (show m < i by omega)]
    omega

/-- Flips leave all gaps unchanged, including the two exterior gaps. -/
theorem flip_profile (h : Words.Flip u v) : profile u = profile v := by
  have hg : gaps u = gaps v := by
    obtain ⟨a,b,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h <;>
      rw [Flip.gaps_flip a b L R (by decide) (by decide),
          Flip.gaps_flip a b R L (by decide) (by decide)]
  funext i
  simp only [profile,pre,gz,hg]

/-- Lower bound for *every* unrestricted path, including detours through flips. -/
theorem lower (h : Walk u v n) (m : ℕ) :
    Loads.cost (profile u) (profile v) m ≤ n := by
  induction h with
  | nil w =>
    induction m with
    | zero => simp [Loads.cost]
    | succ k ih => simpa [Loads.cost] using ih
  | @cons u w v k step _ ih =>
    rcases swap_iff.mp step with hs|hf
    · obtain ⟨j,hj|hj⟩ := transfer_of_slide hs
      · rw [transferred hj] at ih
        exact (one_change m (j+1) (by omega) (profile u) (profile v)).1.trans
          (Nat.add_le_add_right ih 1)
      · rw [transferred hj]
        exact (one_change m (j+1) (by omega) (profile w) (profile v)).2.trans
          (Nat.add_le_add_right ih 1)
    · rw [flip_profile hf]
      omega

/-- Each prefix increment is its actual gap, with zeros beyond the word. -/
theorem load_profile (w : Word) (i : ℕ) : Loads.load (profile w) i = (gz w i : ℤ) := by
  simp [Loads.load,profile,pre,Finset.sum_range_succ]

/-- In the unrestricted graph, every gap may be any nonnegative integer. -/
def free : Loads.Intervals := fun _ z => 0 ≤ z

/-- Unrestricted intervals satisfy the hypotheses of Paper I, Lemma 2.1. -/
theorem free_band (i : ℕ) : Loads.Band (free i) :=
  ⟨fun _ h => h, ⟨0,1,le_rfl,by unfold free; omega,by decide⟩,fun _ _ _ h _ h' _ => le_trans h h'⟩

/-- The cumulative profile has fixed boundary values and nonnegative loads. -/
theorem valid (w : Word) :
    Loads.Valid free (skeleton w).length (w.count o) (profile w) := by
  refine ⟨by simp [profile,pre],?_,fun i _ => ?_⟩
  · intro t ht
    have eq : pre w t = w.count o := by
      rw [← pre_length w]
      unfold pre
      rw [← Finset.sum_range_add_sum_Ico (gz w) (show (skeleton w).length + 1 ≤ t by omega)]
      have hzero : ∑ i ∈ Finset.Ico ((skeleton w).length + 1) t, gz w i = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        have hle := (Finset.mem_Ico.mp ha).1
        simp [gz,List.getElem?_eq_none (by rw [length_gaps]; exact hle : (gaps w).length ≤ a)]
      rw [hzero,add_zero]
    simp [profile,eq]
  · rw [load_profile]
    exact Int.natCast_nonneg _

/-- Read a skeleton beginning at gap i of a cumulative load profile. -/
def render : Word → Loads.Profile → ℕ → Word
  | [], x, i => List.replicate (Loads.load x i).toNat o
  | p :: s, x, i => List.replicate (Loads.load x i).toNat o ++ p :: render s x (i+1)

/-- Reading loads agrees with the gap decoder when all slots agree. -/
theorem render_decode (s : Word) (z : List ℕ) (x : Loads.Profile) (i : ℕ)
    (h : ∀ k, (Loads.load x (i+k)).toNat = (z[k]?).getD 0) :
    render s x i = decode s z := by
  induction s generalizing i z with
  | nil => cases z <;> simp [render, decode, show (Loads.load x i).toNat = _ from h 0]
  | cons p s ih =>
    have ih' : render s x (i+1) = decode s z.tail := by
      apply ih
      intro k
      rw [show i+1+k=i+(k+1) by omega,h]
      cases z <;> simp
    rw [render,decode,ih']
    have h0 := h 0
    cases z <;> simp_all only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_nil,
      Option.getD_some, Option.getD_none, List.headD_cons, List.headD_nil]

/-- Decoding a word's cumulative profile recovers the word. -/
theorem render_profile (w : Word) : render (skeleton w) (profile w) 0 = w := by
  refine (render_decode _ (gaps w) _ _ ?_).trans (decode_coords w)
  intro k
  simp [load_profile,gz]

/-- Changes to earlier prefixes do not affect the unread suffix. -/
theorem render_tail (s : Word) (x : Loads.Profile) (i j : ℕ) (h : j < i) :
    render s (Loads.change x j (-1)) i = render s x i := by
  induction s generalizing i with
  | nil => simp [render,Loads.load,Loads.change,ne_of_gt h,show i+1 ≠ j by omega]
  | cons p s ih =>
    rw [render,render,ih _ (by omega)]
    simp [Loads.load,Loads.change,ne_of_gt h,show i+1 ≠ j by omega]

/-- The suffix at the decreased prefix gains a leading vacancy. -/
theorem render_gain (s : Word) (x : Loads.Profile) (j : ℕ) (h : 0 ≤ Loads.load x j) :
    render s (Loads.change x j (-1)) j = o :: render s x j := by
  have h' : (Loads.load (Loads.change x j (-1)) j).toNat = (Loads.load x j).toNat + 1 := by
    simp only [Loads.load, Loads.change, if_neg (show j+1 ≠ j by omega), if_pos] at *
    omega
  cases s <;> simp [render,h',List.replicate_succ,render_tail _ _ (j+1) j (by omega)]

/-- Prefixing both words preserves the same slide. -/
theorem slide_append (a : Word) (h : Slide u v) : Slide (a++u) (a++v) := by
  obtain ⟨b,c,p,hp,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact ⟨a++b,c,p,hp,Or.inl (by simp)⟩
  · exact ⟨a++b,c,p,hp,Or.inr (by simp)⟩

/-- Lowering internal prefix j by one slides particle j one place to the left. -/
theorem render_step (s : Word) (hs : o ∉ s) (x : Loads.Profile)
    (j : ℕ) (hp : 0 < j) (hl : 0 < Loads.load x (j-1)) (hr : 0 ≤ Loads.load x j)
    (i : ℕ) (h : i < j) (le : j ≤ i + s.length) :
    Slide (render s x i) (render s (Loads.change x j (-1)) i) := by
  induction s generalizing i with
  | nil => simp at le; omega
  | cons p s ih =>
    simp only [List.mem_cons,not_or] at hs
    simp only [List.length_cons] at le
    rw [render,render]
    by_cases e : j = i+1
    · subst j
      rw [render_gain _ _ _ hr]
      have step : (Loads.load x i).toNat =
          (Loads.load (Loads.change x (i+1) (-1)) i).toNat + 1 := by
        simp [Loads.load,Loads.change] at hl ⊢
        omega
      rw [step,List.replicate_succ']
      exact ⟨_, _, p, Ne.symm hs.1, Or.inl ⟨by simp, rfl⟩⟩
    · have same : Loads.load (Loads.change x j (-1)) i = Loads.load x i := by
        simp [Loads.load,Loads.change,ne_of_lt h,Ne.symm e]
      rw [same]
      apply slide_append
      exact slide_append [p] (ih hs.2 (i+1) (by omega) (by omega))

/-- Every point at the beginning of an interval route is valid. -/
theorem head_valid (r : Loads.Route free m b x y n) : Loads.Valid free m b x := by
  cases r with
  | stay h => exact h
  | step h _ _ _ _ => exact h

/-- When both load profiles are valid, a decrease gives a legal unrestricted slide. -/
theorem down (s : Word) (hs : o ∉ s) (hx : Loads.Valid free s.length b x)
    (hy : Loads.Valid free s.length b (Loads.change x j (-1))) (hp : 0 < j) (hj : j ≤ s.length) :
    Slide (render s x 0) (render s (Loads.change x j (-1)) 0) := by
  apply render_step s hs x j hp _ (hx.mem j hj) 0 hp (by omega)
  have h : 0 ≤ Loads.load (Loads.change x j (-1)) (j-1) := hy.mem _ (by omega)
  simp only [Loads.load,Loads.change,Nat.sub_add_cancel hp,if_pos,
    if_neg (show j-1 ≠ j by omega)] at h ⊢
  omega

/-- A route of length n lifts to exactly n unrestricted slides. -/
theorem lift_route (s : Word) (hs : o ∉ s) (r : Loads.Route free s.length b x y n) :
    BySlides (render s x 0) (render s y 0) n := by
  induction r with
  | stay => exact .nil _
  | @step x y j t k hx hp hj step tail ih =>
    have hv := head_valid tail
    apply BySlides.cons _ ih
    rcases step with rfl|rfl
    · have undo : Loads.change (Loads.change x j 1) j (-1) = x := by
        funext i
        by_cases h : i = j <;> simp [Loads.change,h]
      have back := down s hs hv (j := j) (by rw [undo]; exact hx) hp hj
      rw [undo] at back
      exact back.symm
    · exact down s hs hx hv hp hj

/-- Fixed-skeleton distance formula. Equal vacancy counts and equal skeletons
suffice. The exhibited path uses slides. Minimality allows arbitrary flips. -/
theorem distance (hs : skeleton u = skeleton v) (hb : u.count o = v.count o) :
    BySlides u v (discrepancy u v) ∧ Walk u v (discrepancy u v) ∧
      ∀ k, Walk u v k → discrepancy u v ≤ k := by
  have hv : Loads.Valid free (skeleton u).length (u.count o) (profile v) := by
    rw [hs,hb]
    exact valid v
  have path := (Loads.distance (fun i _ => free_band i) (valid u) hv).1
  have lifted := lift_route _ (o_not_mem_skeleton u) path
  rw [render_profile, hs, render_profile, ← hs] at lifted
  exact ⟨lifted,forget lifted,fun _ h => lower h _⟩

/-- The cost is exactly the sum of absolute prefix discrepancies printed
in I (4) and II (2). Paper index i corresponds to prefix length i+1. -/
theorem cost_sum (u v : Word) (m : ℕ) :
    Loads.cost (profile u) (profile v) m =
      ∑ i ∈ Finset.range m,
        (∑ j ∈ Finset.range (i+1), ((gz u j : ℤ) - (gz v j : ℤ))).natAbs := by
  induction m with
  | zero => simp [Loads.cost]
  | succ m ih =>
    rw [Loads.cost, ih, Finset.sum_range_succ]
    have cast (w : Word) (t : ℕ) :
        profile w t = ∑ i ∈ Finset.range t, (gz w i : ℤ) := by
      unfold profile pre
      induction t with
      | zero => simp
      | succ t hi =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, hi]
    rw [cast u, cast v, Finset.sum_sub_distrib]

/-- Paper I (4) in the L/R model, equivalently Paper II (2). The displayed
sum is attained by slides and bounds the length of any swap path from below. -/
theorem prefix_formula (hs : skeleton u = skeleton v) (hb : u.count o = v.count o) :
    let d := ∑ i ∈ Finset.range (skeleton u).length,
      (∑ j ∈ Finset.range (i+1), ((gz u j : ℤ) - (gz v j : ℤ))).natAbs
    BySlides u v d ∧ Walk u v d ∧ ∀ k, Walk u v k → d ≤ k := by
  have h := distance hs hb
  unfold discrepancy at h
  rw [cost_sum] at h
  exact h

end PrefixDistance

