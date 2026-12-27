import ForbiddenGaps.Forms

/-!
# Recovering the particle positions and comparing component parameters

The first and last LR positions are determined by the number of L particles
and the number of blocks. The prefix before the first tight slot gives r.
The middle tuple then determines every tight prefix. The final vacancy total
determines s. Neither h nor any of the tuple entries is chosen by search.
-/
namespace Classification
open Words Words.Letter Gaps Slides Zero Reduction Compartments Packing

variable {K : Set ℕ} {w u v : Word} {i f l g m : ℕ} {B : Set ℕ} {d : JamKey}

/-- Particle i is L exactly in the initial run or at an even offset
inside the alternating chain. A sorted wall has f = l. -/
def Pattern (w : Word) (f l : ℕ) :=
  f ≤ l ∧ l < (skeleton w).length ∧
    ∀ i, 1 ≤ i → i ≤ (skeleton w).length →
      (bits w i = true ↔ i ≤ f ∨ (i ≤ l ∧ (i-f)%2 = 0))

/-- Each jam has the indicated alternating particle pattern. -/
theorem Frame.pattern (h : Frame K w f l) : Pattern w f l := by
  refine ⟨h.order,(bond_iff.mpr h.finish.1).2.1,?_⟩
  intro i pos le
  by_cases a : i ≤ f
  · simp [a,h.left i pos a]
  by_cases b : i ≤ l
  · rcases (h.middle i (by omega) b).2 with ⟨t,e⟩|⟨down,e⟩
    · simp [(bond_iff.mpr t.1).2.2.1,b,e]
    · simp [(down_iff.mpr down).2.2.1,e,a]
  · simp [h.right i (by omega) le,a,b]

/-- In a wall, all L particles precede all R particles. -/
theorem wall_pattern (flat : ∀ j, ¬ Down w j) (b : IsBond w i) : Pattern w i i := by
  obtain ⟨pos,lt,x,y⟩ := bond_iff.mpr b
  refine ⟨le_rfl,lt,?_⟩
  intro j hj le
  by_cases a : j ≤ i
  · have e : bits w j = true := by
      rcases eq_or_lt_of_le a with rfl|less
      · exact x
      cases e : bits w j with
      | true => rfl
      | false => exact (sorted_bits flat hj lt.le less e x).elim
    simp [e,a]
  · have e : bits w j ≠ true := by
      intro eq
      by_cases h : j = i+1
      · rw [h,y] at eq; contradiction
      exact sorted_bits flat (by omega) le (by omega) y eq
    simp [e,a]

/-- Count L particles in every initial segment of a pattern. -/
theorem pattern_prefix (p : Pattern w f l) (n : ℕ) (bound : n ≤ (skeleton w).length) :
    (∑ j ∈ Finset.range n, if (skeleton w)[j]? = some L then 1 else 0) =
      min n f + (min n l - f)/2 := by
  have ord := p.1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih (by omega)]
    have e := (true_iff w n).symm.trans (p.2.2 (n+1) (by omega) bound)
    split_ifs with h
    · have := e.mp h
      omega
    · have := mt e.mpr h
      omega

/-- In particular the first bond has index a-h+1 for a jam or a for a wall. -/
theorem pattern_count (p : Pattern w f l) : w.count L = f + (l-f)/2 := by
  rw [← count_skeleton w L (by decide),count_eq_sum,pattern_prefix p _ le_rfl]
  have := p.1
  have := p.2.1
  omega

/-- A common pattern and equal content determine the same full skeleton. -/
theorem same_skeleton (perm : u.Perm v) (a : Pattern u f l) (b : Pattern v f l) :
    skeleton u = skeleton v := by
  have len : (skeleton u).length = (skeleton v).length := by
    rw [length_skeleton,length_skeleton,perm.count_eq L,perm.count_eq R]
  apply List.ext_getElem?
  intro j
  by_cases hu : j < (skeleton u).length
  · have hv : j < (skeleton v).length := by omega
    have iff' := (a.2.2 (j+1) (by omega) hu).trans (b.2.2 (j+1) (by omega) hv).symm
    by_cases e : bits u (j+1) = true
    · exact ((true_iff _ _).mp e).trans ((true_iff _ _).mp (iff'.mp e)).symm
    · have e' : bits v (j+1) ≠ true := fun h => e (iff'.mpr h)
      have fu : bits u (j+1) = false := by cases h : bits u (j+1) <;> simp_all
      have fv : bits v (j+1) = false := by cases h : bits v (j+1) <;> simp_all
      exact ((false_iff hu).mp fu).trans ((false_iff hv).mp fv).symm
  · rw [List.getElem?_eq_none (by omega : (skeleton u).length ≤ j),
      List.getElem?_eq_none (by omega : (skeleton v).length ≤ j)]

/-- Equal bands can be tested at a single allowed representative. -/
theorem band_eq {a b : ℕ} (e : SameBand K a b) : bandOf K a = bandOf K b := by
  ext k
  exact ⟨fun h => (same_rev e).trans h,fun h => e.trans h⟩

/-- Any two admissible words of the same content with wall parameter B
satisfy the slide criterion. -/
theorem wall_match (hu : Admissible K u) (perm : u.Perm v)
    (a : Wall K B u) (b : Wall K B v) : SlideClasses.Match K u v := by
  have nt := (wall_blocked a).2
  obtain ⟨fl,i,bi,_,_,rfl⟩ := a
  obtain ⟨fr,j,bj,_,_,eq⟩ := b
  have pu := wall_pattern fl bi
  have pv := wall_pattern fr bj
  have ij : i = j := by
    have le := pattern_count pu
    have re := pattern_count pv
    have := perm.count_eq L
    omega
  subst j
  have s := same_skeleton perm pu pv
  refine ⟨s,?_,totals_of_prefix ?_ (fun k h => absurd h (nt k))⟩
  · intro k bk
    rw [unique_bond fl bk bi]
    have mem : gz u i ∈ bandOf K (gz u i) := SameBand.refl (gz_not_mem hu bi)
    rw [eq] at mem
    exact same_rev mem
  · rw [pre_length,s,pre_length,perm.count_eq o]

/-- For fixed content, h fixes both boundary indices. -/
theorem frame_indices (perm : u.Perm v) (a : Frame K u f l) (b : Frame K v g m)
    (eq : key u f l = key v g m) : f = g ∧ l = m := by
  have A := pattern_count a.pattern
  have B := pattern_count b.pattern
  have C := congrArg JamKey.h eq
  have ha := a.span
  have hb := b.span
  have := perm.count_eq L
  simp only [key] at C ha hb
  omega

/-- Matching interleaved tuples fix every interior gap. -/
theorem key_gap (eq : key u f l = key v f l) (a : f ≤ i) (b : i ≤ l) :
    gz u i = gz v i := by
  have e := congrArg (fun k : JamKey => k.middle (i-f)) eq
  simpa only [key,if_pos (show i-f ≤ l-f by omega),Nat.add_sub_of_le a] using e

/-- The left exterior total and the tuple fix all prefixes up through l+1. -/
theorem key_prefix (eq : key u f l = key v f l) (a : f ≤ i) (b : i ≤ l+1) :
    pre u i = pre v i := by
  have start : pre u f = pre v f := congrArg JamKey.r eq
  induction i with
  | zero => have : f = 0 := by omega
            rwa [this] at start
  | succ i ih =>
    by_cases e : f = i+1
    · rwa [e] at start
    have step := ih (by omega) (by omega)
    simp only [pre,Finset.sum_range_succ] at step ⊢
    rw [step,key_gap eq (by omega : f ≤ i) (by omega)]

/-- Equal jam parameters imply equal slide invariants, including the
two exterior compartment loads. -/
theorem jam_match (hu : Admissible K u) (perm : u.Perm v)
    (a : Jam K d u) (b : Jam K d v) : SlideClasses.Match K u v := by
  obtain ⟨f,l,x,rfl⟩ := a
  obtain ⟨g,m,y,eq⟩ := b
  obtain ⟨rfl,rfl⟩ := frame_indices perm x y eq
  have s := same_skeleton perm x.pattern y.pattern
  refine ⟨s,?_,totals_of_prefix ?_ ?_⟩
  · intro i bi
    obtain ⟨lo,hi⟩ := x.bounds bi
    rw [← key_gap eq lo hi]
    exact SameBand.refl (gz_not_mem hu bi)
  · rw [pre_length,s,pre_length,perm.count_eq o]
  · intro i ti
    obtain ⟨lo,hi⟩ := x.bounds ti.1
    exact ⟨key_prefix eq lo (by omega),key_prefix eq (by omega) (by omega)⟩

end Classification
