import ForbiddenGaps.CornerProgress

/-!
# Paths of length at most B through one of the two corners (Paper II)
-/
namespace Metrics
open Words Words.Letter Counting Compartments Classification Packing
variable {K : Set ℕ} {a b c : ℕ} {u v w : Word}

/-- A swap preserves all three population constraints. -/
theorem content_step (h : Content a b c u) (p : u.Perm v) : Content a b c v := by
  unfold Content
  rw [← p.count_eq,← p.count_eq,← p.count_eq]
  exact h

/-- Strict unit descent to a zero of a potential gives a path of its exact length. -/
theorem descend (cost : Word → ℕ) (goal : Word) (zero : cost goal = 0)
    (next : ∀ w, Content a b c w → Admissible K w →
      w = goal ∨ ∃ v, edges K w v ∧ cost w = cost v + 1)
    (con : Content a b c u) (g : Admissible K u) : Steps (edges K) u goal (cost u) := by
  suffices h : ∀ n w, Content a b c w → Admissible K w → cost w = n →
      Steps (edges K) w goal n from h _ _ con g rfl
  intro n
  induction n with
  | zero =>
    intro w cw hw e
    rcases next w cw hw with rfl|⟨_,_,z⟩
    · exact .nil _
    · omega
  | succ n ih =>
    intro w cw hw e
    rcases next w cw hw with rfl|⟨v,t,z⟩
    · omega
    · exact .cons t (ih v (content_step cw t.2.2.perm) t.2.1 (by omega))

/-- The two sorting routes for each admissible word have total length B. -/
theorem routes (interval : InitialInterval K) (h : Content a b c w) (g : Admissible K w) :
    Steps (edges K) w (north a b c) (up w) ∧
    Steps (edges K) w (south a b c) (down w) ∧ up w + down w = B a b c :=
  ⟨descend up _ (up_north _ _ _) (fun _ => north_progress interval) h g,
    descend down _ (down_south _ _ _) (fun _ => south_progress interval) h g,complement h⟩

/-- Choosing the shorter of the two corner paths gives the sharp universal
upper bound B whenever the allowed set is an initial interval containing 1. -/
theorem short_route (interval : InitialInterval K) (cu : Content a b c u)
    (cv : Content a b c v) (gu : Admissible K u) (gv : Admissible K v) :
    ∃ k ≤ B a b c, Steps (edges K) u v k := by
  obtain ⟨un,us,eu⟩ := routes interval cu gu
  obtain ⟨vn,vs,ev⟩ := routes interval cv gv
  by_cases h : up u + up v ≤ B a b c
  · exact ⟨_,h,un.join (vn.reverse (fun _ _ e => e.symm))⟩
  · exact ⟨down u + down v,by omega,us.join (vs.reverse (fun _ _ e => e.symm))⟩

/-- The ambient graph corresponds to the empty set of forbidden lengths. -/
theorem unrestricted : InitialInterval ∅ := by simp [InitialInterval]

/-- Every ambient pair of one content has distance at most B. -/
theorem ambient_le (cu : Content a b c u) (cv : Content a b c v) :
    distance Swap u v ≤ B a b c := by
  have free : ∀ x, Admissible ∅ x := fun _ _ h => h.elim
  obtain ⟨k,le,p⟩ := short_route unrestricted cu cv (free _) (free _)
  have s : Steps Swap u v k := p.mono fun _ _ e => e.2.2
  exact ((exact_of_steps s).2 _ s).trans le

/-- Opposite corners attain the full ambient diameter, including the binary cases. -/
theorem ambient_corners (a b c : ℕ) :
    OneRight.Exact Swap (south a b c) (north a b c) (B a b c) := by
  have free : ∀ x, Admissible ∅ x := fun _ _ h => h.elim
  obtain ⟨cu,cv⟩ := corner_counts a b c
  obtain ⟨k,le,p⟩ := short_route unrestricted cv cu (free _) (free _)
  have m (i) (t : Steps Swap (south a b c) (north a b c) i) : B a b c ≤ i := by
    simpa only [up_south,up_north,zero_add] using up_bound t
  have s : Steps Swap (south a b c) (north a b c) k := p.mono fun _ _ e => e.2.2
  exact ⟨(Nat.le_antisymm le (m _ s)) ▸ s,m⟩

/-- The upper corner is the standard word. -/
theorem north_main (h0 : 0 ∉ K) (a b c : ℕ) : Main K (north a b c) := by
  have h := standard_main h0 (north a b c)
  obtain ⟨l,z,r⟩ := (corner_counts a b c).1
  rw [normal,l,z,r] at h
  exact h

/-- The lower corner has no LR bond. If c>0, its leading R already
excludes every exceptional class. -/
theorem south_main (h0 : 0 ∉ K) (a b c : ℕ) : Main K (south a b c) := by
  have good := packed_good h0 (w := copies R c ++ copies L a) (by simp [copies]) b
  change Admissible K (south a b c) at good
  by_contra e
  have h : Outside K a b c (south a b c) := ⟨⟨(corner_counts _ _ _).2,good⟩,e⟩
  have f := (outside_chain h).1
  cases c with
  | zero => unfold Fits at f; omega
  | succ c =>
    apply e
    simp only [south,copies,List.replicate_succ,List.cons_append] at good ⊢
    exact TwoLeft.leading_R good

end Metrics
