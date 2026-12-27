import ForbiddenGaps.ShortTransfer
import ForbiddenGaps.LengthCount

/-!
# Finite rule information in the remarks of Paper I

At fixed vacancy count b, agreement through b determines the whole graph.
For a test of isolation one further value suffices. No cost model is assumed.
-/
namespace PaperI
open Words Words.Letter Gaps Slides Counting
variable {K H : Set ℕ} {u v : Word} {i b : ℕ}

/-- A bond gap is at most the number of vacancies. -/
theorem bond_bound (h : IsBond u i) : gz u i ≤ u.count o :=
  ShortTransfer.gap_bound (Reduction.bond_iff.mpr h).2.1.le

/-- Agreement through b determines admissibility of words with b vacancies. -/
theorem legal_of_queries (q : ∀ j ≤ b, j ∈ K ↔ j ∈ H)
    (cnt : u.count o = b) (ad : Admissible K u) : Admissible H u := by
  apply legal
  intro j bond
  rw [← q _ ((bond_bound bond).trans cnt.le)]
  exact gz_not_mem ad bond

/-- Each step of a path stays inside the same vacancy count. -/
theorem paths_of_queries (q : ∀ j ≤ b, j ∈ K ↔ j ∈ H)
    (cnt : u.count o = b) (s : Reach (Admissible K) u v) :
    Reach (Admissible H) u v := by
  induction s with
  | refl => exact .refl
  | @tail x y p e ih =>
    have c : x.count o = b := (Reach.count_eq p o).symm.trans cnt
    have d : y.count o = b := (e.2.2.count_eq o).symm.trans c
    exact ih.tail ⟨legal_of_queries q c e.1,legal_of_queries q d e.2.1,e.2.2⟩

/-- Remark 3.5: positive queries through b determine connectivity if both
rules allow zero. The extra query at b+1 is only needed for local labels. -/
theorem remark_3_5 (k : 0 ∉ K) (h : 0 ∉ H)
    (q : ∀ j, 1 ≤ j → j ≤ b → (j ∈ K ↔ j ∈ H)) (cnt : u.count o = b) :
    (Admissible K u ↔ Admissible H u) ∧
    (Reach (Admissible K) u v ↔ Reach (Admissible H) u v) := by
  have f (j : ℕ) (hj : j ≤ b) : j ∈ K ↔ j ∈ H := by
    cases j with
    | zero => simp [k,h]
    | succ j => exact q _ (by omega) hj
  have g (j : ℕ) (hj : j ≤ b) := (f j hj).symm
  exact ⟨⟨legal_of_queries f cnt,legal_of_queries g cnt⟩,
    ⟨paths_of_queries f cnt,paths_of_queries g cnt⟩⟩

/-- Band comparison includes the case of a comparison with zero. -/
theorem band_queries (q : ∀ j ≤ b, j ∈ K ↔ j ∈ H) {x y : ℕ} (hx : x ≤ b) (hy : y ≤ b) :
    SameBand K x y ↔ SameBand H x y := by
  constructor <;> intro p j lo hi
  · rw [← q j (hi.trans (max_le hx hy))]
    exact p j lo hi
  · rw [q j (hi.trans (max_le hx hy))]
    exact p j lo hi

/-- Whether a bond is tight can be determined through b+1. -/
theorem tight_queries (q : ∀ j ≤ b+1, j ∈ K ↔ j ∈ H) (cnt : u.count o = b) :
    IsTight K u i ↔ IsTight H u i := by
  by_cases e : IsBond u i
  · have bound := (bond_bound e).trans cnt.le
    rw [IsTight,IsTight,q (gz u i) (by omega),q (gz u i-1) (by omega),
        q (gz u i+1) (by omega)]
  · simp [IsTight,e]

/-- In the contest instance of Remark 3.6, positive particle counts give
exactly two components starting at three vacancies and one below that. -/
theorem contest_count {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (b : ℕ) :
    Sized (IsComponent {2} a b c) (if 3 ≤ b then 2 else 1) := by
  have no : NoIso {2} := by
    intro j
    simp [Iso,Compartments.Isolated]
    omega
  have e (i : ℕ) : Start {2} i ↔ i = 3 := by
    simp [Start]
    omega
  have eq : beta {2} b = if 3 ≤ b then 1 else 0 := by
    apply (starts_size _ _).unique
    split
    · apply Sized.one 3
      intro i
      rw [e]
      omega
    · apply Sized.empty
      intro i
      rw [e]
      omega
  have p := count_no_iso (by simp) no ha hc b
  rw [eq] at p
  split <;> split at p <;> first | exact p | omega

end PaperI
