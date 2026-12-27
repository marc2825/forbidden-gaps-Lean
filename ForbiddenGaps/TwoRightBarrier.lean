import ForbiddenGaps.TwoRightStats

/-!
# A distance lower bound at the last flip into LRR (Paper II, 5.1(b))

If the unique L becomes the first particle, the number of vacancies between
the R particles at that flip cannot exceed s. A potential changes sign in
its excess term only across such flips. It is Lipschitz on every legal edge,
without assuming an optimal path or a particular number of flips.
-/
namespace TwoRight
open Words Words.Letter Compartments
variable {K : Set ℕ} {u v w : Word} {s n i : ℕ}

/-- Allowed gaps form the single finite interval [0,s]. -/
def Initial (K : Set ℕ) (s : ℕ) := ∀ k, k ∉ K ↔ k ≤ s

/-- All prefix R particles occur before the displayed L. -/
theorem rank_prefix (p q : Word) : p.count R ≤ rank (p ++ L :: q) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases a <;> simp [rank] <;> omega

/-- Vacancies before both R particles cannot be inside. -/
theorem inside_skip (p : Word) (h : 2 ≤ w.count R) : inside (p ++ w) = inside w := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ne : p.count R + w.count R ≠ 1 := by omega
    simp [inside,ne,ih]

/-- A suffix without any R contributes no inside vacancies. -/
theorem inside_none (h : w.count R = 0) : inside w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp at h <;> simp [inside,h,ih h]

/-- In a suffix with one R and no L, the inside vacancies are its leading run. -/
theorem inside_one (l : w.count L = 0) (r : w.count R = 1) :
    first w = some R ∧ inside w = lead w := by
  induction w with
  | nil => simp at r
  | cons a w ih =>
    cases a <;> simp at l r
    · obtain ⟨e,g⟩ := ih l r
      simp [first,inside,lead,e,g,r,Nat.add_comm]
    · simp [first,inside,lead,inside_none r]

/-- At any legal flip from rank zero, all the inside vacancies form the
new LR gap. This is the only place the forbidden set enters the lower bound. -/
theorem turn_bound (bound : Initial K s) (l : u.count L = 1) (r : u.count R = 2)
    (step : Turn u v) (zero : rank u = 0) (adm : Admissible K v) : inside u ≤ s := by
  obtain ⟨p,q,rfl,rfl⟩ := step
  have le := rank_prefix p (R :: q)
  simp at l r
  have lq : q.count L = 0 := by omega
  have rq : q.count R = 1 := by omega
  obtain ⟨e,g⟩ := inside_one lq rq
  have t := (admissible_append p _).mp adm |>.2.1
  have a := (admissible_cons R _).mp t |>.2
  have b := ((admissible_cons L q).mp a).1 rfl e
  rw [inside_skip _ (by simp [rq])]
  simpa [inside,g] using (bound _).mp b

/-- Distance potential. The offset n and truncation at n keep both
branches nonnegative, including on words outside the prescribed content. -/
def potential (s n : ℕ) (w : Word) :=
  let q := min n (inside w-s)
  position w + (if rank w = 0 then n-q else n+q)

/-- Each directed legal edge can decrease the potential by at most one. -/
theorem edge_bound (bound : Initial K s) (l : u.count L = 1) (r : u.count R = 2)
    (e : Edge (Admissible K) u v) (n : ℕ) : potential s n u ≤ potential s n v + 1 := by
  have lv : v.count L = 1 := (e.2.2.count_eq L).symm.trans l
  have rv : v.count R = 2 := (e.2.2.count_eq R).symm.trans r
  unfold potential
  dsimp only
  rcases swap_effect e.2.2 with ⟨x,y,z,t⟩|⟨z,x,y,h⟩
  · rw [x,y]; split_ifs <;> omega
  · rw [z]
    rcases h with eq|⟨turn,eq⟩|⟨turn,eq⟩
    · rw [eq]; omega
    · by_cases hu : rank u = 0
      · have := turn_bound bound l r turn hu e.2.1
        split_ifs <;> omega
      · split_ifs <;> omega
    · by_cases hv : rank v = 0
      · have := turn_bound bound lv rv turn hv e.1
        split_ifs <;> omega
      · split_ifs <;> omega

/-- Summing the local bound gives a certificate for every legal path. -/
theorem path_bound (bound : Initial K s) (l : u.count L = 1) (r : u.count R = 2)
    (p : Steps (Edge (Admissible K)) u v i) (n : ℕ) :
    potential s n u ≤ potential s n v + i := by
  induction p with
  | nil => exact le_rfl
  | cons e _ ih =>
    have k := ih ((e.2.2.count_eq L).symm.trans l) ((e.2.2.count_eq R).symm.trans r)
    have := edge_bound bound l r e n
    omega

end TwoRight
