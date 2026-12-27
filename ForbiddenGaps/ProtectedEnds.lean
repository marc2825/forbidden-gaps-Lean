import ForbiddenGaps.CollarStep

/-!
# The protected path theorem, Paper II, Lemma 4.3
-/
namespace Collar
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

variable {g f : Bool}

/-- Protecting the left end costs at most the variation of its gap.
The original variation of the right gap is available for the next lift. -/
theorem Trace.extend (h : Trace K u v n l r) (hp : p ∉ K) (hs : p+1 ∉ K)
    (fit : Fits K g a) :
    ∃ m i, m ≤ n+l ∧ Trace K (arm p g a u) (arm p g a v) m i r := by
  induction h with
  | nil => exact ⟨0,0,le_rfl,.nil _⟩
  | one h => exact lift_edge hp hs fit h
  | join _ _ x y =>
    obtain ⟨m,i,z,d⟩ := x
    obtain ⟨s,j,q,e⟩ := y
    exact ⟨m+s,i+j,by omega,d.join e⟩

/-- Attach the left and right exteriors. The right insertion is the
reflected left insertion and hence puts p vacancies followed by R
immediately after the last particle. -/
def frame (p : ℕ) (g f : Bool) (a b w : Word) :=
  sigma (arm p f (sigma b) (sigma (arm p g a w)))

/-- At an unprotected right end the first exterior particle cannot be R. -/
theorem right_fit (hb : Admissible K b) (free : f = false → first b ≠ some R) :
    Fits K f (sigma b) := by
  refine ⟨admissible_sigma.mpr hb,fun x => ?_⟩
  rw [last_sigma]
  have d := free x
  cases h : first b with
  | none => simp
  | some y => cases y <;> simp_all

/-- A framed factor is admissible even for a path of length zero. -/
theorem frame_good (hp : p ∉ K) (ha : Fits K g a) (hb : Fits K f (sigma b))
    (hu : Admissible K u) : Admissible K (frame p g f a b u) :=
  admissible_sigma.mpr (arm_good hp hb (admissible_sigma.mpr (arm_good hp ha hu)))

/-- Lift the entire path, preserving either free cut and paying only
for variation of the two original gaps. -/
theorem Trace.frame_steps (h : Trace K u v n l r) (hp : p ∉ K) (hs : p+1 ∉ K)
    (ha : Fits K g a) (hb : Fits K f (sigma b)) :
    ∃ m, m ≤ n+l+r ∧
      Steps (edges K) (frame p g f a b u) (frame p g f a b v) m := by
  obtain ⟨s,i,z,d⟩ := h.extend hp hs ha
  obtain ⟨t,j,q,w⟩ := d.mirror.extend hp hs hb
  exact ⟨t,by omega,w.mirror.steps⟩

/-- Paper II, Lemma 4.3, with b (the vacancy count) in place of N.
The Boolean flags select the protected ends. The other cuts must be
free. The lift works for every path, not just shortest legal paths. -/
theorem protected_ends (hp : p ∉ K) (hs : p+1 ∉ K)
    (ha : Admissible K a) (hb : Admissible K b)
    (left : g = false → last a ≠ some L) (right : f = false → first b ≠ some R)
    (hu : Admissible K u) (h : Steps (edges K) u v (distance Swap u v + e)) :
    Admissible K (frame p g f a b u) ∧
    ∃ m, m ≤ distance Swap u v + 3*e + 4*u.count o ∧
      Steps (edges K) (frame p g f a b u) (frame p g f a b v) m := by
  have x : Fits K g a := ⟨ha,left⟩
  have y := right_fit hb right
  obtain ⟨l,r,t⟩ := record h
  obtain ⟨m,le,d⟩ := t.frame_steps hp hs x y
  obtain ⟨sl,sr⟩ := t.variation
  exact ⟨frame_good hp x y hu,m,by omega,d⟩

/-- The paper's length bound for factors with at least two particles. -/
theorem lemma_4_3 (hp : p ∉ K) (hs : p+1 ∉ K)
    (ha : Admissible K a) (hb : Admissible K b)
    (left : g = false → last a ≠ some L) (right : f = false → first b ≠ some R)
    (hu : Admissible K u) (size : 2 ≤ u.count L + u.count R)
    (h : Steps (edges K) u v (distance Swap u v + e)) :
    ∃ m, m ≤ distance Swap u v + 3*e + 4*u.length ∧
      Steps (edges K) (frame p g f a b u) (frame p g f a b v) m := by
  obtain ⟨_,m,le,d⟩ := protected_ends hp hs ha hb left right hu h
  have z := word_length (a := u.count L) (b := u.count o) (c := u.count R)
    (u := u) ⟨rfl,rfl,rfl⟩
  exact ⟨m,by omega,d⟩

end Collar
