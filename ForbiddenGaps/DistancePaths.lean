import ForbiddenGaps.DistanceClasses
import ForbiddenGaps.QuadraticMetric
import ForbiddenGaps.ExactCounts

/-!
# Paper II, the metric conclusions of Sections 2 and 3

Distances are used together with attained path lengths. In particular,
none of the conclusions can be witnessed by the value assigned by the
metric to a pair outside its connected domain.
-/
namespace PaperII
open Words Words.Letter Compartments Gaps Metrics Classification Counting
variable {K I J : Set ℕ} {u v w : Word} {a b c n m s t p i j k d : ℕ}

open Zero Sweep Packing

/-- Attainment in the slide graph and equality of both distances are
literal consequences of a common minimum in the three graphs. -/
theorem attained (h : SlideClasses.Optimal K u v n) :
    Steps (SlideEdge K) u v (distance Swap u v) ∧
      distance (edges K) u v = distance Swap u v := by
  obtain ⟨slide,legal,ambient,lo,lower⟩ := h
  have x := distance_eq (E := Swap) (u := u) (v := v) (i := n) ⟨ambient,lower⟩
  have y := distance_eq (E := edges K) (u := u) (v := v) (i := n) ⟨legal,lo⟩
  rw [x,y]
  exact ⟨slide,rfl⟩

/-- Proposition 2.2 combines the skeleton, band and compartment criterion
with attainment of the ambient distance by admissible slides. -/
theorem proposition_2_2 (g : Admissible K u) (h : Admissible K v) :
    (SlideReach K u v ↔ SlideClasses.Match K u v) ∧
    (SlideClasses.Match K u v →
      Steps (SlideEdge K) u v (distance Swap u v) ∧
      distance (edges K) u v = distance Swap u v) := by
  have m := SlideClasses.slide_iff g h
  exact ⟨m,fun e => attained (SlideClasses.isometry g (m.mpr e))⟩

/-- Section 2.3. Every wall and every jam is an isometric subgraph
of the unrestricted graph. The shortest path uses only slides. -/
theorem exceptional_isometry (h0 : 0 ∉ K) {x : Classification.Name}
    (ne : x ≠ .main) (hu : u ∈ Family K a b c x) (hv : v ∈ Family K a b c x) :
    Steps (SlideEdge K) u v (distance Swap u v) ∧
    distance (edges K) u v = distance Swap u v := by
  have reach : Reach (Admissible K) u v := by
    rw [family_eq h0 hu] at hv
    exact hv
  have g := family_good hu.2
  have blocked : Blocked K u := by
    apply (blocked_iff g).mpr
    cases x with
    | main => exact (ne rfl).elim
    | wall B => exact .inl ⟨B,hu.2.2⟩
    | jam q => exact .inr ⟨q,hu.2.2⟩
  exact attained (blocked_isometry g blocked reach)

/-- Lemma 3.1 in terms of counts of actual moves of each kind. -/
theorem lemma_3_1 (h0 : 0 ∉ K) (g : Main K u) (con : Content a b c u)
    (mix : 0 < a*c) :
    ∃ v i j, Contact v ∧ Counted K u v i j ∧ i ≤ 2*b ∧ j ≤ 1 := by
  have e : Mixed u := by
    unfold Mixed
    rw [con.1,con.2.2]
    exact ⟨Nat.pos_of_ne_zero (fun h => by simp [h] at mix),
      Nat.pos_of_ne_zero (fun h => by simp [h] at mix)⟩
  obtain ⟨v,n,r,le,h⟩ := short_contact h0 g.1 e ((main_iff h0 g.1).mp g)
  rw [con.2.1] at le
  obtain ⟨i,j,l,k,t⟩ := (from_slides r).realize
  rcases h with h | ⟨w,s,f,h⟩
  · exact ⟨_,_,_,h,t,l.trans le,by omega⟩
  · exact ⟨_,_,_,h,t.join (.flip s f),by omega,by omega⟩

/-- Theorem 3.2 with one actual counted path, its distance bound,
and both diameter bounds at the same content. -/
theorem theorem_3_2 (h0 : 0 ∉ K) (g : Main K u) (con : Content a b c u) :
    (∃ i j, Counted K u (north a b c) i j ∧ i ≤ 5*b*(a+c) ∧ j ≤ 9*a*c) ∧
    distance (edges K) u (north a b c) ≤ 5*b*(a+c)+9*a*c ∧
    ∃ d, Diameter K a b c d ∧ b*(a+c)+a*c ≤ d ∧ d ≤ 10*b*(a+c)+18*a*c := by
  have h := quadratic_path h0 g
  have m := standard_bound h0 g con
  have e : normal u = north a b c := by
    rw [normal,north,con.1,con.2.1,con.2.2]
  rw [e,con.1,con.2.1,con.2.2] at h
  rw [e] at m
  obtain ⟨i,j,l,k,t⟩ := h.realize
  obtain ⟨d,r⟩ := diameter_exists h0 a b c
  exact ⟨⟨i,j,t,l,k⟩,m,d,r,diameter_bounds h0 r⟩

end PaperII
