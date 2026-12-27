import ForbiddenGaps.TwoRightPaths
import ForbiddenGaps.ComponentCount

/-!
# The initial-band graph has no exceptional words

This also identifies the distance witnesses of II 5.1(b) as main pairs,
independently of the explicit shortest path.
-/
namespace TwoRight
open Words Words.Letter Counting Classification
variable {K : Set ℕ} {u v : Word} {s : ℕ}

/-- No high band and no positive isolated value are possible when A=[0,s]. -/
theorem initial_main (bound : Initial K s) (hu : Admissible K u) : Main K u := by
  have con : Content (u.count L) (u.count o) (u.count R) u := ⟨rfl,rfl,rfl⟩
  refine ⟨hu,?_⟩
  rintro (⟨B,wall⟩ | ⟨d,jam⟩)
  · obtain ⟨i,p,_⟩ := (read_wall (B := B) ⟨con,hu,wall⟩).2.2.2
    have le := (bound i).mp p.2.2.1
    exact (bound (i-1)).mpr (by omega) p.2.1
  · have ok := (jam_nonempty_iff (K := K) (d := d) (a := u.count L)
      (b := u.count o) (c := u.count R)).mp ⟨u,con,hu,jam⟩ |>.1
    obtain ⟨p,iso⟩ := ok.body 0 (by unfold width; omega)
    obtain ⟨good,low,_⟩ := iso rfl
    have le := (bound _).mp good
    exact (bound _).mpr (Nat.sub_le _ _ |>.trans le) (low.resolve_left p.ne')

/-- Connectivity of the whole fixed-content graph in the initial-band case. -/
theorem initial_connected (bound : Initial K s) (hu : Admissible K u) (hv : Admissible K v)
    (same : u.Perm v) : Reach (Admissible K) u v :=
  (component (x := .main) ((bound 0).mpr (Nat.zero_le _)) hu hv same
    (initial_main bound hu)).mpr (initial_main bound hv)

/-- Both words used to attain the excess in II 5.1(b) are main words. -/
theorem main_endpoints (bound : Initial K s) (n : ℕ) :
    Main K (source n s 0) ∧ Main K (target n s 0) :=
  ⟨initial_main bound (source_good bound le_rfl n 0),initial_main bound (target_good bound n 0)⟩

end TwoRight
