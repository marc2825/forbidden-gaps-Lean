import ForbiddenGaps.BatchParking
import ForbiddenGaps.BatchVacancy

/-!
# One batch at a particle, Paper II C.2
-/
namespace Batch
open Words Words.Letter Gaps Packing Sweep Compartments Metrics Passage Cleaning
open TwoRight (pad pad_succ pad_last)
variable {u v w p q t : Word} {i j k n : ℕ} {x y : Letter}

/-- On the side where L precedes the run, every interior gap of the
run is already zero. Only the outside words need cleaning. -/
theorem clean_after (p q : Word) (n : ℕ) :
    clean (p ++ L :: (copies R (n+1) ++ q)) =
      clean p ++ L :: (copies R (n+1) ++ clean q) := by
  rw [clean_L_cut,clean_run]
  have e : copies R (n+1) = R :: copies R n := List.replicate_succ
  rw [e,List.cons_append]
  exact congrArg (fun z => clean p ++ L :: z)
    (tuck_R 0 (copies R n ++ clean q))

/-- Pass any run of n right particles across L. Each vacancy immediately
before the run costs at most three slides, and each vacancy immediately
after the L costs at most one. Both endpoints use the literal C_R. -/
theorem particle_run (p q : Word) (n : ℕ) :
    Route star (clean (p ++ (copies R n ++ L :: q)))
      (clean (p ++ L :: (copies R n ++ q))) (3*trail p + lead q) n := by
  cases n with
  | zero => exact (Route.nil _).weaken (Nat.zero_le _) le_rfl
  | succ n =>
    obtain ⟨b,r,s⟩ := left_wait p q n
    have g := good (p ++ (copies R (n+1) ++ L :: q))
    have a := front star_interval.1 (n+1) (r.good g)
    have k := s _ (a.good (r.good g))
    let t := clean p ++ [L] ++ copies R (n+1)
    have gt : Admissible star (t ++ tuck (clean q)) := by
      simpa [t] using k.good (a.good (r.good g))
    have d := unpark_right (run_last (clean p ++ [L]) n) gt
    have z : Route star (clean p ++ L :: (copies R (n+1) ++ tuck (clean q)))
        (clean p ++ L :: (copies R (n+1) ++ clean q)) (lead q) 0 := by
      simpa [t] using d
    rw [clean_after]
    exact (((r.join a).join k).join z).weaken (by omega) (by omega)

end Batch
