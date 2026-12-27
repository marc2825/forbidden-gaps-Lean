import ForbiddenGaps.BankRun

/-!
# Exact crossing of a large bank of right particles in Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}
variable {b₁ b₂ : Word} {N : ℕ}

/-- All free vacancies are placed first. The last L protects the
final p vacancies. In this notation h=m+1 and q=t+p. -/
def staged (p m t : ℕ) := copies o t ++ copies L (m+1) ++ copies o p

/-- The reduced stock after releasing two right particles. -/
def reduced (p : ℕ) : Word := [L,R] ++ copies o p ++ [R]

/-- The core that will be restored after crossing. -/
def core (p m t g : ℕ) :=
  reduced p ++ copies R g ++ copies o t ++ copies L m ++ [R,L]

/-- After the initial vacancy run, all h left particles cross the
k+2 right particles by legal forward flips. Including the last
turn costs at most 2s beyond the necessary k times s. -/
theorem passage (rules : Rules K p) (hp : 2 ≤ p) (f : Pile.Left K a)
    (g : Admissible K b) (s : Starts b) (m t k : ℕ) :
    Budget K (a ++ (copies R (k+2) ++ (staged p m t ++ b)))
      (a ++ (copies o t ++ (copies L m ++ R :: L :: (copies o p ++ (copies R (k+1) ++ b)))))
      ((m+1+(t+p))*k + 2*(m+1+(t+p))) := by
  have z : Pile.Left K [] := ⟨admissible_nil,by decide⟩
  have y := guard_run rules z g s m
  rw [List.nil_append] at y
  have r := rectangle f y (k+2) t
  have h := free_right (f.pad t).1 y (f.pad t).2 (copies R (k+2)) (by simp [copies])
  have w := Sweep.order rules.zero (a := a ++ copies o t) (b := copies o p ++ b) (m+1) (k+2)
    (by simpa only [List.append_assoc] using h)
  have d := cost w
  have j := turn_back rules (f.pad t) g m k
  simp only [staged,block,List.append_assoc] at r d j ⊢
  apply ((r.join d).join j).weaken
  have hh : (k+2)*t+(0+(m+1)*(k+2))+((k+1)*p+1)+p =
    (m+1+(t+p))*k+2*(m+1+(t+p))+1 := by ring
  omega

/-- The exact bank loan. The two moving particles cross p vacancies
between fixed right particles. -/
theorem borrow (rules : Rules K p) (ha : Admissible K a) (hb : Admissible K b) :
    Budget K (a ++ (J p ++ b)) (a ++ (reduced p ++ (copies R 2 ++ b))) (2*p) := by
  have l : Pile.Left K (a ++ [L,R]) :=
    ⟨(Flip.admissible_LR a []).mpr ⟨ha,rules.zero,admissible_nil⟩,by simp [last]⟩
  have r := rectangle l (b := R :: b) (by simp [admissible_cons,hb]) 2 p
  simpa only [J,reduced,show copies R 2 = [R,R] by rfl,List.append_assoc,
    List.cons_append,List.nil_append] using r

/-- The reduced stock can follow any admissible prefix, leaving a
free cut for the passage. -/
theorem reduced_free (h0 : 0 ∉ K) (ha : Admissible K a) (p : ℕ) :
    Pile.Left K (a ++ reduced p) := by
  have l : Pile.Left K (a ++ [L,R]) :=
    ⟨(Flip.admissible_LR a []).mpr ⟨ha,h0,admissible_nil⟩,by simp [last]⟩
  simpa [reduced] using (l.pad p).seal h0 (u := []) (by simp)

end Bank
