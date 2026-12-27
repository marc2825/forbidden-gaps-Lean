import ForbiddenGaps.BankSort

/-!
# Staging a cell legally before the bank crosses in Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}
variable {b₁ b₂ : Word} {N t : ℕ}

/-- The untouched suffix in staging begins with a particle and has
a contact even when e vanishes. -/
theorem suffix (h0 : 0 ∉ K) (e : ℕ) :
    Admissible K (copies R e ++ H) ∧ Starts (copies R e ++ H) :=
  ⟨(Flip.admissible_LR _ []).mpr ⟨(parked K e).1,h0,admissible_nil⟩,
    starts (show Begins H from ⟨[R],rfl⟩) e⟩

/-- Staging has a legal target. The only possible new terminal
bond faces a run of R's at distance p. -/
theorem staged_good (rules : Rules K p) (t m e : ℕ) :
    Admissible K (staged p m t ++ (copies R e ++ H)) := by
  obtain ⟨g,s⟩ := suffix rules.zero e
  have l : Pile.Left K [] := ⟨admissible_nil,by decide⟩
  simpa only [staged,List.nil_append] using guard_run rules (l.pad t) g s m

/-- The first linear coefficient in the large-window proof. -/
def stageRate (p : ℕ) := 2*p+2 + ((24*p+380)*(3*p))*2

/-- Legally strip all right particles from a cell. Both endpoints
have a contact in H, and the cost is independent of the incoming run. -/
theorem stage (rules : Rules K p) (hp : 2 ≤ p) (f : Cell p (m+1) (t+p) x) :
    Budget K (H ++ x) (staged p m t ++ (copies R (x.count R) ++ H))
      (distance Swap x (erase R x ++ copies R (x.count R)) + stageRate p*x.length) := by
  have l : Main K (H ++ x) := contact_main rules.zero
    ((Flip.admissible_LR [] _).mpr ⟨admissible_nil,rules.zero,(f.free rules.zero).1⟩)
    ⟨[],x,rfl⟩
  have r : Main K (staged p m t ++ (copies R (x.count R) ++ H)) :=
    contact_main rules.zero (staged_good rules _ _ _)
      ⟨staged p m t ++ copies R (x.count R),[],by simp [H]⟩
  have lim : (H ++ x).count L ≤ 3*p ∨ (H ++ x).count o ≤ 3*p := by
    have := f.small
    simp [H,f.left,f.other]
    omega
  have a := stage_ambient hp f
  apply (near rules l r a.1 lim).weaken
  have b : (H ++ x).length ≤ 2*x.length := by
    have := size f
    simp [H]
    omega
  have d := Nat.mul_le_mul_left ((24*p+380)*(3*p)) b
  have z := a.2
  rw [stageRate,Nat.add_mul (2*p+2),Nat.mul_assoc _ 2 x.length]
  omega

/-- The freely exposed last R of J remains the last particle to
the left of staging when the incoming run is empty. -/
theorem before_stage (rules : Rules K p) (ha : Admissible K a) (i : ℕ) :
    Pile.Left K (a ++ (J p ++ copies R i)) := by
  have l : Pile.Left K (a ++ J p) := by
    have e : Admissible K (J p) := prefix_good (head_free rules.zero p).1
    exact ⟨(admissible_append _ _).mpr ⟨ha,e,fun _ h => by simp [J] at h⟩,
      by simp [J,last]⟩
  rw [← List.append_assoc]
  exact add_R l i

end Bank
