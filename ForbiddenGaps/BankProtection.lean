import ForbiddenGaps.BankReduction

/-!
# Protecting both ends of a short core in Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}
variable {b₁ b₂ : Word} {N : ℕ}

/-- An exterior selects one fixed arm for every window that starts
with a particle. No prefix length enters the cost bound. -/
theorem select_arm (f : Exterior K p a) :
    ∃ (z : Word) (flag : Bool), Collar.Fits K flag z ∧
      ∀ {u : Word}, Starts u → Collar.arm p flag z u = a ++ u := by
  rcases f with l|⟨z,h,rfl⟩
  · exact ⟨a,false,⟨l.1,fun _ => l.2⟩,fun _ => rfl⟩
  exact ⟨z,true,⟨h,by simp⟩,fun g => protected_start g p z⟩

/-- An admissible word can precede a full guard at an initial
particle. The only new bond has allowed gap p. -/
theorem guard_good (hp : p ∉ K) (ha : Admissible K a)
    (f : Starts b) (hb : Admissible K b) :
    Admissible K ((a ++ (L :: copies o p)) ++ b) := by
  rw [← protected_start f]
  exact Collar.arm_good hp ⟨ha,by simp⟩ hb

/-- The right protection before a fixed suffix b appears as
p vacancies followed by one R. -/
theorem right_arm (f : Starts (sigma u)) (p : ℕ) (a b : Word) :
    sigma (Collar.arm p true (sigma b) (sigma (a ++ u))) =
      a ++ (u ++ (copies o p ++ R :: b)) := by
  rw [sigma_append,protected_start (f.append _),sigma_append,
    sigma_append,sigma_append,sigma_sigma,sigma_sigma,sigma_sigma]
  have e : sigma (L :: copies o p) = copies o p ++ [R] := by simp [sigma,copies]
  simp [e]

/-- Protect the fixed right suffix and, when needed, the left cut.
Variation is measured on the original core in both directions. -/
theorem protect_both (rules : Rules K p) (ext : Exterior K p a) (hb : Admissible K b)
    (f : Starts u) (g : Starts v) (x : Starts (sigma u)) (y : Starts (sigma v))
    (d : Budget K u v (distance Swap u v+e)) :
    Budget K (a ++ (u ++ (copies o p ++ R :: b))) (a ++ (v ++ (copies o p ++ R :: b)))
      (distance Swap u v+3*e+4*u.length) := by
  obtain ⟨z,flag,fit,h⟩ := select_arm ext
  obtain ⟨k,le,s⟩ := d
  obtain ⟨i,j,t⟩ := Collar.record s
  obtain ⟨m,_,c,w⟩ := t.extend rules.middle rules.high fit
  rw [h f,h g] at w
  have r : Collar.Fits K true (sigma b) := ⟨admissible_sigma.mpr hb,by simp⟩
  obtain ⟨n,_,l,d⟩ := w.mirror.extend rules.middle rules.high r
  have path := d.mirror.steps
  rw [right_arm x,right_arm y] at path
  obtain ⟨r₁,r₂⟩ := t.variation
  have := List.count_le_length (a := o) (l := u)
  exact ⟨_,by omega,path⟩

end Bank
