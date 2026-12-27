import ForbiddenGaps.BankPassage

/-!
# Ambient sorting of passive letters for the bank in Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}
variable {b₁ b₂ : Word} {N t : ℕ}

/-- Reverse an ambient operation at the same cost. -/
theorem reverse (m : Ambient x y n) : Ambient y x n :=
  ⟨m.1.symm,by rw [symmetric m.1.symm]; exact m.2⟩

/-- A prepared cell has exactly the passive word used in staging. -/
theorem layout (x₀ : Cell p (m+1) (t+p) x) :
    erase R x = copies L m ++ copies o t ++ (L :: copies o p) := by
  rw [x₀.fixed]
  simp [shape,cap,copies,List.count_replicate]

/-- The vacancy run and the first m left particles are exchanged
once. This is the only passive rearrangement used in either core. -/
theorem sort (x₀ : Cell p (m+1) (t+p) x) :
    Ambient (erase R x) (staged p m t) (t*m) := by
  have d := (exchange (copies L m) (copies o t)).after (L :: copies o p)
  rw [layout x₀,staged,show copies L (m+1) = copies L m ++ [L] from List.replicate_succ']
  simpa [copies] using d

/-- Each cell length decomposes into its two passive counts and
its moving count. -/
theorem size (x₀ : Cell p (m+1) (t+p) x) :
    x.length = m+1+(t+p)+x.count R := word_length ⟨x₀.left,x₀.other,rfl⟩

/-- At least one side of the passive exchange is short. -/
theorem rectangle_bound (hp : 2 ≤ p) (x₀ : Cell p (m+1) (t+p) x) :
    t*m ≤ 2*p*x.length := by
  have l := size x₀
  rcases x₀.small with a|b
  · rw [Nat.mul_comm t]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact Nat.mul_le_mul (by omega) (by omega)

/-- Stripping all R's to the right produces an ambient permutation. -/
theorem to_end (x : Word) : x.Perm (erase R x ++ copies R (x.count R)) := by
  apply perm
  · rw [project,blank,List.append_nil]
    simp [erase]
  have z : (erase R x).count R = 0 := List.count_eq_zero.mpr (by simp [erase])
  simp [copies,z]

/-- The analogous permutation before distributing from the left. -/
theorem from_front (y : Word) : (copies R (y.count R) ++ erase R y).Perm y :=
  List.perm_append_comm.trans (to_end y).symm

/-- The staging cost includes the true distance to right-parking,
one exchange of the passives and the displacement of H. -/
theorem stage_ambient (hp : 2 ≤ p) (x₀ : Cell p (m+1) (t+p) x) :
    Ambient (H ++ x) (staged p m t ++ (copies R (x.count R) ++ H))
      (distance Swap x (erase R x ++ copies R (x.count R)) + (2*p+2)*x.length) := by
  have r : Ambient x (erase R x ++ copies R (x.count R))
      (distance Swap x (erase R x ++ copies R (x.count R))) := ⟨to_end x,le_rfl⟩
  have d := (exchange H x).join (r.after H)
  have s := ((sort x₀).after (copies R (x.count R))).after H
  rw [← List.append_assoc]
  apply (d.join s).weaken
  have := rectangle_bound hp x₀
  rw [show H.length = 2 by rfl,Nat.add_mul (2*p),Nat.mul_comm x.length]
  omega

end Bank
