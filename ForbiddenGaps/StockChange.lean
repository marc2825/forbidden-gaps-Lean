import ForbiddenGaps.StockPacket

/-!
# One replacement with a bounded packet, Paper II, Lemma 4.4
-/
namespace Convoy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting
variable {x y z d : Word} {j₁ j₂ l₁ r₁ m M : ℕ}

/-- The coefficient for one window. The two terms pay for ambient
motion and for the excess from the minority theorem. -/
def fee (p M : ℕ) := 2*M + (24*p+380)*M

/-- Take the cheaper of the minority estimate and the quadratic
diameter estimate on the actual window. -/
def bill (p M n : ℕ) := min (fee p M*n) (15*n*n)

/-- With at most M letters in the new packet, the selected
rearrangement takes at most fee(p,M) times the window length. -/
theorem linear_path (rules : Rules K p) (gu : Main K u) (gv : Main K v)
    (small : min (u.count L) (u.count R) ≤ M) (le : i ≤ M)
    (a : Ambient u v (2*i*u.length)) : Budget K u v (fee p M*u.length) := by
  apply (minority_path rules gu gv a.1).weaken
  rw [← Nat.mul_assoc 4,← Nat.mul_assoc 4,show 4*(6*p+95) = 24*p+380 by omega,
    fee,Nat.add_mul (2*M)]
  exact Nat.add_le_add (a.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small))

/-- Using the quadratic bound for short windows keeps the total
charge quadratic in the size of the stock. -/
theorem local_path (rules : Rules K p) (gu : Main K u) (gv : Main K v)
    (small : min (u.count L) (u.count R) ≤ M) (le : i ≤ M)
    (a : Ambient u v (2*i*u.length)) : Budget K u v (bill p M u.length) := by
  unfold bill
  rcases le_total (fee p M*u.length) (15*u.length*u.length) with h|h
  · rw [min_eq_left h]
    exact linear_path rules gu gv small le a
  rw [min_eq_right h]
  have con : Content (u.count L) (u.count o) (u.count R) u := ⟨rfl,rfl,rfl⟩
  have l := word_length con
  exact (window rules.zero gu gv a.1).weaken
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 15 (by omega)))

/-- Absorb the prescribed list d into w while putting the result z
at the front. The residual word is obtained entirely from a. -/
theorem absorb (rules : Rules K p) (g : Main K (a ++ w)) (no : L ∉ a ∨ R ∉ a)
    (fit : Seed.Fits d a) (e : (w ++ d).Perm z) (out : Packet K l r j z)
    (size : z.length ≤ M) :
    ∃ v, a.Perm (d ++ v) ∧ Budget K (a ++ w) (z ++ v) (bill p M (a ++ w).length) := by
  obtain ⟨v,s,h⟩ := select_letters fit e
  have good : Admissible K v := by
    rcases no with g|g
    · exact admissible_of_L_not_mem (absent s g)
    exact left_good (absent s g)
  exact ⟨v,s,local_path rules g (out.after rules.zero good) (rare no e size) size h⟩

/-- Collect e vacancies from a part containing at most one particle
species. The case of an empty part includes the final layout change. -/
theorem one_kind (rules : Rules K p) (s : Packet K l r j w)
    (out : Packet K l r (j+e) z) (size : z.length ≤ M)
    (no : L ∉ a ∨ R ∉ a) (need : e ≤ a.count o) (g : Admissible K (a ++ w)) :
    ∃ v, a.Perm (copies o e ++ v) ∧
      Budget K (a ++ w) (z ++ v) (bill p M (a ++ w).length) := by
  have fit : Seed.Fits (copies o e) a := by
    intro x
    cases x <;> simp [copies,List.count_replicate,need]
  have eq : (w ++ copies o e).Perm z := by
    apply Content.perm _ out.1
    obtain ⟨a₁,a₂,a₃⟩ := s.1
    simp [Content,copies,List.count_replicate,a₁,a₂,a₃]
  exact absorb rules (s.before rules.zero g) no fit eq out size

/-- Absorb one L and e vacancies from the left run. The window
is initially main because its last letter is L. -/
theorem take_left (rules : Rules K p) (out : Packet K (l+2) (r+1) (j+e) z)
    (size : z.length ≤ M) (no : R ∉ a) (has : L ∈ a) (need : e ≤ a.count o)
    (g : Admissible K (a ++ R :: spine l r j)) :
    ∃ v, R ∉ v ∧ Budget K (a ++ R :: spine l r j) (z ++ v)
      (bill p M (a ++ R :: spine l r j).length) := by
  have m : Main K (a ++ R :: spine l r j) := by
    rw [show a ++ R :: spine l r j =
      (a ++ R :: (copies R r ++ copies o j ++ copies L l)) ++ [L] by simp [spine]] at g ⊢
    exact tail_main g
  have fit : Seed.Fits (L :: copies o e) a := by
    intro x
    cases x <;> simp [copies,List.count_replicate,need,has]
  obtain ⟨v,h,d⟩ := absorb rules m (.inr no) fit (spine_perm out) out size
  exact ⟨v,absent h no,d⟩

end Convoy
