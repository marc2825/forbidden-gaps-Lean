import ForbiddenGaps.BankStage

/-!
# Contents and admissibility of the restoration core in Lemma 4.6, Paper II
-/
namespace Bank
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
open Partitioning
variable {d e g C : ℕ}
variable {b₁ b₂ : Word} {N t : ℕ}

/-- The part of J preceding the p vacancies used for protection. -/
def stub : Word := [L,R,R,R]

/-- The portion of the restoration core where the two exceptional
letters meet the reduced stock. -/
def smallCore (p : ℕ) := reduced p ++ [R,L]

/-- Only p+5 letters are involved in this ambient reordering. -/
theorem small_core (p : ℕ) :
    Ambient (smallCore p) ((L :: copies o p) ++ stub) ((p+5)*(p+5)) := by
  have e : (smallCore p).Perm ((L :: copies o p) ++ stub) := by
    apply List.perm_iff_count.mpr
    intro s
    cases s <;> simp [smallCore,reduced,stub,copies,List.count_replicate]
  have d := Convoy.reorder_all e
  simpa [smallCore,stub,reduced,copies] using d

/-- Both cores begin and end with particles, so inserting guards
leaves their first and last letters in the predicted positions. -/
theorem boundaries (f : Cell p (m+1) (t+p) y) (g : ℕ) :
    Starts (core p m t g) ∧ Starts (y ++ stub) ∧
    Starts (sigma (core p m t g)) ∧ Starts (sigma (y ++ stub)) := by
  obtain ⟨v,rfl⟩ := f.begins
  refine ⟨⟨L,_,by decide,rfl⟩,⟨L,_,by decide,rfl⟩,?_,?_⟩
  · rw [core,sigma_append]
    exact ⟨R,_,by decide,rfl⟩
  rw [sigma_append]
  exact ⟨L,_,by decide,rfl⟩

/-- Both cores are main. An explicit contact is supplied by J on
the source side and by the fixed stub on the destination side. -/
theorem cores_main (h0 : 0 ∉ K) (f : Cell p (m+1) (t+p) y) (g : ℕ) :
    Main K (core p m t g) ∧ Main K (y ++ stub) := by
  have d := add_R (reduced_free h0 (a := []) admissible_nil p) g
  rw [List.nil_append] at d
  have z := (d.pad t).add h0 (u := copies L m ++ [R,L]) (by simp [copies])
  have src : Admissible K (core p m t g) := by rw [core,List.append_assoc]; exact z
  have dst : Admissible K (y ++ stub) := (Flip.admissible_LR y [R,R]).mpr
    ⟨(f.free h0).1,h0,admissible_of_L_not_mem (by simp)⟩
  exact ⟨contact_main h0 src ⟨[],_,rfl⟩,contact_main h0 dst ⟨y,[R,R],rfl⟩⟩

/-- The moving population can be large. The other two counts
still satisfy the bound used by the local excess estimate. -/
theorem core_bound (hp : 2 ≤ p) (f : Cell p (m+1) (t+p) y) (g : ℕ) :
    (core p m t g).count L ≤ 3*p ∨ (core p m t g).count o ≤ 3*p := by
  have := f.small
  simp [core,reduced,copies,List.count_replicate]
  omega

/-- The length of the restoration window is independent of the
surplus crossing to the next cell. -/
theorem core_size (hp : 2 ≤ p) (f : Cell p (m+1) (t+p) y) :
    (core p m t (y.count R)).length ≤ 2*y.length := by
  have l := size f
  have s := f.large
  simp [core,reduced,copies]
  omega

end Bank
