import ForbiddenGaps.StockSelection

/-!
# The invariant at a free cut, Paper II, Lemma 4.4
-/
namespace Convoy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting
variable {x y z d : Word} {j₁ j₂ l₁ r₁ m M : ℕ}

/-- A packet has fixed particle counts, j vacancies, a free cut on
its right and an internal contact. No left boundary condition is needed. -/
def Packet (K : Set ℕ) (l r j : ℕ) (w : Word) :=
  Content l j r w ∧ Pile.Left K w ∧ Contact w

/-- The packet length is the sum of its three prescribed counts. -/
theorem Packet.size (s : Packet K l r j w) : w.length = l+j+r := word_length s.1

/-- A contact remains a contact under arbitrary extension on the left. -/
theorem prefix_contact (c : Contact w) (a : Word) : Contact (a ++ w) := by
  obtain ⟨x,y,rfl⟩ := c
  exact ⟨a ++ x,y,by simp⟩

/-- A contact remains a contact under arbitrary extension on the right. -/
theorem suffix_contact (c : Contact w) (a : Word) : Contact (w ++ a) := by
  obtain ⟨x,y,rfl⟩ := c
  exact ⟨x,y ++ a,by simp⟩

/-- The packet supplies a contact in the initial window. -/
theorem Packet.before (s : Packet K l r j w) (h0 : 0 ∉ K)
    (g : Admissible K (a ++ w)) : Main K (a ++ w) :=
  contact_main h0 g (prefix_contact s.2.2 a)

/-- Any legal remainder may follow the packet in the target window. -/
theorem Packet.after (s : Packet K l r j w) (h0 : 0 ∉ K)
    (g : Admissible K v) : Main K (w ++ v) :=
  contact_main h0 ((admissible_append _ _).mpr
    ⟨s.2.1.1,g,fun h => (s.2.1.2 h).elim⟩) (suffix_contact s.2.2 v)

/-- The part of the intermediate packet before the two retained
letters LR. It ends in L even when l is zero. -/
def spine (l r j : ℕ) : Word := copies R r ++ copies o j ++ copies L l ++ [L]

/-- A convenient intermediate layout for l+2 L's and r+1 R's. -/
def slot (l r j : ℕ) : Word := spine l r j ++ [L,R]

/-- All vacancies lie between an R run and an L run. Thus the only
bond of the intermediate layout is the displayed contact. -/
theorem slot_spec (h0 : 0 ∉ K) (l r j : ℕ) : Packet K (l+2) (r+1) j (slot l r j) := by
  have h : Admissible K (spine l r j) := by
    unfold spine
    rw [List.append_assoc (copies R r ++ copies o j)]
    exact ((parked K r).pad j).add h0 (by simp [copies])
  refine ⟨?_,⟨(Flip.admissible_LR _ []).mpr ⟨h,h0,admissible_nil⟩,?_⟩,
    ⟨spine l r j,[],rfl⟩⟩
  · simp [Content,slot,spine,copies,List.count_replicate]
  · simp [slot,last]

/-- During the second replacement the R retained on the left joins
the spine. Adding one L and e vacancies restores a full packet. -/
theorem spine_perm (s : Packet K (l+2) (r+1) (j+e) z) :
    ((R :: spine l r j) ++ (L :: copies o e)).Perm z := by
  apply Content.perm _ s.1
  simp [Content,spine,copies,List.count_replicate]

end Convoy
