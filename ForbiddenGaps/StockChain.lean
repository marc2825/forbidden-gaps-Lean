import ForbiddenGaps.StockContact
import ForbiddenGaps.StockPacket

/-!
# Repeated access to contacts, Paper II, Lemma 4.4
-/
namespace Convoy
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
variable {K : Set ℕ} {u v w a b t : Word} {n p e i j k l r : ℕ}

open Stocks Sweep Classification
variable {q h c N : ℕ}

open Park Counting
variable {x y z d : Word} {j₁ j₂ l₁ r₁ m M : ℕ}

/-- The terminal string (LR)^h. -/
def chain : ℕ → Word
  | 0 => []
  | h+1 => chain h ++ [L,R]

/-- Appending a contact gives a new free left exterior. -/
theorem chain_left (h0 : 0 ∉ K) (h : ℕ) : Pile.Left K (chain h) := by
  induction h with
  | zero => exact ⟨admissible_nil,by decide⟩
  | succ h ih => simpa [chain] using ih.seal h0 (u := [L]) (by simp)

/-- No vacancy is needed to assemble the string of contacts. -/
theorem chain_counts (h : ℕ) : Content h 0 h (chain h) := by
  induction h with
  | zero => simp [chain,Content]
  | succ h ih =>
    obtain ⟨x,b,y⟩ := ih
    simp [Content,chain,x,b,y]

/-- A nonempty chain can serve as the moving packet. -/
theorem chain_spec (h0 : 0 ∉ K) (h : ℕ) : Packet K (h+1) (h+1) 0 (chain (h+1)) :=
  ⟨chain_counts _,chain_left h0 _,chain h,[],rfl⟩

/-- Assemble h+2 contacts using only h+2 of each species. The
last application leaves two contacts and needs no extra particles.
All contacts set aside earlier remain fixed. -/
theorem assemble (rules : Rules K p) (g : Main K u) (hl : h+2 ≤ u.count L)
    (hr : h+2 ≤ u.count R) :
    ∃ v, Budget K u (v ++ chain (h+2)) ((h+1)*pick p*u.length) := by
  induction h generalizing u with
  | zero =>
    obtain ⟨v,_,d⟩ := take_last rules g hl hr
    exact ⟨v,by simpa [chain] using d⟩
  | succ h ih =>
    obtain ⟨v,m,d⟩ := take_last rules g (by omega) (by omega)
    have l := d.perm.count_eq L
    have r := d.perm.count_eq R
    obtain ⟨w,f⟩ := ih m (by simp at l; simp; omega) (by simp at r; simp; omega)
    have y := d.join (f.right (pair_free rules.zero))
    have len := d.perm.length_eq
    have le : (v ++ [L,R]).length ≤ u.length := by rw [len]; simp
    have b := Nat.mul_le_mul_left ((h+1)*pick p) le
    refine ⟨w,?_⟩
    rw [show chain (h.succ+2) = chain (h+2) ++ [L,R] by rfl,← List.append_assoc,
      Nat.succ_mul (h+1),Nat.add_mul ((h+1)*pick p)]
    exact y.weaken (by omega)

end Convoy
