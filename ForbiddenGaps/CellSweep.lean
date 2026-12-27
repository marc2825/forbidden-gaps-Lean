import ForbiddenGaps.CellStep

/-!
# Simultaneous preparation at a common passive projection in Lemma 4.5, Paper II
-/
namespace Partitioning
open Words Words.Letter Compartments Metrics Passage Symmetry Packing
open Stocks Sweep Classification Park Counting Gaps Slides
variable {K : Set ℕ} {u v w a b t x y z s : Word} {p i j k l r h q m n : ℕ}
variable {X Y : Letter} {d f g : Word}

/-- Pair two sequences cell by cell. Their raw lengths, physical
cut positions and moving populations need not agree. -/
inductive Tandem (X Y : Letter) (p : ℕ) : Word → Word → Prop
  | nil : Tandem X Y p [] []
  | cons {h q : ℕ} {x y u v : Word} (left : Block X Y p h q x)
      (right : Block X Y p h q y) (tail : Tandem X Y p u v) :
      Tandem X Y p (x ++ u) (y ++ v)

/-- Read a nonterminal cut of the plan in one of the input words. -/
theorem stage (mode : Mode X Y) (rules : Rules K p) (hp : 2 ≤ p)
    (pay : Transfer Y p l r i j h q s) (pos : 0 < s.count L) (cut : Start t)
    (x : Exterior K p a) (g : Admissible K u) (e : erase X u = s ++ t) :
    ∃ w b c, u = b ++ c ∧ Block X Y p h q w ∧ Exterior K p (a ++ w) ∧
      Admissible K c ∧ erase X c = t ∧
      Budget K (a ++ (stock Y p l r ++ u))
        ((a ++ w) ++ (stock Y p i j ++ c)) (rate p*b.length) := by
  obtain ⟨b,c,rfl,hb,hc,f⟩ := raw_cut e cut
  subst s
  have l : 0 < b.length := by
    rw [(counts mode b).1] at pos
    exact lt_of_lt_of_le pos List.count_le_length
  obtain ⟨w,d,y,k⟩ := perform mode rules hp pay x (prefix_good g) (f.free (suffix_good g)) l le_rfl
  exact ⟨w,b,c,rfl,d,y,suffix_good g,hc,k⟩

/-- The common residual packet after the one final donation. -/
def residual (Y : Letter) (p : ℕ) := stock Y p (p+6) 8

/-- Both linear path budgets follow by induction on a single plan.
Only nonterminal pieces pay their raw lengths. -/
theorem sweep (mode : Mode X Y) (rules : Rules K p) (hp : 2 ≤ p)
    (pl : Plan Y p l r s) (fa : Exterior K p a) (fb : Exterior K p b)
    (gu : Admissible K u) (gv : Admissible K v) (eu : erase X u = s) (ev : erase X v = s) :
    ∃ x y, Tandem X Y p x y ∧
      Budget K (a ++ (stock Y p l r ++ u)) (a ++ (x ++ residual Y p)) (rate p*(u.length+1)) ∧
      Budget K (b ++ (stock Y p l r ++ v)) (b ++ (y ++ residual Y p)) (rate p*(v.length+1)) := by
  induction pl generalizing a b u v with
  | final pay =>
    obtain ⟨w,c,d⟩ := terminal mode rules hp pay fa gu eu
    obtain ⟨z,f,k⟩ := terminal mode rules hp pay fb gv ev
    exact ⟨w ++ [],z ++ [],.cons c f .nil,by rwa [List.append_nil],by rwa [List.append_nil]⟩
  | step pay pos cut _ ih =>
    obtain ⟨w,m,t,rfl,c,hw,gt,et,d⟩ := stage mode rules hp pay pos cut fa gu eu
    obtain ⟨z,n,s,rfl,f,hz,gs,es,k⟩ := stage mode rules hp pay pos cut fb gv ev
    obtain ⟨x,y,rest,j,i⟩ := ih hw hz gt gs et es
    refine ⟨_,_,.cons c f rest,?_,?_⟩
    · rw [List.length_append,Nat.add_assoc,Nat.mul_add]
      simpa only [List.append_assoc] using d.join j
    rw [List.length_append,Nat.add_assoc,Nat.mul_add]
    simpa only [List.append_assoc] using k.join i

end Partitioning
