import ForbiddenGaps.GapOneOrders

/-!
# Reducing pair excess to the two allowed gaps, Paper II, Appendix C
-/
namespace Metrics
open Words Words.Letter Classification Counting Compartments Scan
variable {K : Set ℕ} {a b c n : ℕ} {u v : Word} {e t : ℤ}

/-- Forbidden set for the auxiliary allowed set A* = {0,1}. -/
def star : Set ℕ := {k | 1 < k}

/-- The auxiliary graph has one band containing both small gaps. -/
theorem star_interval : InitialInterval star := by
  unfold InitialInterval star
  simp only [Set.mem_setOf_eq]
  exact ⟨by omega,by omega,by intros; omega⟩

/-- A word in the auxiliary graph is legal for any rule allowing zero and one. -/
theorem star_good (h0 : 0 ∉ K) (h1 : 1 ∉ K) (h : Admissible star u) : Admissible K u := by
  intro k hk
  exact h k (show 1 < k from by
    have ne : k ≠ 0 := fun e => h0 (e ▸ hk)
    have one : k ≠ 1 := fun e => h1 (e ▸ hk)
    omega)

/-- The two scans reduce every main pair to a packed pair in A*.
The sum of the legal detour and the change of ambient distance costs at most
four access budgets. No estimate on paths within the auxiliary graph is assumed. -/
theorem reduce_to_packed (h0 : 0 ∉ K) (h1 : 1 ∉ K) (h : Pair K a b c (u,v)) :
    ∃ x y, Pair star a b c (x,y) ∧ Admissible positive x ∧ Admissible positive y ∧
      distance (edges K) u v + distance Swap x y ≤
        distance Swap u v + distance (edges star) x y + 4 * eta a b c := by
  obtain ⟨x,i,cx,_,ax,s,le⟩ := low_access h0 h1 h.2.1 h.1
  obtain ⟨y,j,cy,_,ay,r,lt⟩ := low_access h0 h1 h.2.2.1 (content_step h.1 h.2.2.2)
  have px : u.Perm x := (show Packing.Path K u x from s.reach).perm
  have py : v.Perm y := (show Packing.Path K v y from r.reach).perm
  have p : u.Perm v := h.2.2.2
  have xy := px.symm.trans (p.trans py)
  have mx := interval_main star_interval (low_good (packed_low star_interval.1 ax))
  have my := interval_main star_interval (low_good (packed_low star_interval.1 ay))
  refine ⟨x,y,⟨cx,mx,my,xy⟩,ax,ay,?_⟩
  have d := (pair_exact star_interval.1 mx my xy).1
  have path := (s.join (d.1.mono (F := edges K)
    (fun _ _ q => ⟨star_good h0 h1 q.1,star_good h0 h1 q.2.1,q.2.2⟩))).join
    (r.reverse (fun _ _ e => e.symm))
  have l : distance (edges K) u v ≤ i + distance (edges star) x y + j :=
    (exact_of_steps path).2 _ path
  have sx : distance Swap x u ≤ i := (Passage.shortest px.symm).2 _
    ((s.mono (F := Swap) (fun _ _ z => z.2.2)).reverse (fun _ _ z => z.symm))
  have sy : distance Swap v y ≤ j :=
    (Passage.shortest py).2 _ (r.mono (fun _ _ z => z.2.2))
  have x1 := Passage.triangle px.symm p
  have x2 := Passage.triangle (px.symm.trans p) py
  omega

/-- The full maximum pair excess is bounded by its value for A* plus 24n.
The empty word is included by the binary isometry. -/
theorem excess_reduction (h0 : 0 ∉ K) (h1 : 1 ∉ K)
    (h : PairExcess K n e) (g : PairExcess star n t) : e ≤ t + 24*(n : ℤ) := by
  obtain ⟨⟨u,v⟩,p,rfl⟩ := h.1
  let a := u.count L
  let b := u.count o
  let c := u.count R
  have pair : Pair K a b c (u,v) := ⟨⟨rfl,rfl,rfl⟩,p.2⟩
  have len : a+b+c = n := (word_length pair.1).symm.trans p.1
  dsimp only
  by_cases z : a = 0
  · have miss : a*b*c = 0 := by simp [z]
    rw [binary_isometry h0 pair.1 miss pair.2.2.2]
    dsimp only
    obtain ⟨q,hq⟩ := pair_exists star_interval.1 a b c
    have bound := g.2 q (hq.at_length len)
    dsimp only at bound
    rw [binary_isometry star_interval.1 hq.1 miss hq.2.2.2] at bound
    omega
  obtain ⟨x,y,xy,_,_,cost⟩ := reduce_to_packed h0 h1 pair
  have bound := g.2 (x,y) (xy.at_length len)
  dsimp only at bound
  unfold eta at cost
  omega

end Metrics
