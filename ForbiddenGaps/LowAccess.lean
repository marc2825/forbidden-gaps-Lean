import ForbiddenGaps.TwoScans
import ForbiddenGaps.OrderBounds

/-!
# Access to the low graph and the linear diameter bound, Paper II C.1
-/
namespace Metrics
open Words Words.Letter Classification Counting Compartments Scan
variable {K : Set ℕ} {a b c d n : ℕ} {e : ℤ} {u v : Word}

/-- The manuscript's access cost for a content with m = a+c particles. -/
def eta (a b c : ℕ) := 6*b+(a+c)+1

/-- A low representative reached with the claimed cost. The construction
also proves that every bond of this particular representative is packed. -/
theorem low_access (h0 : 0 ∉ K) (h1 : 1 ∉ K) (main : Main K u) (con : Content a b c u) :
    ∃ w i, Content a b c w ∧ LowWord K w ∧ Admissible positive w ∧
      Steps (edges K) u w i ∧ i ≤ eta a b c := by
  obtain ⟨w,ok,p⟩ := packed_access h0 h1 main
  obtain ⟨i,le,s⟩ := p.path
  refine ⟨w,i,content_step con p.perm,packed_low h0 ok,ok,s,?_⟩
  rw [con.1,con.2.1,con.2.2] at le
  unfold eta
  omega

/-- Paths in the induced low graph are legal in the original graph. -/
theorem low_edge (s : edges (lowForbidden K) u v) : edges K u v :=
  ⟨low_good (low_iff.mp s.1),low_good (low_iff.mp s.2.1),s.2.2⟩

/-- Route a main pair through the low graph, paying for access at both ends. -/
theorem via_low {p : Word × Word} (h0 : 0 ∉ K) (h1 : 1 ∉ K) (h : Pair K a b c p) :
    distance (edges K) p.1 p.2 ≤ B a b c + 2*eta a b c := by
  obtain ⟨x,i,cx,gx,_,s,le⟩ := low_access h0 h1 h.2.1 h.1
  obtain ⟨y,j,cy,gy,_,t,lt⟩ := low_access h0 h1 h.2.2.1 (content_step h.1 h.2.2.2)
  obtain ⟨k,lk,r⟩ := short_route (low_interval h0 h1) cx cy (low_iff.mpr gx) (low_iff.mpr gy)
  have d := (s.join (r.mono (F := edges K) (fun _ _ e => low_edge e))).join
    (t.reverse (fun _ _ e => e.symm))
  exact ((exact_of_steps d).2 _ d).trans (by omega)

/-- Paper II, Proposition C.1, the diameter estimate for mixed content. -/
theorem low_upper (h0 : 0 ∉ K) (h1 : 1 ∉ K) (mix : 0 < a*c) (m : Diameter K a b c d) :
    d ≤ b*(a+c)+a*c + 2*eta a b c ∧
    b*(a+c)+a*c + 2*eta a b c ≤ b*(a+c)+a*c + 12*(a+b+c) := by
  obtain ⟨p,hp,rfl⟩ := m.1
  have upper := via_low h0 h1 hp
  have pos : 0 < a := Nat.pos_of_ne_zero (fun z => by simp [z] at mix)
  rw [show B a b c = b*(a+c)+a*c by unfold B; ring] at upper
  refine ⟨upper,?_⟩
  unfold eta
  omega

end Metrics
