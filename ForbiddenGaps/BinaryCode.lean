import ForbiddenGaps.PairProjection

/-!
# Reading a binary projection as particles and vacancies

Delete A and send X to L and Y to vacancy. The third letter is sent
to R to extend the relabeling to the whole ambient graph.
-/
namespace Passage
open Words Words.Letter Compartments Metrics
variable {A X Y : Letter} {u v : Word} {n : ℕ}

/-- The three roles are distinct. -/
structure Roles (A X Y : Letter) : Prop where
  ax : A ≠ X
  ay : A ≠ Y
  xy : X ≠ Y
  all : ∀ a, a = A ∨ a = X ∨ a = Y

/-- Letter permutation sending (X,Y,A) to (L,o,R). -/
def code (X Y a : Letter) := if a = X then L else if a = Y then o else R

/-- Read the binary coordinates back in the original alphabet. -/
def uncode (A X Y : Letter) : Letter → Letter
  | L => X
  | o => Y
  | R => A

/-- Reading a recoded letter returns that letter. -/
theorem decode_code (r : Roles A X Y) : Function.LeftInverse (uncode A X Y) (code X Y) := by
  intro a
  rcases r.all a with rfl|rfl|rfl <;> simp [code,uncode,r.ax,r.ay,r.xy.symm]

/-- Recoding after reading has the same inverse law. -/
theorem code_decode (r : Roles A X Y) : Function.LeftInverse (code X Y) (uncode A X Y) := by
  intro a
  cases a <;> simp [code,uncode,r.ax,r.ay,r.xy.symm]

/-- Injective relabeling takes each exchange to one exchange. -/
theorem map_path (p : Steps Swap u v n) {f : Letter → Letter} (h : Function.Injective f) :
    Steps Swap (u.map f) (v.map f) n := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih =>
    obtain ⟨p,q,a,b,ne⟩ := e
    exact .cons (by simpa using Swap.mk (p.map f) (q.map f) (f a) (f b) (h.ne ne)) ih

/-- The image of a binary projection. -/
def image (A X Y : Letter) (w : Word) := (erase A w).map (code X Y)

/-- Relabeling is an isometry of binary projections. -/
theorem image_distance (r : Roles A X Y) (p : u.Perm v) :
    binary A u v = distance Swap (image A X Y u) (image A X Y v) := by
  have e : (erase A u).Perm (erase A v) := p.filter _
  have d := shortest e
  have k := shortest (e.map (code X Y))
  have t := map_path k.1 (code_decode r).injective
  have eq : uncode A X Y ∘ code X Y = id := funext (decode_code r)
  simp only [List.map_map,eq,List.map_id] at t
  exact le_antisymm (d.2 _ t) (k.2 _ (map_path d.1 (decode_code r).injective))

/-- The recoded skeleton is a single run of X particles. -/
theorem image_counts (r : Roles A X Y) (w : Word) :
    Gaps.skeleton (image A X Y w) = List.replicate (w.count X) L ∧
      (image A X Y w).count o = w.count Y := by
  induction w with
  | nil => simp [image,erase]
  | cons a w ih =>
    obtain ⟨s,k⟩ := ih
    rcases r.all a with h|h|h <;> subst a <;>
      simp [image,erase,code,r.ax,r.ay,r.xy,r.ax.symm,r.ay.symm,r.xy.symm,
        List.replicate_succ] at s k ⊢ <;> simp [s,k]

end Passage
