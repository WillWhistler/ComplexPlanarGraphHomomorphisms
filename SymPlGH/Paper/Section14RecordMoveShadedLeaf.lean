module

public import SymPlGH.Paper.Section14RecordMoveShaded
public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# The shaded doubled leaf on records (Lemma 14.9(b), proof of Lemma 14.23): the parts

The move at a doubled leaf whose bigon is shaded, at the dart `d` of the leaf vertex `u` (darts `d`, `L d`; the hub
has the darts `R d` and `R (L d) = L (R d)`), is the shaded bigon at `d` in which the two faces across the edges of
the bigon are one unshaded face `W`, and the leaf loses its two edges:

* the darts of the two edges of the leaf go, and the rotation at the hub bridges the gap (`ubCode`);
* the tree of `u`, seen from its corner in the bigon, with the graft of that corner at its root, is a closed tree
  (`closedWith`), brought to normal form; it is the tree of a box of Lemma 14.22 (`Record.slParts`);
* the tree of the hub receives the graft at its corner in the bigon, as in the shaded bigon; when the hub has degree
  two as well (the final digon, `DartCode.slFinal`) its tree is closed in the same way.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

namespace DartCode

variable (c : DartCode) (d : ℕ)

/-- The side of the leaf vertex of the dart `d`. -/
def slSide : Bool := c.shore.getD d false

/-- **The final digon**: the hub has degree two as well. -/
def slFinal : Bool := decide (c.L (c.L (c.R d)) = c.R d)

/-- The end `x` (on the shore `L`) of the bigon is closed: it is the leaf, or the digon is final. -/
def slClosedX : Bool := !c.slSide d || c.slFinal d

/-- The end `y` (on the shore `R`) of the bigon is closed. -/
def slClosedY : Bool := c.slSide d || c.slFinal d

end DartCode

/-- **A tree closed by the graft at its root corner**: the equality tensor of the tree and the graft. -/
def closedWith (t g : RTree) : RTree := .equality (.cons t (.cons g .nil))

/-- **The parts of the shaded doubled leaf at the dart `d`**: those of the shaded bigon, the tree of each closed end
being the closed tree of its tree and its graft, in normal form. -/
def Record.slParts (r : Record) (d : ℕ) : SBParts :=
  let c := r.graph
  let p := r.sbParts d
  let b := r.sbKeyBound
  let tx := if c.slClosedX d then closedWith p.vx.1.2 p.xg
    else RTree.sbSubstCorner (c.sbCname (c.sbP d)) p.xg p.vx.1.2
  let ty := if c.slClosedY d then closedWith p.vy.1.2 p.yg
    else RTree.sbSubstCorner (c.sbCname (c.sbQ d)) p.yg p.vy.1.2
  let nx := tx.norm (p.sLL.2, 2 * b + 1 + p.sL.1.length)
  { p with nx := nx, ny := ty.norm nx.2.1 }

/-- The closed tree of the leaf, in normal form. -/
def Record.slLeafTree (r : Record) (d : ℕ) : RTree :=
  if r.graph.slSide d then (r.slParts d).ny.1 else (r.slParts d).nx.1

/-- The tree of the hub after the move, in normal form (closed in the final digon). -/
def Record.slHubTree (r : Record) (d : ℕ) : RTree :=
  if r.graph.slSide d then (r.slParts d).nx.1 else (r.slParts d).ny.1

/-- The program after the normal forms. -/
def Record.slProgram (r : Record) (d : ℕ) : WordProgram := (r.slParts d).ny.2.1.1

/-! ## The darts -/

theorem length_filter_four (n a b c e : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    ((List.range n).filter fun i => !(decide (i = a) || decide (i = b) || decide (i = c) || decide (i = e))).length
      + 4 = n := by
  have hsplit := List.length_eq_length_filter_add (l := List.range n)
    (fun i => !(decide (i = a) || decide (i = b) || decide (i = c) || decide (i = e)))
  rw [List.length_range] at hsplit
  have hp : ((List.range n).filter fun i =>
      !!(decide (i = a) || decide (i = b) || decide (i = c) || decide (i = e))).Perm [a, b, c, e] := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) _).2
    · intro x
      simp only [List.mem_filter, List.mem_range, Bool.not_not, Bool.or_eq_true, decide_eq_true_eq,
        List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨-, h⟩; tauto
      · intro h; refine ⟨?_, by tauto⟩; rcases h with h | h | h | h <;> subst h <;> assumption
    · simp [hab, hac, hae, hbc, hbe, hce]
  have := hp.length_eq
  simp only [List.length_cons, List.length_nil] at this
  omega

/-- **Four darts go**: at a doubled leaf whose four darts are distinct darts of the code, the code after the move has
four darts fewer. -/
theorem ubCode_count_leaf (c : DartCode) (d : ℕ) (h₁ : d < c.count) (h₂ : c.F d < c.count) (h₃ : c.R d < c.count)
    (h₄ : c.R (c.F d) < c.count) (h₁₂ : d ≠ c.F d) (h₁₃ : d ≠ c.R d) (h₁₄ : d ≠ c.R (c.F d))
    (h₂₃ : c.F d ≠ c.R d) (h₂₄ : c.F d ≠ c.R (c.F d)) (h₃₄ : c.R d ≠ c.R (c.F d)) :
    (ubCode c d).count + 4 = c.count := by
  have := length_filter_four c.count d (c.F d) (c.R d) (c.R (c.F d)) h₁ h₂ h₃ h₄ h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄
  simp only [ubCode, DartCode.restrict]
  convert this using 4
  funext i
  rfl

end SymPlGH.Paper.Section14Record
