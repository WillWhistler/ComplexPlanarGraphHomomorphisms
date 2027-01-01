module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCounts
public import SymPlGH.Paper.Section14RecordMoveWBPieces
public import SymPlGH.Decision.Even.Open.StateWLPNorm
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvShape

/-!
# The clearing before the unshaded doubled leaf (Lemma 14.11)

At a doubled leaf whose bigon is unshaded, with the leaf vertex at the darts `d` and `L d`, the tree of the hub is
cleared at the corner `P_x` of the dart `R (L d)` (`Record.clearVertex`): seen from `P_x` and made bare, the readouts
of the hub that lie in the bigon (the chains before the leg of `P_z`) leave it and end the stretch on the edge of
`L d`. The tree of the hub is then an equality tensor whose first leg is the leg of `P_z`, crossed by one string `U` or
by none (`hubSplit`).

* `wlpClear`: the clearing on records.
* `WLPClearSpec`: what it gives against the cleared state `wlpClear` of the lift of the state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The clearing before the unshaded doubled leaf at `d`** (proof of Lemma 14.11): the tree of the hub cleared at
the corner `P_x` of the dart `R (L d)`. -/
def wlpClear (r : Record) (d : ℕ) : Record := r.clearVertex (r.graph.R (r.graph.L d))

/-- The expression nodes the clearing of a vertex writes, at most, for `λ` tree leaves. -/
def clearVertexExprBound (lam : ℕ) : ℕ := 4 * lam

section Spec

variable (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The clearing before the unshaded doubled leaf on records** (proof of Lemma 14.11, with Lemma 14.23). Let the
record `r` of the run describe the clean unmarked state `st` with the enumeration `e`, let the lift of `st` at the white
corner `c` of the outer face have an unshaded doubled leaf at the dart `d`, and let `i = e d`. Then `wlpClear r i`
describes, with some naming and the same enumeration, the cleaned cleared state `clean ((st.liftAt c).wlpClear d)`;
it keeps the invariants between the stages, the sound forms, the dart code, the exponent, the corner and readout
leaves, the tree leaves and the vertex trees, it is cleared at the doubled leaf as the move reads it (`LeafShape`)
and the cleared tree of the hub splits (`hubSplit`), its program nodes with three for each crossing grow by at most
`3λ`, it writes at most `clearVertexExprBound λ` expression nodes, and its crossings grow by at most `λ`. -/
def WLPClearSpec (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E) : Prop :=
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c d : Dt),
    KitLaws Kt letters decs →
    DenotesE Kt K r nm e st → UInv Kt letters decs PM st → st.Clean → RunInv K r →
    (∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) → r.FormsSound K Kt →
    st.pieces = [.face ds] → LiftSpot st ds c → OpenInv Kt letters decs PM (st.liftAt c) →
    WLPAt (st.liftAt c) d →
    ∃ (nm' : Naming) (e' : Dt ≃ Fin (wlpClear r (e d).val).graph.count),
      DenotesE Kt K (wlpClear r (e d).val) nm' e' (clean ((st.liftAt c).wlpClear d)) ∧
      (∀ x, (e' x).val = (e x).val) ∧
      StageInv K letters (wlpClear r (e d).val) ∧ (wlpClear r (e d).val).FormsSound K Kt ∧
      (wlpClear r (e d).val).graph = r.graph ∧ (wlpClear r (e d).val).q = r.q ∧
      (wlpClear r (e d).val).treeCorners = r.treeCorners ∧
      (wlpClear r (e d).val).treeReadouts = r.treeReadouts ∧
      (wlpClear r (e d).val).vertexTrees.length = r.vertexTrees.length ∧
      (wlpClear r (e d).val).treeLeaves = r.treeLeaves ∧ LeafShape (wlpClear r (e d).val) (e d).val ∧
      (∃ U cz th, hubSplit ((wlpClear r (e d).val).vertexTreeAt ((wlpClear r (e d).val).graph.leafR₂ (e d).val)) =
        some (U, cz, th)) ∧
      (wlpClear r (e d).val).programNodes + 3 * (wlpClear r (e d).val).treeCrossings ≤
        r.programNodes + 3 * r.treeCrossings + 3 * r.treeLeaves ∧
      (wlpClear r (e d).val).exprNodes ≤ r.exprNodes + clearVertexExprBound r.treeLeaves ∧
      (wlpClear r (e d).val).treeCrossings ≤ r.treeCrossings + r.treeLeaves

end Spec

end SymPlGH.Paper.Section14Record
