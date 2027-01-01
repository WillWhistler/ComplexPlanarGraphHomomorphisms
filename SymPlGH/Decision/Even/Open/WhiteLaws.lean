module

public import SymPlGH.Decision.Even.Open.MoveTransitions
public import SymPlGH.Decision.Even.Open.FoldedEmission
public import SymPlGH.Decision.Even.Open.EmissionMirror
public import SymPlGH.Decision.Even.Open.OpenLaws
public import SymPlGH.Decision.Even.Open.StateVac

/-!
# What the white moves read of the plane maps

Lemma 14.20 (a disk with only old content has state `J(ω_B ⊗ ω_A)` where `J` is natural for
both physical wires), Theorem 14.10 and Lemma 14.11 (the unshaded bigon with distinct hosts and the unshaded leaf with
repeated host) and Theorem 42.1 (at a disk the collection rule applies, and in a folded emission the old body is
natural and allowed). Besides the laws of the kit, the white moves read of the plane maps (`WhiteLaws`):

* the normal form of the old content (`OldNF`) on the plane maps;
* the vacua of the banks plane (`VacPlane`) and passing the opposite strand (`VacOpposite`);
* the emitted states plane at hubs of both shores (`EmissionPlane`, `EmissionPlaneR`);
* the folded emission of the kit (`FoldedEmission`).

The white moves as transitions of the open induction are the white bigon (`WBTransitions`) and the white leaf petal
(`WLPTransitions`): every state with the invariant at such a move has a finite list of states with the invariant on
fewer darts, one per term of the normal form of the old content of the disk or petal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even (PlaneMaps)

/-- **What the white moves read of the plane maps**: the normal form of the old content, the vacua of the banks plane
and passing the opposite strand, the emitted states plane at hubs of both shores, and the folded emission. -/
structure WhiteLaws (Kt : OpenKit) (decs : Bool → List ℕ) (PM : PlaneMaps Kt.dim ℂ) (bank : Bool → Letter → Prop)
    (vac : Letter → ℕ → ℂ) (GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop) : Prop where
  nf : OldNF Kt.dim Kt.q Kt.pass bank vac PM.mem GenMap
  vacOpp : VacOpposite Kt bank vac
  vacPlane : VacPlane bank vac PM
  emitL : EmissionPlane Kt.dim bank vac GenMap PM
  emitR : EmissionPlaneR Kt.dim bank vac GenMap PM
  fold : FoldedEmission Kt bank vac decs

/-- **The white bigon as transitions** (Theorem 14.10, the unshaded bigon with distinct hosts): at a white face of
length two other than the outer face, with distinct opposite faces. -/
def WBTransitions (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ) (PM : PlaneMaps Kt.dim ℂ) : Prop :=
  MoveTransitions Kt (OpenInv Kt letters decs PM) fun st d => BigonAt st.S st.OuterP d ∧ st.C.faceColour d = false

/-- **The white leaf petal as transitions** (Lemma 14.11, the unshaded leaf with repeated host): at an unmarked
vertex of degree two whose two edges bound a white face of length two other than the outer face. -/
def WLPTransitions (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ) (PM : PlaneMaps Kt.dim ℂ) : Prop :=
  MoveTransitions Kt (OpenInv Kt letters decs PM) fun st d =>
    LeafAt st.S st.OuterP st.markedP d ∧ st.C.faceColour d = false

end SymPlGH.Decision.Even.Open
