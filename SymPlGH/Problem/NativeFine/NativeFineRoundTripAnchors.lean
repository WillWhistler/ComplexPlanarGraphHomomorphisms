module

public import SymPlGH.Problem.Native.NativeThreeSlotHostChannel
public import SymPlGH.Problem.Ordinary.OrdinaryThreeSlotDefect
public import SymPlGH.Problem.CurrentCodeMapBankAssociator
public import SymPlGH.Problem.NativeFine.NativeFineCodeCable
public import SymPlGH.Problem.SupportedUnitaryHostExpectation

/-!
# Anchored three-site channels of the native fine passage

The adjacent crossings use their original wires. The relative
braid product uses the first site as host, and the conjugated
square uses the last site through the marked mirror. Both
closures give paid expectations at their respective host.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeNeutralProbeFamily

open SymPlGH Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {Z : Type} {V : Z → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  (F : NativeNeutralProbeFamily R V)

local notation "emb" => P.field.complexEmbedding
local notation "Colour" => Fin l ⊕ Fin r

private theorem appendConstant {n m : ℕ} {A : Type} (x : A) :
    Fin.append (fun _ : Fin n => x) (fun _ : Fin m => x) = (fun _ : Fin (n+m) => x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Fin.append_left,Fin.append_right]

private theorem appendZero (n m : ℕ) :
    Fin.append (0 : Fin n → R.PortCurrent) (0 : Fin m → R.PortCurrent) = 0 :=
  appendConstant 0

variable (i : Z)
  (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
variable (keep : ∀ t : P.field.K, P.field.complexEmbedding (conj t) = star (P.field.complexEmbedding t))
variable (edge : ∀ a b, P.field.complexEmbedding (P.block a b ^ (M.period - 1)) =
    star (P.field.complexEmbedding (P.block a b)))
variable (left : ∀ j a, P.field.complexEmbedding (P.leftFields.get (M.leftLabel j) a) =
    star (P.field.complexEmbedding (P.leftFields.get j a)))
variable (right : ∀ j b, P.field.complexEmbedding (P.rightFields.get (M.rightLabel j) b) =
    star (P.field.complexEmbedding (P.rightFields.get j b)))

local notation "Site" => V i
local notation "J" => F.chart i
local notation "Pair" => orderedProductChart J J
local notation "Triple" => orderedProductChart J Pair
local notation "word" => (fun _ : Fin 3 => F.shore i)
local notation "cross" => (NativeProbeExchange.exchange (F.exchange i i))
local notation "rev" => ordinaryReverseThree Site
local notation "square" => (Matrix.submatrix (ordinaryConjugatedSquare cross) rev rev)
local notation "bank" => R.currentCodeMapBank word word 0 0 Triple Triple

private theorem paid_adjacentSelfCrossings :
    ordinaryFirstTwo cross ∈ bank ∧ ordinaryLastTwo cross ∈ bank := by
  let X := F.exchange i i
  let A := ordinaryFirstTwo X.exchange
  let B := ordinaryLastTwo X.exchange
  have hA : A ∈ bank := by
    have joined := R.currentCodeMapBank_parallel X.mem_currentCodeMapBank (F.wire i)
    have first := R.currentCodeMapBank_assocOutputRight (R.currentCodeMapBank_assocInputRight joined)
    simpa only [A,ordinaryFirstTwo,Matrix.submatrix_submatrix,Function.comp_id,
      Function.id_comp,appendConstant,appendZero] using first
  have hB : B ∈ bank := by
    have last := R.currentCodeMapBank_parallel (F.wire i) X.mem_currentCodeMapBank
    simpa only [B,ordinaryLastTwo,appendConstant,appendZero] using last
  exact ⟨hA,hB⟩

include M conj keep edge left right in
/-- The mirrored conjugated square is a sequence of four actual
adjacent crossings on the original three fine cuts. -/
theorem paid_selfConjugatedSquare : square ∈ bank := by
  obtain ⟨hA,hB⟩ := F.paid_adjacentSelfCrossings i
  have pairIso := orderedProductChart_isometry J J (F.isometry i) (F.isometry i)
  have iso := orderedProductChart_isometry J Pair (F.isometry i) pairIso
  have placedAdj := R.currentCodeMapBank_adjoint M edge left right conj keep hA
  have sew {U W : Matrix (Site × (Site × Site)) (Site × (Site × Site)) ℂ}
      (first : U ∈ bank) (next : W ∈ bank) : W * U ∈ bank :=
    R.currentCodeMapBank_series (B := Triple) (by convert iso) first next
  exact R.currentCodeMapBank_mirrorThree (F.shore i) J (sew placedAdj (sew (sew hB hB) hA))

variable [Nonempty (V i)] [Nonempty (Fin l ⊕ Fin r)]

include M conj keep edge left right in
/-- The channel of the paid square belongs to the anchored family
at the last original site. -/
theorem selfConjugatedSquare_expectation
    (real : ∀ a u, star (J a u) = J a u)
    (finite : (ResidueBoundaryGadget.rays R
      (operatorContour (neutralChannelWord (F.shore i)) (neutralChannelWord (F.shore i)))).Finite) :
    SupportedAnchoredExpectation (I := Site) R (neutralChannelWord (F.shore i)) 0 Pair
      (unitaryHostChannel square) := by
  let X := F.exchange i i
  have actual := F.paid_selfConjugatedSquare i M conj keep edge left right
  have mate := R.currentCodeMapBank_adjoint M edge left right conj keep actual
  have pairIso := orderedProductChart_isometry J J (F.isometry i) (F.isometry i)
  have placed := R.currentCodeMapBank_threeSlotHostChannel (F.shore i) J Pair real
    (by convert pairIso) actual mate
  obtain ⟨source,target,uniform,xi,live,fix⟩ :=
    ordinaryConjugatedSquare_mirror_anchors X.exchange
      (fun b c d => (X.units.first c d b).trans (if_congr eq_comm rfl rfl))
      (fun a c d => (X.units.second c d a).trans (if_congr eq_comm rfl rfl)) X.iso X.coiso
  exact SupportedAnchoredExpectation.of_placedUnitaryHostChannel J M conj keep edge left right
    (F.isometry i) placed source target uniform xi live fix finite

include M conj keep edge left right in
/-- The relative product of the two paid triple passages gives
an anchored channel at the first original fine site. -/
theorem selfBraidDefect_expectation
    (real : ∀ a u, star (J a u) = J a u)
    (finite : (ResidueBoundaryGadget.rays R
      (operatorContour (neutralChannelWord (F.shore i)) (neutralChannelWord (F.shore i)))).Finite) :
    SupportedAnchoredExpectation (I := Site) R (neutralChannelWord (F.shore i)) 0 Pair
      (unitaryHostChannel (ordinaryBraidDefect cross)) := by
  let X := F.exchange i i
  obtain ⟨a,b⟩ := F.paid_adjacentSelfCrossings i
  have pairIso := orderedProductChart_isometry J J (F.isometry i) (F.isometry i)
  have tripleIso := orderedProductChart_isometry J Pair (F.isometry i) pairIso
  have sew {U W : Matrix (Site × (Site × Site)) (Site × (Site × Site)) ℂ}
      (first : U ∈ bank) (next : W ∈ bank) : W * U ∈ bank :=
    R.currentCodeMapBank_series (B := Triple) (by convert tripleIso) first next
  have adj {U : Matrix (Site × (Site × Site)) (Site × (Site × Site)) ℂ}
      (actual : U ∈ bank) : Uᴴ ∈ bank :=
    R.currentCodeMapBank_adjoint M edge left right conj keep actual
  have actual : ordinaryBraidDefect cross ∈ bank := sew (sew a (sew b a)) (adj (sew b (sew a b)))
  have placed := R.currentCodeMapBank_threeSlotHostChannel (F.shore i) J Pair real
    (by convert pairIso) actual (adj actual)
  obtain ⟨source,target,uniform,xi,live,fix⟩ :=
    ordinaryBraidDefect_anchors X.exchange
      (fun b c d => (X.units.first c d b).trans (if_congr eq_comm rfl rfl))
      (fun a c d => (X.units.second c d a).trans (if_congr eq_comm rfl rfl)) X.iso X.coiso
  exact SupportedAnchoredExpectation.of_placedUnitaryHostChannel J M conj keep edge left right
    (F.isometry i) placed source target uniform xi live fix finite

end SymPlGH.TwoSorted.NativeNeutralProbeFamily
