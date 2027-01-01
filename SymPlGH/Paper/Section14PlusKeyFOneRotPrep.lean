module

public import SymPlGH.Paper.Section14PlusKeyFOneSideAt
public import SymPlGH.Paper.Section14PlusKeyFOneRot
public import SymPlGH.Paper.Section14PlusKeyShp

/-! # Combining the sides of a rotation, allowing one identity side -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs.GateValue
open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}
  {C : GateData T S}

theorem stackSteps_noRight (f g : GateValue C) (v : List (Fin n))
    (hf : f = ids C f.src) (he : f.src ++ v = [] ++ g.tgt) :
    stackSteps f g [] v = g := by
  rw [stackSteps, hf, ids_nil_tensor, ids_tensor_ids, he, List.nil_append, comp_ids]

theorem stackSteps_noLeft (f g : GateValue C) (u : List (Fin n))
    (hg : g = ids C g.src) (he : f.src ++ [] = u ++ g.tgt) :
    stackSteps f g u [] = f := by
  have hgt : g.tgt = g.src := congrArg GateValue.tgt hg
  rw [hgt, List.append_nil] at he
  rw [stackSteps, hg, ids_tensor_ids, tensor_ids_nil, ← he, ids_comp]

end SymPlGH.Paper.StepsDiscs.GateValue

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

section Plus

open SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs.GateValue
open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections
  SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {wsr : WordProgram}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐏𝐜" => plusColF X
local notation "𝐂𝐨" s:max => colourAt X (routeTyping X) s false
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐒" => (𝐔).withMirrors.signature
local notation "𝐂" => plusKeyGD X
local notation "𝐖" => (concreteCat X).plusProgram wsr
local notation "𝐀" => (concreteCat X).colourLetter
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐌" => Expr.mapSig (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx


local notation "𝐁" => plusDataAt X (routeTyping X) (concExtra X)
local notation "𝐰" o:max => (rotSideColours (concreteCat X) o).map (𝐥𝐨)

set_option maxHeartbeats 700000

/-- The side is either the identity of the word or the active crossing. -/
def FOneSide (o : Option (RotSide (𝐁))) (Z : Word) (ns : ℕ → ℕ) (g : GateValue (𝐂)) : Prop :=
  match o with
  | none => g = ids (𝐂) g.src
  | some sp => plusCrossSideW X sp.side Z ns = some g

theorem fOne_rot_collect (oR oL : Option (RotSide (𝐁)))
    (hne : rotSideColours (concreteCat X) oR ++ rotSideColours (concreteCat X) oL ≠ [])
    (Z : Word) (ns : ℕ → ℕ) (gR gL : GateValue (𝐂))
    (hm : gR.src ++ (𝐰 oL) = (𝐰 oR) ++ gL.tgt)
    (hR : FOneSide (X := X) oR Z ns gR) (hL : FOneSide (X := X) oL Z ns gL) :
    plusCrossChiW X (plusCrossShpOf X (rotSideColours (concreteCat X) oR ++ rotSideColours (concreteCat X) oL)) Z ns =
      some (stackSteps gR gL (𝐰 oR) (𝐰 oL)) := by
  cases oR with
  | none =>
    cases oL with
    | none => exact (hne rfl).elim
    | some sp =>
      rw [rotSideColours, rotSideColours, List.nil_append, plusCrossShpOf_one]
      refine Eq.trans (show plusCrossSideW X sp.side Z ns = some gL from hL) ?_
      exact congrArg some (stackSteps_noRight gR gL (𝐰 (some sp)) hR hm).symm
  | some sp =>
    cases oL with
    | none =>
      rw [rotSideColours, rotSideColours, List.append_nil, plusCrossShpOf_one]
      refine Eq.trans (show plusCrossSideW X sp.side Z ns = some gR from hR) ?_
      exact congrArg some (stackSteps_noLeft gR gL (𝐰 (some sp)) hL hm).symm
    | some sp' =>
      change plusCrossSideW X _ Z ns = some gR at hR
      change plusCrossSideW X _ Z ns = some gL at hL
      rw [rotSideColours, rotSideColours, plusCrossShpOf_two, plusCrossChiW, hR, hL]
      rfl

theorem fOne_id_side (o : Option (RotSide (𝐁))) {a b : List (Fin (𝐔).letters)}
    {e : OExpr (𝐔).signature a b} {ps : List ℕ}
    (he : CExpr.expandVars (𝐗) (𝐖) ((concreteCat X).idPorts wsr
      (Section14Composite.leafPorts (concreteCat X) wsr (rotSideColours (concreteCat X) o))) =
      some (⟨a, b, e⟩, ps)) :
    Expr.IdOnly (plusMirDrop X e) ∧ a = (𝐰 o) := by
  refine ⟨idOnly_mapSig_readDropK (S := (𝐔).signature) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
    (𝐏𝐜) _ (idOnly_of_expandVars_idPorts (concreteCat X) wsr (𝐗) _ he), ?_⟩
  cases o with
  | none =>
    have hs := he.symm.trans (expandVars_idPorts_rotSideColours_none (concreteCat X) wsr (𝐗))
    exact congrArg (fun E => E.1) (Prod.mk.inj (Option.some.inj hs)).1
  | some sp =>
    have hs := he.symm.trans (expandVars_idPorts_rotSideColours_some (concreteCat X) wsr (𝐗) sp)
    exact congrArg (fun E => E.1) (Prod.mk.inj (Option.some.inj hs)).1

theorem fOne_side_eval (o : Option (RotSide (𝐁)))
    {p : ℕ × Bool} (hp : p.1 < (concreteCat X).n1 wsr) {Z : Word}
    (hpw : portWordAt (𝐖) p = Z)
    (hZ : ∀ a ∈ Z, (𝐏𝐜) (𝐥𝐨 a) = false ∧ (𝐏𝐜) (𝐥𝐨 (dualLetter a)) = false)
    (hZo : ∀ a ∈ Z, a.1 ∈ (routeTable X (routeTyping X)).oldLetters)
    {u v : List (Fin (𝐔).letters)} {e : OExpr (𝐔).signature u v} {ps : List ℕ}
    (he : CExpr.expandVars (𝐗) (𝐖) (flatten (concreteCat X) wsr (sideChi (concreteCat X) wsr p o)) =
      some (⟨u, v, e⟩, ps)) :
    ((readSlots (plusMirDrop X e)).length = 0 ∨ (readSlots (plusMirDrop X e)).length = 4 * Z.length) ∧
    ∀ (ns : ℕ → ℕ) (μ : Expr.Labels (𝐏) (𝐫𝐝) (plusMirDrop X e)) (hμ : LabOne _ μ),
      CrossLayerReads Z.length ns _ μ → ∀ hP : wordPerm (𝐓𝐋𝐔).σ u = wordPerm (𝐓𝐋𝐔).σ v,
        FOneSide (X := X) o Z ns (eval (𝐂) _ μ hμ hP) := by
  cases o with
  | none =>
    have ho : Expr.IdOnly (plusMirDrop X e) :=
      idOnly_mapSig_readDropK (S := (𝐔).signature) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
        (𝐏𝐜) _ (idOnly_of_expandVars_idPorts (concreteCat X) wsr (𝐗)
          (Section14Composite.leafPorts (concreteCat X) wsr ((concreteCat X).pws wsr [p])) he)
    have hz := ew_readSlots_nil _ (readLettersOf_of_idOnly _ ho)
    exact ⟨Or.inl (congrArg List.length hz), fun _ μ hμ _ hP => eval_of_idOnly (𝐂) _ ho μ hμ hP⟩
  | some sp =>
    obtain ⟨-, -, hlen, hv⟩ := plusCrossSideW_eval (X := X) sp hp hpw hZ hZo he
    exact ⟨Or.inr hlen, hv⟩


end Plus
end SymPlGH.Paper.Section14Record
