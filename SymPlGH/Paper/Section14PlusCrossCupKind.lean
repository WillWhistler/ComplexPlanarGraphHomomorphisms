module

public import SymPlGH.Paper.Section14PlusCrossCupVals
public import SymPlGH.Paper.Section14PlusWrapCrossKindDrops
public import SymPlGH.Paper.Section14PlusColourRule3Key
public import SymPlGH.Paper.Section14PlusDiscBandExpand

/-! # The nested cup readings in the gate of a crossing key -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable
variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐂" => concreteCat X
local notation "𝐊" r₀:max => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐏𝐃" => plusDataKit X (routeBlocks X) (routeBanks X)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)


local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
local notation "𝐑𝐝" => bandRightW (fun a => 𝐥𝐨 (dualLetter a)) (x :: xs)
local notation "𝐏₀" => dropReads (fun i => Q (i + 2)) eP
local notation "𝐂₀" => dropReads (fun i => Q (i + (2 + Expr.arity eP))) cupE
local notation "𝐗₀" => dropReads (fun i => Q (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE
local notation "𝐡𝐐" => cbBand_hQ X x xs up
local notation "𝐆" => wrapYGate (𝐏₀) (𝐂₀) (idsE (𝐑𝐝)) (𝐗₀) h₁
local notation "𝐁" => bandCupE (fa := 𝐥𝐨) (fb := fun a => 𝐥𝐨 (dualLetter a)) (𝐫𝐜) (x :: xs)

/-- The prescribed readings of the two parts of the original expansion give the cup and crossing
readings at exactly the labels extracted by regrouping the wrap at the key. -/
theorem plusCross_gate_layer_reads_of_kind (ws : WordProgram) (Q : ℕ → Bool) (ρ : Equiv.Perm 𝐕)
    {x : Letter} {xs : List Letter}
    (hold : ∀ a ∈ x :: xs, a.1 ∈ (𝐂).oldNames)
    {wP wP' Cw up vd : List (Fin (𝐔).letters)}
    (eP : Expr (𝐔).signature wP wP') (cupE : Expr (𝐔).signature [] Cw)
    (chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) (x :: xs)) (bandLeftW (𝐥𝐨) (x :: xs) ++ up))
    (ed : Expr (𝐔).signature up vd)
    (h₁ : (wP' ++ bandLeftW (𝐥𝐨) (x :: xs)) ++ (𝐑𝐝) = wP' ++ Cw)
    (hC : CExpr.expandVars (𝐗) ((𝐂).plusProgram ws) ((𝐂).cupPorts ws (Section14Composite.leafPorts (𝐂) ws (x :: xs))) =
      some (⟨_, _, cupE⟩, []))
    (μ : Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: xs)))
      (idsE (𝐑𝐝)) chiE ed h₁))
    (hK : KindDrops (fun i => Q (i + (2 + Expr.arity eP))) (colF (𝐂)) cupE)
    (ns : ℕ → ℕ)
    (hr : CupLayerReads ns (𝐂₀)
      (dropLab (fun i => Q (i + (2 + Expr.arity eP))) cupE μ.2.1.2.2) ∧
      CrossLayerReads (x :: xs).length ns (𝐗₀)
        (dropLab (fun i => Q (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE
          (castSourceLabInv h₁ _ μ.2.2).2.1.2.1))
    (μP : Expr.Labels 𝐏 (𝐫𝐝) (bandCastOut (𝐡𝐐) (𝐆)))
    (hμ : HEq (Expr.labelsMap 𝐏 (𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _ μP)
      (wrapYLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) ρ x xs _ _ _ _ h₁ (𝐡𝐐)
        (plusCrossLabM X Q eP cupE chiE ed h₁ μ)).2.1) :
    (∀ ν' : Expr.Labels 𝐏 (𝐫𝐝) (𝐁), HEq ν' (bandCastOutLabInv (𝐫𝐝) (𝐡𝐐) (𝐆) μP).2.1.2.2 →
      BandCupsReads (𝐫𝐜) (x :: xs) ns ν') ∧
    CrossLayerReads (x :: xs).length ns (𝐗₀)
      (castSourceLabInv h₁ _ (bandCastOutLabInv (𝐫𝐝) (𝐡𝐐) (𝐆) μP).2.2).2.1 := by
  have hY : ∀ a ∈ x :: xs, a ∈ (𝐂).letters ∧ dualLetter a ∈ (𝐂).letters :=
    fun a ha => ⟨mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ (hold a ha)),
      mem_nameLetters.mpr (routeNames_old X (routeTyping X) _ (hold a ha))⟩
  have hs := hC.symm.trans (plus_cupPorts_expand X (routeTyping X) (concExtra X) (𝐂) ws
    (x :: xs) (List.cons_ne_nil _ _) (fun a ha => (hY a ha).1))
  have hd := sigma_dropReads_plus_bandCupE X (routeTyping X) (concExtra X) (x :: xs) cupE
    (Prod.mk.inj (Option.some.inj hs)).1 _ _ hK (fun a ha =>
      ⟨plus_colF_old X (hY a ha).1 (hold a ha), plus_colF_old X (hY a ha).2 (hold a ha)⟩)
  refine ⟨plusCross_gate_cup_reads X Q ρ x xs eP cupE chiE ed h₁ μ
    μP hμ ns hd hr.1, ?_⟩
  have hv := (plusCross_gate_part_vals X Q ρ x xs eP cupE chiE ed h₁ μ
    μP hμ).2
  exact layerReads_of_vals rfl hv hr.2


end SymPlGH.Paper.Section14Record
