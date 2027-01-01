module
public import SymPlGH.Paper.Section14PlusGatePerm
public import SymPlGH.Paper.Section14PlusGateSlots
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic
variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S S' : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ}


theorem wrapGate_part_perms {σ : Fin n → H} {wP wP' Cw Lw Rd up : List (Fin n)}
    {eP : Expr S wP wP'} {cupE : Expr S [] Cw} {IR : Expr S Rd Rd}
    {chiE : Expr S (wP' ++ Lw) (Lw ++ up)} {h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw}
    (h : Expr.Untwisted σ (wrapYGate eP cupE IR chiE h₁)) :
    wordPerm σ wP = wordPerm σ wP' ∧ wordPerm σ [] = wordPerm σ Cw ∧
    wordPerm σ (wP' ++ Lw) = wordPerm σ (Lw ++ up) :=
  ⟨wordPerm_eq_of_untwisted eP h.1.1, wordPerm_eq_of_untwisted cupE h.1.2,
    wordPerm_eq_of_untwisted chiE ((untwisted_castSource h₁ (Expr.tensor chiE IR)).mp h.2).1⟩

theorem layerReads_labelsMap {G : Type} (f : Fin S.coupons → Fin S'.coupons)
    (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
    {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) {ns : ℕ → ℕ} :
    LayerReads ns (Expr.mapSig f hin hout e) (Expr.labelsMap G readers f hin hout e ℓ) ↔ LayerReads ns e ℓ := by
  unfold LayerReads valsAt
  rw [Expr.readSlots_mapSig, labelVals_labelsMap]

theorem wrapYEMap_chi_lab {wP wP' Lw Rd Cw up vd : List (Fin n)} {eP : Expr S wP wP'}
    {eP₂ : Expr S' wP wP'} {cupE : Expr S [] Cw} {cupE₂ : Expr S' [] Cw} {IL : Expr S Lw Lw}
    {IL₂ : Expr S' Lw Lw} {IR : Expr S Rd Rd} {IR₂ : Expr S' Rd Rd} {chiE : Expr S (wP' ++ Lw) (Lw ++ up)}
    {chiE₂ : Expr S' (wP' ++ Lw) (Lw ++ up)} {ed : Expr S up vd} {ed₂ : Expr S' up vd}
    {h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw}
    (fP : Expr.Labels R.Perms readers eP → Expr.Labels R.Perms readers eP₂)
    (fC : Expr.Labels R.Perms readers cupE → Expr.Labels R.Perms readers cupE₂)
    (fX : Expr.Labels R.Perms readers chiE → Expr.Labels R.Perms readers chiE₂)
    (fR : Expr.Labels R.Perms readers IR → Expr.Labels R.Perms readers IR₂)
    (fL : Expr.Labels R.Perms readers IL → Expr.Labels R.Perms readers IL₂)
    (fD : Expr.Labels R.Perms readers ed → Expr.Labels R.Perms readers ed₂)
    (μ : Expr.Labels R.Perms readers (wrapYE eP cupE IL IR chiE ed h₁)) :
    (castSourceLabInv h₁ _ (wrapYEMap fP fC fX fR fL fD μ).2.2).2.1.2.1 =
      fX (castSourceLabInv h₁ _ μ.2.2).2.1.2.1 := by
  unfold wrapYEMap
  erw [castSourceLabInv_castSourceLab]

end Generic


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


theorem plusCrossLabM_parts {wP wP' Lw Rd Cw up vd : List (Fin (𝐔).letters)} (Q : ℕ → Bool)
    (eP : Expr (𝐔).signature wP wP') (cupE : Expr (𝐔).signature [] Cw)
    (chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up)) (ed : Expr (𝐔).signature up vd)
    (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁)) :
    let μM := plusCrossLabM X Q eP cupE chiE ed h₁ μ
    μM.2.1.2.1 = (𝐔).labelsToMirrors _ (dropLab (fun i => Q (i + 2)) eP μ.2.1.2.1) ∧
    μM.2.1.2.2 = (𝐔).labelsToMirrors _ (dropLab (fun i => Q (i + (2 + Expr.arity eP))) cupE μ.2.1.2.2) ∧
    (castSourceLabInv h₁ _ μM.2.2).2.1.2.1 = (𝐔).labelsToMirrors _
      (dropLab (fun i => Q (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE
        (castSourceLabInv h₁ _ μ.2.2).2.1.2.1) := by
  refine ⟨rfl, rfl, ?_⟩
  unfold plusCrossLabM
  erw [wrapYEMap_chi_lab, wrapYEMap_chi_lab]
  rfl

theorem plusCrossLabM_gate_reads {wP wP' Lw Rd Cw up vd : List (Fin (𝐔).letters)} (Q : ℕ → Bool)
    (eP : Expr (𝐔).signature wP wP') (cupE : Expr (𝐔).signature [] Cw)
    (chiE : Expr (𝐔).signature (wP' ++ Lw) (Lw ++ up)) (ed : Expr (𝐔).signature up vd)
    (h₁ : (wP' ++ Lw) ++ Rd = wP' ++ Cw)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE Lw) (idsE Rd) chiE ed h₁))
    {fC fX : ℕ → ℕ}
    (hc : LayerReads fC _ (dropLab (fun i => Q (i + (2 + Expr.arity eP))) cupE μ.2.1.2.2))
    (hx : LayerReads fX _ (dropLab (fun i => Q (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE
      (castSourceLabInv h₁ _ μ.2.2).2.1.2.1)) :
    let μM := plusCrossLabM X Q eP cupE chiE ed h₁ μ
    LayerReads fC (cbPartC X Q eP cupE) μM.2.1.2.2 ∧
    LayerReads fX (cbPartX X Q eP cupE chiE) (castSourceLabInv h₁ _ μM.2.2).2.1.2.1 := by
  obtain ⟨_, hc', hx'⟩ := plusCrossLabM_parts X Q eP cupE chiE ed h₁ μ
  constructor
  · rw [hc']
    exact (layerReads_labelsMap (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _ _).mpr hc
  · rw [hx']
    exact (layerReads_labelsMap (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _ _).mpr hx

end SymPlGH.Paper.Section14Record
