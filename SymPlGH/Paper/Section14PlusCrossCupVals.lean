module

public import SymPlGH.Paper.Section14PlusGateArms
public import SymPlGH.Paper.Section14PlusWrapCrossGateCup
public import SymPlGH.Paper.Section14PlusExpReaders

/-! # Transport of the reader values to the regrouped gate of a crossing wrap -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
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

private theorem cross_labelVals_of_mapped {n : ℕ} {S S' : CouponSignature n} {G : Type}
    {readers : Fin n → ℕ} {u v : List (Fin n)} (f : Fin S.coupons → Fin S'.coupons)
    (hi : ∀ k, S'.input (f k) = S.input k) (ho : ∀ k, S'.output (f k) = S.output k)
    (a : Expr S u v) (l l' : Expr.Labels G readers a)
    (h : Expr.labelsMap G readers f hi ho a l = Expr.labelsMap G readers f hi ho a l') :
    labelVals a l = labelVals a l' := by
  rw [← labelVals_labelsMap f hi ho a l, h, labelVals_labelsMap]

private theorem cross_bandCups_of_layer {n : ℕ} {S : CouponSignature n} {G : Type}
    {readers : Fin n → ℕ} {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S [] [fa x, fb x])
    (hrc : ∀ x, (readSlots (rc x)).length = 2) (Y : List ι) (ns : ℕ → ℕ)
    {v : List (Fin n)} (a : Expr S [] v) (l : Expr.Labels G readers a)
    (hsig : (⟨[], v, a⟩ : Σ u v, Expr S u v) = ⟨[], _, bandCupE rc Y⟩)
    (hr : CupLayerReads ns a l) :
    ∀ l' : Expr.Labels G readers (bandCupE rc Y), HEq l' l → BandCupsReads rc Y ns l' := by
  cases hsig
  intro l' hl
  cases hl
  exact bandCupsReads_of_cupLayerReads rc hrc Y ns _ hr

variable (Q : ℕ → Bool) (ρ : Equiv.Perm 𝐕) (x : Letter) (xs : List Letter)
  {wP wP' Cw up vd : List (Fin (𝐔).letters)}
  (eP : Expr (𝐔).signature wP wP') (cupE : Expr (𝐔).signature [] Cw)
  (chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) (x :: xs)) (bandLeftW (𝐥𝐨) (x :: xs) ++ up))
  (ed : Expr (𝐔).signature up vd)
  (h₁ : (wP' ++ bandLeftW (𝐥𝐨) (x :: xs)) ++ bandRightW (fun a => 𝐥𝐨 (dualLetter a)) (x :: xs) = wP' ++ Cw)
  (μ : Expr.Labels 𝐏 (𝐫𝐝) (wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) (x :: xs)))
    (idsE (bandRightW (fun a => 𝐥𝐨 (dualLetter a)) (x :: xs))) chiE ed h₁))

local notation "𝐑𝐝" => bandRightW (fun a => 𝐥𝐨 (dualLetter a)) (x :: xs)
local notation "𝐏₀" => dropReads (fun i => Q (i + 2)) eP
local notation "𝐂₀" => dropReads (fun i => Q (i + (2 + Expr.arity eP))) cupE
local notation "𝐗₀" => dropReads (fun i => Q (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE
local notation "𝐡𝐐" => cbBand_hQ X x xs up
local notation "𝐆" => wrapYGate (𝐏₀) (𝐂₀) (idsE (𝐑𝐝)) (𝐗₀) h₁
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
local notation "𝐁" => bandCupE (fa := 𝐥𝐨) (fb := fun a => 𝐥𝐨 (dualLetter a)) (𝐫𝐜) (x :: xs)

variable (μP : Expr.Labels 𝐏 (𝐫𝐝) (bandCastOut (𝐡𝐐) (𝐆)))
  (hμ : HEq (Expr.labelsMap 𝐏 (𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _ μP)
    (wrapYLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) ρ x xs _ _ _ _ h₁ (𝐡𝐐) (plusCrossLabM X Q eP cupE chiE ed h₁ μ)).2.1)

include hμ

/-- Regrouping the crossing wrap into the gate preserves the reader values in both the nested cups
and the crossing, after replacing the chosen readers. -/
theorem plusCross_gate_part_vals :
    let ν := bandCastOutLabInv (𝐫𝐝) (𝐡𝐐) (𝐆) μP
    labelVals (𝐂₀) ν.2.1.2.2 =
      labelVals (𝐂₀) (dropLab (fun i => Q (i + (2 + Expr.arity eP))) cupE μ.2.1.2.2) ∧
    labelVals (𝐗₀) (castSourceLabInv h₁ _ ν.2.2).2.1 =
      labelVals (𝐗₀) (dropLab (fun i => Q (i + (4 + Expr.arity eP + Expr.arity cupE))) chiE
        (castSourceLabInv h₁ _ μ.2.2).2.1.2.1) := by
  obtain ⟨hc,hχ⟩ := wrapYLab_mapped_parts (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
    (𝐓𝐋𝐔) (𝐚𝐜𝐭) ρ x xs (𝐏₀) (𝐂₀) (𝐗₀) (cbPartD X (Rd := 𝐑𝐝) Q eP cupE chiE ed) h₁ (𝐡𝐐)
    (plusCrossLabM X Q eP cupE chiE ed h₁ μ) μP hμ
  obtain ⟨_,hc',hχ'⟩ := plusCrossLabM_parts X Q eP cupE chiE ed h₁ μ
  exact ⟨cross_labelVals_of_mapped (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _ _ _
      (hc.trans hc'),
    cross_labelVals_of_mapped (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx _ _ _ (hχ.trans hχ')⟩

/-- Transfer the readings of the nested cups to the cup clause of the crossing gate. -/
theorem plusCross_gate_cup_reads (ns : ℕ → ℕ)
    (hsig : (⟨[], Cw, 𝐂₀⟩ : Σ u v, Expr (𝐔).signature u v) = ⟨[], _, 𝐁⟩)
    (hc : CupLayerReads ns (𝐂₀) (dropLab (fun i => Q (i + (2 + Expr.arity eP))) cupE μ.2.1.2.2)) :
    ∀ ν' : Expr.Labels 𝐏 (𝐫𝐝) (𝐁), HEq ν' (bandCastOutLabInv (𝐫𝐝) (𝐡𝐐) (𝐆) μP).2.1.2.2 →
      BandCupsReads (𝐫𝐜) (x :: xs) ns ν' := by
  have hv := (plusCross_gate_part_vals X Q ρ x xs eP cupE chiE ed h₁ μ μP hμ).1
  refine cross_bandCups_of_layer (𝐫𝐜) ?_ (x :: xs) ns (𝐂₀) _ hsig (layerReads_of_vals rfl hv hc)
  intro a
  have h : readSlots ((𝐫𝐜) a) = [10, 13] := (readSlots_readCup_lc _ _ [a]).trans rfl
  exact congrArg List.length h


end SymPlGH.Paper.Section14Record
