module

public import SymPlGH.Paper.Section14PlusWrapCrossGateSplit
public import SymPlGH.Paper.Section14WrapCrossLayerReads
public import SymPlGH.Paper.Section14WrapCrossChiWord

/-!
# The law of the typed crossings of a crossing wrap by a string from the law at labels reading its numbers
(Lemma 14.51)

In the proof of Lemma 14.51 every letter of the string `Y` of a crossing wrap keeps its number through the crossings
with the colour wires. When the typed crossings `chiE` carry the readers of `Y` at the numbers `ns` of its positions
from their input (after the port `wP`) to their output (before the rest) and these readers factor through them, at every
consistent labels whose readers read the numbers of the positions of `Y` (`CrossLayerReads`), and the labels of the
crossings in the gate labels `μP` read these numbers, the law `PlusGateChi` holds with the slots `pIn = pL` the numbers
`ns` (`plusGateChi_of_law`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

section Mirrors

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
local notation "𝐓𝐃" => plusTDatum X R ex
local notation "𝐥𝐰" => plusTD_laws X R ex
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a

set_option maxHeartbeats 8000000 in
/-- **The law of the typed crossings of a crossing wrap by a string from the law at labels reading its numbers**
(Lemma 14.51): when at every consistent labels of the typed crossings reading the numbers `ns` of the positions of the
string (`CrossLayerReads`) the typed crossings carry the readers of the string at `ns` after the port to those before
the rest and factor, and the labels of the crossings in the gate labels `μP` read these numbers, the typed crossings
carry the slots `some ∘ ns` of the string to `some ∘ ns` and factor (`PlusGateChi`). -/
theorem plusGateChi_of_law (ρ : Equiv.Perm (ClassVariant D DL DR C)) {ι : Type}
    {fa fb : ι → Fin (plusRD X R ex).letters} {wP u Cw : List (Fin (plusRD X R ex).letters)}
    (x : ι) (X' : List ι) (eP : OExpr (plusRD X R ex).signature wP wP)
    (cupE : OExpr (plusRD X R ex).signature [] Cw)
    (chiE : OExpr (plusRD X R ex).signature (wP ++ bandLeftW fa (x :: X')) (bandLeftW fa (x :: X') ++ u))
    (h₁ : (wP ++ bandLeftW fa (x :: X')) ++ bandRightW fb (x :: X') = wP ++ Cw)
    (hQ : (bandLeftW fa (x :: X') ++ u) ++ bandRightW fb (x :: X') =
      [fa x] ++ ((bandLeftW fa X' ++ (u ++ bandRightW fb X')) ++ [fb x]))
    (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE) (ns : ℕ → ℕ)
    (hlaw : ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex)
        (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ) chiE hchi) ℓ →
      LayerReads (crossReadsPat (x :: X').length ns) (LiftedLetters.typedImage (plusTypedImage X R ex)
        (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ) chiE hchi) ℓ →
      CrossXFac (𝐥𝐰) (colPos wP.length (fun k => some (ns k))) (strPos (x :: X').length (fun k => some (ns k)))
        (LiftedLetters.typedImage (plusTypedImage X R ex) (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ) chiE hchi) ℓ)
    (μP : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
        (bandCastOut hQ (wrapYGate eP cupE (idsE (bandRightW fb (x :: X'))) chiE h₁)))
    (hreads : CrossLayerReads (x :: X').length ns chiE
      (castSourceLabInv h₁ _ (bandCastOutLabInv (𝐫𝐝) hQ _ μP).2.2).2.1) :
    PlusGateChi X R ex ρ x X' eP cupE chiE h₁ hQ hchi (fun k => some (ns k)) (fun k => some (ns k)) μP := by
  intro ℓχ hc hv
  have hr : LayerReads (crossReadsPat (x :: X').length ns) (LiftedLetters.typedImage (plusTypedImage X R ex)
      (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ) chiE hchi) ℓχ :=
    layerReads_of_vals (readSlots_typedImage _ _ _ _) hv hreads
  obtain ⟨h1, h2⟩ := hlaw ℓχ hc hr
  have hlL : ((𝐓𝐋𝐔).word (bandLeftW fa (x :: X')) (leftLift (𝐓𝐋𝐔).σ (bandLeftW fa (x :: X'))
      (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ))).length = (x :: X').length := by
    rw [LiftedLetters.length_word, bandLeftW, List.length_map]
  have hlP : ((𝐓𝐋𝐔).word wP (leftLift (𝐓𝐋𝐔).σ wP (leftLift (𝐓𝐋𝐔).σ Cw ρ))).length = wP.length := by
    rw [LiftedLetters.length_word]
  have hout : (𝐓𝐃).selAtO (𝐥𝐰) ((𝐓𝐋𝐔).word (bandLeftW fa (x :: X') ++ u)
        (leftLift (𝐓𝐋𝐔).σ (bandLeftW fa (x :: X') ++ u) (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ)))
      ((𝐓𝐃).appendPosO ((𝐓𝐋𝐔).word (bandLeftW fa (x :: X'))
        (leftLift (𝐓𝐋𝐔).σ (bandLeftW fa (x :: X')) (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ)))
        (fun k => some (ns k)) (fun _ => none)) =
      (𝐓𝐃).selAtO (𝐥𝐰) ((𝐓𝐋𝐔).word (bandLeftW fa (x :: X') ++ u)
        (leftLift (𝐓𝐋𝐔).σ (bandLeftW fa (x :: X') ++ u) (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ)))
        (strPos (x :: X').length (fun k => some (ns k))) := by
    refine (𝐓𝐃).selAtO_congr (𝐥𝐰) _ _ _ fun k _ => ?_
    unfold RecordDatum.appendPosO strPos
    rw [hlL]
  have hin : (𝐓𝐃).selAtO (𝐥𝐰) ((𝐓𝐋𝐔).word (wP ++ bandLeftW fa (x :: X'))
        (leftLift (𝐓𝐋𝐔).σ (wP ++ bandLeftW fa (x :: X')) (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ)))
      ((𝐓𝐃).appendPosO ((𝐓𝐋𝐔).word wP (leftLift (𝐓𝐋𝐔).σ wP (leftLift (𝐓𝐋𝐔).σ Cw ρ))) (fun _ => none)
        (fun k => some (ns k))) =
      (𝐓𝐃).selAtO (𝐥𝐰) ((𝐓𝐋𝐔).word (wP ++ bandLeftW fa (x :: X'))
        (leftLift (𝐓𝐋𝐔).σ (wP ++ bandLeftW fa (x :: X')) (leftLift (𝐓𝐋𝐔).σ (bandRightW fb (x :: X')) ρ)))
        (colPos wP.length (fun k => some (ns k))) := by
    refine (𝐓𝐃).selAtO_congr (𝐥𝐰) _ _ _ fun k _ => ?_
    unfold RecordDatum.appendPosO colPos
    rw [hlP]
  refine ⟨fun _ => none, ?_, ?_⟩
  · rw [hout, hin]
    exact h1
  · rw [hout]
    exact h2

end Mirrors

end SymPlGH.Paper.Section14Record
