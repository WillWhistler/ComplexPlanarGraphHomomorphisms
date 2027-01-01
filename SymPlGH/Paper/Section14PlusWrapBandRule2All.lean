module

public import SymPlGH.Paper.Section14PlusWrapBandRule2
public import SymPlGH.Paper.Section14PlusBandNil

/-!
# (14.wrap) along a band, the empty band included (proof of Lemma 14.36)

As `plusBand_ne_zero_iff`, for every band, the empty one included: at the empty band the wrap is its wrapped disc
beside identities of the empty word (`stationRow_bandX_nil`), so its value at a station does not vanish exactly when
that of the wrapped disc at the same lift and station does not (`plusBand_ne_zero_iff_all`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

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
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)



local notation "𝐟𝐚" => plusLo X R ex
local notation "𝐟𝐛" => fun x => plusLo X R ex (dualLetter x)
local notation "𝐓𝐃" => plusTDatum X R ex

local notation "𝐁" => bandX (fa := plusLo X R ex) (fb := fun x => plusLo X R ex (dualLetter x)) (plusBandRC X R ex)


set_option maxHeartbeats 8000000 in
/-- **(14.wrap) along a band, the empty band included** (Lemma 14.51 applied once for each letter from the outside in):
as `plusBand_ne_zero_iff`, at every band; at the empty band the value of the wrap is that of the wrapped disc at the
same lift and station. -/
theorem plusBand_ne_zero_iff_all {w : List (Fin (plusRD X R ex).letters)}
    (Y : Expr (plusRD X R ex).withMirrors.signature [] w) (tX : TSel (𝐫𝐝)) (htX : tX.letters = w) :
    ∀ (Xs : List Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C)) (fL fR : ℕ → ∀ a, Fin ((𝐫𝐝) a))
      (c : Fin (plusML X R ex).blocks) (μ : Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) (𝐁 Xs Y)),
      (𝐓𝐃).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
        ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (𝐦) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ (𝐁 Xs Y) μ →
      (∀ x ∈ Xs, (∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐟𝐚 x))) ∧
        ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (𝐟𝐛 x))) →
      (∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫)
          (bandFront (frontOfNums (bandLeftW (𝐟𝐚) Xs) fL) tX (frontOfNums (Xs.map (𝐟𝐛)) fR))
          (leftLift (𝐓𝐋𝐔).σ (bandLeftW (𝐟𝐚) Xs ++ (w ++ bandRightW (𝐟𝐛) Xs)) ρ), (plusML X R ex).isLine y.1) →
      PlusBandSlots X R ex Y Xs ρ fL fR c μ →
      ∀ (hw : (bandFront (frontOfNums (bandLeftW (𝐟𝐚) Xs) fL) tX (frontOfNums (Xs.map (𝐟𝐛)) fR)).letters =
          bandLeftW (𝐟𝐚) Xs ++ (w ++ bandRightW (𝐟𝐛) Xs)),
      stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ (𝐁 Xs Y) μ
          (bandFront (frontOfNums (bandLeftW (𝐟𝐚) Xs) fL) tX (frontOfNums (Xs.map (𝐟𝐛)) fR)) hw c ≠ 0 ↔
        stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫)
          (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums (Xs.map (𝐟𝐛)) fR) ρ) Y (bandInner (plusBandRC X R ex) Xs Y μ) tX htX
          (bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := plusML X R ex) (frontOfNums (Xs.map (𝐟𝐛)) fR) ρ c) ≠ 0
  | [], ρ, fL, fR, c, μ, hc, _, _, _, hw => by
      have hf : bandFront (frontOfNums (bandLeftW (𝐟𝐚) ([] : List Letter)) fL) tX
          (frontOfNums (([] : List Letter).map (𝐟𝐛)) fR) = tX := by
        simp [bandFront, bandLeftW, frontOfNums]
      rw [stationRow_tw_congr (ML := plusMLs X R ex) (n := (plusRD X R ex).letters)
        (S := (plusRD X R ex).withMirrors.signature) (T := 𝐓𝐋𝐔) (mat := 𝐦) (A := plusTwist X R ex)
        (hreaders := 𝐡𝐫) ρ _ μ hf hw (by rw [← hf]; exact hw)]
      exact Iff.of_eq (congrArg (· ≠ 0) (stationRow_bandX_nil (ML := plusMLs X R ex) (readers := 𝐫𝐝) (hreaders := 𝐡𝐫)
        (plusBandRC X R ex) (plusTwist_lawsAct X R ex) (plus_twistsLettersU X R ex) ρ Y μ hc tX _ htX c))
  | x :: Xs, ρ, fL, fR, c, μ, hc, hlin, hl, hs, hw =>
      plusBand_ne_zero_iff X R ex Y tX htX (x :: Xs) ρ fL fR c μ (List.cons_ne_nil _ _) hc hlin hl hs hw

end SymPlGH.Paper.Section14Record
