module

public import SymPlGH.Paper.Section14PlusDiscMirror
public import SymPlGH.Paper.Section14PlusDiscDirectionsBank
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftMapSig
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLiftedRows

/-!
# The discs of the expansion in the two signatures

A term of the expansion and its labelling are sent into the signature with mirrors for the ring
in Lemma 14.55. On this image, the value, its restriction at a station, the positive operator
and the station row all agree with their readings in the original signature. The original bank
therefore gives one finite enumeration of station directions over all these discs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames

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

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

local notation "𝐦" => routeMat (plusCore X R ex) 𝐟 𝐜
local notation "𝐦𝐌" => routeMatM (plusCore X R ex) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X R ex
local notation "𝐀" => plusTwist X R ex
local notation "𝐌" => plusML X R ex
local notation "𝐌𝐋" => plusMLs X R ex
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X R ex
local notation "𝐏" => (plusTDatum X R ex).Perms

section AtDisc

variable (ρ : Equiv.Perm 𝐕) {u v : List (Fin (𝐔).letters)}
  (e : Expr (𝐔).signature u v) (μ : Expr.Labels 𝐏 (𝐫𝐝) e)

/-- The value of a disc of the expansion is unchanged by adjoining mirrors. -/
theorem plusDiscVal_toMirrors :
    discVal (𝐓𝐋𝐔) (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e μ) =
      discVal (𝐓𝐋𝐔) (𝐥𝐰) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ e μ :=
  routeUnitL_toMirrors (plusTD X R ex) 𝐟 𝐜 (routePerm X) (𝐥𝐰) (plusCore X R ex) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ e μ

/-- At a fixed station the two signatures read the same restriction of the disc. -/
theorem plusDiscValAt_toMirrors (c : Fin (𝐌).blocks) :
    discValAt (𝐓𝐋𝐔) (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌) ρ c ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e μ) =
      discValAt (𝐓𝐋𝐔) (𝐥𝐰) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌) ρ c e μ := by
  rw [discValAt, discValAt, plusDiscVal_toMirrors]

/-- The operator in the ring of four discs is the operator in the original signature. -/
theorem plusDiscP_toMirrors (c : Fin (𝐌).blocks) :
    discP (𝐓𝐋𝐔) (𝐥𝐰) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌) ρ c ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e μ) =
      discP (𝐓𝐋𝐔) (𝐥𝐰) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌) ρ c e μ := by
  rw [discP, discP, plusDiscValAt_toMirrors]

/-- The station rows agree for every choice of numbers on the front. -/
theorem plusStationRow_toMirrors (tw : TSel (𝐫𝐝)) (hw : tw.letters = v) (c : Fin (𝐌).blocks) :
    stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e μ) tw hw c =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ e μ tw hw c := by
  have h := plusDiscVal_toMirrors X R ex ρ e μ
  unfold discVal at h
  unfold stationRow LiftedLetters.typedVal
  rw [h]

/-- The row in the signature with mirrors belongs to the set of original disc vectors. -/
theorem plusStationRow_toMirrors_mem_discVecs {N : ℕ} (hu : u.length ≤ N)
    (tw : TSel (𝐫𝐝)) (hw : tw.letters = v)
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ v ρ), (𝐌).isLine y.1)
    (c : Fin (𝐌).blocks) :
    stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e μ) tw hw c ∈
      discVecs (𝐓𝐋𝐔) (𝐥𝐰) (𝐦) (𝐀) (𝐫𝐝) (𝐡𝐫) (𝐌) (𝐌𝐋) N := by
  rw [plusStationRow_toMirrors]
  exact stationRow_mem_discVecs (plusTwist_laws X R ex) ρ e μ hu tw hw hl c

end AtDisc

/-- One list of directions for all the station rows of the discs of the expansion, read with mirrors.
Only the letters of the selected front at the indicated lift need to be lines. -/
theorem plusStationRow_directions_toMirrors (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X R ex) (N : ℕ) :
    ∃ (r : ℕ) (dir : Fin r → (𝐌).PRow), Function.Injective dir ∧
      ∀ (ρ : Equiv.Perm 𝐕) {u v : List (Fin (𝐔).letters)} (e : Expr (𝐔).signature u v)
        (μ : Expr.Labels 𝐏 (𝐫𝐝) e), u.length ≤ N → ∀ (tw : TSel (𝐫𝐝)) (hw : tw.letters = v),
          (∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) tw (leftLift (𝐓𝐋𝐔).σ v ρ), (𝐌).isLine y.1) → ∀ c : Fin (𝐌).blocks,
            lineDir (routeLetters X).K.K (stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ρ
              ((𝐔).toMirrors e) ((𝐔).labelsToMirrors e μ) tw hw c) ∈ Set.range dir := by
  obtain ⟨r, dir, hi, hd⟩ := stationRow_directions_of_bank (plusProbeRowBankL X R ex Cp finite hcoupon N)
  refine ⟨r, dir, hi, ?_⟩
  intro ρ u v e μ hu tw hw hl c
  rw [plusStationRow_toMirrors]
  exact hd ρ e μ hu tw hw hl c

end SymPlGH.Paper.Section14Record
