module

public import SymPlGH.Paper.Section14RootRowRead
public import SymPlGH.Paper.Section14PlusDiscMirrorBank
public import SymPlGH.Paper.Section14RecordPlusDatumPlus
public import SymPlGH.Paper.Section14RecordPlusEntryTablesLines
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesLifts

/-!
# The record of the expansion and the value of its root disc (proof of Lemma 14.36)

At the expansion of the run, the record of a closed expression (`plusRecord`) is its root reading with lifts in the
labelled frame (`plusRecord_eq_twRecord`). It does not vanish exactly when its list at the root is `1` and the value of
the disc of the whole expression at the base point, read with mirrors, does not vanish
(`plusTwRecord_ne_zero_iff_stationRow`, `plusRecord_ne_zero_iff_stationRow`); at the list `1` that value is the record
times the unit row of the empty port (`plusStationRow_root_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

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
local notation "𝐔" => plusRD X R ex
local notation "𝐏" => (plusTDatum X R ex).Perms

/-- **The record of a closed expression of the expansion is its root reading with lifts in the labelled frame**
(Section 14.10, 'Lifts and names'). -/
theorem plusRecord_eq_twRecord (E : Expr (𝐔).signature [] []) (ℓ : Expr.Labels 𝐏 (𝐫𝐝) E) :
    plusRecord X R ex E ℓ =
      twRecord (plusTDatum X R ex) (𝐥𝐰) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) ((𝐓𝐋𝐔).liftedReader (𝐫𝐝) (𝐡𝐫)) E ℓ :=
  rfl

/-- **The record with lifts of a closed expression of the expansion does not vanish exactly when its list at the root
is `1` and the value of its disc at the base point, read with mirrors, does not vanish** (Lemma 14.36 at the root
disc; Section 14.10, 'The table' and 'The value at a station'). -/
theorem plusTwRecord_ne_zero_iff_stationRow (E : Expr (𝐔).signature [] []) (ℓ : Expr.Labels 𝐏 (𝐫𝐝) E) :
    twRecord (plusTDatum X R ex) (𝐥𝐰) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) ((𝐓𝐋𝐔).liftedReader (𝐫𝐝) (𝐡𝐫)) E ℓ ≠ 0 ↔
      Expr.top E ℓ = 1 ∧
        stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) 1 ((𝐔).toMirrors E) ((𝐔).labelsToMirrors E ℓ) [] rfl
          (𝐌).readingBlock ≠ 0 := by
  rw [plusStationRow_toMirrors X R ex 1 E ℓ [] rfl (𝐌).readingBlock]
  exact twRecord_ne_zero_iff_stationRow (𝐌𝐋) (plusTwist_lawsAct X R ex)
    (plusTD_twistsLetters X R ex (routePerm X) (fun _ => rfl) (tablePerm_dual D DL DR C X.fixed X.finite)) E ℓ

/-- **The record of a closed expression of the expansion does not vanish exactly when its list at the root is `1` and
the value of its disc at the base point, read with mirrors, does not vanish.** -/
theorem plusRecord_ne_zero_iff_stationRow (E : Expr (𝐔).signature [] []) (ℓ : Expr.Labels 𝐏 (𝐫𝐝) E) :
    plusRecord X R ex E ℓ ≠ 0 ↔
      Expr.top E ℓ = 1 ∧
        stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) 1 ((𝐔).toMirrors E) ((𝐔).labelsToMirrors E ℓ) [] rfl
          (𝐌).readingBlock ≠ 0 :=
  plusTwRecord_ne_zero_iff_stationRow X R ex E ℓ

/-- **At the list `1` at the root, the value of the root disc at the base point is the record times the unit row of
the empty port** (Section 14.10, 'The table': `F(z)` is the scalar by which the central value acts at the base point). -/
theorem plusStationRow_root_eq (E : Expr (𝐔).signature [] []) (ℓ : Expr.Labels 𝐏 (𝐫𝐝) E)
    (htop : Expr.top E ℓ = 1) :
    stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) 1 ((𝐔).toMirrors E) ((𝐔).labelsToMirrors E ℓ) [] rfl (𝐌).readingBlock =
      twRecord (plusTDatum X R ex) (𝐥𝐰) (𝐓𝐋𝐔) (𝐦) (𝐀) (𝐫𝐝) ((𝐓𝐋𝐔).liftedReader (𝐫𝐝) (𝐡𝐫)) E ℓ •
        (𝐌𝐋).mrow (1 : Matrix ((plusTDatum X R ex).Reg × WordIdx (plusTDatum X R ex).letterDim [])
          ((plusTDatum X R ex).Reg × WordIdx (plusTDatum X R ex).letterDim []) (routeLetters X).K.K) [] rfl
          (𝐌).readingBlock := by
  refine (plusStationRow_toMirrors X R ex 1 E ℓ [] rfl (𝐌).readingBlock).trans ?_
  refine (stationRow_nil_central (𝐌𝐋) (plusTwist_lawsAct X R ex) 1 E ℓ htop (𝐌).readingBlock).trans ?_
  congr 1
  exact ((𝐓𝐋𝐔).twRecord_eq_twReadAt (𝐌) (plusTwist_lawsAct X R ex) E ℓ htop).symm

end SymPlGH.Paper.Section14Record
