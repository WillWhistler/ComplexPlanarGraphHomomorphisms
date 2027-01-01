module

public import SymPlGH.Paper.Section14PlusColourKeyVal
public import SymPlGH.Paper.Section14PlusColourKeyDiscOn

/-!
# The values of the discs of the keys with the colour summands summed, at a closed text (proof of Lemma 14.36)

As `Section14PlusColourKeyVal`, at a closed text `t : ClosedTextOn X ws c` of any compressed expression `c`:
`plusDiscLabKOn_plusDropDataOn` (the labels named by the labels of the text, with the colour readers replaced),
`plusKeyDiscOfOn_val_drop`, `plusKeyDiscZOfOn_val_drop` and `plusKeyDiscSumOn_val` (the values).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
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
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth


/-! ## The labels of the data with the colour readers replaced -/

variable {words : List GroupWordNode}

set_option maxHeartbeats 4000000 in
/-- **The labels of a disc named by the labels of the text, with the readers at `cq` replaced**: those of the data read
down by `dropLab` at the coordinates shifted by the coordinate of the disc. -/
theorem plusDiscLabKOn_plusDropDataOn {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {r₀ : Record}
    {t : ClosedTextOn X ws c} (cq : ℕ → Bool)
    (d : PlusDiscAtDataOn X r₀ t) (ℓ : PlusTextLabOn t) :
    plusDiscLabKOn X (plusDropDataOn cq d) ℓ = dropLab (fun i => cq (i + d.o)) d.e (plusDiscLabKOn X d ℓ) := by
  unfold plusDiscLabKOn ofPlusLab
  split_ifs <;> rfl

variable (fr : PlusDiscKey X → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
      (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))

/-! ## The values -/

set_option maxHeartbeats 4000000 in
/-- **The value of the disc of a key from the data at its position with the readers at `cq` replaced**, at the labels
of the text: the station row of the expansion with the readers at the shifted coordinates replaced, read with mirrors,
at the labels read down and at the numbers of the front. -/
theorem plusKeyDiscOfOn_val_drop (cq : ℕ → Bool) (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c) (k : PlusDiscKey X)
    (d : PlusDiscAtDataOn X r₀ t) (ℓ : PlusTextLabOn t) :
    (plusKeyDiscOfOn X fr dfl r₀ t k (plusDropDataOn cq d) (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 ((𝐔).toMirrors (dropReads (fun i => cq (i + d.o)) d.e))
        ((𝐔).labelsToMirrors (dropReads (fun i => cq (i + d.o)) d.e)
          (dropLab (fun i => cq (i + d.o)) d.e (plusDiscLabKOn X d ℓ)))
        (frontOfNums d.v (fr k)) (frontOfNums_letters _ _) k.2.2.2 := by
  rw [plusKeyDiscOfOn_val X fr dfl r₀ t k (plusDropDataOn cq d) ℓ, plusDiscLabKOn_plusDropDataOn X cq d ℓ]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The value of the disc of a key with its front numbers at the tuples, from the data at its position with the
readers at `cq` replaced**, at the labels of the text: as `plusKeyDiscOfOn_val_drop`, at the front numbers named at the
labels of the text. -/
theorem plusKeyDiscZOfOn_val_drop (cq : ℕ → Bool) (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c) (k : PlusDiscKey X)
    (d : PlusDiscAtDataOn X r₀ t) (ℓ : PlusTextLabOn t) :
    (plusKeyDiscZOfOn X frZ dfl r₀ t k (plusDropDataOn cq d) (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 ((𝐔).toMirrors (dropReads (fun i => cq (i + d.o)) d.e))
        ((𝐔).labelsToMirrors (dropReads (fun i => cq (i + d.o)) d.e)
          (dropLab (fun i => cq (i + d.o)) d.e (plusDiscLabKOn X d ℓ)))
        (frontOfNums d.v (plusFrontKOn X frZ r₀ t k ℓ)) (frontOfNums_letters _ _) k.2.2.2 := by
  rw [plusKeyDiscZOfOn_val X frZ dfl r₀ t k (plusDropDataOn cq d) ℓ, plusDiscLabKOn_plusDropDataOn X cq d ℓ]
  rfl

variable (cq : (r₀ : Record) → {ws : WordProgram} →
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} → ClosedTextOn X ws c → ℕ → Bool)

set_option maxHeartbeats 4000000 in
/-- **The value of the disc of a key with the colour summands summed** (Lemma 14.36, the values of the keys; Section
14.10): when the key has the data of a disc at its position, its value at the labels of the text is the station row of
the expansion with the readers at the colour turns, shifted by the coordinate of the disc, replaced by identities, read
with mirrors, at the labels read down and at the numbers of the front. -/
theorem plusKeyDiscSumOn_val (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c) (k : PlusDiscKey X)
    (hex : ∃ d : PlusDiscAtDataOn X r₀ t, d.Valid (hid r₀ t) k) (ℓ : PlusTextLabOn t) :
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t k (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1
        ((𝐔).toMirrors (dropReads (fun i => cq r₀ t (i + hex.choose.o)) hex.choose.e))
        ((𝐔).labelsToMirrors (dropReads (fun i => cq r₀ t (i + hex.choose.o)) hex.choose.e)
          (dropLab (fun i => cq r₀ t (i + hex.choose.o)) hex.choose.e (plusDiscLabKOn X hex.choose ℓ)))
        (frontOfNums hex.choose.v (plusFrontKOn X frZ r₀ t k ℓ)) (frontOfNums_letters _ _) k.2.2.2 := by
  rw [plusKeyDiscSumOn_eq X hid frZ dfl cq hex]
  exact plusKeyDiscZOfOn_val_drop X frZ dfl (cq r₀ t) r₀ t k hex.choose ℓ

end SymPlGH.Paper.Section14Record
