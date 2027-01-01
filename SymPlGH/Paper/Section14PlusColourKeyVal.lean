module

public import SymPlGH.Paper.Section14PlusColourKeyDisc

/-!
# The values of the discs of the keys with the colour summands summed (proof of Lemma 14.36)

At the data of a disc with the readers at the colour turns `cq` replaced by identities (`plusDropData`), the labels of
the disc named by the labels of the text are those of the data read down by `dropLab` (`plusDiscLabK_plusDropData`).
So the value of the disc of a key with the colour summands summed (`plusKeyDiscSum`) is the station row of the expansion
with the readers at the shifted colour turns replaced, read with mirrors, at the labels read down and at the numbers of
the front, which stay as they are (`plusKeyDiscSum_val`). The readers at the numbers of the front are added by the key
after the expansion (`frontReadE`), so they carry no coordinate of the closed expression and are never replaced.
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
theorem plusDiscLabK_plusDropData {r₀ : Record} {t : PlusClosedText X Cp r₀} (cq : ℕ → Bool)
    (d : PlusDiscAtData X r₀ t) (ℓ : PlusTextLab X r₀ t) :
    plusDiscLabK X (plusDropData cq d) ℓ = dropLab (fun i => cq (i + d.o)) d.e (plusDiscLabK X d ℓ) := by
  unfold plusDiscLabK ofPlusLab
  split_ifs <;> rfl

variable (fr : PlusDiscKey X → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusDiscKey X → PlusTextTuple X r₀ t → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → (t : PlusClosedText X Cp r₀) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))

/-! ## The values -/

set_option maxHeartbeats 4000000 in
/-- **The value of the disc of a key from the data at its position with the readers at `cq` replaced**, at the labels
of the text: the station row of the expansion with the readers at the shifted coordinates replaced, read with mirrors,
at the labels read down and at the numbers of the front. -/
theorem plusKeyDiscOf_val_drop (cq : ℕ → Bool) (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X)
    (d : PlusDiscAtData X r₀ t) (ℓ : PlusTextLab X r₀ t) :
    (plusKeyDiscOf X fr dfl r₀ t k (plusDropData cq d) (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 ((𝐔).toMirrors (dropReads (fun i => cq (i + d.o)) d.e))
        ((𝐔).labelsToMirrors (dropReads (fun i => cq (i + d.o)) d.e)
          (dropLab (fun i => cq (i + d.o)) d.e (plusDiscLabK X d ℓ)))
        (frontOfNums d.v (fr k)) (frontOfNums_letters _ _) k.2.2.2 := by
  rw [plusKeyDiscOf_val X fr dfl r₀ t k (plusDropData cq d) ℓ, plusDiscLabK_plusDropData X cq d ℓ]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The value of the disc of a key with its front numbers at the tuples, from the data at its position with the
readers at `cq` replaced**, at the labels of the text: as `plusKeyDiscOf_val_drop`, at the front numbers named at the
labels of the text. -/
theorem plusKeyDiscZOf_val_drop (cq : ℕ → Bool) (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X)
    (d : PlusDiscAtData X r₀ t) (ℓ : PlusTextLab X r₀ t) :
    (plusKeyDiscZOf X frZ dfl r₀ t k (plusDropData cq d) (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1 ((𝐔).toMirrors (dropReads (fun i => cq (i + d.o)) d.e))
        ((𝐔).labelsToMirrors (dropReads (fun i => cq (i + d.o)) d.e)
          (dropLab (fun i => cq (i + d.o)) d.e (plusDiscLabK X d ℓ)))
        (frontOfNums d.v (plusFrontK X frZ r₀ t k ℓ)) (frontOfNums_letters _ _) k.2.2.2 := by
  rw [plusKeyDiscZOf_val X frZ dfl r₀ t k (plusDropData cq d) ℓ, plusDiscLabK_plusDropData X cq d ℓ]
  rfl

variable (cq : (r₀ : Record) → PlusClosedText X Cp r₀ → ℕ → Bool)

set_option maxHeartbeats 4000000 in
/-- **The value of the disc of a key with the colour summands summed** (Lemma 14.36, the values of the keys; Section
14.10): when the key has the data of a disc at its position, its value at the labels of the text is the station row of
the expansion with the readers at the colour turns, shifted by the coordinate of the disc, replaced by identities, read
with mirrors, at the labels read down and at the numbers of the front. -/
theorem plusKeyDiscSum_val (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X)
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k) (ℓ : PlusTextLab X r₀ t) :
    (plusKeyDiscSum X hid frZ dfl cq r₀ t k (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) k.2.2.1
        ((𝐔).toMirrors (dropReads (fun i => cq r₀ t (i + hex.choose.o)) hex.choose.e))
        ((𝐔).labelsToMirrors (dropReads (fun i => cq r₀ t (i + hex.choose.o)) hex.choose.e)
          (dropLab (fun i => cq r₀ t (i + hex.choose.o)) hex.choose.e (plusDiscLabK X hex.choose ℓ)))
        (frontOfNums hex.choose.v (plusFrontK X frZ r₀ t k ℓ)) (frontOfNums_letters _ _) k.2.2.2 := by
  rw [plusKeyDiscSum_eq X hid frZ dfl cq hex]
  exact plusKeyDiscZOf_val_drop X frZ dfl (cq r₀ t) r₀ t k hex.choose ℓ

end SymPlGH.Paper.Section14Record
