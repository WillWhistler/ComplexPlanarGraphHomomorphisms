module

public import SymPlGH.Paper.Section14PlusWrapBandPartial

/-!
# Lemma 14.36 at the table of `D⁺`: the data of the letters of a band read off a tuple

The data of a letter of a band that a tuple determines are finitely many: an old letter, the labels of its gate, the
numbers of its two ends and the lift of the front word of the inner disc at the letter (`PlusWrapRaw`). They match the
datum of the letter (`BandLetterD`) when they agree with it up to the top label of the regrouped inner disc, the front
word being read through its lift (`PlusWrapRaw.Matches`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.StepsDiscs
open SymPlGH.Evaluation.Odd.Record (TSel)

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

local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐑𝐂" => fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)

/-- The old letters: an old name and a side. -/
abbrev PlusOldLetter : Type := {n : ℕ // n ∈ (concreteCat X).oldNames.toFinset} × Bool

/-- The letter of an old letter. -/
abbrev PlusOldLetter.letter {X : RouteEntrance D DL DR C} (a : PlusOldLetter X) : Letter := (a.1.1, a.2)

/-- The number of an end of a letter: a letter of the untyped datum and one of its readers. -/
abbrev PlusEndNum : Type := Σ b : Fin (𝐔).letters, Fin ((𝐫𝐝) b)

/-- **The data of a letter of a band read off a tuple**: an old letter, the labels of the gate of its read cup, the
numbers of its two ends and the lift `wordPerm σ V` of the front word `V` of the inner disc at the letter. -/
abbrev PlusWrapRaw : Type :=
  Σ a : PlusOldLetter X, Expr.Labels 𝐏 (𝐫𝐝) (bandG ((𝐑𝐂) a.letter)) × PlusEndNum X × PlusEndNum X ×
    Equiv.Perm (ClassVariant D DL DR C)

/-- The data of a letter read off a tuple are finitely many. -/
noncomputable instance plusWrapRawFintype : Fintype (PlusWrapRaw X) := by
  haveI : ∀ a : PlusOldLetter X, Fintype (Expr.Labels 𝐏 (𝐫𝐝) (bandG ((𝐑𝐂) a.letter))) :=
    fun a => Expr.labelsFintype _ _
  unfold PlusWrapRaw
  infer_instance

/-- **The data read off a tuple match the datum of a letter of a band** (`BandLetterD`): the same letter and labels of
the gate, the same numbers of the two ends, and the lift of the front word of the inner disc; the top label of the
regrouped inner disc is not read. -/
def PlusWrapRaw.Matches (r : PlusWrapRaw X) (d : BandLetterD (R := plusTDatum X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐑𝐂)) :
    Prop :=
  (⟨r.1.letter, r.2.1⟩ : Σ x : Letter, Expr.Labels 𝐏 (𝐫𝐝) (bandG ((𝐑𝐂) x))) = ⟨d.1.1, d.1.2.1⟩ ∧
    r.2.2.1 = d.2.1 ∧ r.2.2.2.1 = d.2.2.1 ∧ r.2.2.2.2 = wordPerm (𝐓𝐋𝐔).σ d.2.2.2

end SymPlGH.Paper.Section14Record
