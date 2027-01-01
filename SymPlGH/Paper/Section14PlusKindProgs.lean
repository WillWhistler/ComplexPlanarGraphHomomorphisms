module

public import SymPlGH.Paper.Section14PlusC3Programs

/-!
# The kinds of the entries of the fold, as programs (proof of Lemma 14.36)

At a key of the list of the discs (its position in the list, its entry and its station, with the input) the kind of
the disc is read from the tag of its entry: the entries of Rule 1 have the tags `0` and `1` (`plusIsAP`, the test
`tag ≤ 1`), the entries of Rule 2 the tag `2` (`plusIsBP`, the test `tag = 2`), the entries of Rule 3 the tags from `3`
on.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run orBP orBP_run)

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
local notation "𝐏" => plusDataAt X (routeTyping X) (concExtra X)
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The inputs of the programs of an entry. -/
local notation "𝐈𝐧" => (ℕ × (DiscEntry 𝐏 × 𝐎)) × Input D
/-- The encoding of the inputs of the programs of an entry. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits 𝐏) (finTypeBits 𝐎)))
  (InputBits D)

/-- **Whether the entry is of Rule 1**: its tag is `0` or `1`. -/
def plusIsAP : Program 𝐈𝐧 Bool 𝐈𝐁 BB :=
  orBP (isNatProgram (plusC3TagP X) 0) (isNatProgram (plusC3TagP X) 1)

theorem plusIsAP_run (y : 𝐈𝐧) : (plusIsAP X).run y = decide ((plusC3TagP X).run y ≤ 1) := by
  simp only [plusIsAP, orBP_run, isNatProgram_run]
  rcases Nat.lt_or_ge ((plusC3TagP X).run y) 2 with h | h
  · interval_cases ((plusC3TagP X).run y) <;> simp
  · have h0 : (plusC3TagP X).run y ≠ 0 := by omega
    have h1 : (plusC3TagP X).run y ≠ 1 := by omega
    have h2 : ¬ (plusC3TagP X).run y ≤ 1 := by omega
    simp [h0, h1, h2]

/-- **Whether the entry is of Rule 2**: its tag is `2`. -/
def plusIsBP : Program 𝐈𝐧 Bool 𝐈𝐁 BB :=
  isNatProgram (plusC3TagP X) 2

theorem plusIsBP_run (y : 𝐈𝐧) : (plusIsBP X).run y = decide ((plusC3TagP X).run y = 2) := by
  simp only [plusIsBP, isNatProgram_run]

end SymPlGH.Paper.Section14Record
