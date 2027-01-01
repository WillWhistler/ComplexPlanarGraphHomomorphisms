module

public import SymPlGH.Paper.Section14PlusTableQueryH
public import SymPlGH.Paper.Section14PlusDiscSeamRows

/-!
# Lemma 14.36 at the table of `D⁺`: the choice of the entries by their kind

The choice of the fold at an entry read off its kind (`plusChooseP`): the entry at the index of the query read from the
list of the entries, and then the program of the entries of Rule 1, of the wraps or of Rule 3 by its kind
(`plusChooseP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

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

/-- The stations. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The entries of the list of the discs. -/
local notation "𝐄𝐭" => DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎
/-- The input of a conversion. -/
local notation "𝐈𝐧" => (ℕ × 𝐄𝐭) × Input D
/-- The encoding of the input of a conversion. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)
/-- The slot width. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The encoding of the input of a query. -/
local notation "𝐐𝐁" => prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))

variable (ep : Program (Input D) (List 𝐄𝐭) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (e₀ : 𝐄𝐭) (isA isB : Program 𝐈𝐧 Bool 𝐈𝐁 BB) {r' : ℕ}
  (c1B wB cB : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r') 𝐐𝐁 (finBitEncoding r'))

/-- **The entry at the index of a query**, with its index and the input. -/
def plusEntryQP : Program ((Input D × ℕ) × List (Fin 𝐝)) 𝐈𝐧 𝐐𝐁 𝐈𝐁 :=
  (((projectSecond _ _).comp (projectFirst _ _)).fanout
    (getDP ((projectSecond _ _).comp (projectFirst _ _)) (ep.comp ((projectFirst _ _).comp (projectFirst _ _))) e₀)).fanout
    ((projectFirst _ _).comp (projectFirst _ _))

theorem plusEntryQP_run (x : Input D) (t : ℕ) (zs : List (Fin 𝐝)) :
    (plusEntryQP X ep e₀).run ((x, t), zs) = ((t, (ep.run x).getD t e₀), x) := by
  simp [plusEntryQP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run]

/-- **The choice of the fold by the kind of the entry**: the program of the entries of Rule 1 where `isA`, of the
wraps where `isB`, of Rule 3 elsewhere. -/
def plusChooseP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r') 𝐐𝐁 (finBitEncoding r') :=
  ifProgram (isA.comp (plusEntryQP X ep e₀)) c1B (ifProgram (isB.comp (plusEntryQP X ep e₀)) wB cB)

/-- **The choice at an entry of the list** is that of its kind. -/
theorem plusChooseP_run (x : Input D) (t : ℕ) (ht : t < (ep.run x).length) (zs : List (Fin 𝐝)) :
    (plusChooseP X ep e₀ isA isB c1B wB cB).run ((x, t), zs) =
      if isA.run ((t, (ep.run x)[t]), x) then c1B.run ((x, t), zs)
      else if isB.run ((t, (ep.run x)[t]), x) then wB.run ((x, t), zs) else cB.run ((x, t), zs) := by
  have h : (ep.run x).getD t e₀ = (ep.run x)[t] := List.getD_eq_getElem _ _ ht
  simp only [plusChooseP, ifProgram_run, Program.comp_run, plusEntryQP_run, h]

end SymPlGH.Paper.Section14Record
