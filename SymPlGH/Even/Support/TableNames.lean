module

public import SymPlGH.Even.Support.TableBend
public import SymPlGH.Even.Support.Classes

@[expose] public section

attribute [local simp] Function.swap

/-!
# Finitely many names for the old words of the replay table

Theorem 42.2 (each simple occurring in such a word occurs in `B`) and Lemma 14.20 (one
name for each class of simple summands of old words, with the tensor unit for zero, and native unitary
decompositions).

The native objects of the old words (`OldTable.flatObj`) are dominated by one finite family
(`exists_flatDomination`), so their minimal native projections fall into finitely many classes with representatives
on old words (`exists_flatNames`), and every old word has a native unitary decomposition into the representatives
(`exists_nameDecomposition`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.CopyPartition Matrix NativeObject
  MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope
open scoped Matrix Kronecker BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (E : EvenTableLetters D DL DR C)
  {L' : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.transpose.presentation.field.complexEmbedding}
  {T' : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.transpose.presentation.field.complexEmbedding}
  {DL' : NativeBankShoreData L'} {DR' : NativeBankShoreData T'}

variable (DL') in
include DL' in
/-- **Finite support of the old words** (Theorem 42.2), on the native objects of the old words. -/
theorem exists_flatDomination (C' : D.transpose.RightEntranceCarriers DR'.control period phasePeriod)
    (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
    (name : NativeSourceUnit period phasePeriod) (dRoot : D.presentation.field.K)
    (dRead : D.presentation.field.complexEmbedding dRoot = balancedCopyScale
      (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine C.fine).fineWidth)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (dRoot' : D.presentation.field.K)
    (dRead' : D.transpose.presentation.field.complexEmbedding dRoot' = balancedCopyScale
      (FramedProductData.rightCarryChartForControl (half := 1) D.transpose DR'.control C'.positive C'.hadamard
        C'.fine C'.fine).fineWidth)
    (finite' : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.transpose.residuePalette word).Finite)
    (rootL : D.presentation.field.K) (rootReadL : D.presentation.field.complexEmbedding rootL = L.codeAtomLength DL.root)
    (rootR : D.presentation.field.K) (rootReadR : D.presentation.field.complexEmbedding rootR = T.codeAtomLength DR.root) :
    ∃ (β : Type) (_ : Finite β) (F : β → NativeObject D.residuePalette),
      ∀ V : Word, Dominated (OldTable.flatObj E V) F := by
  obtain ⟨β, fin, F, hF⟩ := exists_oldWordDomination E DL' C' divides twoPower name dRoot dRead finite dRoot'
    dRead' finite' rootL rootReadL rootR rootReadR
  exact ⟨β, fin, F, fun V => (OldTable.flatObj_dominated E (MirrorData.ofControl DR.control) V).trans fun _ => hF V⟩

variable (DL') in
include DL' in
/-- **Finitely many names** (Theorem 42.2): minimal native projections `p i` on old words `Z i`, pairwise inequivalent,
to one of which every minimal native projection on every old word is equivalent. -/
theorem exists_flatNames (C' : D.transpose.RightEntranceCarriers DR'.control period phasePeriod)
    (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
    (name : NativeSourceUnit period phasePeriod) (dRoot : D.presentation.field.K)
    (dRead : D.presentation.field.complexEmbedding dRoot = balancedCopyScale
      (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine C.fine).fineWidth)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (dRoot' : D.presentation.field.K)
    (dRead' : D.transpose.presentation.field.complexEmbedding dRoot' = balancedCopyScale
      (FramedProductData.rightCarryChartForControl (half := 1) D.transpose DR'.control C'.positive C'.hadamard
        C'.fine C'.fine).fineWidth)
    (finite' : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.transpose.residuePalette word).Finite)
    (rootL : D.presentation.field.K) (rootReadL : D.presentation.field.complexEmbedding rootL = L.codeAtomLength DL.root)
    (rootR : D.presentation.field.K) (rootReadR : D.presentation.field.complexEmbedding rootR = T.codeAtomLength DR.root) :
    ∃ (n : ℕ) (Z : Fin n → Word) (p : ∀ i, Matrix (WordAssign E.dim (Z i)) (WordAssign E.dim (Z i)) ℂ),
      (∀ i, (OldTable.flatObj E (Z i)).IsMinimal (p i)) ∧
      (∀ i j, Equivalent (OldTable.flatObj E (Z i)) (OldTable.flatObj E (Z j)) (p i) (p j) → i = j) ∧
      ∀ V (e : Matrix (WordAssign E.dim V) (WordAssign E.dim V) ℂ), (OldTable.flatObj E V).IsMinimal e →
        ∃ i, Equivalent (OldTable.flatObj E V) (OldTable.flatObj E (Z i)) e (p i) := by
  obtain ⟨β, fin, F, hF⟩ := exists_flatDomination E DL' C' divides twoPower name dRoot dRead finite dRoot' dRead'
    finite' rootL rootReadL rootR rootReadR
  exact exists_classRepresentatives (MirrorData.ofControl DR.control) (OldTable.flatObj E) F hF

end SymPlGH.Even.Support
