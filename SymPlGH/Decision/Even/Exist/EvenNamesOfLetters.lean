module

public import SymPlGH.Decision.Even.Exist.EvenNames
public import SymPlGH.Problem.Native.NativeOriginalBankRoots

@[expose] public section

attribute [local simp] Function.swap

/-!
# The names of an even table from its letters

Theorem 42.2, with the
root coefficients of the banks (Lemma 13.23, the lengths of the root atoms and the fine width in the field of the
datum).

The letters of an even table have names (`evenNames_of_letters`): the field of the datum, and that of its transpose,
contain the lengths of the root atoms of both banks and the copy scale of the fine width
(`FramedProductData.exists_originalBankRootCoefficients`), which are the coefficients that `exists_flatNames`
reads.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.TwoSorted SymPlGH.Record.Direct FieldReaderCycle SymPlGH.CopyPartition
open scoped Matrix BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {L' : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.transpose.presentation.field.complexEmbedding}
  {T' : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.transpose.presentation.field.complexEmbedding}
  {DR' : NativeBankShoreData T'}

/-- **The names of an even table from its letters** (Theorem 42.2): the root coefficients of the banks of the datum
and of its transpose lie in their fields, so the old words of the table have finitely many names. -/
theorem evenNames_of_letters (E : EvenTableLetters D DL DR C) (DL' : NativeBankShoreData L')
    (C' : D.transpose.RightEntranceCarriers DR'.control period phasePeriod)
    (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)
    (name : NativeSourceUnit period phasePeriod)
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (fixed' : ∀ n ≤ q, ∃ root : D.transpose.presentation.field.K,
      D.transpose.presentation.field.complexEmbedding root = balancedCopyScale n)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (finite' : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.transpose.residuePalette word).Finite) :
    EvenNames E := by
  obtain ⟨lRoot, rRoot, dRoot, lRead, rRead, dRead⟩ := D.exists_originalBankRootCoefficients DL DR C fixed
  obtain ⟨-, -, dRoot', -, -, dRead'⟩ := D.transpose.exists_originalBankRootCoefficients DL' DR' C' fixed'
  exact exists_flatNames E DL' C' divides twoPower name dRoot dRead finite dRoot' dRead' finite' lRoot lRead rRoot rRead

end SymPlGH.Decision.Even.Exist
