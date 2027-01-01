module

public import SymPlGH.Even.Support.OldWords
public import SymPlGH.Even.Support.TableBridge
public import SymPlGH.Decision.Even.Bound.NameCount
public import SymPlGH.Decision.Even.Bound.BankBound

@[expose] public section

attribute [local simp] Function.swap

/-!
# At most `B_*` names, each of dimension at most `B_*`

Theorem 42.2, bounding the simple support: at finite type at most `B_*` names, each
of dimension at most `B_*`, are used, since each chosen simple occurs in `B`.

Pairwise inequivalent minimal native projections `p i` on old words (the names of `Exist.EvenNames`) number at
most `nameBound q h nL nR`, and each has rank at most `nameBound q h nL nR` (`evenNames_le`): every old word is
dominated by one family of that total dimension (`exists_oldWordDomination_dims`), and the names of a dominated
family are counted by its dimensions (`names_le`). With the bank bound of Theorem 42.2 the bound depends only on `q`,
the period `h` of the carriers and the tag period `N` of a cyclic presentation (`evenNames_le_of_cyclic`):
`nameBound q h P P`, `P = 3^(φ(N) q⁴)`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Bound

open SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Even.Support Matrix
  NativeObject FieldReaderCycle SymPlGH.Envelope SymPlGH.Decision.Spaces.Pair
open scoped Matrix Kronecker BigOperators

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
  {DL' : NativeBankShoreData L'} {DR' : NativeBankShoreData T'}
  (E : EvenTableLetters D DL DR C)

variable (DL') in
include DL' in
/-- **The names bound** (Section 42): pairwise inequivalent minimal native projections on old words number at most
`nameBound q period nL nR`, `nL`, `nR` the currents of the two banks, and each has rank at most that bound. -/
theorem evenNames_le (C' : D.transpose.RightEntranceCarriers DR'.control period phasePeriod)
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
    (rootR : D.presentation.field.K) (rootReadR : D.presentation.field.complexEmbedding rootR = T.codeAtomLength DR.root)
    {n : ℕ} (Z : Fin n → Word) (p : ∀ i, Matrix (WordAssign E.dim (Z i)) (WordAssign E.dim (Z i)) ℂ)
    (hmin : ∀ i, (OldTable.flatObj E (Z i)).IsMinimal (p i))
    (hdist : ∀ i j, Equivalent (OldTable.flatObj E (Z i)) (OldTable.flatObj E (Z j)) (p i) (p j) → i = j) :
    n ≤ nameBound q period (Fintype.card (TableBank DL DR false)) (Fintype.card (TableBank DL DR true)) ∧
      ∀ i, isoRank (p i) ≤
        nameBound q period (Fintype.card (TableBank DL DR false)) (Fintype.card (TableBank DL DR true)) := by
  obtain ⟨β, fin, F, hdim, hF⟩ := exists_oldWordDomination_dims E DL' C' divides twoPower name dRoot dRead finite
    dRoot' dRead' finite' rootL rootReadL rootR rootReadR
  have e : nameBound q period (Nat.card DL.Label) (Nat.card DR.Label) =
      nameBound q period (Fintype.card (TableBank DL DR false)) (Fintype.card (TableBank DL DR true)) := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]; rfl
  rw [e] at hdim
  have hdom : ∀ V, Dominated (OldTable.flatObj E V) F := fun V =>
    (OldTable.flatObj_dominated E (MirrorData.ofControl DR.control) V).trans fun _ => hF V
  obtain ⟨hn, hrank⟩ := names_le (MirrorData.ofControl DR.control) (OldTable.flatObj E) F hdom Z p hmin hdist
  refine ⟨hn.trans hdim, fun i => ?_⟩
  obtain ⟨b, hb⟩ := hrank i
  exact hb.trans ((Finset.single_le_sum (fun b _ => Nat.zero_le _) (Finset.mem_univ b)).trans hdim)

variable (DL') in
include DL' in
/-- **The names bound in terms of the input** (Theorem 42.2): at a cyclic presentation of the datum with
tag period `N`, the names number at most `nameBound q period P P`, `P = 3^(φ(N) q⁴)`, and each has rank at most
that bound. -/
theorem evenNames_le_of_cyclic {entryPeriod : ℕ} (Cy : FramedCyclicPresentation D entryPeriod)
    (C' : D.transpose.RightEntranceCarriers DR'.control period phasePeriod)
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
    (rootR : D.presentation.field.K) (rootReadR : D.presentation.field.complexEmbedding rootR = T.codeAtomLength DR.root)
    {n : ℕ} (Z : Fin n → Word) (p : ∀ i, Matrix (WordAssign E.dim (Z i)) (WordAssign E.dim (Z i)) ℂ)
    (hmin : ∀ i, (OldTable.flatObj E (Z i)).IsMinimal (p i))
    (hdist : ∀ i j, Equivalent (OldTable.flatObj E (Z i)) (OldTable.flatObj E (Z j)) (p i) (p j) → i = j) :
    n ≤ nameBound q period (3 ^ (Nat.totient Cy.tagPeriod * q ^ 4)) (3 ^ (Nat.totient Cy.tagPeriod * q ^ 4)) ∧
      ∀ i, isoRank (p i) ≤
        nameBound q period (3 ^ (Nat.totient Cy.tagPeriod * q ^ 4)) (3 ^ (Nat.totient Cy.tagPeriod * q ^ 4)) := by
  obtain ⟨hn, hr⟩ := evenNames_le DL' E C' divides twoPower name dRoot dRead finite dRoot' dRead' finite' rootL
    rootReadL rootR rootReadR Z p hmin hdist
  have hm := nameBound_mono (q := q) (h := period) (card_tableBank_le DL DR Cy false) (card_tableBank_le DL DR Cy true)
  exact ⟨hn.trans hm, fun i => (hr i).trans hm⟩

end SymPlGH.Decision.Even.Bound
