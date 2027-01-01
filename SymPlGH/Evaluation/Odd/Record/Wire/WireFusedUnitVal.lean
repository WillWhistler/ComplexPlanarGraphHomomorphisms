module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedLetterUnitVal
public import SymPlGH.Evaluation.Odd.Record.Wire.WireFusedLetters

/-!
# The letters of the wire datum read on their wire words at the unit (Lemma 15.17)

Lemma 15.17.

The reading `wireφ` of every letter of the wire datum on its word of wire letters is read at the unit as `1 ⊗ U` for a
matrix `U` of the coordinates: the identity on the wire letters, the matching of coordinates on the fused letter of the
left shore (`unitValC_fusedWireIso`) and the source on the fused letter of the right shore (`unitValC_fusedSourceIso`)
(`ResolvedChargedData.exists_unitValC_wireφ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **Every letter of the wire datum is read on its word of wire letters as `1 ⊗ U`** (Lemma 15.17),
for a source natural from the right carriers of grades `1` and `N − 1` to the left ones. -/
theorem exists_unitValC_wireφ (laws : (X.adjoinWireDatum E false).Laws) (hper : 1 < period)
    {U : Matrix (Fin qP) (Fin qP) ℂ} (h₁ : FrobCodeFamily.Carrier.Hom (V 1) (W 1) U)
    (h₂ : FrobCodeFamily.Carrier.Hom (V (period - 1)) (W (period - 1)) (U.map star))
    {UL : Matrix (Fin qP) (Fin qP) X.L.K} (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j)
    (c : Fin (X.adjoinWireDatum E false).letters) :
    ∃ M : Matrix (WordIdx (X.adjoinWireDatum E false).letterDim (X.wireFl R E c))
        (WordIdx (X.adjoinWireDatum E false).letterDim [c]) ℂ,
      (X.adjoinWireDatum E false).unitValC laws (X.wireφ R E laws UL c) =
        (1 : Matrix (X.adjoinWireDatum E false).Reg (X.adjoinWireDatum E false).Reg ℂ) ⊗ₖ M := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun b => Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) b)
    i) c
  · exact ⟨(1 : Matrix (WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wire])
      (WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wire]) ℂ),
      (congrArg SymPlGH.Evaluation.Odd.Chains.BimHom.mat
        ((X.adjoinWireDatum E false).openedHom_oid laws _)).trans Matrix.one_kronecker_one.symm⟩
  · exact ⟨(1 : Matrix (WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual])
      (WordIdx (X.adjoinWireDatum E false).letterDim [RecordDatum.wireDual]) ℂ),
      (congrArg SymPlGH.Evaluation.Odd.Chains.BimHom.mat
        ((X.adjoinWireDatum E false).openedHom_oid laws _)).trans Matrix.one_kronecker_one.symm⟩
  · exact ⟨_, X.unitValC_fusedWireIso E laws⟩
  · exact ⟨_, X.unitValC_fusedSourceIso R E laws hper h₁ h₂ hUL⟩

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
