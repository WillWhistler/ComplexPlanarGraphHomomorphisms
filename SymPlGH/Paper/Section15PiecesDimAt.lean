module

public import SymPlGH.Paper.Section15PiecesDim
public import SymPlGH.Evaluation.Odd.Record.FrobFusedRoot

/-!
# Lemma 15.17(c) at the cells of the construction

The record field of the construction splits the centre of the charged datum (`FrobNewCodes.exists_fusedRecord`,
`FrobNewCodes.Placement.exists_fusedRecord_available`, `FrobNewCodes.Placement.exists_fusedRecord_readers_le_extra`,
`FrobNewCodes.Placement.exists_fusedRecord_readers`), so at its cells signed coordinates exist and Lemma 15.17(c)
holds with no further condition.

* `PiecesCAt X`: Lemma 15.17(c) at every cell over the charged datum `X`: for every atom datum on the pieces of the
  host of the cell, signed coordinates exist, and in signed coordinates the algebra of every piece is the graded
  matrix algebra `End(ℂ^(p|q))` with `p + q = d`, the residual dimension.
* `piecesCAt_of`: `PiecesCAt X` when the record field of `X` splits the centre of the charged datum.
* `exists_fusedRecord_piecesC`, `exists_fusedRecord_available_piecesC`, `exists_fusedRecord_readers_le_extra_piecesC`,
  `exists_fusedRecord_readers_piecesC`: the charged data of the construction, with their properties, satisfy
  `PiecesCAt`.

Paper: Lemma 15.17(c); Section 15.12.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Idempotents
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.AtomWord SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.Evaluation.Symmetric (UnitarySuperFibre)
open SymPlGH.CopyPartition (balancedCopyScale)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal SymPlGH.CompactOpening.karoubi_monoidal_preadditive
  SymPlGH.CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {Dp : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette Dp period)}
  {S : ChargedSupportInputs Dp period pair} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- **Lemma 15.17(c) at every cell over a charged datum**: at every cell and every inputs of the data of its host at
the charged datum `X`, for every atom datum on the pieces of the host (its whole lifts), signed coordinates (a unitary
super fibre) exist; and in any signed coordinates passages are read as the super flip, and every piece `a` at the
atom has the residual dimension `d = hostDB`, its algebra a fibre of dimension `d²`, the reading of every projection
on it the trace of its rank, and a unitary chart to `End(ℂ^(p|q))`, `p + q = d`, `p = (d + t)/2` even indices first,
the trace of the parity being `t² = (p - q)²`. -/
def PiecesCAt {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
    (X : ResolvedChargedData Dp period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))) : Prop :=
  ∀ {C : FramedCyclicPresentation Dp period} {finite : C.HasFiniteRawType} (Y : RNatCell S C finite)
    (Np : N.Placement) (E : X.ExtendedReaders) (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K)
    (hO : MatOverL X.L Y.O.res.ι) (B : RNatCell.CellBentInputs Y Np R' X E hK hO)
    (Dt : AtomDatum (X.bendWireDatum_laws E false)), Dt.W = RecordDatum.WireCell.lifts B.data.cw →
    Nonempty (UnitarySuperFibre (Ranges Dt) (rangesDagger Dt)) ∧
    ∀ ω : UnitarySuperFibre (Ranges Dt) (rangesDagger Dt),
    (∀ U V : Ranges Dt, ω.map (β_ U V).hom * ω.J U V =
      ω.J V U * SymPlGH.Evaluation.Symmetric.superFlipFin (ω.γ U) (ω.γ V)) ∧
    ∀ a : Fin Dt.p, (X.bendWireDatum E false).prod Dt.ev (Dt.W.inc (Dt.ty a)) = Dt.ev →
      Dt.W.dim (Dt.ty a) = Y.hostDB ∧
      ω.n (XR Dt [a]) = Y.hostDB ^ 2 ∧
      (∀ f : XR Dt [a] ⟶ XR Dt [a], f ≫ f = f → (ω.map f).trace = ((ω.map f).rank : ℂ)) ∧
      ∃ t : ℕ, t ≤ Y.hostDB ∧ Even (Y.hostDB + t) ∧ (ω.γ (XR Dt [a])).trace = (t : ℂ) ^ 2 ∧
        Nonempty (AtomChart ω a (evenFirst (Dt.W.dim (Dt.ty a)) t))

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.17(c) at every cell over a charged datum whose record field splits its centre** (`pieces_c_cells`). -/
theorem piecesCAt_of {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
    {X : ResolvedChargedData Dp period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
    (hmin : ∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a) : PiecesCAt X :=
  fun _ _ _ _ _ B Dt hD => ⟨(pieces_c_cells B Dt hD).1 hmin, (pieces_c_cells B Dt hD).2⟩

set_option maxHeartbeats 4000000 in
/-- **The fused record of the construction satisfies Lemma 15.17(c) at its cells**: the data of
`FrobNewCodes.exists_fusedRecord`, at which `PiecesCAt` holds. -/
theorem exists_fusedRecord_piecesC (N : FrobNewCodes S) (C : FramedCyclicPresentation Dp period)
    (finite : C.HasFiniteRawType) (O : OuterOpening S.outer) (hO : ∀ x i, IsAlgebraic ℚ (O.res.ι x i)) :
    ∃ (Cd : N.family.Coords) (k' : ℕ) (R' : Cd.FrameResolution k')
      (X : ResolvedChargedData Dp period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
        (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))),
      (∀ t i, R'.ι t i ∈ X.L.complexEmbedding.range) ∧ (∀ x i, O.res.ι x i ∈ X.L.complexEmbedding.range) ∧
      X.seed = supportSeed Dp period pair ∧ X.L.complexEmbedding X.root = 1 ∧ X.fields = recordFields Dp X.ι ∧
      X.block = recordBlock Dp ∧ X.invRoot = (1 : ℂ)⁻¹ ∧
      (∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a) ∧ X.baseK.CentralIdemsFromField X.baseK_laws ∧
      PiecesCAt X := by
  obtain ⟨Cd, k', R', X, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := N.exists_fusedRecord C finite O hO
  exact ⟨Cd, k', R', X, h1, h2, h3, h4, h5, h6, h7, h8, h9, piecesCAt_of h8⟩

section Placement

variable {Yf : SupportFinePalette (core Dp.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette Dp period).leftOrder ∣ Yf.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette Dp period).rightOrder ∣ Yf.palette.rightOrder}
  (xfer : FineToLocal Dp period Yf hl hr)
  (roots : ∀ n ≤ q, ∃ root : Dp.presentation.field.K,
    Dp.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation Dp period) (conj : Dp.presentation.field.K →+* Dp.presentation.field.K)
  (keep : ∀ a, Dp.presentation.field.complexEmbedding (conj a) = star (Dp.presentation.field.complexEmbedding a))

set_option maxHeartbeats 4000000 in
/-- **The fused record of the construction rooted at a minimal available projection satisfies Lemma 15.17(c) at its
cells**: the data of `FrobNewCodes.Placement.exists_fusedRecord_available`, at which `PiecesCAt` holds. -/
theorem exists_fusedRecord_available_piecesC {N : FrobNewCodes S} (Np : N.Placement)
    (finite : C.HasFiniteRawType) (O : OuterOpening S.outer) (hO : ∀ x i, IsAlgebraic ℚ (O.res.ι x i)) :
    ∃ (Cd : N.family.Coords) (k' : ℕ) (R' : Cd.FrameResolution k')
      (X : ResolvedChargedData Dp period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
        (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))),
      (∀ t i, R'.ι t i ∈ X.L.complexEmbedding.range) ∧ (∀ x i, O.res.ι x i ∈ X.L.complexEmbedding.range) ∧
      X.seed = supportSeed Dp period pair ∧ X.L.complexEmbedding X.root = 1 ∧ X.fields = recordFields Dp X.ι ∧
      X.block = recordBlock Dp ∧ X.invRoot = (1 : ℂ)⁻¹ ∧
      ComplexRecordData.MinimalAvailableProj (C := X.complexData)
        ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') X.h ∧
      (∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a) ∧ X.baseK.CentralIdemsFromField X.baseK_laws ∧
      PiecesCAt X := by
  obtain ⟨Cd, k', R', X, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    Np.exists_fusedRecord_available xfer roots C conj keep finite O hO
  exact ⟨Cd, k', R', X, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, piecesCAt_of h9⟩

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

set_option maxHeartbeats 4000000 in
/-- **The fused record of the construction with the readers of the comparison codes, rooted below an available
projection, satisfies Lemma 15.17(c) at its cells**: the data of
`FrobNewCodes.Placement.exists_fusedRecord_readers_le_extra`, at which `PiecesCAt` holds. -/
theorem exists_fusedRecord_readers_le_extra_piecesC (Np : (openedNewCodes Dt L).Placement)
    (finite : C.HasFiniteRawType) (O : OuterOpening S.outer)
    (hO : ∀ x i, IsAlgebraic ℚ (O.res.ι x i)) (Cd : (openedNewCodes Dt L).family.Coords) {k' : ℕ}
    (R' : Cd.FrameResolution k') (J : OpenedCompReaders Dt L R') (hι : ∀ t i, IsAlgebraic ℚ (R'.ι t i))
    {e₀ : Fin k' → ℂ}
    (hEv : frameAvailable R'.toSlotFrame.mul ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') e₀)
    (hE0 : e₀ ≠ 0) (hEa : ∀ i, IsAlgebraic ℚ (e₀ i)) (Z : Finset ℂ) (hZ : ∀ z ∈ Z, IsAlgebraic ℚ z) :
    ∃ X : ResolvedChargedData Dp period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
        (openedNewCodes Dt L).letterSort
        (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')),
      (∀ t i, R'.ι t i ∈ X.L.complexEmbedding.range) ∧ (∀ x i, O.res.ι x i ∈ X.L.complexEmbedding.range) ∧
      X.seed = supportSeed Dp period pair ∧ X.L.complexEmbedding X.root = 1 ∧ X.fields = recordFields Dp X.ι ∧
      X.block = recordBlock Dp ∧ X.invRoot = (1 : ℂ)⁻¹ ∧
      ComplexRecordData.MinimalAvailableProj (C := X.complexData)
        ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') X.h ∧
      (∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a) ∧ X.baseK.CentralIdemsFromField X.baseK_laws ∧
      (∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
        X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range) ∧
      (∀ n ≤ q, ∃ root : X.L.K, X.L.complexEmbedding root = balancedCopyScale n) ∧
      X.complexData.prod X.h e₀ = X.h ∧ (∀ i, e₀ i ∈ X.L.complexEmbedding.range) ∧
      (∀ z ∈ Z, z ∈ X.L.complexEmbedding.range) ∧ PiecesCAt X := by
  obtain ⟨X, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    Np.exists_fusedRecord_readers_le_extra xfer roots C conj keep finite O hO Cd R' J hι hEv hE0 hEa Z hZ
  exact ⟨X, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, piecesCAt_of h9⟩

set_option maxHeartbeats 4000000 in
/-- **The fused record of the construction with the readers of the comparison codes satisfies Lemma 15.17(c) at its
cells**: the data of `FrobNewCodes.Placement.exists_fusedRecord_readers`, at which `PiecesCAt` holds. -/
theorem exists_fusedRecord_readers_piecesC (Np : (openedNewCodes Dt L).Placement)
    (finite : C.HasFiniteRawType) (O : OuterOpening S.outer)
    (hO : ∀ x i, IsAlgebraic ℚ (O.res.ι x i)) {Cd₀ : (openedNewCodes Dt L).family.Coords} {k₀ : ℕ}
    {R₀' : Cd₀.FrameResolution k₀} (J₀ : OpenedCompReaders Dt L R₀') :
    ∃ (Cd : (openedNewCodes Dt L).family.Coords) (k' : ℕ) (R' : Cd.FrameResolution k')
      (X : ResolvedChargedData Dp period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
          (openedNewCodes Dt L).letterSort
        (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R'))),
      (∀ t i, R'.ι t i ∈ X.L.complexEmbedding.range) ∧ (∀ x i, O.res.ι x i ∈ X.L.complexEmbedding.range) ∧
      X.seed = supportSeed Dp period pair ∧ X.L.complexEmbedding X.root = 1 ∧ X.fields = recordFields Dp X.ι ∧
      X.block = recordBlock Dp ∧ X.invRoot = (1 : ℂ)⁻¹ ∧
      ComplexRecordData.MinimalAvailableProj (C := X.complexData)
        ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') X.h ∧
      (∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a) ∧ X.baseK.CentralIdemsFromField X.baseK_laws ∧
      (∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
        X.openedReaderJ (J₀.atFrame R') j i p q ∈ X.L.complexEmbedding.range) ∧
      (∀ n ≤ q, ∃ root : X.L.K, X.L.complexEmbedding root = balancedCopyScale n) ∧ PiecesCAt X := by
  obtain ⟨Cd, k', R', X, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    Np.exists_fusedRecord_readers xfer roots C conj keep finite O hO J₀
  exact ⟨Cd, k', R', X, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, piecesCAt_of h9⟩

end Placement

end SymPlGH.Paper.Section15
