module

public import SymPlGH.Evaluation.Odd.Structure.FineBraids
public import SymPlGH.Problem.NativeFine.NativeFineFamilyEndpoints
public import SymPlGH.Problem.Marked.MarkedFineVacuumCut

/-!
# The fine family and its two maximal codes as one datum (Lemma 15.16)

Lemma 15.16, and Lemma 15.16 (the vacuum atom `P_0` is actual).

The statements at the fine palette of a support pair (`SupportFinePalette.fineFamily_braids`,
`fineCodePassages`, `vacuumPartition`) each assert the existence of a fine family with its codes.
`FineCodeData` fixes one fine family `F` and, on each strand, one maximal anchored expectation with
its split model `D` (its maximal code `K`) and its vacuum atom `root`, together with the
identities of Lemma 15.16 that hold for them. Every later construction of the fine
opening is a function of one such datum (`SupportFinePalette.nonempty_fineCodeData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (controlEmbedding leftColourEmbedding)
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}

/-- **The fine family with its two maximal codes** (Lemma 15.16) at the fine palette of a support pair:
the strands `false = D_L` (on `S`) and `true = D_R` (on `T`), their passages, and on each strand the
maximal code with its split model and its vacuum atom. -/
structure FineCodeData (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (CL : MaskedHadamardClassNumbering Hᵀ T) where
  /-- The fine family of Lemma 15.16. -/
  F : NativeNeutralProbeFamily X.palette (FineProbeLabel S T)
  shore : F.shore = id
  chartL : F.chart false = physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
    Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)
  chartR : F.chart true = physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
    Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _)
  /-- The charts of the fine strands are real. -/
  real : ∀ i x j, star (F.chart i x j) = F.chart i x j
  /-- The self-passages `R_L`, `R_R` have magic Gram projections (Lemma 15.16). -/
  blocksL : CheckerboardBlockProjections (F.exchange false false).exchange
  blocksR : CheckerboardBlockProjections (F.exchange true true).exchange
  /-- The passage `τ` of `D_L` through `D_R` and its inverse `R_0` (Lemma 15.16). -/
  twist : (F.exchange false true).exchange = (doubleFineFourCycle CR CL).map (starRingEnd ℂ)
  back : (F.exchange true false).exchange = (F.exchange false true).exchangeᴴ
  /-- Every pure and mixed half-braid of the family (Lemma 15.16). -/
  braid : ∀ i j k, ProbeHalfBraid (F.exchange i j).exchange (F.exchange i k).exchange
    (F.exchange j k).exchange
  /-- The maximal anchored expectation of each strand (Lemma 15.16). -/
  E : ∀ i, Matrix (FineProbeLabel S T i × FineProbeLabel S T i)
    (FineProbeLabel S T i × FineProbeLabel S T i) ℂ
  native : ∀ i, SupportedAnchoredExpectation (I := FineProbeLabel S T i) X.palette
    (neutralChannelWord (F.shore i)) 0 (orderedProductChart (F.chart i) (F.chart i)) (E i)
  common : ∀ i (A : Matrix (FineProbeLabel S T i × FineProbeLabel S T i)
      (FineProbeLabel S T i × FineProbeLabel S T i) ℂ),
    SupportedAnchoredExpectation (I := FineProbeLabel S T i) X.palette
      (neutralChannelWord (F.shore i)) 0 (orderedProductChart (F.chart i) (F.chart i)) A →
    E i * A = E i ∧ A * E i = E i
  /-- The split model of the maximal code: its atoms are the `codeAtom`s. -/
  D : ∀ i, SplitExpectationModel (FineProbeLabel S T i) (E i)
  one : ∀ i a, (D i).multiplicity a = 1
  sizes : ∀ i a b, (D i).size a = (D i).size b
  code : ∀ i, (D i).commutantChannel ∈ X.palette.currentCodeMapBank (neutralChannelWord (F.shore i))
    (neutralChannelWord (F.shore i)) 0 0 (orderedProductChart (F.chart i) (F.chart i))
    (orderedProductChart (F.chart i) (F.chart i))
  /-- The vacuum atom `P_0` (for Lemma 15.17): the only atom not killing the constant vector. -/
  root : ∀ i, Fin (D i).blockCount
  line : ∀ i a, (D i).codeAtom a *ᵥ (1 : FineProbeLabel S T i → ℂ) = if a = root i then 1 else 0
  /-- The vacuum atom is actual. -/
  vacuum : ∀ i, (D i).codeAtom (root i) ∈ X.palette.currentCodeMapBank (fun _ : Fin 1 => F.shore i)
    (fun _ : Fin 1 => F.shore i) 0 0 (F.chart i) (F.chart i)
  /-- The vacuum atom is actual as a state of the pair. -/
  vacuumState : ∀ i, (Matrix.of fun ab (_ : Unit) => ChannelProjection.entries ((D i).codeAtom (root i)) ab) ∈
    X.palette.currentCodeMapBank Fin.elim0 (neutralChannelWord (F.shore i)) 0 0 emptyPacketChart
      (orderedProductChart (F.chart i) (F.chart i))
  /-- The uniform state of each strand pair is actual. -/
  uniformState : ∀ i, (Matrix.of (fun _ _ => 1) :
      Matrix (FineProbeLabel S T i × FineProbeLabel S T i) Unit ℂ) ∈
    X.palette.currentCodeMapBank Fin.elim0 (neutralChannelWord (F.shore i)) 0 0 emptyPacketChart
      (orderedProductChart (F.chart i) (F.chart i))

namespace FineCodeData

variable {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  (d : FineCodeData X CR CL)

/-- The number `s` of atoms of the maximal code of a strand. -/
abbrev s (i : Bool) : ℕ := (d.D i).blockCount

/-- The atom chart `B` of the maximal code of a strand: the atoms as columns, normalized. -/
abbrev B (i : Bool) : Matrix (FineProbeLabel S T i × FineProbeLabel S T i) (Fin (d.s i)) ℂ :=
  (d.D i).uniformAtomChart (d.root i)

/-- The commutant isometry of each fine code is an isometry. -/
theorem B_isometry (i : Bool) : (d.B i)ᴴ * d.B i = 1 :=
  (d.D i).uniformAtomChart_isometry (d.root i) (d.one i) (fun a => d.sizes i a (d.root i))

/-- The range projection of the commutant isometry is the commutant channel. -/
theorem B_projection (i : Bool) : d.B i * (d.B i)ᴴ = (d.D i).commutantChannel :=
  (d.D i).uniformAtomChart_projection (d.root i) (d.one i) (fun a => d.sizes i a (d.root i))

end FineCodeData

set_option maxHeartbeats 2000000 in
/-- **(Lemma 15.16) on one fine family**: at the fine palette of a support pair a `FineCodeData` exists. -/
theorem _root_.SymPlGH.TwoSorted.SupportFinePalette.nonempty_fineCodeData (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) :
    Nonempty (FineCodeData X CR CL) := by
  rcases X with ⟨Q, R, core, hadamard, common, periodic, M, power, edge, left, right, conj, keep, finite,
    sLive, tLive, hL, hR, readL, readR, maskR, placedMaskR, readMaskR, fieldR, placedFieldR, offR, unitR,
    maskL, placedMaskL, readMaskL, fieldL, placedFieldL, offL, unitL⟩
  subst core
  let X : SupportFinePalette _ S T := ⟨Q, R, rfl, hadamard, common, periodic, M, power, edge, left, right,
    conj, keep, finite, sLive, tLive, hL, hR, readL, readR, maskR, placedMaskR, readMaskR, fieldR,
    placedFieldR, offR, unitR, maskL, placedMaskL, readMaskL, fieldL, placedFieldL, offL, unitL⟩
  change Nonempty (FineCodeData X CR CL)
  have : Nonempty S := sLive.to_subtype
  have : Nonempty T := tLive.to_subtype
  obtain ⟨F, shore, chartL, chartR, blocksL, blocksR, twist, back, braid, _, codes⟩ :=
    X.fineFamily_braids CR FR CL FL
  have real : ∀ i x j, star (F.chart i x j) = F.chart i x j := by
    intro i x j
    cases i
    · rw [chartL]
      exact congrFun (congrFun (SymmetricCycleRead.finePhysicalChart_real CR (leftColourEmbedding q q)) x) j
    · rw [chartR]
      exact congrFun (congrFun (SymmetricCycleRead.finePhysicalChart_real CL (controlEmbedding q q)) x) j
  have states := NativeNeutralProbeFamily.paid_uniformFineStates CR CL F shore chartL chartR
  choose E native common D one sizes code _ using codes
  have vac := fun i => SupportedAnchoredExpectation.exists_paidVacuum (F.chart i)
    (F.isometry i) (real i) (native i) (D i) (one i) (code i) (states i)
  choose root line vacuumState vacuum using vac
  exact ⟨⟨F, shore, chartL, chartR, real, blocksL, blocksR, twist, back, braid, E, native, common, D, one,
    sizes, code, root, line, vacuum, vacuumState, states⟩⟩

end SymPlGH.Evaluation.Odd.Fine
