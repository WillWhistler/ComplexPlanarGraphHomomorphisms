module

public import SymPlGH.Evaluation.Odd.Record.KernelProgram
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ZeroTestProgram
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotCoordinates
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.TerminalSplit

/-!
# The kernel test as a program at the phase spinors

Theorem 15.22 and Lemma 15.23.

At a member with algebraic block coefficients and a diagram system, one program on two pairs and a window decides,
whenever the pairs and the window satisfy the hypotheses of the kernel test, whether the kernel of the two fibre
states on the window is nonzero (`PhaseComp.exists_kernelTestProgram`; at the member of a verification datum with its
diagrams, `VerificationData.exists_kernelTestProgram`). It prints the input of the kernel test (`kernelRawProgram`),
checks that it is a valid input of Theorem 15.22, and tests the overlap of Theorem 15.22 on the twisted phase spinors
for
zero; the overlap is read in `ℂ` by the embedding of the phase field (`map_overlapValue`, `map_twistCoeff`), where it
vanishes exactly when the kernel does (`KernelHyp.overlap_ne_zero_iff`, with the degrees of a parity table of the
homogeneous phase spinors).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Overlap Twist Doubling KernelLists
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding

namespace KernelLists

/-- **The complex coordinates of the twisted spinors are the twisted complex coordinates.** -/
theorem map_twistCoeff {L' : ExactFieldPresentation} {S : SiteAlphabet} (sp : SpinorList L' S) (j : L'.K →+* ℂ) :
    (fun k l => j ((twistSpinors sp).coeff k l)) = twistCoeffC sp (fun k l => j (sp.coeff k l)) := by
  funext k l
  unfold twistCoeffC twistSpinors
  dsimp only
  rw [map_mul]
  congr 1
  unfold signOf sgn
  split_ifs <;> simp

/-- In blocks that fit a word, every block has as many positions as its spinor has sites. -/
theorem length_of_fit {L' : ExactFieldPresentation} {S : SiteAlphabet} {sp : SpinorList L' S}
    {w : List (Fin S.types)} {bl : List (Block sp.size)} (fit : BlocksFit sp w bl) :
    ∀ β ∈ bl, β.2.length = (sp.sites β.1).length := fun β hβ => by
  have h := congrArg List.length (fit.2 β hβ)
  simpa using h

end KernelLists

/-- **The kernel of two fibre states reads only the coordinates of the blocks of the two pairs.** -/
theorem fibreKernelC_congr {S : SiteAlphabet} {m : ℕ} {coeff coeff' : Fin m → List ℕ → ℂ}
    {raw raw' : RawProductPair S m} (Y : List ℕ)
    (h : ∀ b ∈ raw.2.1 ++ raw.2.2 ++ raw'.2.1 ++ raw'.2.2, coeff b.1 = coeff' b.1) :
    fibreKernelC coeff raw raw' Y = fibreKernelC coeff' raw raw' Y := by
  classical
  have h1 : ∀ x, blockPartialOverlapC coeff raw x = blockPartialOverlapC coeff' raw x :=
    blockPartialOverlapC_congr fun b hb => h b (by simp only [List.mem_append] at hb ⊢; tauto)
  have h2 : ∀ x, blockPartialOverlapC coeff raw' x = blockPartialOverlapC coeff' raw' x :=
    blockPartialOverlapC_congr fun b hb => h b (by simp only [List.mem_append] at hb ⊢; tauto)
  have hk : ∀ w w', kernelPairC coeff raw raw' Y w w' = kernelPairC coeff' raw raw' Y w w' := by
    intro w w'
    unfold kernelPairC
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [h1, h2]
  unfold fibreKernelC
  simp only [hk]

namespace PhaseComp

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {S : VerShared R laws} {A : PhaseAction S}
  (C : PhaseComp A)

/-- **The kernel test of Theorem 15.22 at the phase spinors of a member** (Theorem 15.22 and Lemma 15.23): for a diagram
system at the member and a set `B` of diagram blocks, a program on two pairs and a window that, when the two pairs and
the window satisfy the hypotheses of the kernel test, the words of the two pairs are live at the member and the blocks
of the two pairs lie in `B`, decides whether the kernel of the two fibre states on the window is nonzero, with the
block coefficients in `ℂ`. The phase spinors run on the live alphabet, whose kernels on live words are those of the
pieces (`fibreKernelC_liveAssign`). -/
theorem exists_kernelTestProgram (D : C.DiagramSystem) (ha : S.BlockCoeffAlgebraic)
    (B : Fin S.blockCount → Prop) (hB : ∀ k, B k → C.DiagramBlock D k) :
    ∃ kt : Program ((RawProductPair S.pieceAlphabet S.blockCount × RawProductPair S.pieceAlphabet S.blockCount) ×
        List ℕ) Bool (prodBitEncoding (prodBitEncoding (rawProductPairBits S.pieceAlphabet S.blockCount)
          (rawProductPairBits S.pieceAlphabet S.blockCount)) NL) BB,
      ∀ (raw raw' : RawProductPair S.pieceAlphabet S.blockCount) (Y : List ℕ),
        (∀ {L' : ExactFieldPresentation} (coeff : Fin S.blockCount → List ℕ → L'.K),
          KernelHyp (S.blockSpinors coeff) raw raw' Y) →
        C.LiveWord raw.1 → C.LiveWord raw'.1 → (∀ b ∈ raw.2.1 ++ raw.2.2 ++ raw'.2.1 ++ raw'.2.2, B b.1) →
        (kt.run ((raw, raw'), Y) = true ↔ fibreKernelC S.blockCoeff raw raw' Y ≠ 0) := by
  classical
  obtain ⟨L', -, conj', coeff, collection, hact, j, hinj, -, hconj, -, hj⟩ := C.exists_phaseSpinors_on D ha B hB
  obtain ⟨⟨P⟩, -⟩ := Overlap.overlapProgramsExist conj' collection (twistSpinors (C.liveBlockSpinors coeff))
    (spinorsActual_twist collection (C.liveBlockSpinors coeff) hact)
  let KB := prodBitEncoding (prodBitEncoding (rawProductPairBits S.pieceAlphabet S.blockCount)
    (rawProductPairBits S.pieceAlphabet S.blockCount)) NL
  let valid : (RawProductPair S.pieceAlphabet S.blockCount × RawProductPair S.pieceAlphabet S.blockCount) × List ℕ →
      Prop := fun x =>
    OverlapValid (twistSpinors (C.liveBlockSpinors coeff)) ((kernelRawProgram (C.liveBlockSpinors coeff)).run x)
  let guard : Program _ Bool KB BB :=
    (ProductValues.validProgram (twistSpinors (C.liveBlockSpinors coeff))).comp
      (kernelRawProgram (C.liveBlockSpinors coeff))
  have sound : ∀ x, guard.run x = true → valid x := fun x hx => by
    have hx' : (ProductValues.validProgram (twistSpinors (C.liveBlockSpinors coeff))).run
        ((kernelRawProgram (C.liveBlockSpinors coeff)).run x) = true := by
      rw [← Program.comp_run]
      exact hx
    exact (ProductValues.validProgram_run (twistSpinors (C.liveBlockSpinors coeff))
      ((kernelRawProgram (C.liveBlockSpinors coeff)).run x)).mp hx'
  let client : Program {x // valid x} Bool (KB.restrict valid) BB :=
    (zeroFlag L').comp (P.program.comp (((kernelRawProgram (C.liveBlockSpinors coeff)).restrictInput).certifyOutput
      (predicate := OverlapValid (twistSpinors (C.liveBlockSpinors coeff))) fun x => x.2))
  have hclient : ∀ x, client.run x = true ↔
      overlapValue (twistSpinors (C.liveBlockSpinors coeff)) conj'
        ((kernelRawProgram (C.liveBlockSpinors coeff)).run x.val) = 0 :=
    fun x => by
      show (zeroFlag L').run (P.program.run _) = true ↔ _
      rw [zeroFlag_run, P.correct]
      rfl
  obtain ⟨work, -, hwork⟩ := Program.exists_guardedCertifiedProgram guard sound
    (fun x b => (b = true ↔
      overlapValue (twistSpinors (C.liveBlockSpinors coeff)) conj'
        ((kernelRawProgram (C.liveBlockSpinors coeff)).run x) = 0))
    (fun _ => ⟨client, hclient⟩)
  refine ⟨(ofFiniteDomain (optionBitEncoding BB) BB fun o => !(o.getD true)).comp work,
    fun raw raw' Y hK hlw hlw' hread => ?_⟩
  have h : KernelHyp (C.liveBlockSpinors coeff) raw raw' Y :=
    let h' := hK coeff
    ⟨h'.len, h'.coverT, h'.coverT', h'.fitC, h'.fitC', h'.cov', h'.winLt, h'.winCov, h'.winEq, h'.contig⟩
  have hsites : ∀ β ∈ raw.2.1 ++ raw.2.2 ++ raw'.2.1 ++ raw'.2.2,
      β.2.length = ((C.liveBlockSpinors coeff).sites β.1).length := by
    intro β hβ
    simp only [List.mem_append] at hβ
    rcases hβ with ((hβ | hβ) | hβ) | hβ
    · exact length_of_fit h.coverT.1 β hβ
    · exact length_of_fit h.fitC β hβ
    · exact length_of_fit h.coverT'.1 β hβ
    · exact length_of_fit h.fitC' β hβ
  have hrun := kernelRawProgram_run (C.liveBlockSpinors coeff) raw raw' Y h.len
    (fun p hp => blocks_fit_lt _ h.fitC p hp) (fun p hp => (h.cov' p).mp hp) hsites
  have hv : valid ((raw, raw'), Y) := by
    show OverlapValid _ _
    rw [hrun]
    exact h.kernelRaw_valid
  have hg : guard.run ((raw, raw'), Y) = true := by
    have h' := (ProductValues.validProgram_run (twistSpinors (C.liveBlockSpinors coeff))
      ((kernelRawProgram (C.liveBlockSpinors coeff)).run ((raw, raw'), Y))).mpr hv
    rw [← Program.comp_run] at h'
    exact h'
  obtain ⟨b, hb, hbr⟩ := hwork _ hg
  have hres : ((ofFiniteDomain (optionBitEncoding BB) BB fun o => !(o.getD true)).comp work).run ((raw, raw'), Y) =
      !b := by
    rw [Program.comp_run, hb]
    rfl
  obtain ⟨deg, hdeg⟩ := exists_parityTable (homogeneous_of_spinorsActual collection _ hact)
  have hom : ∀ k ℓ, ValidLetters ((C.liveBlockSpinors coeff).sites k) ℓ → j ((C.liveBlockSpinors coeff).coeff k ℓ) ≠ 0 →
      (letterParities C.liveAlphabet ((C.liveBlockSpinors coeff).sites k) ℓ).sum = deg k := fun k ℓ hvl hne =>
    hdeg k ℓ (SlotChange.mem_of_validLetters hvl) fun h0 => hne (by
      show j (coeff k ℓ) = 0
      rw [show coeff k ℓ = 0 from h0, map_zero])
  have hcoeff : fibreKernelC S.blockCoeff raw raw' Y =
      fibreKernelC (S := C.liveAlphabet) (fun k l => j ((C.liveBlockSpinors coeff).coeff k l)) raw raw' Y :=
    (C.fibreKernelC_liveAssign S.blockCoeff raw raw' Y hlw hlw').trans
      (fibreKernelC_congr Y fun b hb => funext fun l => (hj b.1 (hread b hb) l).symm)
  have hmap := map_overlapValue (twistSpinors (C.liveBlockSpinors coeff)) conj' j hconj
    (kernelRaw (C.liveBlockSpinors coeff) (kcls (Overlap.positions raw.2.2) Y) raw raw')
  rw [map_twistCoeff] at hmap
  rw [hres, hcoeff, ← h.overlap_ne_zero_iff _ deg hom, ← hmap, ne_eq, map_eq_zero_iff j hinj, ← hrun, ← hbr]
  cases b <;> simp

end PhaseComp

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The kernel test of Theorem 15.22 at the phase spinors of a member** (Theorem 15.22 and Lemma 15.23): for a set
`A` of
diagram blocks, a program on two pairs and a window that, when the two pairs and the window satisfy the hypotheses of
the kernel test, the words of the two pairs are live at the member and the blocks of the two pairs lie in `A`, decides
whether the kernel of the two fibre states on the window is nonzero, with the block coefficients in `ℂ`: the kernel
test at the diagram system of the member of the verification data. -/
theorem exists_kernelTestProgram (V : VerificationData R laws) (ha : V.BlockCoeffAlgebraic)
    (A : Fin V.blockCount → Prop) (hA : ∀ k, A k → V.DiagramBlock k) :
    ∃ kt : Program ((RawProductPair V.pieceAlphabet V.blockCount × RawProductPair V.pieceAlphabet V.blockCount) ×
        List ℕ) Bool (prodBitEncoding (prodBitEncoding (rawProductPairBits V.pieceAlphabet V.blockCount)
          (rawProductPairBits V.pieceAlphabet V.blockCount)) NL) BB,
      ∀ (raw raw' : RawProductPair V.pieceAlphabet V.blockCount) (Y : List ℕ),
        (∀ {L' : ExactFieldPresentation} (coeff : Fin V.blockCount → List ℕ → L'.K),
          KernelHyp (V.blockSpinors coeff) raw raw' Y) →
        V.LiveWord raw.1 → V.LiveWord raw'.1 → (∀ b ∈ raw.2.1 ++ raw.2.2 ++ raw'.2.1 ++ raw'.2.2, A b.1) →
        (kt.run ((raw, raw'), Y) = true ↔ fibreKernelC V.blockCoeff raw raw' Y ≠ 0) :=
  V.phaseComp.exists_kernelTestProgram V.diagramSystem ha A fun k hk => V.diagramBlock_phaseComp (hA k hk)

end VerificationData
