module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCountsCopyMoves
public import SymPlGH.Evaluation.Odd.Record.CarriedTraceRightBlocks

/-!
# The dimension counts of the fused readers from the block moves at each opened copy (Lemma 15.17)

Lemma 15.17 (on an opened copy the matrix on centre points is a scalar magic matrix, hence a permutation; the
product and unit squares carry the block at `i` to the block at that permuted index; an old passage can move points; in
deriving the Gram identity of the corner the scalar magic matrix on the opened centre points is used; the pieces of
equal size).

At every resolved charged datum the place of a point of `J`, read against the inverse passage of a block unit of the
reference through the pair word of a fused letter, has right trace `d_B tr E_β`:
`Σ_h tr((Z_h ⊗ ρ_h) cᴴ (1 ⊗ E_β) c) = d_B tr E_β` (at the surviving centre index of the scalar magic matrix). Then
the carried fibres count `d_B` on every block unit (`sum_trace_carried_mul_of_rightTrace`), and the readers of `J`
have the dimension counts (`OpenedCompReaders.fusedSlotCounts_of_copyMovesAt`). The inverse-block form
`cᴴ (1 ⊗ E_β) c = Σ_α E_α ⊗ R_(β α)` is one way to compute these traces (`rightTrace_of_inverseBlocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Placement

open ComplexRecordData (carriedFibre)
open SymPlGH.Evaluation.Odd.Codes (placeSlice)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace OpenedCompReaders

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd₀ : (openedNewCodes Dt L).family.Coords} {k₀ : ℕ}
  {R₀ : Cd₀.FrameResolution k₀}

/-- **The dimension counts of the readers of the fused letters from the block moves at each opened copy**
(Lemma 15.17): if every slice of the action has the counit trace, the readers of `J` have the
carried form at every resolution, and at every resolved charged datum the place of every point of `J` has right
trace `d_B tr E_β` against the inverse passage of every block unit through the pair word of a fused letter, then
`FusedSlotCounts d_B J`. -/
theorem fusedSlotCounts_of_copyMovesAt (J : OpenedCompReaders Dt L R₀) (dB : ℕ) (hB : (dB : ℂ) ≠ 0)
    (htr : ∀ j h, (placeSlice (J.ρ j) h).trace =
      dB * star (((openedNewCodes Dt L).family.code ((ResolvedChargedData.srtJ (L := L)) j)).η h ()))
    (hcar : ∀ {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R : Cd.FrameResolution k), (J.atFrame R).PairCarried)
    (hcopies : ∀ (Cd : (openedNewCodes Dt L).family.Coords) {k' : ℕ} (R' : Cd.FrameResolution k')
      (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
        (openedNewCodes Dt L).letterSort
        (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
      (a : Fin 2), ∀ x β,
        ∑ h, ((show Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf a))
            (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf a)) ℂ from
            (R'.z ((ResolvedChargedData.srtJ (L := L)) a) h x)ᴴ ⊗ₖ placeSlice (J.ρ a) h) *
          ((X.pairPassB a)ᴴ * ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
              (WordIdx X.base.letterDim (X.pairOf a)) ℂ)
            ⊗ₖ X.blockE β) * X.pairPassB a)).trace = (dB : ℂ) * (X.blockE β).trace) :
    FusedSlotCounts dB J := by
  intro Cd k' R' X hmem hright
  have hsumL : ∀ (a : Fin 2) (i : Fin (Fintype.card (Cd.X ((ResolvedChargedData.srtJ (L := L)) a)))),
      ∑ h, ((openedNewCodes Dt L).family.code ((ResolvedChargedData.srtJ (L := L)) a)).η h () •
        rightMulM R'.toSlotFrame.mul (R'.copyImage ((ResolvedChargedData.srtJ (L := L)) a) i h) = 1 := fun a i => by
    simp only [R'.rightMulM_copyImage]
    exact R'.sum_unit_smul_z _ _
  refine fusedSlotCountsAt_of_realized dB X _ fun a i => ⟨?_, ?_⟩
  · refine X.leftCutRealization_of_weightedRanks (X.extendedReadersOfOpened (J.atFrame R') hmem hright) a i dB hB
      (R'.copyImage ((ResolvedChargedData.srtJ (L := L)) a) i) (fun h => (placeSlice ((J.atFrame R').ρ a) h)ᴴ) rfl
      (fun h => ((openedNewCodes Dt L).family.code ((ResolvedChargedData.srtJ (L := L)) a)).η h ())
          (hsumL a i) fun h => ?_
    show ((placeSlice (J.ρ a) h)ᴴ).trace = _
    exact (Matrix.trace_conjTranspose _).trans ((congrArg star (htr a h)).trans
      (by rw [star_mul', star_star, star_natCast]))
  · have hcar' := (hcar R') X a i
    erw [X.actionPairReader_openedJ (J.atFrame R') a i] at hcar'
    exact X.rightCutRealization_of_copyCounts (X.extendedReadersOfOpened (J.atFrame R') hmem hright) a i dB hB
      _ _ (fun c hz => (J.atFrame R').trace_rcut_jpoints X hmem hright (hcar R') a i c hz)
      (fun β => sum_trace_carried_mul_of_rightTrace (X.pairPassB a) (X.blockE β)
        (fun h => (R'.z ((ResolvedChargedData.srtJ (L := L)) a) h
          ((Fintype.equivFin (Cd.X ((ResolvedChargedData.srtJ (L := L)) a))).symm i))ᴴ)
        (placeSlice (J.ρ a)) (dB : ℂ) (hcopies Cd R' X a _ β) _ _ hcar')

end OpenedCompReaders

end Placement

end SymPlGH.Evaluation.Odd.Record
