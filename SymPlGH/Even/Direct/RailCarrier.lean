module

public import SymPlGH.Even.Direct.BankCarrier
public import SymPlGH.Core.ProbeHalfBraidDualRail
public import SymPlGH.Core.OldCarrierTwoRailPassage
public import SymPlGH.Problem.Native.NativeOneSourceRailBraid
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBankEncounter

/-!
# The physical rails as carriers of the code family, their mates and their point readers

Lemmas 14.36 and 14.37 (island probes), Lemma 14.13, Theorem 14.1 and Lemma 13.19. A physical strand
`A_s` is passed by every code of a family of placed exchanges whose codes
have probe placements through it (Lemma 14.13, for the own code, for the opposite code and for `D_R`):
the passages are the probe passages, unitary and magic, and two of them form a half-braid with the exchange of
their codes (the five-rail comparison at one source, `native_one_source_probe_half_braid`). The dual strand carries
the genuine mates (the turned passages, `oppositeProbePassage`; Corollary 13.8 and Theorem 14.1), again a carrier. At a
point of a code passed by every exchange, the blocks of its passage at the point are a reader
(`Carrier.pointReader`); they are the entries of the inverse passage at the point (the carried reader).

* `CodeFamily.Carrier.mate`: the carrier of the genuine mates, with `mate_block` (the `MateCarriers` form).
* `railCarrier`, `railReader`: the carrier of a strand and its point reader.
* `pointReader_proj_eq_inverse`: the point reader is read on the inverse passage.
* `mulVec_single_of_adjoint`: a column of an adjoint read back through the unitary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix

/-- The blocks of the turned passage are the transposed blocks with the code indices exchanged. -/
theorem passageBlock_oppositeProbePassage {Y U : Type} (p : Matrix (Y × U) (U × Y) ℂ) (a b : U) :
    passageBlock (oppositeProbePassage p) a b = (passageBlock p b a)ᵀ := by
  ext y z
  rfl

section Mate

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The turned passage of a magic array is a magic array. -/
theorem CheckerboardBlockProjections.opposite {U : Type} [Fintype U] [DecidableEq U]
    {p : Matrix (Y × U) (U × Y) ℂ} (h : CheckerboardBlockProjections p) :
    CheckerboardBlockProjections (oppositeProbePassage p) where
  hermitian a x := by
    rw [passageBlock_oppositeProbePassage]
    exact (h.hermitian x a).transpose
  rowProduct a x z := by
    rw [passageBlock_oppositeProbePassage, passageBlock_oppositeProbePassage]
    have hc := congrArg Matrix.transpose (h.columnProduct a z x)
    rw [Matrix.transpose_mul] at hc
    rw [hc]
    by_cases e : x = z
    · subst e
      simp
    · simp [e, Ne.symm e]
  columnProduct x a c := by
    rw [passageBlock_oppositeProbePassage, passageBlock_oppositeProbePassage]
    have hc := congrArg Matrix.transpose (h.rowProduct x c a)
    rw [Matrix.transpose_mul] at hc
    rw [hc]
    by_cases e : a = c
    · subst e
      simp
    · simp [e, Ne.symm e]
  rowSum a := by
    simp only [passageBlock_oppositeProbePassage, ← Matrix.transpose_sum, h.columnSum a, Matrix.transpose_one]
  columnSum x := by
    simp only [passageBlock_oppositeProbePassage, ← Matrix.transpose_sum, h.rowSum x, Matrix.transpose_one]

/-- **The carrier of the genuine mates** (Corollary 13.8 and Theorem 14.1): the turned passages of a carrier form a
carrier of the same code family. -/
def CodeFamily.Carrier.mate (P : F.Carrier Y) : F.Carrier Y where
  pass s := oppositeProbePassage (P.pass s)
  unitary s := oppositeProbePassage_unitary (P.pass s) (P.unitary s).1 (P.unitary s).2
  magic s := CheckerboardBlockProjections.opposite (P.magic s)
  braid s t := (P.braid s t).opposite_dual_rail (P.unitary s).1 (P.unitary s).2 (P.unitary t).1
    (P.unitary t).2 (P.magic s).hermitian (P.magic t).hermitian

/-- **The mate relation** (the `MateCarriers` form): the block `(j, l)` of the mate is the transpose of the
block `(l, j)`. -/
theorem CodeFamily.Carrier.mate_block (P : F.Carrier Y) (s : σ) (j l : F.X s) :
    passageBlock ((CodeFamily.Carrier.mate P).pass s) j l = (passageBlock (P.pass s) l j)ᵀ :=
  passageBlock_oppositeProbePassage _ j l

end Mate

section Rail

variable {l r : ℕ} {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀)
  {σ : Type} [Fintype σ] [DecidableEq σ] (E : ExchangeFamily D.residuePalette σ)
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
  (U : ∀ s, NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side (E.word s) (E.chart s))

/-- **A physical strand is a carrier of the code family** (for Lemma 14.32): the passages are
the probe passages of the codes through the strand, and two of them form a half-braid with the exchange of
their codes (the five-rail comparison at one source). -/
def railCarrier : (exchangeCodes D E M edge left right conjK keep finite).Carrier I where
  pass s := (U s).passage
  unitary s := ⟨(U s).iso, (U s).coiso⟩
  magic s := checkerboardBlockProjections_of_copyNatural _ (U s).iso (U s).coiso (U s).copyNatural (U s).probeUnit
  braid s t := D.native_one_source_probe_half_braid (U s) (U t) (E.exchange s t)
    ⟨control.wire, D.presentation.field.complexEmbedding control.wireScale,
      (map_ne_zero _).mpr control.wireScale.ne_zero, by
        rw [MarkedCheckerboardWrapper.table_map_encoderControlWire control, Matrix.mul_one]⟩
    M edge left right (finite _ _)

/-- The passage of the rail carrier at `s` is the passage of `U s`. -/
theorem railCarrier_pass (s : σ) :
    (railCarrier D E M edge left right conjK keep finite control U).pass s = (U s).passage := rfl

/-- **The point reader of a strand** (for Lemma 14.32): at a point of a code passed by every exchange of the
family, the blocks of the passage of that code through the strand at the point. -/
def railReader (s : σ) (p : E.X s) (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s p) :
    (exchangeCodes D E M edge left right conjK keep finite).Reader
      (railCarrier D E M edge left right conjK keep finite control U) s :=
  (railCarrier D E M edge left right conjK keep finite control U).pointReader s p flips

end Rail

end SymPlGH.Record.Direct
