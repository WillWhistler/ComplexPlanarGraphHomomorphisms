module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeHostOsep
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyZsumAdj
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockRoot
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The copies of the centre resolve the separability projection of the realized uncut host (Lemma 15.17)

See Lemma 15.17.

* `RNatCell.wholeHost_osepW_eq_sum`: `osepW(m_H, u_H, X₀) = d_B⁻¹ Σ_i c_i c_i^*` at the base pair, for the copies of the
  centre with `root = √d_B`: the separability projection is the realized projection onto the centre
  (`wholeHost_osepW`), which the copies resolve with the factor `root · conj root = d_B`
  (`sum_centreCopy_ocomp_oadj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- `d⁻¹ (r F) = F` for `r = d ≠ 0`. -/
theorem inv_smul_smul_of_eq {K M : Type} [Field K] [MulAction K M] {r d : K} (hd : r = d) (hne : d ≠ 0)
    (F : M) : d⁻¹ • (r • F) = F := by
  rw [hd, smul_smul, inv_mul_cancel₀ hne, one_smul]

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Symmetric (sepMorW)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.Rb_3
  Notation.lawsb_3 Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY
  Notation.HostY Notation.Mul₀Y_3 Notation.Unit₀Y_3 Notation.HRY Notation.AWdY Notation.Aq Notation.AA Notation.AWd
  Notation.WH_UH_etc Notation.saH Notation.sbH

variable {Pi : Detectors.Alpha.aread (AlphY).obj (UH) ⟶ Detectors.Alpha.aread (AlphY).obj (UH)}
  (Pp : LetterPasses (AlphY) (UH) (HRY).e.hom Pi (Mul₀Y).hom (Unit₀Y).hom) (UL : Matrix (Fin q) (Fin q) X.L.K)

open scoped Notation.CentresOneY

/-- **The copies of the centre resolve the realized projection of the centre at the bent datum.** -/
theorem sum_centreCopy_ocomp_oadj_bend {zs : N.τ} {hZ : N.G.code zs = (zWordCode Y).codeR}
    (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (root : X.L.K) :
    ∑ i, RecordDatum.ocomp (lawsb) (centreCopy E hK hO hF root i)
      (RecordDatum.oadj (lawsb) (centreCopy E hK hO hF root i)) =
        (root * (Rn).conj root) • cellHostE Y N R' X E hK hO (zWordCode Y) :=
  sum_centreCopy_ocomp_oadj E hK hO hF root

/-- A root of the block dimension times its conjugate is the block dimension. -/
theorem root_mul_conj_hostDB (root : X.L.K)
    (hroot : X.L.complexEmbedding root = ((Real.sqrt (hostDB Y : ℝ) : ℝ) : ℂ)) :
    root * (Rn).conj root = (hostDB Y : X.L.K) := by
  apply X.L.complexEmbedding.injective
  refine ((map_mul _ _ _).trans ((congrArg₂ (· * ·) hroot (((RLaws).conj_embedding _).trans
    (congrArg _ hroot))).trans ?_)).trans (map_natCast _ _).symm
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- **The copies of the centre resolve the separability projection of the realized uncut host**
(Lemma 15.17): `osepW(m_H, u_H, X₀) = d_B⁻¹ Σ_i c_i c_i^*` at the base pair, for `root = √d_B`. -/
theorem wholeHost_osepW_eq_sum {zs : N.τ} {hZ : N.G.code zs = (zWordCode Y).codeR}
    (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (root : X.L.K)
    (hroot : X.L.complexEmbedding root = ((Real.sqrt (hostDB Y : ℝ) : ℝ) : ℂ))
    (hSself : hostSelfCab Y Pp = (HRY).self)
    (hNe : CellNatural Y N R' X E (HRY).e) (hNm : CellNatural Y N R' X E (Mul₀Y))
    (hNu : CellNatural Y N R' X E (Unit₀Y))
    (hXb : (Rb).OBimod (lawsb) (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL)) :
    RecordDatum.osepW (lawsb) (cellHostMul Y N R' X E hK hO (WH)) (cellHostUnit Y N R' X E hK hO (WH))
      (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL) =
        ((hostDB Y : X.L.K))⁻¹ • ∑ i, RecordDatum.ocomp (lawsb) (centreCopy E hK hO hF root i)
          (RecordDatum.oadj (lawsb) (centreCopy E hK hO hF root i)) := by
  have hv := wholeHost_osepW Y N R' X E hK hO Pp UL hSself hNe hNm hNu hXb
  have hs' := sum_centreCopy_ocomp_oadj_bend Y N R' X E hK hO hF root
  have hd := root_mul_conj_hostDB Y N R' X E root hroot
  have hne : (hostDB Y : X.L.K) ≠ 0 := fun h0 => (Nat.cast_ne_zero (R := ℂ)).mpr (CentresOneY).dB_pos.ne'
    ((map_natCast X.L.complexEmbedding _).symm.trans ((congrArg _ h0).trans (map_zero _)))
  exact hv.trans ((inv_smul_smul_of_eq hd hne _).symm.trans (congrArg (((hostDB Y : X.L.K))⁻¹ • ·) hs'.symm))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
