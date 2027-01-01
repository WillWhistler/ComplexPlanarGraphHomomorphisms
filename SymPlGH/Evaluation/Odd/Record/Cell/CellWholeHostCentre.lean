module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireSepReal
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeHostSep
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSelf
public import SymPlGH.Evaluation.Odd.Record.BendAdjoinBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The centre of the realized uncut host of the cell at the base pair (Lemma 15.17)

Lemmas 15.16 and 15.17.

For the uncut host code of the cell (`wholeHostCode`), the crossing of the realized host with itself at the base pair
is the realization of the cut self-crossing induced through the realization of the host (`vcrossOf_cellHostE`). When
that self-crossing is the self-passage of the host (`hSself`, for the passages of the host detector), the projection
onto the centre of the realized host is self-adjoint at the base pair (`wholeHost_centre_adjoint_base`) and its
column is `d_B⁻¹ e` (`wholeHost_centre_column_base`): the laws of the separability map of the code
(`wholeHost_sepMorW_adjoint`, `wholeHost_sepMorW_column`) realized
(`cellHost_centre_adjoint_base`, `cellHost_centre_column_base`).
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

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (hd : ∀ a, R.dual (R.dual a) = a) {W : R.WireLetters}
  (la : (R.adjoinWire W).Laws) (lb : ((R.bendDatum hd).adjoinWire (W.toBend hd)).Laws)

end RecordDatum

/-- The value of a scale `(c a)⁻² n⁻¹` under a ring homomorphism. -/
theorem ringHom_colScale {K : Type} [Field K] (f : K →+* ℂ) (c a : K) (n : ℕ) :
    f (((c * a) ^ 2)⁻¹ * (n : K)⁻¹) = ((f c * f a) ^ 2)⁻¹ * (((n : ℝ) : ℂ))⁻¹ := by
  simp only [map_mul, map_inv₀, map_pow, map_natCast, Complex.ofReal_natCast]

/-- The product `a (a a c b) c κ` for `a b = 1` and `κ = (c a)⁻² d⁻¹` is `d⁻¹`. -/
theorem colScale_value {A B Cb : ℂ} (d : ℂ) (hab : A * B = 1) (hne : Cb * A ≠ 0) :
    A * (A * (A * (Cb * B)) * Cb) * (((Cb * A) ^ 2)⁻¹ * d⁻¹) = d⁻¹ := by
  have key : A * (A * (A * (Cb * B)) * Cb) = (Cb * A) ^ 2 := by
    linear_combination (Cb ^ 2 * A ^ 2) * hab
  rw [key, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hne), one_mul]

/-- The value of the scale of a column under a ring homomorphism. -/
theorem ringHom_colScale_value {K : Type} [Field K] (f : K →+* ℂ) (a b c κ : K) (d : ℂ)
    (hab : f a * f b = 1) (hne : f c * f a ≠ 0) (hκ : f κ = ((f c * f a) ^ 2)⁻¹ * d⁻¹) :
    f (a * (a * (a * (c * b)) * c) * κ) = d⁻¹ := by
  simp only [map_mul]
  rw [hκ]
  exact colScale_value d hab hne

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

/-- The crossing of the realized uncut host with itself at the base pair is the realization of the cut induced
self-crossing. -/
theorem wholeHost_cross₀_eq :
    cellWireCross₀ Y N R' X E hK hO (WH) Pp UL =
      realNatAt Y N R' X E hK hO (((HRY).e ⊗ₘ (HRY).e) ≫ hostSelfCab Y Pp ≫ ((HRY).e ⊗ₘ (HRY).e))
        ((EActY).comp_mem (actual_tensorHom_cell Y (CellWordCode.he (WH)) (CellWordCode.he (WH)))
          ((EActY).comp_mem (hostSelfCab_actual Y (WH) Pp)
            (actual_tensorHom_cell Y (CellWordCode.he (WH)) (CellWordCode.he (WH))))) AH AH :=
  (RecordDatum.vcrossOf_withCoupons (RLaws) (X.bendWireDatum E false).coupons (X.bendWireDatum E false).couponIn
      (X.bendWireDatum E false).couponOut (X.bendWireDatum E false).coupon _ _ _).trans
  (vcrossOf_cellHostE Y N R' X E hK hO (WH) Pp (cellWirePass₀ Y N R' X E hK hO (WH) Pp UL)
    (cellWirePass₀_cellWireLetter Y N R' X E hK hO (WH) Pp UL))

set_option maxHeartbeats 300000

/-- **The projection onto the centre of the realized uncut host is self-adjoint at the base pair** (Lemma 15.17). -/
theorem wholeHost_centre_adjoint_base (hSself : hostSelfCab Y Pp = (HRY).self) (hNe : CellNatural Y N R' X E (HRY).e)
    (hNm : CellNatural Y N R' X E (Mul₀Y)) (hNu : CellNatural Y N R' X E (Unit₀Y))
    (hXb : (Rb).OBimod (lawsb) (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL)) :
    (RecordDatum.wordDagger (lawsb)).adjoint (sepMorW (RecordDatum.wordDagger (lawsb))
      (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO (WH)))
      (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO (WH)))
      (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL))) =
        sepMorW (RecordDatum.wordDagger (lawsb)) (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO (WH)))
          (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO (WH)))
          (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL)) := by
  have hS'a : (((HRY).e ⊗ₘ (HRY).e) ≫ hostSelfCab Y Pp ≫ ((HRY).e ⊗ₘ (HRY).e)).hom ∈ (EActY).actual :=
    (EActY).comp_mem (actual_tensorHom_cell Y (CellWordCode.he (WH)) (CellWordCode.he (WH)))
    ((EActY).comp_mem (hostSelfCab_actual Y (WH) Pp)
      (actual_tensorHom_cell Y (CellWordCode.he (WH)) (CellWordCode.he (WH))))
  have hG := cellHost_sepCut_actual (Y := Y) (K := WH) hS'a
  have h1 := (wholeHost_sepCut_eq Y (hostSelfCab Y Pp)).trans
    (congrArg (sepMorW (AWdY) (Mul₀Y) (Unit₀Y)) hSself)
  have hGa : (AWdY).adjoint ((λ_ (UH)).inv ≫ ((Unit₀Y ≫ (AWdY).adjoint (Mul₀Y)) ⊗ₘ (HRY).e) ≫
      (α_ (UH) (UH) (UH)).hom ≫ ((HRY).e ⊗ₘ ((((HRY).e ⊗ₘ (HRY).e) ≫ hostSelfCab Y Pp ≫ ((HRY).e ⊗ₘ (HRY).e)) ≫
        Mul₀Y)) ≫ Mul₀Y) = (λ_ (UH)).inv ≫ ((Unit₀Y ≫ (AWdY).adjoint (Mul₀Y)) ⊗ₘ (HRY).e) ≫
      (α_ (UH) (UH) (UH)).hom ≫ ((HRY).e ⊗ₘ ((((HRY).e ⊗ₘ (HRY).e) ≫ hostSelfCab Y Pp ≫ ((HRY).e ⊗ₘ (HRY).e)) ≫
        Mul₀Y)) ≫ Mul₀Y :=
    (congrArg (AWdY).adjoint h1).trans ((wholeHost_sepMorW_adjoint Y).trans h1.symm)
  have a := cellHost_centre_adjoint_base (Y := Y) (N := N) (R' := R') (X := X) (E := E) (hK := hK) (hO := hO)
    (K := WH) (Pp := Pp) (UL := UL) hS'a (wholeHost_cross₀_eq Y N R' X E hK hO Pp UL)
    hNe hNm hNu hXb hG hGa
  exact a

set_option maxHeartbeats 200000

/-- The scale of the column of the realized uncut host, in the field of the record: `(ā a)⁻² d_B⁻¹`. -/
abbrev wholeHostColScale : X.L.K := (((Rn).conj (saH) * saH) ^ 2)⁻¹ * ((hostDB Y : ℕ) : X.L.K)⁻¹

/-- The complex embedding of the host scale is `hostScaleA`. -/
theorem emb_saH : X.L.complexEmbedding (saH) = hostScaleA Y := cellHost_a_emb Y N R' X (WH)

/-- The complex embedding of the column scale of the whole host is `(|s|²)⁻² dB⁻¹` with `s` the
    host scale. -/
theorem emb_wholeHostColScale : X.L.complexEmbedding (wholeHostColScale Y N R' X E) =
    ((X.L.complexEmbedding ((Rn).conj (saH)) * X.L.complexEmbedding (saH)) ^ 2)⁻¹ *
      ((((hostDB Y : ℕ) : ℝ) : ℂ))⁻¹ :=
  ringHom_colScale X.L.complexEmbedding _ _ _

set_option maxHeartbeats 480000

/-- **The column of the centre of the realized uncut host is `d_B⁻¹ e` at the base pair** (Lemma 15.17). -/
theorem wholeHost_centre_column_base (hSself : hostSelfCab Y Pp = (HRY).self)
    (hNe : CellNatural Y N R' X E (HRY).e) (hNm : CellNatural Y N R' X E (Mul₀Y))
    (hNu : CellNatural Y N R' X E (Unit₀Y))
    (hXb : (Rb).OBimod (lawsb) (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL)) :
    (RecordDatum.wordDagger (lawsb)).adjoint (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO (WH))) ≫
      ((⟨cellHostWord Y N R' X E (UH)⟩ : RecordDatum.WordCat (lawsb)) ◁ sepMorW (RecordDatum.wordDagger (lawsb))
        (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO (WH)))
        (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO (WH)))
        (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO (WH) Pp UL))) ≫
      RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO (WH)) =
        ((((hostDB Y : ℕ) : ℝ) : ℂ))⁻¹ • RecordDatum.wordRd (lawsb) (cellHostE Y N R' X E hK hO (WH)) := by
  have hS'a : (((HRY).e ⊗ₘ (HRY).e) ≫ hostSelfCab Y Pp ≫ ((HRY).e ⊗ₘ (HRY).e)).hom ∈ (EActY).actual :=
    (EActY).comp_mem (actual_tensorHom_cell Y (CellWordCode.he (WH)) (CellWordCode.he (WH)))
    ((EActY).comp_mem (hostSelfCab_actual Y (WH) Pp)
      (actual_tensorHom_cell Y (CellWordCode.he (WH)) (CellWordCode.he (WH))))
  have hG := cellHost_sepCut_actual (Y := Y) (K := WH) hS'a
  have he := CellWordCode.he (WH)
  have hmu := CellWordCode.hmu (WH)
  have hC := (EActY).comp_mem ((EActY).adjoint_mem hmu) ((EActY).comp_mem (actual_tensorHom_cell Y he hG) hmu)
  have h1 := (wholeHost_sepCut_eq Y (hostSelfCab Y Pp)).trans
    (congrArg (sepMorW (AWdY) (Mul₀Y) (Unit₀Y)) hSself)
  have hcol := wholeHost_sepMorW_column Y
  have hA : X.L.complexEmbedding (saH) = hostScaleA Y := emb_saH Y N R' X
  have hCb : X.L.complexEmbedding ((Rn).conj (saH)) = (starRingEnd ℂ) (hostScaleA Y) :=
    ((RLaws).conj_embedding _).trans (congrArg _ hA)
  have hGc : (AWdY).adjoint (Mul₀Y) ≫ ((HRY).e ⊗ₘ ((λ_ (UH)).inv ≫ ((Unit₀Y ≫ (AWdY).adjoint (Mul₀Y)) ⊗ₘ (HRY).e) ≫
      (α_ (UH) (UH) (UH)).hom ≫ ((HRY).e ⊗ₘ ((((HRY).e ⊗ₘ (HRY).e) ≫ hostSelfCab Y Pp ≫ ((HRY).e ⊗ₘ (HRY).e)) ≫
        Mul₀Y)) ≫ Mul₀Y)) ≫ Mul₀Y = X.L.complexEmbedding (wholeHostColScale Y N R' X E) • (HRY).e := by
    have k1 := congrArg (fun G => (AWdY).adjoint (Mul₀Y) ≫ ((HRY).e ⊗ₘ G) ≫ Mul₀Y) h1
    have k2 : (AWdY).adjoint (Mul₀Y) ≫ ((HRY).e ⊗ₘ sepMorW (AWdY) (Mul₀Y) (Unit₀Y) (HRY).self) ≫ Mul₀Y =
        (AWdY).adjoint (Mul₀Y) ≫ ((UH) ◁ sepMorW (AWdY) (Mul₀Y) (Unit₀Y) (HRY).self) ≫ Mul₀Y :=
      (congrArg (fun T => (AWdY).adjoint (Mul₀Y) ≫ (T ⊗ₘ sepMorW (AWdY) (Mul₀Y) (Unit₀Y) (HRY).self) ≫ Mul₀Y)
        (wholeHostCode_e Y)).trans (congrArg (fun T => (AWdY).adjoint (Mul₀Y) ≫ T ≫ Mul₀Y)
          (MonoidalCategory.id_tensorHom _ _))
    have hval : X.L.complexEmbedding (wholeHostColScale Y N R' X E) =
        (((starRingEnd ℂ) (hostScaleA Y) * hostScaleA Y) ^ 2)⁻¹ * (((hostDB Y : ℕ) : ℂ))⁻¹ :=
      ((emb_wholeHostColScale Y N R' X E).trans (congrArg₂ (fun x y => ((x * y) ^ 2)⁻¹ *
        ((((hostDB Y : ℕ) : ℝ) : ℂ))⁻¹) hCb hA)).trans (by rw [Complex.ofReal_natCast])
    exact k1.trans (k2.trans (hcol.trans (congrArg₂ (· • ·) hval.symm (wholeHostCode_e Y).symm)))
  have hab : X.L.complexEmbedding (saH) * X.L.complexEmbedding (sbH) = 1 :=
    (map_mul _ _ _).symm.trans ((congrArg X.L.complexEmbedding (cellHost_ab Y N R' X (WH))).trans (map_one _))
  have hne : X.L.complexEmbedding ((Rn).conj (saH)) * X.L.complexEmbedding (saH) ≠ 0 := by
    refine mul_ne_zero (fun h => ?_) (fun h => hostScaleA_ne Y (hA.symm.trans h))
    exact (map_ne_zero (starRingEnd ℂ)).mpr (hostScaleA_ne Y) (hCb.symm.trans h)
  have hκ := ringHom_colScale_value X.L.complexEmbedding (saH) (sbH) ((Rn).conj (saH))
    (wholeHostColScale Y N R' X E) ((((hostDB Y : ℕ) : ℝ) : ℂ)) hab hne (emb_wholeHostColScale Y N R' X E)
  have a := cellHost_centre_column_base (Y := Y) (N := N) (R' := R') (X := X) (E := E) (hK := hK) (hO := hO)
    (K := WH) (Pp := Pp) (UL := UL) hS'a (wholeHost_cross₀_eq Y N R' X E hK hO Pp UL)
    hNe hNm hNu hXb hG hC (hostDB Y) (wholeHostColScale Y N R' X E) hGc hκ
  exact a

set_option maxHeartbeats 200000

end RNatCell

end SymPlGH.Evaluation.Odd.Record
