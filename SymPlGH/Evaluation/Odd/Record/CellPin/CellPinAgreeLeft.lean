module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellColumnHeadBlock
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHeadPinScalar
public import SymPlGH.Evaluation.Odd.Codes.OpenedLeftAction
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadPinBlocks
public import SymPlGH.Evaluation.Odd.Record.Wire.WirePieceSrc
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# Slice and column of the centre agree on a head pin block when no other pin feeds it (Lemma 15.17)

Lemma 15.17 (reading the diagonal at the common reference; use this transported index at
the far end of a passage), Lemma 15.17 (different centre points; the row equation (R): multiplication by
the joint head `D_t` retains the sectors moving `t`).

On the joint head block `P_t` of a fused letter read on the letter, the slice `root⁻¹ B_(h')` of the head action of the
centre is `root⁻¹ Σ_x emb_R(x, h') A_x` (all coordinates `x` of the opened host word, `A = centreTurnAct`), and the
column `ξ Q_(h', t)` is `root⁻¹ Σ_v emb_R((t, v), h') A_(t, v)` (`cellQv_eq_turnCol`, by `ξ · √d_B · c_S² = a`). So the
two agree on `P_t`, read through the factor `A` of the letter (`1`, resp. `Ū`), as soon as the turned actions at the
coordinates of the other pins vanish on the pin block `Q_t` (`headPin_agree_left`). No scalar per pin is used. The
algebra is `sum_mul_pinBlock_of_off` and `conj_sliceColumn_agree`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

/-- **The scale identity of the column**: `ξ (c ((ξ r c²) / c)⁻¹) = r⁻¹`. -/
theorem turned_scale_identity (ξ r c : ℂ) (hξ : ξ ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0) :
    ξ * (c * (ξ * r * c ^ 2 / c)⁻¹) = r⁻¹ := by
  field_simp

/-- A product of three matrices read on the first coordinate is the product of the read matrices. -/
theorem submatrix_fst_mul3 {n : Type} [Fintype n] [DecidableEq n] (A B C : Matrix n n ℂ) :
    (A * B * C).submatrix (Prod.fst : n × Unit → n) (Prod.fst : n × Unit → n) =
      A.submatrix (Prod.fst : n × Unit → n) (Prod.fst : n × Unit → n) *
        B.submatrix (Prod.fst : n × Unit → n) (Prod.fst : n × Unit → n) *
        C.submatrix (Prod.fst : n × Unit → n) (Prod.fst : n × Unit → n) := by
  have hbij : Function.Bijective (Prod.fst : n × Unit → n) := (Equiv.prodPUnit n).bijective
  rw [← Matrix.submatrix_mul _ _ _ Prod.fst _ hbij, ← Matrix.submatrix_mul _ _ _ Prod.fst _ hbij]

/-- The sum of conjugates is the conjugate of the sum. -/
theorem sum_smul_conj {W n : Type} [Fintype W] [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) (f : W → ℂ)
    (Act : W → Matrix n n ℂ) : ∑ w, f w • (Uᴴ * Act w * U) = Uᴴ * (∑ w, f w • Act w) * U := by
  rw [Matrix.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Even.Record
open scoped Kronecker

namespace RNatCell

open scoped Notation.cSY Notation.HostY Notation.LObjY Notation.AlphY Notation.EActY Notation.YB Notation.CBaseY
  Notation.HB Notation.wT Notation.Eb Notation.Rb_2 Notation.cw Notation.dW_3 Notation.PbS Notation.QvK Notation.eWv

section Residue

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

variable (hcup : cupWire Y ∈ (EActY).actual) (hv : [dW] = cellWord Y N R' X (Eb) (wT))
  (hu : List.append (((AlphY).rword (HostY).obj).map (cw)) [dW] = cellWord Y N R' X (Eb) ((HB) ⊗ (wT)))
  {e : (HostY).obj ⟶ (HostY).obj} {mu : (HostY).obj ⊗ (HostY).obj ⟶ (HostY).obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (HostY).obj} (K : CellWordCode Y (HostY).obj e mu u)

variable {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)

open scoped Notation.BRL

include hcup in
/-- **The column of the centre at a pin read through the scale** (Lemma 15.17): with `κ = a / c_S`
(`a = za`), `ξ Q_(h', t) = root⁻¹ Σ_v emb_R((t, v), h') A_(t, v)` on the letter, `A = centreTurnAct κ`
(`cellQv_eq_turnCol`, `ξ · √d_B · c_S² = a`). -/
theorem cellQv_turnCol_root (hn : turnedClassCount pair ≠ 0) (t : oneSlotPt S) (h' : K.codeR.H) :
    X.L.complexEmbedding (cellTurnedScale Y X) • (QvK) h' t =
      (X.L.complexEmbedding (cellBlockRoot Y X))⁻¹ •
        (∑ v, K.embR (t, v) h' • centreTurnAct Y (za Y / (cSY)) e (t, v)).submatrix (eWv) (eWv) := by
  have hz : za Y ≠ 0 := by
    obtain ⟨t, ht, he⟩ := za_field Y
    rw [← he]
    exact (map_ne_zero _).mpr ht
  have hc2 := cS_sq Y.positive.ne' hn
  have hc : (cSY) ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hc2
    exact div_ne_zero (by exact_mod_cast Y.positive.ne') (by exact_mod_cast hn) hc2.symm
  have hroot := cellTurned_root_scale Y X hn
  have hr : X.L.complexEmbedding (cellBlockRoot Y X) ≠ 0 := by
    rw [cellBlockRoot_spec]
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hostDB_pos Y))).ne'
  have hξ : X.L.complexEmbedding (cellTurnedScale Y X) ≠ 0 := by
    intro h0
    apply hz
    refine hroot.symm.trans ?_
    rw [h0, zero_mul, zero_mul]
  have hscale : X.L.complexEmbedding (cellTurnedScale Y X) * ((cSY) * (za Y / (cSY))⁻¹) =
      (X.L.complexEmbedding (cellBlockRoot Y X))⁻¹ := by
    rw [← hroot]
    exact turned_scale_identity _ _ _ hξ hr hc
  have hQ := cellQv_eq_turnCol Y N R' X E hcup hv hu K (za Y / (cSY)) (div_ne_zero hz hc) h' t
  exact (congrArg (fun M => X.L.complexEmbedding (cellTurnedScale Y X) • M) hQ).trans
    ((smul_smul _ _ _).trans (congrArg (fun z : ℂ => z •
      (∑ v, K.embR (t, v) h' • centreTurnAct Y (za Y / (cSY)) e (t, v)).submatrix (eWv) (eWv)) hscale))

end Residue

end RNatCell

end SymPlGH.Evaluation.Odd.Record
