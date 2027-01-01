module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreNorm
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostMaps
public import SymPlGH.Evaluation.Odd.Record.Cap.CapDeletion
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The unit of a host on the same word against a copy of the centre (Lemma 15.17, `CopyCutData.c_norm`)

Lemma 15.17 (the block fact `η Q η^* = d_B s_i`), Lemma 15.17 (the code of the centre has the
unscaled product and unit of the host, the unit divided by `d_B^(1/2)`).

The copy of the centre `c_i` is read against the realized unit of the code of the centre in `centreCopy_c_norm`. A
host code on the same word with the same unscaled unit differs only in the scale of its unit, so its realized unit
against the copy is the block dimension times the rescaled support (`centreCopy_c_norm_host`):
`(b_H u)^* c_i = b • ((b̄_H / b̄_Z) s_i)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

namespace RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)

open scoped Notation.ZY Notation.YB Notation.AlphY Notation.EActY Notation.CTY

variable {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc

/-- **The scale of the unit of a code is the value of a nonzero element of the field of the record.** -/
theorem cellHost_b_ne {U' : Detectors.Alpha.AWords (LObjY)} {e' : U' ⟶ U'} {mu' : U' ⊗ U' ⟶ U'}
    {u' : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U'} (K' : CellWordCode Y U' e' mu' u') :
    X.ι K'.b_field.choose ≠ 0 := by
  intro h
  have h1 : X.L.complexEmbedding (X.ι K'.b_field.choose) = K'.b := (X.hι _).trans K'.b_field.choose_spec.2
  rw [h, map_zero] at h1
  exact right_ne_zero_of_mul_eq_one K'.hab h1.symm

/-- **The realized unit of a host code on the word of the centre against a copy of the centre**
(`CopyCutData.c_norm`, Lemma 15.17): for a code `K'` on the same word with the same unscaled unit, the realized unit of
`K'` after the copy `c_i` is `b` times the support rescaled by the conjugate ratio of the scales of the units. -/
theorem centreCopy_c_norm_host {e' : U ⟶ U} {mu' : U ⊗ U ⟶ U} (K' : CellWordCode Y U e' mu' u)
    (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K) (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) {b : ℕ}
    (hb : (b : X.L.K) ≠ 0) (hs : (Rn).IsCentral (centreSupp E hK hO hF root i b)) :
    RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (cellHostUnit Y N R' X E hK hO K'))
        (centreCopy E hK hO hF root i) =
      (b : X.L.K) • RecordDatum.ocut (Rn) ((Rn).conj (X.ι K'.b_field.choose * (X.ι K.b_field.choose)⁻¹) •
        centreSupp E hK hO hF root i b) (RecordDatum.oid (RLaws) []) := by
  have hz := cellHost_b_ne Y N R' X K
  have e2 : cellHostUnit Y N R' X E hK hO K' = (X.ι K'.b_field.choose * (X.ι K.b_field.choose)⁻¹) •
      (X.ι K.b_field.choose • realNat Y N R' X E hK hO u (CellWordCode.hu K)) := by
    have hc : X.ι K'.b_field.choose * (X.ι K.b_field.choose)⁻¹ * X.ι K.b_field.choose = X.ι K'.b_field.choose :=
      inv_mul_cancel_right₀ hz _
    rw [smul_smul, hc]
    exact rfl
  have h := centreCopy_c_norm Y N R' K zs hZ X E hK hO hF root i hb hs
  refine (congrArg (fun T => RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) T)
    (centreCopy E hK hO hF root i)) e2).trans ?_
  refine ((congrArg (fun T => RecordDatum.ocomp (RLaws) T (centreCopy E hK hO hF root i))
    (oadj_smul (RLaws) _ _)).trans (ocomp_smul_left _ _ _)).trans ?_
  refine (congrArg (fun T => (Rn).conj (X.ι K'.b_field.choose * (X.ι K.b_field.choose)⁻¹) • T) h).trans ?_
  rw [RecordDatum.WholeLifts.ocut_smul_cut, smul_comm]
  rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
