module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopy
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The unit of the host against a copy of the centre of the cell (Lemma 15.17)

Lemma 15.17 (the block fact `η Q η^* = d_B s_i`: the squared norm of the unit cut by the copy
is the block dimension times the support).

* `nilImage`, `realMat_nil`: the realization of a map between the openings of the empty word is the right
  multiplication by the image of its value at the unit under the column map of the chain;
* `centreSuppRaw`: `b̄ √d_B Σ_{h,h'} (m^* η)(h,h') γ_i(e_h) K(u^* col h')`;
* `centreCopy_norm`: the adjoint of the realized scaled unit of the host after the copy `c_i` is the right
  multiplication by `centreSuppRaw`;
* `centreSupp`, `centreCopy_c_norm`: the support `s_i = centreSuppRaw / b`; for a central support this is the law
  `c_norm` of `CopyCutData`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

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

include hK hO in
/-- The value at the unit of a map between the openings of the empty word, carried into the regular frame by the
column map of the chain, is over the field of the record. -/
theorem nilImage_overL
    {W : Matrix (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y [])) (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y [])) ℂ}
    (hW : MatOverL X.L W) (z y : Fine.wordTy (YB) (wireBase Y [])) :
    MatOverL X.L ((Cfc).K * fcol Y.O.res.unitCol W z y) :=
  hK.mul (MatOverL.mul (fun i j => hW (i, z) (j, y)) (oldUnitCol_overL Y N R' X hO))

/-- **The image of a map of the empty word**: its value at the unit carried into the regular frame by the column map
of the chain, as an element of the regular frame over the field of the record. -/
def nilImage
    (W : Matrix (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y [])) (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y [])) ℂ)
    (hW : MatOverL X.L W) : (Rn).Reg → X.L.K :=
  fun t => (nilImage_overL Y N R' X hK hO hW (wireEquiv Y N R' X E [] ()) (wireEquiv Y N R' X E [] ()) t ()).choose

/-- **The realization of a map of the empty word is the right multiplication by its image.** -/
theorem realMat_nil
    (W : Matrix (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y [])) (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y [])) ℂ)
    (hW : MatOverL X.L W) :
    realMat Y N R' X E hK hO (l := []) (l' := []) W hW = RecordDatum.rmulO (RLaws) (nilImage Y N R' X E hK hO W hW) :=
  RecordDatum.recordWordRealizeAtL_nil (RLaws) (Cfc) (realize_hm N R' X E) _ _ hK (oldUnitCol_overL Y N R' X hO) hW
    _ fun t => (nilImage_overL Y N R' X hK hO hW (wireEquiv Y N R' X E [] ()) (wireEquiv Y N R' X E [] ()) t
      ()).choose_spec

/-- The adjoint transport of the unit applied to a bundle column, a map of the empty word. -/
abbrev centreNormCol (a : (ZY).codeR.H) :
    Matrix (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y [])) (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y [])) ℂ :=
  ((CTY) u)ᴴ * centreCol Y K a

variable {Y N R' K zs hZ X} in
/-- **The support of the copy of the centre at a slot, before normalization**: `b̄ √d_B Σ_{h,h'} (m^* η)(h,h')
γ_i(e_h) K(u^* col h')`, the value of `u^* c_i` at the unit. -/
def centreSuppRaw (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) (hcol : ∀ a, MatOverL X.L (centreNormCol Y K a)) :
    (Rn).Reg → X.L.K :=
  ((Rn).conj (X.ι K.b_field.choose) * root) • ∑ h, ∑ h', (hF.vec h h').choose •
    (Rn).prod (fun t => (hF.image i h t).choose) (nilImage Y N R' X E hK hO (centreNormCol Y K h') (hcol h'))

include hO in
/-- The adjoint transport of the unit applied to a bundle column is over the field of the record. -/
theorem centreNormCol_overL (hF : CentreCopyField Y N R' K zs hZ X) (a : (ZY).codeR.H) :
    MatOverL X.L (centreNormCol Y K a) :=
  ((realNat_overL Y N R' X hO K.hu).conjTranspose X.conj X.hconj).mul (hF.col a)

set_option maxHeartbeats 1200000 in
/-- **The unit of the host against a copy of the centre** (`CopyCutData.c_norm` before the normalization): the adjoint
of the realized scaled unit after the copy is the right multiplication by `centreSuppRaw`. -/
theorem centreCopy_norm (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    RecordDatum.ocomp (RLaws)
        (RecordDatum.oadj (RLaws) (X.ι K.b_field.choose • realNat Y N R' X E hK hO u K.hu))
        (centreCopy E hK hO hF root i) =
      RecordDatum.rmulO (RLaws) (centreSuppRaw E hK hO hF root i (centreNormCol_overL Y N R' K zs hZ X hO hF)) := by
  have hadj := oadj_realMat Y N R' X E hK hO (l := (AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))
    (l' := (AlphY).rword U) (realNat_leftLin Y K.hu)
    (realNat_overL Y N R' X hO K.hu) ((realNat_overL Y N R' X hO K.hu).conjTranspose X.conj X.hconj)
  unfold centreCopy centreSuppRaw
  rw [oadj_smul, ocomp_smul_left, ocomp_smul_right]
  rw [RecordDatum.ocomp_sum_right (laws := RLaws) (u := []) (v := cellWord Y N R' X E U)
    (w := cellWord Y N R' X E (𝟙_ (Detectors.Alpha.AWords (LObjY))))]
  rw [RecordDatum.rmulO_smul, RecordDatum.rmulO_sum, smul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [RecordDatum.ocomp_sum_right, RecordDatum.rmulO_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [ocomp_smul_right, RecordDatum.rmulO_smul, RecordDatum.ocomp_assoc]
  congr 1
  unfold realNat
  rw [hadj, ocomp_realMat Y N R' X E hK hO (centreCol_leftLin Y K h')
      (leftLin_conjTranspose_of Y.O.res.specialDaggerFrobenius (realNat_leftLin Y K.hu)) (hF.col h')
      ((realNat_overL Y N R' X hO K.hu).conjTranspose X.conj X.hconj) (centreNormCol_overL Y N R' K zs hZ X hO hF h')]
  exact (congrArg (fun T => RecordDatum.ocomp (RLaws) T (RecordDatum.rmulO (RLaws) (fun t => (hF.image i h t).choose)))
    (realMat_nil Y N R' X E hK hO _ (centreNormCol_overL Y N R' K zs hZ X hO hF h'))).trans
    (RecordDatum.ocomp_rmulO _ _)

variable {Y N R' K zs hZ X} in
/-- **The support of the copy of the centre at a slot** (Lemma 15.17, `η Q η^* = d_B s_i`): `centreSuppRaw / b`. -/
def centreSupp (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K) (i : Fin (Fintype.card (Cd.X (Sum.inr zs))))
    (b : ℕ) : (Rn).Reg → X.L.K :=
  ((b : X.L.K))⁻¹ • centreSuppRaw E hK hO hF root i (centreNormCol_overL Y N R' K zs hZ X hO hF)

/-- **The squared norm of the unit cut by the copy is the block dimension times the support**
(`CopyCutData.c_norm`), for a central support. -/
theorem centreCopy_c_norm (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) {b : ℕ} (hb : (b : X.L.K) ≠ 0)
    (hs : (Rn).IsCentral (centreSupp E hK hO hF root i b)) :
    RecordDatum.ocomp (RLaws)
        (RecordDatum.oadj (RLaws) (X.ι K.b_field.choose • realNat Y N R' X E hK hO u K.hu))
        (centreCopy E hK hO hF root i) =
      (b : X.L.K) • RecordDatum.ocut (Rn) (centreSupp E hK hO hF root i b) (RecordDatum.oid (RLaws) []) := by
  rw [centreCopy_norm, ← RecordDatum.rmulO_eq_ocut hs, ← RecordDatum.rmulO_smul, centreSupp, smul_smul,
    mul_inv_cancel₀ hb, one_smul]

end SymPlGH.Evaluation.Odd.Record.RNatCell
