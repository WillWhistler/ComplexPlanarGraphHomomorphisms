module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostMaps
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Frobenius laws of the realized host of the cell (Lemma 15.17)

Lemma 15.17 (a code is realized in the opened word of the letters of its realization, special
dagger Frobenius by flattening), Lemma 15.17.

The realization over the whole old reference is linear over the field of the record (`recordWordRealizeAtL_smul`),
depends only on the transported matrix and the coordinates (`recordWordRealizeAtL_congr`), and the transport of a
multiple is the multiple of the transport (`cellTransport_smul`). In given coordinates the realization preserves
adjoints (`oadj_realNatAt`). So the realized host of a code on a word is special (`cellHost_special`): the scales
`a` of the product and the scalar `s` of the special law satisfy `s ā a = 1`.
-/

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

without_info_trees
/-- **The realization of maps of words over a realized alphabet is linear.** -/
theorem realize_smul_alpha {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
    {D : ChainData d act} {L : Type} (A : Detectors.Alpha.Realized D L)
    {U V : FreeMonoidalCategory L} (c : ℂ) (g : Detectors.Alpha.aread A.obj U ⟶ Detectors.Alpha.aread A.obj V) :
    A.realize (c • g) = c • A.realize g := by
  unfold Detectors.Alpha.Realized.realize
  rw [Linear.smul_comp, Linear.comp_smul]

without_info_trees
/-- **The reading of a map of word readings between the openings of the word carriers is linear.** -/
theorem wordTransport_smul {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
    {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
    {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg} {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)]
    [∀ a, DecidableEq (Yl a)] {P : ∀ a, F.Carrier (Yl a)}
    {pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (Fine.wordCar P w) sort R.ι)
      (V * Vᴴ)} {u v : Word L} (c : ℂ) (f : Words.real (Fine.letterRead R hV hp P pass) u ⟶
      Words.real (Fine.letterRead R hV hp P pass) v) :
    Fine.wordTransport R hV hp P pass (c • f) = c • Fine.wordTransport R hV hp P pass f := by
  unfold Fine.wordTransport
  rw [Linear.smul_comp, Linear.comp_smul]

section RealizedUnitors

without_info_trees
variable {Cc : Type*} [Category Cc] [MonoidalCategory Cc] [Preadditive Cc] [Linear ℂ Cc] [MonoidalPreadditive Cc]
  [MonoidalLinear ℂ Cc] {d : MonoidalDagger Cc} {act : ActualClass d} {D : ChainData d act} {L : Type}
  (A : Detectors.Alpha.Realized D L)

without_info_trees
/-- The range projection of `𝟙 ⊗ U` is the range projection of `U`. -/
theorem rproj_unit_tensor (U : FreeMonoidalCategory L) :
    A.rproj (FreeMonoidalCategory.unit.tensor U) = A.rproj U := by
  show d.adjoint ((𝟙 (𝟙_ Cc) ⊗ₘ A.rincl U) ≫ (λ_ _).hom) ≫ ((𝟙 (𝟙_ Cc) ⊗ₘ A.rincl U) ≫ (λ_ _).hom) =
    d.adjoint (A.rincl U) ≫ A.rincl U
  rw [id_tensorHom, leftUnitor_naturality, d.adjoint_comp, d.adjoint_leftUnitor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

without_info_trees
/-- **A map out of `𝟙 ⊗ U` after the inverse left unitor realizes as the map.** -/
theorem realize_leftUnitor_inv_comp {U W : FreeMonoidalCategory L}
    (g : Detectors.Alpha.aread A.obj (FreeMonoidalCategory.unit.tensor U) ⟶ Detectors.Alpha.aread A.obj W) :
    A.realize ((λ_ (Detectors.Alpha.aread A.obj U)).inv ≫ g) = A.realize g := by
  refine (Detectors.Alpha.Realized.realize_comp A (U := U) (V := FreeMonoidalCategory.unit.tensor U)
    (λ_ (Detectors.Alpha.aread A.obj U)).inv g).trans ?_
  refine (congrArg (fun x => x ≫ A.realize (U := FreeMonoidalCategory.unit.tensor U) g)
    (Detectors.Alpha.Realized.realize_leftUnitor_inv A U)).trans ?_
  show A.rproj U ≫ A.realize (U := FreeMonoidalCategory.unit.tensor U) g = A.realize g
  rw [← rproj_unit_tensor A U]
  show (d.adjoint (A.rincl (FreeMonoidalCategory.unit.tensor U)) ≫ A.rincl (FreeMonoidalCategory.unit.tensor U)) ≫
      (d.adjoint (A.rincl (FreeMonoidalCategory.unit.tensor U)) ≫ g ≫ A.rincl W) =
    d.adjoint (A.rincl (FreeMonoidalCategory.unit.tensor U)) ≫ g ≫ A.rincl W
  simp only [Category.assoc]
  rw [reassoc_of% (A.rincl_iso (FreeMonoidalCategory.unit.tensor U))]

end RealizedUnitors

namespace RecordDatum

without_info_trees
variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {m' : Matrix (Fin Rr.rdim) (Fin Rr.rdim × Fin Rr.rdim) ℂ}
  {η' : Matrix (Fin Rr.rdim) Unit ℂ} (C : RefChain R m' η')
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] {u v : List (Fin Rr.letters)}
  (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = m' i (a, b)) (hK : MatOverL L C.K)
  (hu : MatOverL L R.unitCol)

without_info_trees
/-- **The realization over `L` depends only on the coordinates and the transported matrix.** -/
theorem recordWordRealizeAtL_congr {eu eu' : WordIdx Rr.letterDim u ≃ Y} {ev ev' : WordIdx Rr.letterDim v ≃ Z}
    {f f' : Matrix (Fin k × Z) (Fin k × Y) ℂ} (he : eu = eu') (he' : ev = ev') (h : f = f') (hf : MatOverL L f)
    (hf' : MatOverL L f') :
    recordWordRealizeAtL laws C hm eu ev hK hu hf = recordWordRealizeAtL laws C hm eu' ev' hK hu hf' := by
  subst he he' h
  rfl

without_info_trees
/-- **The realization over `L` is linear over the field of the record**: the realization of a multiple of a map by
the value of an element of `L` is the multiple of the realization. -/
theorem recordWordRealizeAtL_smul (eu : WordIdx Rr.letterDim u ≃ Y) (ev : WordIdx Rr.letterDim v ≃ Z) (c : L.K)
    {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : MatOverL L f) (hcf : MatOverL L (L.complexEmbedding c • f)) :
    recordWordRealizeAtL laws C hm eu ev hK hu hcf = c • recordWordRealizeAtL laws C hm eu ev hK hu hf := by
  have hX : (c • atUnit (Rr.regAlgebra laws) (recordWordRealizeAtL laws C hm eu ev hK hu hf)).map
      L.complexEmbedding = recordWordRealizeMatAt C eu ev (L.complexEmbedding c • f) := by
    have e0 := atUnit_recordWordRealizeAtL laws C hm eu ev hK hu hf
    have e1 : recordWordRealizeMatAt C eu ev (L.complexEmbedding c • f) =
        L.complexEmbedding c • recordWordRealizeMatAt C eu ev f := by
      unfold recordWordRealizeMatAt RefChain.realizeMat
      rw [indMat_smul_left, Matrix.mul_smul, Matrix.smul_mul]
    rw [e1, ← e0]
    ext p q
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [recordWordRealizeAtL_eq laws C hm eu ev hK hu hcf _ hX]
  have h1 := (leftExtendL (R := Rr) laws).map_smul c (atUnit (Rr.regAlgebra laws)
    (recordWordRealizeAtL laws C hm eu ev hK hu hf))
  refine h1.trans ?_
  congr 1
  exact (Rr.eq_leftExtend_atUnit laws (Rr.leftLinear_leftExtend laws _)).symm

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record

without_info_trees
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

without_info_trees
open scoped SymPlGH.Evaluation.Odd.Record.Notation.Rn

without_info_trees
open scoped SymPlGH.Evaluation.Odd.Record.Notation.RLaws

without_info_trees
open scoped Notation.YB_2

without_info_trees
open scoped Notation.RngY_2

without_info_trees
open scoped Notation.ExtCY

without_info_trees
open scoped Notation.WAY_3

without_info_trees
open scoped Notation.LObjY_2

without_info_trees
open scoped Notation.AlphY_2

without_info_trees
open scoped Notation.EActY_2

without_info_trees
open scoped SymPlGH.Evaluation.Odd.Record.Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY_2

without_info_trees
open scoped Notation.EWY_2

without_info_trees
/-- **The transport of a multiple of a map of the words with projection letters is the multiple of the transport.** -/
theorem cellTransportE_smul {u v : EWY} (c : ℂ) (φ : u ⟶ v) : cellTransportE Y (c • φ) = c • cellTransportE Y φ := by
  unfold cellTransportE
  rw [extHom_smul]
  generalize ReadWords.extHom (fun a => ((RngY) a).j) φ = G
  exact (congrArg OpenedCarrierData.wmat (wordTransport_smul c G.hom)).trans (BimCat.mat_smul _ _)

without_info_trees
/-- **The transport of a multiple of a map over the alphabet of the cell is the multiple of the transport.** -/
theorem cellTransport_smul {U W : Detectors.Alpha.AWords (LObjY)} (c : ℂ) (g : U ⟶ W) :
    (CTY) (c • g) = c • (CTY) g := by
  show cellTransportE Y ((AlphY).realize (c • g).hom) = c • cellTransportE Y ((AlphY).realize g.hom)
  exact (congrArg (cellTransportE Y) (realize_smul_alpha (AlphY) c g.hom)).trans (cellTransportE_smul Y c _)

without_info_trees
/-- **The realization in given coordinates preserves adjoints.** -/
theorem oadj_realNatAt {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (hga : ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint g).hom ∈ (EActY).actual)
    {x y : List (Fin (Rn).letters)} (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) U))
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W)) :
    RecordDatum.oadj (RLaws) (realNatAt Y N R' X E hK hO g hg ex ey) =
      realNatAt Y N R' X E hK hO ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint g) hga ey ex := by
  have e := cellTransport_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw g
  have hfa : MatOverL X.L ((CTY) g)ᴴ := by
    rw [← e]
    exact realNat_overL Y N R' X hO hga
  unfold realNatAt
  exact (RecordDatum.oadj_recordWordRealizeAtL (RLaws) _ _ _ _ _ _ (realNat_leftLin Y hg)
    (realNat_overL Y N R' X hO hg) hfa).trans
    (RecordDatum.recordWordRealizeAtL_congr (RLaws) _ _ _ _ rfl rfl e.symm _ _)

without_info_trees
/-- **The realization of a map whose transport is a multiple of the transport of another** by the value of an element
of the field of the record is the multiple of the realization. -/
theorem realNatAt_smul_of {U W : Detectors.Alpha.AWords (LObjY)} {g g' : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (hg' : g'.hom ∈ (EActY).actual) (c : X.L.K) (h : (CTY) g' = X.L.complexEmbedding c • (CTY) g)
    {x y : List (Fin (Rn).letters)} (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) U))
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W)) :
    realNatAt Y N R' X E hK hO g' hg' ex ey = c • realNatAt Y N R' X E hK hO g hg ex ey := by
  unfold realNatAt
  have hcf : MatOverL X.L (X.L.complexEmbedding c • (CTY) g) := by
    rw [← h]
    exact realNat_overL Y N R' X hO hg'
  exact (RecordDatum.recordWordRealizeAtL_congr (RLaws) _ _ _ _ rfl rfl h _ hcf).trans
    (RecordDatum.recordWordRealizeAtL_smul (RLaws) _ _ _ _ _ _ c _ hcf)

without_info_trees
variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

without_info_trees
/-- The scale of the product of a code is the value of an element of the field of the record. -/
theorem cellHost_a_emb : X.L.complexEmbedding (X.ι K.a_field.choose) = K.a :=
  (X.hι _).trans K.a_field.choose_spec.2

without_info_trees
/-- The scale of the product of a code is nonzero. -/
theorem cellHost_a_ne : X.ι K.a_field.choose ≠ 0 := by
  intro h
  have h1 := cellHost_a_emb Y N R' X K
  rw [h, map_zero] at h1
  exact left_ne_zero_of_mul_eq_one K.hab h1.symm

without_info_trees
/-- **The realized host of a code is special**: `m m† = e`, since `s ā a = 1`. -/
theorem cellHost_special :
    RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO K)
        (RecordDatum.oadj (RLaws) (cellHostMul Y N R' X E hK hO K)) = cellHostE Y N R' X E hK hO K := by
  have hma : ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint mu).hom ∈ (EActY).actual :=
    (EActY).adjoint_mem (CellWordCode.hmu K)
  have hse : (K.s • e).hom ∈ (EActY).actual :=
    (congrArg (fun f => f.hom ∈ (EActY).actual) (CellWordCode.special K)).mp
      ((EActY).comp_mem hma (CellWordCode.hmu K))
  have hα0 : X.ι K.a_field.choose ≠ 0 := cellHost_a_ne Y N R' X K
  have hc : (CTY) (K.s • e) =
      X.L.complexEmbedding ((Rn).conj (X.ι K.a_field.choose) * X.ι K.a_field.choose)⁻¹ • (CTY) e := by
    rw [cellTransport_smul]
    congr 1
    rw [map_inv₀, map_mul, (RLaws).conj_embedding, cellHost_a_emb Y N R' X K]
    exact eq_inv_of_mul_eq_one_left K.hs
  unfold cellHostMul
  rw [oadj_smul (RLaws), oadj_realNatAt Y N R' X E hK hO (CellWordCode.hmu K) hma,
    ocomp_smul_left (laws := RLaws), ocomp_smul_right (laws := RLaws),
    ocomp_realNatAt Y N R' X E hK hO hma (CellWordCode.hmu K),
    realNatAt_congr Y N R' X E hK hO (CellWordCode.special K) _ hse,
    realNatAt_smul_of Y N R' X E hK hO (CellWordCode.he K) hse _ hc, smul_smul, smul_smul]
  have h1 : X.ι K.a_field.choose * (Rn).conj (X.ι K.a_field.choose) *
      ((Rn).conj (X.ι K.a_field.choose) * X.ι K.a_field.choose)⁻¹ = 1 := by
    rw [mul_comm (X.ι K.a_field.choose) ((Rn).conj (X.ι K.a_field.choose)),
      mul_inv_cancel₀ (mul_ne_zero ((map_ne_zero _).mpr hα0) hα0)]
  rw [h1, one_smul]
  rfl

without_info_trees
/-- **A map out of `𝟙 ⊗ U` realizes, in the coordinates of the juxtaposed record words, as its composite with the
inverse left unitor in the coordinates of the record word of `U`.** -/
theorem realNatAt_leftUnitor {U W : Detectors.Alpha.AWords (LObjY)} {g : 𝟙_ _ ⊗ U ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (hg' : ((λ_ U).inv ≫ g).hom ∈ (EActY).actual) {y : List (Fin (Rn).letters)}
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W)) :
    realNatAt Y N R' X E hK hO g hg
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (𝟙_ _)) (cellWordEquiv Y N R' X E U)).trans
          ((WAY) ((AlphY).rword (𝟙_ _)) ((AlphY).rword U)).symm) ey =
      realNatAt Y N R' X E hK hO ((λ_ U).inv ≫ g) hg' (cellWordEquiv Y N R' X E U) ey := by
  have hr : (AlphY).realize ((λ_ U).inv ≫ g).hom = (AlphY).realize g.hom :=
    realize_leftUnitor_inv_comp (AlphY) g.hom
  unfold realNatAt
  exact RecordDatum.recordWordRealizeAtL_congr (RLaws) _ _ _ _ (Equiv.ext fun _ => rfl) rfl
    (congrArg (cellTransportE Y) hr).symm _ _

without_info_trees
/-- The product of the scales of the product and the unit of a code is `1` in the field of the record. -/
theorem cellHost_ab : X.ι K.a_field.choose * X.ι K.b_field.choose = 1 :=
  X.L.complexEmbedding.injective (by
    rw [map_mul, map_one, cellHost_a_emb Y N R' X K, X.hι, K.b_field.choose_spec.2]
    exact K.hab)

without_info_trees
/-- **The unit of the realized host is a left unit**, on the range of the projection: `m (u ⊗ e) = e`. -/
theorem cellHost_unit_mul :
    RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO K)
        (RecordDatum.otensor (RLaws) (cellHostUnit Y N R' X E hK hO K) (cellHostE Y N R' X E hK hO K)) =
      cellHostE Y N R' X E hK hO K := by
  have hg' : ((λ_ U).inv ≫ (u ⊗ₘ e) ≫ mu).hom ∈ (EActY).actual :=
    (congrArg (fun f => f.hom ∈ (EActY).actual) (CellWordCode.unit_mul K)).mpr (CellWordCode.he K)
  have h1 : RecordDatum.otensor (RLaws) (cellHostUnit Y N R' X E hK hO K) (cellHostE Y N R' X E hK hO K) =
      X.ι K.b_field.choose • realNatAt Y N R' X E hK hO (u ⊗ₘ e)
        (actual_tensorHom_cell Y (CellWordCode.hu K) (CellWordCode.he K))
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (𝟙_ _)) (cellWordEquiv Y N R' X E U)).trans
          ((WAY) ((AlphY).rword (𝟙_ _)) ((AlphY).rword U)).symm)
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
          ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) :=
    (otensor_smul_left (laws := RLaws) _ _ _).trans (congrArg (X.ι K.b_field.choose • ·)
      (otensor_realNat_eq_realNatAt Y N R' X E hK hO (CellWordCode.hu K) (CellWordCode.he K)))
  have h2 := (ocomp_realNatAt Y N R' X E hK hO (actual_tensorHom_cell Y (CellWordCode.hu K) (CellWordCode.he K))
      (CellWordCode.hmu K) _
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U)).trans
        ((WAY) ((AlphY).rword U) ((AlphY).rword U)).symm) (cellWordEquiv Y N R' X E U)).trans
    ((realNatAt_leftUnitor Y N R' X E hK hO _ hg' _).trans
      (realNatAt_congr Y N R' X E hK hO (CellWordCode.unit_mul K) hg' (CellWordCode.he K) _ _))
  refine (congrArg (RecordDatum.ocomp (RLaws) (cellHostMul Y N R' X E hK hO K)) h1).trans ?_
  refine ((ocomp_smul_left (laws := RLaws) _ _ _).trans
    (congrArg (X.ι K.a_field.choose • ·) ((ocomp_smul_right (laws := RLaws) _ _ _).trans
      (congrArg (X.ι K.b_field.choose • ·) h2)))).trans ?_
  exact (smul_smul _ _ _).trans ((congrArg (· • cellHostE Y N R' X E hK hO K) (cellHost_ab Y N R' X K)).trans
    (one_smul _ _))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
