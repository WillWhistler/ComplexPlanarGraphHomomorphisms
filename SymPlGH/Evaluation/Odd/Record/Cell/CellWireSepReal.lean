module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCentreReal
public import SymPlGH.Evaluation.Odd.Record.SepMorCut
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The separability map of the realized host is the realization of the separability map of the code

Lemmas 15.16 and 15.17.

The separability map formed with the projection beside the inputs (`RecordDatum.sepEO`) of the realizations of the
unscaled product `μ`, the unscaled unit `u`, a map `S` and the projection `e` of a code is the realization of
`λ⁻¹ ((u μ^†) ⊗ e) α (e ⊗ S μ) μ` (`sepEO_realNatAt`); its column with the realized product is the realization of
`μ^† (e ⊗ G) μ` (`sepColEO_realNatAt`).
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Symmetric (sepMorW)


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.Rb_3

without_info_trees
open scoped Notation.lawsb_3

without_info_trees
open scoped Notation.hW_2

without_info_trees
open scoped Notation.Aq

without_info_trees
open scoped Notation.AA

without_info_trees
open scoped Notation.AWd

without_info_trees
open scoped Notation.Z1

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "sa" => X.ι K.a_field.choose

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "sb" => X.ι K.b_field.choose

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "sc" => X.ι K.a_field.choose * (X.ι K.a_field.choose * ((Rn).conj (X.ι K.a_field.choose) *
  X.ι K.b_field.choose))

without_info_trees
open scoped Notation.SX

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "GX" => (λ_ U).inv ≫ ((u ≫ (AWd).adjoint mu) ⊗ₘ e) ≫ (α_ U U U).hom ≫ (e ⊗ₘ ((SX) ≫ mu)) ≫ mu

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
  {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (UL : Matrix (Fin q) (Fin q) X.L.K)



set_option maxHeartbeats 1170000 in
/-- **The separability map of the realized unscaled code is the realization of the separability map of the code**
(Lemma 15.17). -/
theorem sepEO_realNatAt {S : U ⊗ U ⟶ U ⊗ U} (hSa : S.hom ∈ (EActY).actual)
    (hG : ((λ_ U).inv ≫ ((u ≫ (AWd).adjoint mu) ⊗ₘ e) ≫ (α_ U U U).hom ≫ (e ⊗ₘ (S ≫ mu)) ≫ mu).hom ∈
      (EActY).actual) :
    RecordDatum.sepEO (RLaws) (realNatAt Y N R' X E hK hO mu (CellWordCode.hmu K) AA Aq)
        (realNatAt Y N R' X E hK hO u (CellWordCode.hu K) Z1 Aq) (realNatAt Y N R' X E hK hO S hSa AA AA)
        (realNatAt Y N R' X E hK hO e (CellWordCode.he K) Aq Aq) =
      realNatAt Y N R' X E hK hO
        ((λ_ U).inv ≫ ((u ≫ (AWd).adjoint mu) ⊗ₘ e) ≫ (α_ U U U).hom ≫ (e ⊗ₘ (S ≫ mu)) ≫ mu) hG Aq Aq := by
  have hmu := CellWordCode.hmu K
  have he := CellWordCode.he K
  have hu := CellWordCode.hu K
  have hma : ((AWd).adjoint mu).hom ∈ (EActY).actual := (EActY).adjoint_mem hmu
  have hSm : (S ≫ mu).hom ∈ (EActY).actual := (EActY).comp_mem hSa hmu
  have heSm := actual_tensorHom_cell Y he hSm
  have hum : (u ≫ (AWd).adjoint mu).hom ∈ (EActY).actual := (EActY).comp_mem hu hma
  have hume := actual_tensorHom_cell Y hum he
  have hT2 : ((α_ U U U).hom ≫ (e ⊗ₘ (S ≫ mu))).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).associator_mem _ _ _) heSm
  have hT3 := (EActY).comp_mem hume hT2
  have hT4 := (EActY).comp_mem hT3 hmu
  have e1 := ocomp_realNatAt Y N R' X E hK hO hSa hmu AA AA Aq
  have e2 := otensor_realNatAt_cast Y N R' X E hK hO he hSm rfl rfl List.map_append.symm rfl
    (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) (appendIdx_cellWordEquiv Y N R' X E U U) (Equiv.ext fun _ => rfl)
  have e3 := (realNatAt_associator_hom Y N R' X E hK hO heSm hT2 AA).symm
  have e4 := oadj_realNatAt Y N R' X E hK hO hmu hma AA Aq
  have e5 := ocomp_realNatAt Y N R' X E hK hO hu hma Z1 Aq AA
  have e6 := otensor_realNatAt_cast Y N R' X E hK hO hum he rfl List.map_append.symm rfl rfl
    (Equiv.ext fun _ => rfl) (appendIdx_cellWordEquiv Y N R' X E U U) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  have e7 := ocomp_realNatAt Y N R' X E hK hO (h := (α_ U U U).hom ≫ (e ⊗ₘ (S ≫ mu))) hume hT2
    ((RecordDatum.appendIdx Z1 Aq).trans
      ((WAY) ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY)))) ((AlphY).rword U)).symm)
    ((RecordDatum.appendIdx AA Aq).trans ((WAY) ((AlphY).rword U ++ (AlphY).rword U) ((AlphY).rword U)).symm) AA
  have e8 := ocomp_realNatAt Y N R' X E hK hO
    (g := ((u ≫ (AWd).adjoint mu) ⊗ₘ e) ≫ (α_ U U U).hom ≫ (e ⊗ₘ (S ≫ mu))) hT3 hmu
    ((RecordDatum.appendIdx Z1 Aq).trans
      ((WAY) ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY)))) ((AlphY).rword U)).symm) AA Aq
  have e9 := realNatAt_leftUnitor Y N R' X E hK hO
    (g := (((u ≫ (AWd).adjoint mu) ⊗ₘ e) ≫ (α_ U U U).hom ≫ (e ⊗ₘ (S ≫ mu))) ≫ mu) hT4
    ((congrArg (fun f => InducedCategory.Hom.hom f ∈ (EActY).actual) (by simp only [Category.assoc])).mp hG) Aq
  have hT := ((congrArg (RecordDatum.otensor (RLaws) (realNatAt Y N R' X E hK hO e he Aq Aq)) e1).trans e2)
  have hT' := (congrArg (RecordDatum.ocast (Rn) (List.append_assoc _ _ _).symm rfl) hT).trans e3
  have hC0 := (congrArg (fun t => RecordDatum.otensor (RLaws) t (realNatAt Y N R' X E hK hO e he Aq Aq))
    ((congrArg (fun t => RecordDatum.ocomp (RLaws) t (realNatAt Y N R' X E hK hO u hu Z1 Aq)) e4).trans e5)).trans e6
  rw [RecordDatum.sepEO_eq_cast]
  have step := (congrArg (RecordDatum.ocomp (RLaws) (realNatAt Y N R' X E hK hO mu hmu AA Aq))
    ((congrArg₂ (RecordDatum.ocomp (RLaws)) hT' hC0).trans e7)).trans e8
  exact (congrArg (RecordDatum.ocast (Rn) (List.nil_append _) rfl) step).trans
    (e9.trans (realNatAt_congr Y N R' X E hK hO (by simp only [Category.assoc]) _ hG Aq Aq))

/-- **The column of the realized unscaled product around a realization is the realization of the column.** -/
theorem sepColEO_realNatAt {G : U ⟶ U} (hG : G.hom ∈ (EActY).actual)
    (hC : ((AWd).adjoint mu ≫ (e ⊗ₘ G) ≫ mu).hom ∈ (EActY).actual) :
    RecordDatum.sepColEO (RLaws) (realNatAt Y N R' X E hK hO mu (CellWordCode.hmu K) AA Aq)
        (realNatAt Y N R' X E hK hO G hG Aq Aq) (realNatAt Y N R' X E hK hO e (CellWordCode.he K) Aq Aq) =
      realNatAt Y N R' X E hK hO ((AWd).adjoint mu ≫ (e ⊗ₘ G) ≫ mu) hC Aq Aq := by
  have hmu := CellWordCode.hmu K
  have he := CellWordCode.he K
  have hma : ((AWd).adjoint mu).hom ∈ (EActY).actual := (EActY).adjoint_mem hmu
  have heG := actual_tensorHom_cell Y he hG
  have e1 := otensor_realNatAt_cast Y N R' X E hK hO he hG rfl rfl rfl rfl (Equiv.ext fun _ => rfl)
    (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  have e2 := oadj_realNatAt Y N R' X E hK hO hmu hma AA Aq
  have e3 := ocomp_realNatAt Y N R' X E hK hO hma heG Aq AA AA
  have e4 := ocomp_realNatAt Y N R' X E hK hO (g := (AWd).adjoint mu ≫ (e ⊗ₘ G)) ((EActY).comp_mem hma heG) hmu
    Aq AA Aq
  unfold RecordDatum.sepColEO
  refine (congrArg (RecordDatum.ocomp (RLaws) (realNatAt Y N R' X E hK hO mu hmu AA Aq))
    ((congrArg (fun t => RecordDatum.ocomp (RLaws) t (RecordDatum.oadj (RLaws)
      (realNatAt Y N R' X E hK hO mu hmu AA Aq))) e1).trans
      ((congrArg (RecordDatum.ocomp (RLaws) (realNatAt Y N R' X E hK hO (e ⊗ₘ G) heG AA AA)) e2).trans e3))).trans
    (e4.trans ?_)
  exact realNatAt_congr Y N R' X E hK hO (Category.assoc _ _ _) _ hC Aq Aq

/-- **The scale of the separability map is real**: `a a ā b = a ā` since `a b = 1`. -/
theorem conj_sepScale : (Rn).conj (sc) = sc := by
  apply X.L.complexEmbedding.injective
  have hab := congrArg X.L.complexEmbedding (cellHost_ab Y N R' X K)
  rw [map_mul, map_one] at hab
  have hc : X.L.complexEmbedding (sc) = X.L.complexEmbedding sa * (starRingEnd ℂ) (X.L.complexEmbedding sa) := by
    rw [map_mul, map_mul, map_mul, (RLaws).conj_embedding]
    linear_combination (X.L.complexEmbedding sa * (starRingEnd ℂ) (X.L.complexEmbedding sa)) * hab
  rw [(RLaws).conj_embedding, hc, map_mul, Complex.conj_conj, mul_comm]

set_option maxHeartbeats 3000000 in
/-- **The separability map of the realized host is the scaled realization of that of the code**, when the crossing
of the host with itself at the base pair is the realization of `(e ⊗ e) S (e ⊗ e)`. -/
theorem cellHost_sepEO_eq {S : U ⊗ U ⟶ U ⊗ U} (hS'a : (SX).hom ∈ (EActY).actual)
    (hX0 : cellWireCross₀ Y N R' X E hK hO K Pp UL = realNatAt Y N R' X E hK hO (SX) hS'a AA AA)
    (hG : (GX).hom ∈ (EActY).actual) :
    RecordDatum.sepEO (lawsb) (cellHostMul Y N R' X E hK hO K) (cellHostUnit Y N R' X E hK hO K)
        (cellWireCross₀ Y N R' X E hK hO K Pp UL) (cellHostE Y N R' X E hK hO K) =
      (sc) • realNatAt Y N R' X E hK hO (GX) hG Aq Aq := by
  rw [hX0]
  exact (RecordDatum.sepEO_smul (RLaws) sa sb _ _ _ _).trans
    (congrArg ((sc) • ·) (sepEO_realNatAt Y N R' X E hK hO K hS'a hG))

set_option maxHeartbeats 2450000 in
/-- **The reading of the separability map formed with the projection is the separability morphism of the realized
host** (Lemma 15.17). -/
theorem cellHost_wordRd_sepEO {S : U ⊗ U ⟶ U ⊗ U} (hS'a : (SX).hom ∈ (EActY).actual)
    (hX0 : cellWireCross₀ Y N R' X E hK hO K Pp UL = realNatAt Y N R' X E hK hO (SX) hS'a AA AA)
    (hNe : CellNatural Y N R' X E e) (hNm : CellNatural Y N R' X E mu) (hNu : CellNatural Y N R' X E u)
    (hXb : (Rb).OBimod (lawsb) (cellWireCross₀ Y N R' X E hK hO K Pp UL)) :
    RecordDatum.wordRd (lawsb) (RecordDatum.sepEO (lawsb) (cellHostMul Y N R' X E hK hO K)
        (cellHostUnit Y N R' X E hK hO K) (cellWireCross₀ Y N R' X E hK hO K Pp UL) (cellHostE Y N R' X E hK hO K)) =
      sepMorW (RecordDatum.wordDagger (lawsb)) (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO K))
        (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO K))
        (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO K Pp UL)) := by
  have hE := obimod_bendDatum N R' X E (obimod_cellHostE Y N R' X E hK hO K hNe)
  have hM := obimod_bendDatum N R' X E (obimod_cellHostMul Y N R' X E hK hO K hNm)
  have hU := obimod_bendDatum N R' X E (obimod_cellHostUnit Y N R' X E hK hO K hNu)
  have hee := actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K)
  have hEE := RecordDatum.wordRd_idem_of_omap (lawsb) hE (cellHostE_idem Y N R' X E hK hO K)
  have hm := RecordDatum.wordRd_tensor_mul_of_omap (lawsb) hE hM (cellHostMul_tensorE Y N R' X E hK hO K)
  have hcO : RecordDatum.ocomp (lawsb) (cellWireCross₀ Y N R' X E hK hO K Pp UL)
      (RecordDatum.otensor (lawsb) (cellHostE Y N R' X E hK hO K) (cellHostE Y N R' X E hK hO K)) =
      cellWireCross₀ Y N R' X E hK hO K Pp UL := by
    have hEE' : RecordDatum.otensor (lawsb) (cellHostE Y N R' X E hK hO K) (cellHostE Y N R' X E hK hO K) =
        realNatAt Y N R' X E hK hO (e ⊗ₘ e) hee AA AA :=
      otensor_realNat_eq_realNatAt Y N R' X E hK hO (CellWordCode.he K) (CellWordCode.he K)
    have hSS : (e ⊗ₘ e) ≫ (SX) = SX := by
      rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, CellWordCode.e_idem K]
    rw [hX0, hEE']
    exact (ocomp_realNatAt Y N R' X E hK hO hee hS'a AA AA AA).trans
      (realNatAt_congr Y N R' X E hK hO hSS _ _ AA AA)
  have hc : (RecordDatum.wordRd (lawsb) (cellHostE Y N R' X E hK hO K) ⊗ₘ
      RecordDatum.wordRd (lawsb) (cellHostE Y N R' X E hK hO K)) ≫
        RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO K Pp UL) =
      RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO K Pp UL) := by
    rw [← RecordDatum.wordRd_otensor (lawsb) hE hE,
      ← RecordDatum.wordRd_ocomp (lawsb) (RecordDatum.obimod_otensor hE hE) hXb]
    exact congrArg (RecordDatum.wordRd (lawsb)) hcO
  exact RecordDatum.wordRd_sepEO hM hU hXb hE hEE hm hc

set_option maxHeartbeats 2420000 in
/-- **The projection onto the centre of the realized host is self-adjoint at the base pair** (Lemma 15.17) when that of
the code is: from the realization of the crossing (`hX0`) and the self-adjointness of the separability map of the
code. -/
theorem cellHost_centre_adjoint_base {S : U ⊗ U ⟶ U ⊗ U} (hS'a : (SX).hom ∈ (EActY).actual)
    (hX0 : cellWireCross₀ Y N R' X E hK hO K Pp UL = realNatAt Y N R' X E hK hO (SX) hS'a AA AA)
    (hNe : CellNatural Y N R' X E e) (hNm : CellNatural Y N R' X E mu) (hNu : CellNatural Y N R' X E u)
    (hXb : (Rb).OBimod (lawsb) (cellWireCross₀ Y N R' X E hK hO K Pp UL))
    (hG : (GX).hom ∈ (EActY).actual) (hGa : (AWd).adjoint (GX) = GX) :
    (RecordDatum.wordDagger (lawsb)).adjoint (sepMorW (RecordDatum.wordDagger (lawsb))
      (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO K))
      (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO K))
      (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO K Pp UL))) =
        sepMorW (RecordDatum.wordDagger (lawsb)) (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO K))
          (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO K))
          (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO K Pp UL)) := by
  have hE := obimod_bendDatum N R' X E (obimod_cellHostE Y N R' X E hK hO K hNe)
  have hM := obimod_bendDatum N R' X E (obimod_cellHostMul Y N R' X E hK hO K hNm)
  have hU := obimod_bendDatum N R' X E (obimod_cellHostUnit Y N R' X E hK hO K hNu)
  have hsep := cellHost_wordRd_sepEO Y N R' X E hK hO K Pp UL hS'a hX0 hNe hNm hNu hXb
  have hval := cellHost_sepEO_eq Y N R' X E hK hO K Pp UL hS'a hX0 hG
  have hGa' : ((AWd).adjoint (GX)).hom ∈ (EActY).actual := (EActY).adjoint_mem hG
  have hadj : RecordDatum.oadj (lawsb) (RecordDatum.sepEO (lawsb) (cellHostMul Y N R' X E hK hO K)
      (cellHostUnit Y N R' X E hK hO K) (cellWireCross₀ Y N R' X E hK hO K Pp UL) (cellHostE Y N R' X E hK hO K)) =
      RecordDatum.sepEO (lawsb) (cellHostMul Y N R' X E hK hO K) (cellHostUnit Y N R' X E hK hO K)
        (cellWireCross₀ Y N R' X E hK hO K Pp UL) (cellHostE Y N R' X E hK hO K) := by
    rw [hval]
    refine (oadj_smul (RLaws) _ _).trans ?_
    rw [conj_sepScale Y N R' X E K]
    exact congrArg ((sc) • ·) ((oadj_realNatAt Y N R' X E hK hO hG hGa' Aq Aq).trans
      (realNatAt_congr Y N R' X E hK hO hGa hGa' hG Aq Aq))
  rw [← hsep]
  exact (RecordDatum.wordRd_oadj (lawsb) (RecordDatum.obimod_sepEO hM hU hXb hE)).symm.trans
    (congrArg (RecordDatum.wordRd (lawsb)) hadj)

set_option maxHeartbeats 820000 in
/-- **The column of the centre of the realized host is `d_B⁻¹ e` at the base pair** (Lemma 15.17) when the column of
the separability map of the code is a field multiple `κ e` of its projection with `a (a ā a b) ā κ = d_B⁻¹`. -/
theorem cellHost_centre_column_base {S : U ⊗ U ⟶ U ⊗ U} (hS'a : (SX).hom ∈ (EActY).actual)
    (hX0 : cellWireCross₀ Y N R' X E hK hO K Pp UL = realNatAt Y N R' X E hK hO (SX) hS'a AA AA)
    (hNe : CellNatural Y N R' X E e) (hNm : CellNatural Y N R' X E mu) (hNu : CellNatural Y N R' X E u)
    (hXb : (Rb).OBimod (lawsb) (cellWireCross₀ Y N R' X E hK hO K Pp UL))
    (hG : (GX).hom ∈ (EActY).actual) (hC : ((AWd).adjoint mu ≫ (e ⊗ₘ (GX)) ≫ mu).hom ∈ (EActY).actual)
    (dB : ℕ) (κ : X.L.K) (hGc : (AWd).adjoint mu ≫ (e ⊗ₘ (GX)) ≫ mu = X.L.complexEmbedding κ • e)
    (hκ : X.L.complexEmbedding (sa * (sc * (Rn).conj sa) * κ) = (((dB : ℝ) : ℂ))⁻¹) :
    (RecordDatum.wordDagger (lawsb)).adjoint (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO K)) ≫
      ((⟨hW⟩ : RecordDatum.WordCat (lawsb)) ◁ sepMorW (RecordDatum.wordDagger (lawsb))
        (RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO K))
        (RecordDatum.wordRd (lawsb) (cellHostUnit Y N R' X E hK hO K))
        (RecordDatum.wordRd (lawsb) (cellWireCross₀ Y N R' X E hK hO K Pp UL))) ≫
      RecordDatum.wordRd (lawsb) (cellHostMul Y N R' X E hK hO K) =
        (((dB : ℝ) : ℂ))⁻¹ • RecordDatum.wordRd (lawsb) (cellHostE Y N R' X E hK hO K) := by
  have hE := obimod_bendDatum N R' X E (obimod_cellHostE Y N R' X E hK hO K hNe)
  have hM := obimod_bendDatum N R' X E (obimod_cellHostMul Y N R' X E hK hO K hNm)
  have hU := obimod_bendDatum N R' X E (obimod_cellHostUnit Y N R' X E hK hO K hNu)
  have hEE := RecordDatum.wordRd_idem_of_omap (lawsb) hE (cellHostE_idem Y N R' X E hK hO K)
  have hm := RecordDatum.wordRd_tensor_mul_of_omap (lawsb) hE hM (cellHostMul_tensorE Y N R' X E hK hO K)
  have hsep := cellHost_wordRd_sepEO Y N R' X E hK hO K Pp UL hS'a hX0 hNe hNm hNu hXb
  have hSb := RecordDatum.obimod_sepEO hM hU hXb hE
  have hcol := RecordDatum.wordRd_sepColEO hM hSb hE hEE hm
  have hval := cellHost_sepEO_eq Y N R' X E hK hO K Pp UL hS'a hX0 hG
  have hκe : (X.L.complexEmbedding κ • e).hom ∈ (EActY).actual := hGc ▸ hC
  have hv : RecordDatum.sepColEO (lawsb) (cellHostMul Y N R' X E hK hO K)
      (RecordDatum.sepEO (lawsb) (cellHostMul Y N R' X E hK hO K) (cellHostUnit Y N R' X E hK hO K)
        (cellWireCross₀ Y N R' X E hK hO K Pp UL) (cellHostE Y N R' X E hK hO K)) (cellHostE Y N R' X E hK hO K) =
      (sa * (sc * (Rn).conj sa) * κ) • cellHostE Y N R' X E hK hO K := by
    rw [hval]
    refine (RecordDatum.sepColEO_smul (RLaws) sa (sc) _ _ _).trans ?_
    refine (congrArg ((sa * (sc * (Rn).conj sa)) • ·) ((sepColEO_realNatAt Y N R' X E hK hO K hG hC).trans
      ((realNatAt_congr Y N R' X E hK hO hGc hC hκe Aq Aq).trans
        (realNatAt_smul_of Y N R' X E hK hO (CellWordCode.he K) hκe κ (cellTransport_smul Y _ e) Aq Aq)))).trans ?_
    rw [smul_smul]
    rfl
  rw [← hsep]
  refine hcol.symm.trans ((congrArg (RecordDatum.wordRd (lawsb)) hv).trans
    ((RecordDatum.wordRd_smul (lawsb) _ hE (obimod_smul _ hE)).trans ?_))
  rw [hκ]

include K in
/-- **The separability map of the code formed with the projection is actual.** -/
theorem cellHost_sepCut_actual {S : U ⊗ U ⟶ U ⊗ U} (hS'a : (SX).hom ∈ (EActY).actual) :
    (GX).hom ∈ (EActY).actual := by
  have hmu := CellWordCode.hmu K
  have he := CellWordCode.he K
  have hma : ((AWd).adjoint mu).hom ∈ (EActY).actual := (EActY).adjoint_mem hmu
  exact (EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _)
    ((EActY).comp_mem (actual_tensorHom_cell Y ((EActY).comp_mem (CellWordCode.hu K) hma) he)
      ((EActY).comp_mem ((EActY).associator_mem _ _ _)
        ((EActY).comp_mem (actual_tensorHom_cell Y he ((EActY).comp_mem hS'a hmu)) hmu)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
