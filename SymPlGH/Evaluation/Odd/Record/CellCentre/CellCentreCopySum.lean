module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreBundle
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyOrth
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostMaps
public import SymPlGH.Evaluation.Odd.Record.CopiedPointCentral
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The copies of the centre of the cell sum to the realized unit (Lemmas 13.19 and 15.17)

Section 13 (the regular part of the frame consists of the bijective lists of the points of each sort over
its slots), Lemma 13.19 (opened points: the slot readers of a code at the places of its sort), Lemma 15.17
(the lifted block units `p̂_i`).

* `FrameResolution.sum_rightMulM_copyImage`: the right multiplications by the images of a coordinate `h` of a code at
  the slots of its sort sum to `conj(η_h)` (the counit law of the slot readers);
* `FrobCode.sum_coproductUnit_conj_unit`: `Σ_h (m^* η)(h,h') conj(η_h) = η_(h')`, the unit law;
* `RecordDatum.exists_eq_smul_unit`: a vector of the reference whose values are a fixed multiple of the unit is that
  multiple of the unit, the multiple lying in the field;
* `RNatCell.sum_centreCol_unit`: the combination of the bundle columns with the coordinates of the unit of the range
  code is the transport of the unit scaled by `b`;
* `RNatCell.sum_centreImageL`: the lifted images of a coordinate of the centre over the slots sum to `conj(η_h)` times
  the unit of the reference;
* `RNatCell.sum_centreCopy_unit`: **the copies of the centre at the slots of its sort sum to the realized unit of the
  code times `root`**: `Σ_i c_i = root · ι(b) F(u)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

namespace FrobCode

/-- **The unit law read on the coproduct of the unit**: `Σ_h (m^* η)(h,h') conj(η_h) = η_(h')`. -/
theorem sum_coproductUnit_conj_unit (K : FrobCode) (h' : K.H) :
    ∑ h, (K.mᴴ * K.η) (h, h') () * star (K.η h ()) = K.η h' () := by
  have hl := fun g h' => congrFun (congrFun K.supp.leftUnit g) h'
  have e : ∀ g, ∑ h, K.m g (h, h') * K.η h () = K.P g h' := fun g => by
    rw [← hl g h']
    simp only [Matrix.mul_apply, SymPlGH.CopyPartition.insertLeftUnit, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, id]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single h' (fun b _ hb => by simp [hb]) (by simp)]
    simp
  calc ∑ h, (K.mᴴ * K.η) (h, h') () * star (K.η h ())
      = ∑ g, star (∑ h, K.m g (h, h') * K.η h ()) * K.η g () := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, star_sum, star_mul']
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => by ring
    _ = ∑ g, K.P h' g * K.η g () := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [e g, ← Matrix.conjTranspose_apply, K.adj]
    _ = K.η h' () := by
        have := congrFun (congrFun K.supp.unitSupport h') ()
        rwa [Matrix.mul_apply] at this

end FrobCode

namespace FrobCodeFamily.Coords.FrameResolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- **The right multiplications by the images of a coordinate at the slots of its sort sum to the conjugate of its
unit coordinate.** -/
theorem sum_rightMulM_copyImage (s : σ) (h : (F.code s).H) :
    ∑ i, SymPlGH.Evaluation.Odd.Structure.rightMulM R.toSlotFrame.mul (R.copyImage s i h) =
      star ((F.code s).η h ()) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  simp only [R.rightMulM_copyImage]
  rw [← R.sum_z s h]
  exact Fintype.sum_equiv (Fintype.equivFin (C.X s)).symm _ _ fun _ => rfl

end FrobCodeFamily.Coords.FrameResolution

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A vector of the reference whose values are a fixed multiple of the unit** is that multiple of the unit, the
multiple lying in the field. -/
theorem exists_eq_smul_unit {g : R.Reg → L.K} {c : ℂ}
    (hg : ∀ t, L.complexEmbedding (g t) = c * L.complexEmbedding (R.unit t)) (hne : ∃ t, R.unit t ≠ 0) :
    ∃ cL : L.K, L.complexEmbedding cL = c ∧ g = cL • R.unit := by
  obtain ⟨t₀, ht₀⟩ := hne
  have hu : L.complexEmbedding (R.unit t₀) ≠ 0 := (map_ne_zero _).mpr ht₀
  refine ⟨g t₀ / R.unit t₀, ?_, ?_⟩
  · rw [map_div₀, hg t₀, mul_div_cancel_right₀ _ hu]
  · funext t
    apply L.complexEmbedding.injective
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, hg t₀, mul_div_cancel_right₀ _ hu, hg t]

variable (laws : R.Laws)

include laws in
/-- **A reference with a zero unit is empty.** -/
theorem isEmpty_of_unit_eq_zero (h : ∀ t, R.unit t = 0) : IsEmpty R.Reg := by
  refine ⟨fun t => ?_⟩
  have e := congrFun (R.prod_unit_left' laws (fun _ => (1 : L.K))) t
  have hz : R.unit = 0 := funext h
  rw [hz, R.prod_zero_left'] at e
  exact one_ne_zero e.symm

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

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

open scoped Notation.LObjY Notation.CTY Notation.CRY Notation.AlphY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

set_option maxHeartbeats 1600000 in
/-- **The bundle columns combined with the coordinates of the unit of the range code** are the transport of the
unit scaled by `b`: the range vectors combined with the unit are the unit of the code, `b` times the reading of `u`. -/
theorem sum_centreCol_unit : ∑ a, K.codeR.η a () • centreCol Y K a = K.b • (CTY) u := by
  obtain ⟨Mb, -, rMb, hpo, lMb, hCT⟩ := exists_cellTransport_whole Y (CellWordCode.hu K)
  have hlit : ∀ e i, passageBlock (S.outer.cross (Fine.lastTwo Y.O.sort 1) (Fine.lastTwo Y.O.sort 0)) e i =
      if e = i then 1 else 0 := fun e i => outer_cross_block (cellLastTwo_ne Y) e i
  have rP : ∀ a, FrameBank.Regular (R := Y.O.res) (Fine.placedColumn Y.O.sort (rangeStates Y K a)) :=
    fun a => Fine.regular_placedColumn Y.O.sort Y.O.res _
  have pP : ∀ a, Fine.PairOpened Y.O.sort (Fine.placedColumn Y.O.sort (rangeStates Y K a))
      (diagCol (fun z t => rangeIsoT Y K (t, z) a)) := fun a =>
    (placedPairColumn_eq_diagCol Y.O.sort hlit (rangeStates Y K a)) ▸ Fine.pairOpened_placedColumn Y.O.sort _
  have hL : ∑ a, K.codeR.η a () • centreCol Y K a = FrameBank.cmp (R := Y.O.res)
      (∑ a, K.codeR.η a () • Fine.placedColumn Y.O.sort (rangeStates Y K a)) := by
    simp only [centreCol_eq_cmp, FrameBank.cmp, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have lL : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (FrameBank.cmp (R := Y.O.res)
      (∑ a, K.codeR.η a () • Fine.placedColumn Y.O.sort (rangeStates Y K a))) := by
    have k := leftLin_sum Finset.univ (fun a => K.codeR.η a () • centreCol Y K a)
      fun a _ => leftLin_smul_cell Y (K.codeR.η a ()) (centreCol_leftLin Y K a)
    rwa [hL] at k
  have lR : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (FrameBank.cmp (R := Y.O.res) (K.b • Mb)) := by
    rw [cmp_smul_cell]
    exact leftLin_smul_cell Y _ lMb
  have hη : K.rangeIso * (K.rangeIsoᴴ * K.code.η) = K.b • ((CRY) u * Codes.BundleCodeReads.colA _) := by
    rw [← Matrix.mul_assoc, K.rangeIso_range, K.code.supp.unitSupport, K.code_η]
    rfl
  rw [hL, hCT, ← cmp_smul_cell]
  refine Fine.cmp_eq_of_pairOpened_unit Y.O.res
    (f₁ := ∑ a, K.codeR.η a () • diagCol (fun z t => rangeIsoT Y K (t, z) a)) (f₂ := K.b • (CRY) u)
    (Fine.PairOpened.sum _ fun a _ => (pP a).smul _) (hpo.smul _)
    (regular_sum_cell Y fun a => regular_smul_cell Y _ (rP a)) (regular_smul_cell Y _ rMb) lL lR ?_
  rw [Matrix.sum_mul]
  simp only [Matrix.smul_mul, diagCol_mul_colA]
  have hv : ∑ a, K.codeR.η a () • diagColVec (fun z t => rangeIsoT Y K (t, z) a) =
      K.rangeIso * (K.rangeIsoᴴ * K.code.η) := by
    ext ⟨t, z⟩ v
    simp only [Matrix.sum_apply, Matrix.smul_apply, diagColVec, Matrix.of_apply, smul_eq_mul, rangeIsoT]
    exact (Finset.sum_congr rfl fun a _ => mul_comm _ _).trans (Matrix.mul_apply (M := K.rangeIso)).symm
  exact hv.trans (hη.trans (Matrix.smul_mul _ _ _).symm)

/-- The unit of a Frobenius code is invariant under transport along an equality of codes. -/
theorem frobCode_η_cast {A B : SymPlGH.Evaluation.Odd.Codes.FrobCode} (e : A = B) (h : B.H) :
    A.η (cast (congrArg (fun K' : SymPlGH.Evaluation.Odd.Codes.FrobCode => K'.H) e).symm h) () = B.η h () := by
  subst e
  rfl

variable (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc

variable {Y N R' K zs hZ X}

/-- **The images of a coordinate of the centre at the slots of its sort sum to the conjugate of its unit coordinate
times the unit of the reference.** -/
theorem sum_centreImageL (hF : CentreCopyField Y N R' K zs hZ X) (h : K.codeR.H) (t : (Rn).Reg) :
    X.L.complexEmbedding ((∑ i, centreImageL (E := E) hF i h) t) =
      star (K.codeR.η h ()) * X.L.complexEmbedding ((Rn).unit t) := by
  have hγ := centreImageL_spec (E := E) hF
  have hu : ∀ i, centreImage Y N R' K zs hZ i h =
      SymPlGH.Evaluation.Odd.Structure.rightMulM R'.toSlotFrame.mul (centreImage Y N R' K zs hZ i h) *ᵥ
        (fun s => X.L.complexEmbedding ((Rn).unit s)) := fun i => by
    rw [← vecProd_eq_rightMulM_mulVec]
    funext t
    have e := congrArg (fun g => X.L.complexEmbedding (g t))
      ((Rn).prod_unit_left' (RLaws) (centreImageL (E := E) hF i h))
    refine ((hγ i h t).symm.trans e.symm).trans ?_
    show X.L.complexEmbedding (∑ a, ∑ b, (Rn).mul t (a, b) * (Rn).unit a * centreImageL (E := E) hF i h b) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_mul]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (realize_hm N R' X E t a b) rfl) (hγ i h b)
  have hZ' : N.family.code (Sum.inr zs) = K.codeR := hZ
  have hs := R'.sum_rightMulM_copyImage (Sum.inr zs) (cast (centreH_eq Y N K zs hZ).symm h)
  rw [frobCode_η_cast hZ' h] at hs
  have key : ∑ i, centreImage Y N R' K zs hZ i h =
      star (K.codeR.η h ()) • (fun s => X.L.complexEmbedding ((Rn).unit s)) := by
    calc ∑ i, centreImage Y N R' K zs hZ i h
        = ∑ i, SymPlGH.Evaluation.Odd.Structure.rightMulM R'.toSlotFrame.mul (centreImage Y N R' K zs hZ i h) *ᵥ
            (fun s => X.L.complexEmbedding ((Rn).unit s)) := Finset.sum_congr rfl fun i _ => hu i
      _ = (∑ i, SymPlGH.Evaluation.Odd.Structure.rightMulM R'.toSlotFrame.mul (centreImage Y N R' K zs hZ i h)) *ᵥ
            (fun s => X.L.complexEmbedding ((Rn).unit s)) := (Matrix.sum_mulVec _ _ _).symm
      _ = _ := by
          simp only [centreImage]
          rw [hs, Matrix.smul_mulVec, Matrix.one_mulVec]
          rfl
  rw [Finset.sum_apply, map_sum]
  simp only [hγ]
  exact (Finset.sum_apply t Finset.univ fun i => centreImage Y N R' K zs hZ i h).symm.trans (congrFun key t)

set_option maxHeartbeats 400000 in
/-- **The copies of the centre at the slots of its sort sum to `root` times the realized unit of the code**
Lemma 15.17 and Section 13: at a bijective list every point of the sort sits at exactly one slot, so the images of a
coordinate sum to its unit coordinate, and the unit law of the coproduct of the unit leaves the bundle column of the
unit, the transport of the unit scaled by `b`. -/
theorem sum_centreCopy_unit (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K) :
    ∑ i, centreCopy E hK hO hF root i = root • cellHostUnit Y N R' X E hK hO K := by
  classical
  by_cases hne : ∃ t, (Rn).unit t ≠ 0
  swap
  · simp only [not_exists, not_not] at hne
    have := RecordDatum.isEmpty_of_unit_eq_zero (RLaws) hne
    ext ⟨t, _⟩ _
    exact isEmptyElim t
  choose κ hκe hκs using fun h => RecordDatum.exists_eq_smul_unit (sum_centreImageL E hF h) hne
  have s2 : ∑ i, centreCopy E hK hO hF root i = root • ∑ h', (∑ h, (hF.vec h h').choose * κ h) •
      realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K h') (hF.col h') := by
    rw [sum_centreCopy hF root κ hκe]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h' _ => Finset.sum_smul.symm
  have hbL : X.L.complexEmbedding (X.ι K.b_field.choose) = K.b := (X.hι _).trans K.b_field.choose_spec.2
  have hηL : ∀ h', X.L.complexEmbedding (∑ h, (hF.vec h h').choose * κ h) = K.codeR.η h' () := fun h' => by
    simp only [map_sum, map_mul, hκe, fun h => (hF.vec h h').choose_spec]
    exact SymPlGH.Evaluation.Odd.Codes.FrobCode.sum_coproductUnit_conj_unit K.codeR h'
  have hsum : ∑ h', X.L.complexEmbedding (∑ h, (hF.vec h h').choose * κ h) • centreCol Y K h' =
      X.L.complexEmbedding (X.ι K.b_field.choose) • (CTY) u := by
    simp only [hηL, hbL]
    exact sum_centreCol_unit Y K
  have hu := realNat_overL Y N R' X hO K.hu
  have hs : MatOverL X.L (∑ h', X.L.complexEmbedding (∑ h, (hF.vec h h').choose * κ h) • centreCol Y K h') :=
    hsum ▸ RecordDatum.matOverL_smul_emb _ hu
  have e4 := RecordDatum.recordWordRealizeAtL_sum_smul (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (wireEquiv Y N R' X E []) (wireEquiv Y N R' X E ((AlphY).rword U))
    (fun h' => ∑ h, (hF.vec h h').choose * κ h) (fun h' => hF.col h') hs
  have hs1 : MatOverL X.L (∑ _j : Unit, X.L.complexEmbedding (X.ι K.b_field.choose) • (CTY) u) := by
    rw [Fintype.sum_unique]
    exact RecordDatum.matOverL_smul_emb _ hu
  have e5 := RecordDatum.recordWordRealizeAtL_sum_smul (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (wireEquiv Y N R' X E []) (wireEquiv Y N R' X E ((AlphY).rword U))
    (fun _ : Unit => X.ι K.b_field.choose) (fun _ => hu) hs1
  rw [s2]
  congr 1
  refine e4.symm.trans ?_
  refine (realMat_congr Y N R' X E hK hO (hsum.trans (Fintype.sum_unique
    (fun _ : Unit => X.L.complexEmbedding (X.ι K.b_field.choose) • (CTY) u)).symm) hs hs1).trans ?_
  refine e5.trans ?_
  rw [Fintype.sum_unique]
  rfl

end SymPlGH.Evaluation.Odd.Record.RNatCell
