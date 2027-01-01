module

public import SymPlGH.Paper.Section15BundlesCodeUnitaryIso
public import SymPlGH.Evaluation.Odd.Codes.KrausFreedom
public import SymPlGH.Paper.Section15BundlesJointFamily
public import SymPlGH.Paper.Section15BundlesLabelsCentreWithProducts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Fine.ConjugateMirror
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedShore
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreLetterData

/-!
# Lemma 15.67: unitary isomorphisms of codes from their slices, and the slices of the centre of the cell

Slices of a code (`CodeSliceRep`) with the same channel give a unitary isomorphism of the codes by Kraus unitary
freedom (`exists_codeUnitaryIso_of_channel`, `codeUnitaryIsoOfSlices`). The slices of the centre of the cell in the
coordinates of the range of its code (`cellCentreSlices`, Lemma 15.17(b)) are slices of the code of the centre on
its range (`cellCentreSlices_rep`); `centreBundleCode` is the code of the bundle of the centre (Lemma 15.67(a)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


/-! ### Unitary isomorphisms of codes from their slices -/

section Slices

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- **Slices of a code**: a family of elements indexed by the coordinates of the code, multiplicative for its product
and sending its unit to the identity. -/
def CodeSliceRep (K : Codes.FrobCode) (A : K.H → R) : Prop :=
  (∀ a b, A a * A b = ∑ c, K.m c (a, b) • A c) ∧ ∑ a, K.η a () • A a = 1

/-- Coefficients of a linearly independent family are determined by the combination. -/
theorem coeff_eq_of_linearIndependent {ι : Type} [Fintype ι] {A : ι → R} (hA : LinearIndependent ℂ A)
    {f g : ι → ℂ} (h : ∑ i, f i • A i = ∑ i, g i • A i) : ∀ i, f i = g i := by
  have h0 := Fintype.linearIndependent_iff.mp hA (fun i => f i - g i)
    (by simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact fun i => sub_eq_zero.mp (h0 i)

/-- **Slices of a code from a family on other coordinates**: a family `T` multiplicative for a product `μ` and sending
a unit `υ` to the identity gives slices of `K` through `E`, when `E` carries the product and the unit of `K` to
`μ` and `υ`. -/
theorem codeSliceRep_of_word (K : Codes.FrobCode) {W : Type} [Fintype W] [DecidableEq W] (T : W → R)
    (mulW : Matrix W (W × W) ℂ) (unitW : Matrix W Unit ℂ) (E : Matrix W K.H ℂ)
    (hm : E * K.m = mulW * (E ⊗ₖ E)) (hη : E * K.η = unitW)
    (hTm : ∀ w w', T w * T w' = ∑ v, mulW v (w, w') • T v) (hTη : ∑ w, unitW w () • T w = 1) :
    CodeSliceRep K (fun a => ∑ w, E w a • T w) := by
  refine ⟨fun a b => ?_, ?_⟩
  · have key : ∀ v, ∑ p : W × W, mulW v p * (E p.1 a * E p.2 b) = ∑ c, E v c * K.m c (a, b) := by
      intro v
      have := congrFun (congrFun hm v) (a, b)
      simp only [Matrix.mul_apply] at this
      exact this.symm
    calc (∑ w, E w a • T w) * (∑ w', E w' b • T w')
        = ∑ p : W × W, (E p.1 a * E p.2 b) • ∑ v, mulW v p • T v := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w' _ => ?_
          rw [smul_mul_smul_comm, hTm]
      _ = ∑ v, (∑ p : W × W, mulW v p * (E p.1 a * E p.2 b)) • T v := by
          simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p _ => ?_
          rw [mul_comm]
      _ = ∑ c, K.m c (a, b) • ∑ w, E w c • T w := by
          simp only [key, Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun v _ => ?_
          rw [mul_comm]
  · have key : ∀ w, ∑ a, E w a * K.η a () = unitW w () := fun w => by
      rw [← hη, Matrix.mul_apply]
    calc ∑ a, K.η a () • ∑ w, E w a • T w = ∑ w, (∑ a, E w a * K.η a ()) • T w := by
          simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => ?_
          rw [mul_comm]
      _ = 1 := by simp only [key, hTη]

/-- The conjugate of a matrix of algebraic numbers has algebraic entries. -/
theorem map_star_algebraic {X Z : Type*} {U : Matrix X Z ℂ} (h : ∀ i j, IsAlgebraic ℚ (U i j)) :
    ∀ i j, IsAlgebraic ℚ (U.map star i j) :=
  fun i j => (h i j).algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom

/-- The adjoint of the conjugate of a matrix is its transpose. -/
theorem map_star_conjTranspose' {X Z : Type*} (U : Matrix X Z ℂ) : (U.map star)ᴴ = Uᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

/-- The transpose of the adjoint of a matrix is its conjugate. -/
theorem conjTranspose_transpose' {X Z : Type*} (U : Matrix X Z ℂ) : (Uᴴ)ᵀ = U.map star := by
  ext i j
  simp [Matrix.conjTranspose_apply]

/-- **A unitary isomorphism of codes from their slices** (Kraus unitary freedom read on the codes): if the slices
`A` of `K` are linearly independent and the slices `B` of `K'` are `B_b = Σ_a U_{ba} A_a` for a unitary `U` with
algebraic entries, and both codes have projection `1`, then the conjugate of `U` is a unitary isomorphism of codes
`K → K'`. -/
noncomputable def codeUnitaryIsoOfSlices {K K' : Codes.FrobCode} (hP : K.P = 1) (hP' : K'.P = 1)
    {A : K.H → R} {B : K'.H → R} (hA : CodeSliceRep K A) (hB : CodeSliceRep K' B)
    (hind : LinearIndependent ℂ A) (U : Matrix K'.H K.H ℂ) (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (halg : ∀ i j, IsAlgebraic ℚ (U i j)) (hBA : ∀ b, B b = ∑ a, U b a • A a) : CodeUnitaryIso K K' where
  V := U.map star
  iso := by
    rw [map_star_conjTranspose', ← conjTranspose_transpose', ← Matrix.transpose_mul, hU, Matrix.transpose_one]
  coiso := by
    rw [map_star_conjTranspose', ← conjTranspose_transpose', ← Matrix.transpose_mul, hU', Matrix.transpose_one]
  alg := map_star_algebraic halg
  P := by
    rw [hP, hP', Matrix.mul_one, map_star_conjTranspose', ← conjTranspose_transpose', ← Matrix.transpose_mul, hU',
      Matrix.transpose_one]
  m := by
    have hVV : U.map star * (U.map star)ᴴ = 1 := by
      rw [map_star_conjTranspose', ← conjTranspose_transpose', ← Matrix.transpose_mul, hU', Matrix.transpose_one]
    -- the transpose of `U` carries the product of `K'` to that of `K`
    have hT : Uᵀ * K'.m = K.m * (Uᵀ ⊗ₖ Uᵀ) := by
      ext c ⟨b, b'⟩
      have h1 : B b * B b' = ∑ c, (∑ d, K'.m d (b, b') * U d c) • A c := by
        rw [hB.1 b b']
        simp only [hBA, Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
      have h2 : B b * B b' = ∑ c, (∑ p : K.H × K.H, U b p.1 * U b' p.2 * K.m c p) • A c := by
        rw [hBA b, hBA b', Finset.sum_mul]
        simp only [Finset.mul_sum, smul_mul_smul_comm, hA.1, Finset.smul_sum, smul_smul]
        simp only [Fintype.sum_prod_type, Finset.sum_smul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
      have := coeff_eq_of_linearIndependent hind (h1.symm.trans h2) c
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_congr rfl fun d _ => mul_comm (U d c) (K'.m d (b, b')), this]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Matrix.kroneckerMap_apply, Matrix.transpose_apply]
      ring
    rw [map_star_conjTranspose', Matrix.mul_assoc, ← hT, ← Matrix.mul_assoc, ← map_star_conjTranspose', hVV, Matrix.one_mul]
  η := by
    have hVV : U.map star * (U.map star)ᴴ = 1 := by
      rw [map_star_conjTranspose', ← conjTranspose_transpose', ← Matrix.transpose_mul, hU', Matrix.transpose_one]
    have hT : Uᵀ * K'.η = K.η := by
      ext c u
      have h1 : (1 : R) = ∑ c, (∑ b, K'.η b () * U b c) • A c := by
        rw [← hB.2]
        simp only [hBA, Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
      have := coeff_eq_of_linearIndependent hind (h1.symm.trans hA.2.symm) c
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_congr rfl fun b _ => mul_comm (U b c) (K'.η b u)]
      exact this
    rw [← hT, ← Matrix.mul_assoc, ← map_star_conjTranspose', hVV, Matrix.one_mul]

end Slices


/-- **Slices of a code move along a bijection of the matrix indices**: reindexing is an algebra isomorphism. -/
theorem codeSliceRep_reindex {K : Codes.FrobCode} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] (e : n ≃ n') {A : K.H → Matrix n n ℂ} (hA : CodeSliceRep K A) :
    CodeSliceRep K (fun a => Matrix.reindex e e (A a)) := by
  refine ⟨fun a b => ?_, ?_⟩
  · have := congrArg (Matrix.reindexAlgEquiv ℂ ℂ e) (hA.1 a b)
    simpa only [map_mul, map_sum, map_smul, Matrix.coe_reindexAlgEquiv] using this
  · have := congrArg (Matrix.reindexAlgEquiv ℂ ℂ e) hA.2
    simpa only [map_one, map_sum, map_smul, Matrix.coe_reindexAlgEquiv] using this

/-- Linear independence of slices is kept by reindexing the matrix indices. -/
theorem linearIndependent_reindex {ι n n' : Type} [Fintype n] [Fintype n'] (e : n ≃ n') {A : ι → Matrix n n ℂ}
    (hA : LinearIndependent ℂ A) : LinearIndependent ℂ (fun a => Matrix.reindex e e (A a)) :=
  hA.map' (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap (LinearEquiv.ker _)

/-! ### The slices of the centre of the cell in the coordinates of its range -/

/-- The slices of two codes with projection `1`, linearly independent, with algebraic entries and with the same
channel, have equally many coordinates: both counts are the rank of the Gram matrix of the channel. -/
theorem card_eq_of_channel {ι κ n m : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype n]
    [Fintype m] {A : ι → Matrix n m ℂ} {B : κ → Matrix n m ℂ} (hA : LinearIndependent ℂ A)
    (hB : LinearIndependent ℂ B) (h : ∀ X, ∑ i, A i * X * (A i)ᴴ = ∑ i, B i * X * (B i)ᴴ) :
    Fintype.card ι = Fintype.card κ := by
  classical
  have hS : Matrix.Kraus.stack A * (Matrix.Kraus.stack A)ᴴ = Matrix.Kraus.stack B * (Matrix.Kraus.stack B)ᴴ := by
    ext ⟨a, k⟩ ⟨b, c⟩
    have := congrFun (congrFun (h (Matrix.single k c 1)) a) b
    have e1 := Matrix.Kraus.channel_apply A (Matrix.single k c 1) a b
    have e2 := Matrix.Kraus.channel_apply B (Matrix.single k c 1) a b
    simp only [Matrix.Kraus.channel] at e1 e2
    rw [e1, e2] at this
    simpa [Matrix.single_apply, ite_and] using this
  open ComplexOrder in
  have rk : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] {F : τ → Matrix n m ℂ}, LinearIndependent ℂ F →
      (Matrix.Kraus.stack F * (Matrix.Kraus.stack F)ᴴ).rank = Fintype.card τ := by
    intro τ _ _ F hF
    rw [Matrix.rank_self_mul_conjTranspose, ← Matrix.rank_conjTranspose_mul_self]
    exact Matrix.rank_of_isUnit _ (Matrix.Kraus.isUnit_gram hF)
  rw [← rk hA, hS, rk hB]

/-- **A unitary isomorphism of codes from slices with the same channel** (Kraus unitary freedom,
`Matrix.Kraus.kraus_unitary_freedom_alg`): linearly independent slices with algebraic entries of two codes with
projection `1`, with the same channel, give a unitary isomorphism of the codes. -/
theorem exists_codeUnitaryIso_of_channel {K K' : Codes.FrobCode} {n : Type} [Fintype n] [DecidableEq n]
    (hP : K.P = 1) (hP' : K'.P = 1) {A : K.H → Matrix n n ℂ} {B : K'.H → Matrix n n ℂ} (hA : CodeSliceRep K A)
    (hB : CodeSliceRep K' B) (hAi : LinearIndependent ℂ A) (hBi : LinearIndependent ℂ B)
    (hAalg : ∀ i a b, IsAlgebraic ℚ (A i a b)) (hBalg : ∀ i a b, IsAlgebraic ℚ (B i a b))
    (h : ∀ X, ∑ i, A i * X * (A i)ᴴ = ∑ i, B i * X * (B i)ᴴ) :
    ∃ V : CodeUnitaryIso K K', ∀ b, B b = ∑ a, star (V.V b a) • A a := by
  classical
  let e : K.H ≃ K'.H := Fintype.equivOfCardEq (card_eq_of_channel hAi hBi h)
  have h' : ∀ X, ∑ i, A i * X * (A i)ᴴ = ∑ i, B (e i) * X * (B (e i))ᴴ := fun X => by
    rw [h X]
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  obtain ⟨U, hU, hU', halg, hBU⟩ :=
    Matrix.Kraus.kraus_unitary_freedom_alg hAi h' hAalg (fun i a b => hBalg (e i) a b)
  have hBU' : ∀ b, B b = ∑ a, U.submatrix e.symm id b a • A a := fun b => by
    rw [← e.apply_symm_apply b, hBU]
    simp
  have h1 : (U.submatrix e.symm id)ᴴ * U.submatrix e.symm id = 1 := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hU, Matrix.submatrix_id_id]
  have h2 : U.submatrix e.symm id * (U.submatrix e.symm id)ᴴ = 1 := by
    rw [Matrix.conjTranspose_submatrix, show (id : K.H → K.H) = ⇑(Equiv.refl K.H) from rfl,
      Matrix.submatrix_mul_equiv, hU', Matrix.submatrix_one_equiv]
  refine ⟨codeUnitaryIsoOfSlices hP hP' hA hB hAi (U.submatrix e.symm id) h1 h2 (fun i j => halg _ _) hBU', ?_⟩
  intro b
  rw [hBU' b]
  exact Finset.sum_congr rfl fun a _ => by
    show _ = star (star (U.submatrix e.symm id b a)) • A a
    rw [star_star]

/-- **A unitary isomorphism of codes from slices with the same channel** (`exists_codeUnitaryIso_of_channel`). -/
theorem nonempty_codeUnitaryIso_of_channel {K K' : Codes.FrobCode} {n : Type} [Fintype n] [DecidableEq n]
    (hP : K.P = 1) (hP' : K'.P = 1) {A : K.H → Matrix n n ℂ} {B : K'.H → Matrix n n ℂ} (hA : CodeSliceRep K A)
    (hB : CodeSliceRep K' B) (hAi : LinearIndependent ℂ A) (hBi : LinearIndependent ℂ B)
    (hAalg : ∀ i a b, IsAlgebraic ℚ (A i a b)) (hBalg : ∀ i a b, IsAlgebraic ℚ (B i a b))
    (h : ∀ X, ∑ i, A i * X * (A i)ᴴ = ∑ i, B i * X * (B i)ᴴ) : Nonempty (CodeUnitaryIso K K') :=
  let ⟨V, _⟩ := exists_codeUnitaryIso_of_channel hP hP' hA hB hAi hBi hAalg hBalg h
  ⟨V⟩


/-- **A family on the range is recovered from its slices**: if `T` keeps the range law of `E` (`E` an isometry onto
the range), then `T_v = Σ_a conj(E_{va}) A_a` for the slices `A_a = Σ_w E_{wa} T_w`. -/
theorem word_eq_sum_slices {R : Type*} [Ring R] [Algebra ℂ R] {W Z : Type} [Fintype W] [Fintype Z] (T : W → R)
    (E : Matrix W Z ℂ) (hT : ∀ v, ∑ w, (E * Eᴴ) w v • T w = T v) (v : W) :
    T v = ∑ a, star (E v a) • ∑ w, E w a • T w := by
  rw [← hT v]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]

/-! ### The slices of the centre of the cell in the coordinates of its range -/

/-- The isometry onto the range of a code of the cell carries the product of the code on its range to the product
of the code at its opened word, when the product at the opened word reads as the product of the code. -/
theorem cellWordCode_embR_mul {U e mu u} (K : RNatCell.CellWordCode Y U e mu u)
    (hm : K.embᴴ * K.mulW * (K.emb ⊗ₖ K.emb) = K.code.m) :
    K.embR * K.codeR.m = K.mulW * (K.embR ⊗ₖ K.embR) := by
  have h1 : K.mulW = K.emb * K.code.m * (K.embᴴ ⊗ₖ K.embᴴ) := by
    rw [← hm]
    simp only [← Matrix.mul_assoc]
    rw [K.emb_coiso, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, K.emb_coiso,
      Matrix.one_kronecker_one, Matrix.mul_one]
  show K.emb * K.rangeIso * (K.rangeIsoᴴ * K.code.m * (K.rangeIso ⊗ₖ K.rangeIso)) =
    K.mulW * ((K.emb * K.rangeIso) ⊗ₖ (K.emb * K.rangeIso))
  rw [h1, Matrix.mul_assoc (K.emb * K.code.m), ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc K.embᴴ, K.emb_iso,
    Matrix.one_mul]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc K.emb K.rangeIso, K.rangeIso_range, Matrix.mul_assoc K.emb K.code.P, K.code.supp.output]

/-- The isometry onto the range of a code of the cell carries the unit of the code on its range to the unit of the
code at its opened word. -/
theorem cellWordCode_embR_unit {U e mu u} (K : RNatCell.CellWordCode Y U e mu u) :
    K.embR * K.codeR.η = K.unitW := by
  show K.emb * K.rangeIso * (K.rangeIsoᴴ * K.code.η) = K.unitW
  rw [← Matrix.mul_assoc, Matrix.mul_assoc K.emb, K.rangeIso_range, Matrix.mul_assoc, K.code.supp.unitSupport, ← K.unitEq,
    ← Matrix.mul_assoc, K.emb_coiso, Matrix.one_mul]

/-- **The slices of the centre of the cell** (Lemma 15.17(b), in the coordinates of the range of the code of the
centre): the head action of the centre at the scale `κ` read through the isometry onto the range,
`A_a = Σ_w ι_{wa} T_w`. -/
noncomputable def cellCentreSlices (a : (RNatCell.zWordCode Y).codeR.H) : Matrix (Fin q) (Fin q) ℂ :=
  ∑ w, (RNatCell.zWordCode Y).embR w a •
    RNatCell.centreTurnAct Y (RNatCell.centreKappa Y) (RNatCell.zWordCode Y).eOf w

/-- **The slices of the centre of the cell conjugated by the unitary of a kept grade** (the right shore). -/
noncomputable def cellCentreSlicesConj (g : Charged.KeptGrade period) (a : (RNatCell.zWordCode Y).codeR.H) :
    Matrix (Fin q) (Fin q) ℂ :=
  ∑ w, (RNatCell.zWordCode Y).embR w a •
    Codes.conjAct (srcMat D g) (RNatCell.centreTurnAct Y (RNatCell.centreKappa Y) (RNatCell.zWordCode Y).eOf) w

/-- The product of the code of the centre at its opened word reads as the product of the code. -/
theorem zWordCode_embR_mul :
    (RNatCell.zWordCode Y).embR * (RNatCell.zWordCode Y).codeR.m =
      (RNatCell.zWordCode Y).mulW * ((RNatCell.zWordCode Y).embR ⊗ₖ (RNatCell.zWordCode Y).embR) :=
  cellWordCode_embR_mul Y _ ((RNatCell.zWordCode Y).mulEq (RNatCell.centreLetterDataOld Y).hpass)

/-- **The slices of the centre of the cell are slices of the code of the centre on its range**: multiplicative for
its product, its unit acting as the identity (Lemma 15.17(b), `RNatCell.centreHead_ownProduct`). -/
theorem cellCentreSlices_rep : CodeSliceRep (RNatCell.zWordCode Y).codeR (cellCentreSlices Y) :=
  codeSliceRep_of_word _ _ _ _ _ (zWordCode_embR_mul Y) (cellWordCode_embR_unit Y _)
    (RNatCell.centreTurnAct_mul_kappa Y) (RNatCell.centreTurnAct_unit_kappa Y)

/-- The conjugated slices of the centre of the cell are slices of the code of the centre on its range. -/
theorem cellCentreSlicesConj_rep (g : Charged.KeptGrade period) :
    CodeSliceRep (RNatCell.zWordCode Y).codeR (cellCentreSlicesConj Y g) :=
  codeSliceRep_of_word _ _ _ _ _ (zWordCode_embR_mul Y) (cellWordCode_embR_unit Y _)
    (RNatCell.conjAct_centreTurnAct_mul Y g) (RNatCell.conjAct_centreTurnAct_unit Y g)

/-- **The head action of the centre is recovered from its slices**: `T_w = Σ_a conj(ι_{wa}) A_a`. -/
theorem centreTurnAct_eq_slices : ∀ w,
    RNatCell.centreTurnAct Y (RNatCell.centreKappa Y) (RNatCell.zWordCode Y).eOf w =
      ∑ a, star ((RNatCell.zWordCode Y).embR w a) • cellCentreSlices Y a :=
  word_eq_sum_slices _ _ (RNatCell.centreTurnAct_range (RNatCell.zWordCode Y) (RNatCell.centreKappa Y))

/-- The conjugated head action of the centre is recovered from its slices. -/
theorem conjAct_centreTurnAct_eq_slices (g : Charged.KeptGrade period) : ∀ w,
    Codes.conjAct (srcMat D g) (RNatCell.centreTurnAct Y (RNatCell.centreKappa Y) (RNatCell.zWordCode Y).eOf) w =
      ∑ a, star ((RNatCell.zWordCode Y).embR w a) • cellCentreSlicesConj Y g a :=
  word_eq_sum_slices _ _ (RNatCell.conjAct_centreTurnAct_range Y g)

/-- **The code of the bundle of the centre at the cell** (Lemma 15.67(a)), at the fine code data of the cut of the
cell. -/
def centreBundleCode {pc : (shoreFamily Y.M).Tup bundleSort → ℂ} (hpc : IsPlace Y.M bundleSort pc) :
    Codes.FrobCode :=
  (centreWithProduct Y.M Y.xfer Y.roots Y.conj Y.keep Y.positive Y.d.conjMirror hpc).code

end SymPlGH.Paper.Section15Steps
