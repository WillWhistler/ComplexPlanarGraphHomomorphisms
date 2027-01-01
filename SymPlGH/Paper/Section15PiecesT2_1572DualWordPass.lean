module

public import SymPlGH.Paper.Section15PiecesT2_1572Along
public import SymPlGH.Paper.Section15PiecesT3_1572

/-!
# Lemma 15.75 (T2): the passage through a piece of a lift given by its passage through the doubled wire

The products over `𝒩` of the lifts (the lifts of words of bundles) pass the pieces as the lifts of single bundles do:
everything about the passage through a piece uses only the carrier of the lift (the passage of `𝒩` through it), its
passage `ρ` through the doubled wire `Vᵛ V`, unitary, and the rule `(15.relrule)` for the projections of the pieces.

* `PassDatum`: **a lift with its passage through the doubled wire**; `PassDatum.ofBundle`: the lift of one bundle;
* `datumPiecePass`: the passage `R_{X,Y} = (1 ⊗ ρ)(X^♮ ⊗_𝒩 G)` through the piece of a label; `datumPiecePass_unitary`,
  `datumPiecePass_ranges`, `datumPiecePass_intertwine_left`; `datumPiecePass_ofBundle`: it is `piecePass` for one bundle.

Paper: Lemma 15.73 (T0a); Lemma 15.75, the proof, *properties* (ii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **A lift with its passage through the doubled wire**: the coordinates `Y` of `X̲` (the lift is `𝒩 ⊗ Y`), the
carrier of `X̲` (the passage of `𝒩` through it), and the passage `ρ : X̲ ⊗ Vᵛ V → Vᵛ V ⊗ X̲`, unitary, which commutes
with the projection of every piece placed after the lift ((15.relrule)). -/
structure PassDatum where
  Y : Type
  [fin : Fintype Y]
  [dec : DecidableEq Y]
  V : (Fp).Carrier Y
  ρ : Matrix (DW × Y) (Y × DW) ℂ
  iso : ρᴴ * ρ = 1
  coiso : ρ * ρᴴ = 1
  rel : ∀ x : Cs.X pieceSort, liftStrandPass (k := k) ρ *
      afterCarrier (R.carrierPass V) (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
    (pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ (1 : Matrix Y Y ℂ)) * liftStrandPass (k := k) ρ

attribute [instance] PassDatum.fin PassDatum.dec

/-- **The lift of one bundle** with its passage through the doubled wire. -/
def PassDatum.ofBundle (B : LiftObj M xfer roots conj keep positive d hpc) :
    PassDatum M xfer roots conj keep positive d lxfer hpc R where
  Y := B.L
  V := bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B
  ρ := bundlePassB M xfer roots conj keep positive d B [false, true]
  iso := (bundlePassB_unitary M xfer roots conj keep positive d B [false, true]).1
  coiso := (bundlePassB_unitary M xfer roots conj keep positive d B [false, true]).2
  rel x := liftDoubledPass_mul_liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x

variable {M xfer roots conj keep positive d lxfer hpc R}

/-- **The passage of a lift through a piece** (Lemma 15.73 (T0a)): the passage through the doubled wire after the
projection of `X^♮ ⊗_𝒩 Y`. -/
def datumPiecePass (X : PassDatum M xfer roots conj keep positive d lxfer hpc R) (x : Cs.X pieceSort) :
    Matrix ((Fin k × DW) × X.Y) ((Fin k × X.Y) × DW) ℂ :=
  liftStrandPass (k := k) X.ρ *
    afterCarrier (R.carrierPass X.V) (pieceProj M xfer roots conj keep positive d lxfer hpc R x)

/-- For the lift of one bundle the passage through a piece is `piecePass`. -/
theorem datumPiecePass_ofBundle (B : LiftObj M xfer roots conj keep positive d hpc) (x : Cs.X pieceSort) :
    datumPiecePass (PassDatum.ofBundle M xfer roots conj keep positive d lxfer hpc R B) x =
      piecePass M xfer roots conj keep positive d lxfer hpc R B x := rfl

variable (X : PassDatum M xfer roots conj keep positive d lxfer hpc R) (x : Cs.X pieceSort)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R x

theorem datum_afterCarrier_herm :
    (afterCarrier (R.carrierPass X.V) GG)ᴴ = afterCarrier (R.carrierPass X.V) GG := by
  rw [afterCarrier_conjTranspose, pieceProj_herm]

theorem datum_afterCarrier_idem :
    afterCarrier (R.carrierPass X.V) GG * afterCarrier (R.carrierPass X.V) GG = afterCarrier (R.carrierPass X.V) GG := by
  rw [afterCarrier_mul _ (R.carrierPass_unitary _).2, pieceProj_idem]

/-- **The passage of a lift through a piece is a partial isometry** from `X^♮ ⊗_𝒩 Y` onto `Y ⊗_𝒩 X^♮`. -/
theorem datumPiecePass_unitary :
    (datumPiecePass X x)ᴴ * datumPiecePass X x = afterCarrier (R.carrierPass X.V) GG ∧
      datumPiecePass X x * (datumPiecePass X x)ᴴ = GG ⊗ₖ (1 : Matrix X.Y X.Y ℂ) := by
  have hQ := liftStrandPass_unitary (k := k) X.ρ X.iso X.coiso
  have hc := X.rel x
  have hh := datum_afterCarrier_herm X x
  have hi := datum_afterCarrier_idem X x
  unfold datumPiecePass
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, hh, Matrix.mul_assoc, ← Matrix.mul_assoc (liftStrandPass X.ρ)ᴴ, hQ.1, Matrix.one_mul, hi]
  · rw [Matrix.conjTranspose_mul, hh, Matrix.mul_assoc, ← Matrix.mul_assoc (afterCarrier _ _), hi, ← Matrix.mul_assoc, hc,
      Matrix.mul_assoc, hQ.2, Matrix.mul_one]

/-- **The passage through a piece lands in `Y ⊗_𝒩 X^♮`** and vanishes off `X^♮ ⊗_𝒩 Y`. -/
theorem datumPiecePass_ranges :
    (GG ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) * datumPiecePass X x = datumPiecePass X x ∧
      datumPiecePass X x * afterCarrier (R.carrierPass X.V) GG = datumPiecePass X x := by
  have hc := X.rel x
  have hi := datum_afterCarrier_idem X x
  unfold datumPiecePass
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, hi]
  · rw [Matrix.mul_assoc, hi]

/-- **The passage through a piece commutes with the left action of `𝒩`** (Lemma 15.73 (T0a)). -/
theorem datumPiecePass_intertwine_left (z : Fin k → ℂ) :
    datumPiecePass X x * ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) * datumPiecePass X x := by
  have hQ := liftStrandPass_unitary (k := k) X.ρ X.iso X.coiso
  have hc := X.rel x
  have hL : liftStrandPass (k := k) X.ρ * ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ
      (1 : Matrix DW DW ℂ)) = (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) *
        liftStrandPass (k := k) X.ρ := by
    unfold numLeft
    rw [liftStrandPass_mul_kron, kron_mul_liftStrandPass, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
      Matrix.mul_one, Matrix.one_mul]
  have h2 : (GG ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) * (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ
      (1 : Matrix X.Y X.Y ℂ)) = (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) *
        (GG ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, numLeft_pieceProj_comm]
  have h1 : afterCarrier (R.carrierPass X.V) GG =
      (liftStrandPass (k := k) X.ρ)ᴴ * (GG ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) * liftStrandPass (k := k) X.ρ := by
    rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, hQ.1, Matrix.one_mul]
  have hL' : (liftStrandPass (k := k) X.ρ)ᴴ * (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ
      (1 : Matrix X.Y X.Y ℂ)) = ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) *
        (liftStrandPass (k := k) X.ρ)ᴴ := by
    calc (liftStrandPass (k := k) X.ρ)ᴴ * (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ
          (1 : Matrix X.Y X.Y ℂ))
        = (liftStrandPass (k := k) X.ρ)ᴴ * (numLeft M xfer roots conj keep positive d lxfer hpc R z ⊗ₖ
          (1 : Matrix X.Y X.Y ℂ)) * (liftStrandPass (k := k) X.ρ * (liftStrandPass (k := k) X.ρ)ᴴ) := by
          rw [hQ.2, Matrix.mul_one]
      _ = (liftStrandPass (k := k) X.ρ)ᴴ * (liftStrandPass (k := k) X.ρ *
          ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ))) *
            (liftStrandPass (k := k) X.ρ)ᴴ := by
          rw [hL]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc, hQ.1, Matrix.one_mul]
  have hP : afterCarrier (R.carrierPass X.V) GG * ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ
      (1 : Matrix DW DW ℂ)) = ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) *
        afterCarrier (R.carrierPass X.V) GG := by
    rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, hL, ← Matrix.mul_assoc (GG ⊗ₖ _), h2, Matrix.mul_assoc,
      ← Matrix.mul_assoc (liftStrandPass X.ρ)ᴴ, hL']
    simp only [Matrix.mul_assoc]
  unfold datumPiecePass
  rw [Matrix.mul_assoc, hP, ← Matrix.mul_assoc, hL, Matrix.mul_assoc]

/-! ### Products over `𝒩` of lifts -/

section Tensor

variable {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- **The passage of a product of two lifts through the doubled wire**, factor by factor ((L1)):
`X̲₁ X̲₂ Vᵛ V → X̲₁ Vᵛ V X̲₂ → Vᵛ V X̲₁ X̲₂`. -/
def dwTensorPass (ρ₁ : Matrix (DW × Y₁) (Y₁ × DW) ℂ) (ρ₂ : Matrix (DW × Y₂) (Y₂ × DW) ℂ) :
    Matrix (DW × (Y₁ × Y₂)) ((Y₁ × Y₂) × DW) ℂ :=
  (ρ₁ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
    ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ ρ₂).submatrix id (Equiv.prodAssoc _ _ _)

theorem kronOne_isometry_left {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z : Type) [Fintype Z]
    [DecidableEq Z] {ρ : Matrix A B ℂ} (h : ρᴴ * ρ = 1) :
    (ρ ⊗ₖ (1 : Matrix Z Z ℂ))ᴴ * (ρ ⊗ₖ (1 : Matrix Z Z ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, h, Matrix.one_mul,
    Matrix.one_kronecker_one]

theorem oneKron_isometry_right {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z : Type) [Fintype Z]
    [DecidableEq Z] {ρ : Matrix A B ℂ} (h : ρᴴ * ρ = 1) :
    ((1 : Matrix Z Z ℂ) ⊗ₖ ρ)ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ ρ) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, h, Matrix.one_mul,
    Matrix.one_kronecker_one]

theorem dwTensorPass_unitary {ρ₁ : Matrix (DW × Y₁) (Y₁ × DW) ℂ} {ρ₂ : Matrix (DW × Y₂) (Y₂ × DW) ℂ}
    (h₁ : ρ₁ᴴ * ρ₁ = 1 ∧ ρ₁ * ρ₁ᴴ = 1) (h₂ : ρ₂ᴴ * ρ₂ = 1 ∧ ρ₂ * ρ₂ᴴ = 1) :
    (dwTensorPass ρ₁ ρ₂)ᴴ * dwTensorPass ρ₁ ρ₂ = 1 ∧ dwTensorPass ρ₁ ρ₂ * (dwTensorPass ρ₁ ρ₂)ᴴ = 1 := by
  have k1 := kronOne_isometry_left Y₂ h₁.1
  have k2 : (ρ₁ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * (ρ₁ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, h₁.2, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have k3 := oneKron_isometry_right Y₁ h₂.1
  have k4 : ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ ρ₂) * ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ ρ₂)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, h₂.2, Matrix.one_mul,
      Matrix.one_kronecker_one]
  unfold dwTensorPass
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_submatrix, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((ρ₁ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))ᴴ.submatrix _ _)]
    erw [Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc DW Y₁ Y₂).symm _, k1, Matrix.submatrix_one_equiv, Matrix.one_mul]
    erw [Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _, k3]
    exact Matrix.submatrix_one_equiv _
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_submatrix, Matrix.mul_assoc,
      ← Matrix.mul_assoc (((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ ρ₂).submatrix _ _)]
    erw [Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc Y₁ Y₂ DW) _, k4, Matrix.submatrix_id_id, Matrix.one_mul]
    erw [Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc Y₁ DW Y₂).symm _, k2]
    exact Matrix.submatrix_one_equiv _

end Tensor

/-! ### The product of two lifts as a lift with its passage -/

section TensorDatum

variable (X₁ X₂ : PassDatum M xfer roots conj keep positive d lxfer hpc R)

/-- The coordinates of `X^♮_1 ⊗_𝒩 X^♮_2` split after the first factor. -/
def tensorSrcSplit : (Fin k × X₁.Y) × (X₂.Y × DW) ≃ (Fin k × (X₁.Y × X₂.Y)) × DW where
  toFun p := ((p.1.1, (p.1.2, p.2.1)), p.2.2)
  invFun p := ((p.1.1, p.1.2.1), (p.1.2.2, p.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The passage of a product of two lifts, factor by factor**, read on the split coordinates:
`R_{X₁X₂,Y} = (R_{X₁,Y} ⊗ 1)(1_{X₁} ⊗_𝒩 R_{X₂,Y})` on the passages through the doubled wire. -/
theorem liftStrandPass_dwTensorPass_split :
    (liftStrandPass (k := k) (dwTensorPass X₁.ρ X₂.ρ)).submatrix (Equiv.prodAssoc _ _ _) (tensorSrcSplit X₁ X₂) =
      (liftStrandPass (k := k) X₁.ρ ⊗ₖ (1 : Matrix X₂.Y X₂.Y ℂ)).submatrix id (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix (Fin k × X₁.Y) (Fin k × X₁.Y) ℂ) ⊗ₖ X₂.ρ) := by
  ext ⟨⟨⟨i, w⟩, y₁⟩, y₂⟩ ⟨⟨j, y₁'⟩, ⟨y₂', w'⟩⟩
  simp only [liftStrandPass, dwTensorPass, tensorSrcSplit, Matrix.submatrix_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Equiv.coe_fn_mk, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  simp only [ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem kron_one_prod_submatrix (G : Matrix (Fin k × DW) (Fin k × DW) ℂ) :
    (G ⊗ₖ (1 : Matrix (X₁.Y × X₂.Y) (X₁.Y × X₂.Y) ℂ)).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      (G ⊗ₖ (1 : Matrix X₁.Y X₁.Y ℂ)) ⊗ₖ (1 : Matrix X₂.Y X₂.Y ℂ) := by
  ext ⟨⟨p, a⟩, b⟩ ⟨⟨p', a'⟩, b'⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_and]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]

/-- **The product over `𝒩` of two lifts with their passages through the doubled wire.** -/
def PassDatum.tensor : PassDatum M xfer roots conj keep positive d lxfer hpc R where
  Y := X₁.Y × X₂.Y
  V := X₁.V.tensor X₂.V
  ρ := dwTensorPass X₁.ρ X₂.ρ
  iso := (dwTensorPass_unitary ⟨X₁.iso, X₁.coiso⟩ ⟨X₂.iso, X₂.coiso⟩).1
  coiso := (dwTensorPass_unitary ⟨X₁.iso, X₁.coiso⟩ ⟨X₂.iso, X₂.coiso⟩).2
  rel x := by
    set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x with hG
    set c₁ := R.carrierPass X₁.V
    set c₂ := R.carrierPass X₂.V
    have hc : R.carrierPass (X₁.V.tensor X₂.V) = passComp c₁ c₂ := by
      rw [carrierPass_tensor R X₁.V X₂.V, passComp_eq_successive]
    -- the projection after the product, read on the split coordinates
    have hA : (afterCarrier (R.carrierPass (X₁.V.tensor X₂.V)) G).submatrix (tensorSrcSplit X₁ X₂) (tensorSrcSplit X₁ X₂) =
        carriedPast M xfer roots conj keep positive d lxfer hpc R X₁.V
          ((afterCarrier c₂ G).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) := by
      rw [hc]
      exact (passOver_passOver c₁ c₂ G).symm
    have hc₁ : c₁ᴴ * c₁ = 1 := (R.carrierPass_unitary X₁.V).1
    have hT2 : carriedPast M xfer roots conj keep positive d lxfer hpc R X₁.V
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X₂.ρ) = (1 : Matrix (Fin k × X₁.Y) (Fin k × X₁.Y) ℂ) ⊗ₖ X₂.ρ := by
      rw [carriedPast_kron, Matrix.one_kronecker_one, Matrix.mul_one, hc₁]
    have hL2 : (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X₂.ρ =
        (liftStrandPass (k := k) X₂.ρ).submatrix (Equiv.prodAssoc (Fin k) DW X₂.Y).symm
          (Equiv.prodAssoc (Fin k) X₂.Y DW).symm := by
      ext ⟨i, w, y⟩ ⟨j, y', w'⟩
      simp [liftStrandPass, Matrix.kroneckerMap_apply]
    have hstep2 : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X₂.ρ) *
        (afterCarrier c₂ G).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
        (G ⊗ₖ (1 : Matrix X₂.Y X₂.Y ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X₂.ρ) := by
      rw [hL2, Matrix.submatrix_mul_equiv (liftStrandPass (k := k) X₂.ρ) (afterCarrier c₂ G)
        (Equiv.prodAssoc (Fin k) DW X₂.Y).symm (Equiv.prodAssoc (Fin k) X₂.Y DW).symm
        (Equiv.prodAssoc (Fin k) X₂.Y DW).symm, X₂.rel x,
        ← Matrix.submatrix_mul_equiv (G ⊗ₖ (1 : Matrix X₂.Y X₂.Y ℂ)) (liftStrandPass (k := k) X₂.ρ)
        (Equiv.prodAssoc (Fin k) DW X₂.Y).symm (Equiv.prodAssoc (Fin k) DW X₂.Y).symm
        (Equiv.prodAssoc (Fin k) X₂.Y DW).symm]
    have hstep1 : (liftStrandPass (k := k) X₁.ρ ⊗ₖ (1 : Matrix X₂.Y X₂.Y ℂ)).submatrix id (Equiv.prodAssoc _ _ _).symm *
        (carriedPast M xfer roots conj keep positive d lxfer hpc R X₁.V G ⊗ₖ (1 : Matrix X₂.Y X₂.Y ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
        ((G ⊗ₖ (1 : Matrix X₁.Y X₁.Y ℂ)) ⊗ₖ (1 : Matrix X₂.Y X₂.Y ℂ)) *
          (liftStrandPass (k := k) X₁.ρ ⊗ₖ (1 : Matrix X₂.Y X₂.Y ℂ)).submatrix id (Equiv.prodAssoc _ _ _).symm := by
      rw [Matrix.submatrix_mul_equiv, kronOne_mul_kronOne]
      have := X₁.rel x
      change liftStrandPass (k := k) X₁.ρ * carriedPast M xfer roots conj keep positive d lxfer hpc R X₁.V G = _ at this
      rw [this, ← kronOne_mul_kronOne]
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, id]
      rfl
    have key : (liftStrandPass (k := k) (dwTensorPass X₁.ρ X₂.ρ) *
        afterCarrier (R.carrierPass (X₁.V.tensor X₂.V)) G).submatrix (Equiv.prodAssoc (Fin k × DW) X₁.Y X₂.Y)
          (tensorSrcSplit X₁ X₂) =
        ((G ⊗ₖ (1 : Matrix (X₁.Y × X₂.Y) (X₁.Y × X₂.Y) ℂ)) * liftStrandPass (k := k) (dwTensorPass X₁.ρ X₂.ρ)).submatrix
          (Equiv.prodAssoc (Fin k × DW) X₁.Y X₂.Y) (tensorSrcSplit X₁ X₂) := by
      rw [← Matrix.submatrix_mul_equiv _ _ _ (tensorSrcSplit X₁ X₂),
        ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k × DW) X₁.Y X₂.Y), hA, kron_one_prod_submatrix,
        liftStrandPass_dwTensorPass_split, Matrix.mul_assoc, ← hT2, ← carriedPast_mul, hstep2, carriedPast_mul, hT2,
        carriedPast_kron_assoc, ← Matrix.mul_assoc, hstep1, Matrix.mul_assoc]
    ext i j
    simpa using congrFun (congrFun key ((Equiv.prodAssoc (Fin k × DW) X₁.Y X₂.Y).symm i)) ((tensorSrcSplit X₁ X₂).symm j)

end TensorDatum

/-! ### The lifts of words -/

section Word

/-- **The passage of a word of bundles through the doubled wire**, letter by letter ((L1)); the empty word passes
trivially. -/
def wordDWPass : ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
    Matrix (DW × wordL M xfer roots conj keep positive d hpc U) (wordL M xfer roots conj keep positive d hpc U × DW) ℂ
  | [] => Matrix.of fun p r => if p.1 = r.2 then 1 else 0
  | B :: U => dwTensorPass (bundlePassB M xfer roots conj keep positive d B [false, true]) (wordDWPass U)

theorem wordDWPass_laws : ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
    (wordDWPass U)ᴴ * wordDWPass U = 1 ∧
    wordDWPass U * (wordDWPass U)ᴴ = 1 ∧
    ∀ x : Cs.X pieceSort, liftStrandPass (k := k) (wordDWPass U) *
        afterCarrier (R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U))
          (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x ⊗ₖ
          (1 : Matrix (wordL M xfer roots conj keep positive d hpc U) (wordL M xfer roots conj keep positive d hpc U) ℂ)) *
        liftStrandPass (k := k) (wordDWPass U)
  | [] => by
    have hU : Fintype.card (wordL M xfer roots conj keep positive d hpc []) = 1 := rfl
    refine ⟨?_, ?_, fun x => ?_⟩
    · ext ⟨⟨⟩, w⟩ ⟨⟨⟩, w'⟩
      rcases eq_or_ne w w' with hw | hw
      · subst hw; simp [wordDWPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, hU]
      · simp [wordDWPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, hw, hw.symm]
    · ext ⟨w, ⟨⟩⟩ ⟨w', ⟨⟩⟩
      rcases eq_or_ne w w' with hw | hw
      · subst hw; simp [wordDWPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, hU]
      · simp [wordDWPass, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, hw, hw.symm]
    · have hnil := carrierPass_jointLeg_nil M xfer roots conj keep positive d lxfer hpc
        (partCFamily M xfer roots conj keep positive d hpc) R
      have hnil' : R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc []) = passNil := hnil
      rw [hnil']
      ext ⟨⟨i, w⟩, ⟨⟩⟩ ⟨⟨j, ⟨⟩⟩, w'⟩
      simp [wordDWPass, liftStrandPass, afterCarrier_apply, passNil, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, Matrix.one_apply, hU]
  | B :: U => by
    obtain ⟨h1, h2, h3⟩ := wordDWPass_laws U
    let X₂ : PassDatum M xfer roots conj keep positive d lxfer hpc R :=
      { Y := wordL M xfer roots conj keep positive d hpc U
        V := liftWordCarrier M xfer roots conj keep positive d lxfer hpc U
        ρ := wordDWPass U
        iso := h1
        coiso := h2
        rel := h3 }
    let X := PassDatum.tensor (PassDatum.ofBundle M xfer roots conj keep positive d lxfer hpc R B) X₂
    exact ⟨X.iso, X.coiso, X.rel⟩

variable (M xfer roots conj keep positive d lxfer hpc R) in
/-- **The lift of a word of bundles** (the product over `𝒩` of the lifts of its letters) with its passage through the
doubled wire. -/
abbrev PassDatum.ofWord (U : List (LiftObj M xfer roots conj keep positive d hpc)) :
    PassDatum M xfer roots conj keep positive d lxfer hpc R where
  Y := wordL M xfer roots conj keep positive d hpc U
  V := liftWordCarrier M xfer roots conj keep positive d lxfer hpc U
  ρ := wordDWPass U
  iso := (wordDWPass_laws (R := R) U).1
  coiso := (wordDWPass_laws (R := R) U).2.1
  rel := (wordDWPass_laws (R := R) U).2.2

end Word

end SymPlGH.Paper.Section15Steps
