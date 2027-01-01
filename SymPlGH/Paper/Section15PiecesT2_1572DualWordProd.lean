module

public import SymPlGH.Paper.Section15PiecesT2_1572DualWordCross
public import SymPlGH.Paper.Section15PiecesChartStringNatural

/-!
# Lemma 15.75 (T2b) (ii): the passage of a product of two lifts through a piece, factor by factor

For lifts with their passages through the doubled wire (`PassDatum`), the product over `𝒩` passes a piece factor by
factor ((L2)): `R_{X₁X₂,Y} = (R_{X₁,Y} ⊗ 1)(1_{X₁} ⊗_𝒩 R_{X₂,Y})`; and the passage of a lift whose passage through the
doubled wire is a map of carriers carries the right action of `𝒩` across, so that it commutes with every left-linear
map placed after the wires.

* `datumPiecePass_tensor_split`: **the passage of a product through a piece, factor by factor**;
* `datumPiecePass_rightAct`, `datumPiecePass_interchange`: the passage through a piece carries the right action and
  commutes with the left-linear maps after the wires.

Paper: Lemma 15.75, the proof, *properties* (ii) ((L2)); Lemma 15.73 (T0a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15Steps.StrandPass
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "wC" => wordCross M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bWC" => bundleWordCross M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "wA" => wordAppend M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρD" Z:max => bundlePassB M xfer roots conj keep positive d Z [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρW" U:max => wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
  (positive := positive) (d := d) (hpc := hpc) U

local notation "DW" => strType q [false, true]


set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cD" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => carriedPast M xfer roots conj keep positive d lxfer hpc R

section Piece

variable {M xfer roots conj keep positive d lxfer hpc R}

/-- **The passage of a product of two lifts through a piece, factor by factor** ((L2)):
`R_{X₁X₂,Y} = (R_{X₁,Y} ⊗ 1)(1_{X₁} ⊗_𝒩 R_{X₂,Y})`, read on the split coordinates. -/
theorem datumPiecePass_tensor_split (X₁ X₂ : PassDatum M xfer roots conj keep positive d lxfer hpc R)
    (x : Cs.X pieceSort) :
    (datumPiecePass (X₁.tensor X₂) x).submatrix (Equiv.prodAssoc (Fin k × DW) X₁.Y X₂.Y) (tensorSrcSplit X₁ X₂) =
      (datumPiecePass X₁ x ⊗ₖ (1 : Matrix X₂.Y X₂.Y ℂ)).submatrix id (Equiv.prodAssoc (Fin k × X₁.Y) DW X₂.Y).symm *
        CP X₁.V ((datumPiecePass X₂ x).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) := by
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x
  set c₁ := R.carrierPass X₁.V
  set c₂ := R.carrierPass X₂.V
  have hc : R.carrierPass (X₁.V.tensor X₂.V) = passComp c₁ c₂ := by
    rw [carrierPass_tensor R X₁.V X₂.V, passComp_eq_successive]
  have hA : (afterCarrier (R.carrierPass (X₁.V.tensor X₂.V)) G).submatrix (tensorSrcSplit X₁ X₂)
      (tensorSrcSplit X₁ X₂) = CP X₁.V ((afterCarrier c₂ G).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm) := by
    rw [hc]
    exact (passOver_passOver c₁ c₂ G).symm
  have hc₁ : c₁ᴴ * c₁ = 1 := (R.carrierPass_unitary X₁.V).1
  have hT2 : CP X₁.V ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X₂.ρ) = (1 : Matrix (Fin k × X₁.Y) (Fin k × X₁.Y) ℂ) ⊗ₖ X₂.ρ := by
    rw [carriedPast_kron, Matrix.one_kronecker_one, Matrix.mul_one, hc₁]
  have hL2 : (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X₂.ρ =
      (liftStrandPass (k := k) X₂.ρ).submatrix (Equiv.prodAssoc (Fin k) DW X₂.Y).symm
        (Equiv.prodAssoc (Fin k) X₂.Y DW).symm := by
    ext ⟨i, w, y⟩ ⟨j, y', w'⟩
    simp [liftStrandPass, Matrix.kroneckerMap_apply]
  have hR2 : (datumPiecePass X₂ x).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ X₂.ρ) * (afterCarrier c₂ G).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm := by
    rw [hL2]
    unfold datumPiecePass
    rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) X₂.Y DW).symm]
  have hrng := (datumPiecePass_ranges X₂ x).1
  have hG1 : (afterCarrier c₁ G ⊗ₖ (1 : Matrix X₂.Y X₂.Y ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
      (Equiv.prodAssoc _ _ _).symm =
      CP X₁.V ((G ⊗ₖ (1 : Matrix X₂.Y X₂.Y ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) :=
    (carriedPast_kron_assoc M xfer roots conj keep positive d lxfer hpc R X₁.V G _).symm
  have hRG : CP X₁.V ((G ⊗ₖ (1 : Matrix X₂.Y X₂.Y ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
      CP X₁.V ((datumPiecePass X₂ x).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) =
      CP X₁.V ((datumPiecePass X₂ x).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) := by
    rw [← carriedPast_mul, Matrix.submatrix_mul_equiv, hrng]
  -- the left side
  have hl : (datumPiecePass (X₁.tensor X₂) x).submatrix (Equiv.prodAssoc (Fin k × DW) X₁.Y X₂.Y)
      (tensorSrcSplit X₁ X₂) = (liftStrandPass (k := k) X₁.ρ ⊗ₖ (1 : Matrix X₂.Y X₂.Y ℂ)).submatrix id
        (Equiv.prodAssoc _ _ _).symm *
      CP X₁.V ((datumPiecePass X₂ x).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) := by
    unfold datumPiecePass
    rw [← Matrix.submatrix_mul_equiv _ _ _ (tensorSrcSplit X₁ X₂)]
    change (liftStrandPass (k := k) (dwTensorPass X₁.ρ X₂.ρ)).submatrix _ _ *
      (afterCarrier (R.carrierPass (X₁.V.tensor X₂.V)) G).submatrix _ _ = _
    rw [liftStrandPass_dwTensorPass_split, hA, Matrix.mul_assoc, ← hT2, ← carriedPast_mul, ← hR2]
    rfl
  have hR1 : datumPiecePass X₁ x = liftStrandPass (k := k) X₁.ρ * afterCarrier c₁ G := rfl
  rw [hl, hR1, ← kronOne_mul_kronOne,
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k × X₁.Y) DW X₂.Y).symm, hG1, Matrix.mul_assoc, hRG]

/-- **The passage of a lift through a piece carries the right action of `𝒩` across** (Lemma 15.73 (T0a)), for a
lift whose passage through the doubled wire is a map of carriers. -/
theorem datumPiecePass_rightAct (X : PassDatum M xfer roots conj keep positive d lxfer hpc R)
    (hhom : SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom (X.V.tensor V₀) ((V₀).tensor X.V) X.ρ)
    (x : Cs.X pieceSort) (w : Fin k → ℂ) :
    datumPiecePass X x * afterCarrier (R.carrierPass X.V) ((cD)ᴴ * ((1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * cD) =
      afterCarrier (cD) ((R.carrierPass X.V)ᴴ * ((1 : Matrix X.Y X.Y ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * R.carrierPass X.V) *
        datumPiecePass X x := by
  have hc := (R.carrierPass_unitary X.V).2
  have hG : pieceProj M xfer roots conj keep positive d lxfer hpc R x * ((cD)ᴴ * ((1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * cD) =
      ((cD)ᴴ * ((1 : Matrix DW DW ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * cD) * pieceProj M xfer roots conj keep positive d lxfer hpc R x := by
    rw [← numRight_eq_passConj]
    exact pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x w
  unfold datumPiecePass
  rw [Matrix.mul_assoc, afterCarrier_mul _ hc, hG, ← afterCarrier_mul _ hc, ← Matrix.mul_assoc,
    liftStrandPass_afterCarrier_conj R X.V (V₀) X.ρ hhom, Matrix.mul_assoc]

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem submatrix_submatrix_equiv_symm {α β γ δ : Type} (Q : Matrix α γ ℂ) (e : β ≃ α) (e' : δ ≃ γ) :
    (Q.submatrix e e').submatrix e.symm e'.symm = Q := by
  ext i j; simp

/-- **The passage of a lift through a piece commutes with every left-linear map placed after the wires**, for a
lift whose passage through the doubled wire is a map of carriers: `(R_{X,Y} ⊗ 1)(1_{X Y} ⊗_𝒩 S) =
(1_{Y X} ⊗_𝒩 S)(R_{X,Y} ⊗ 1)`. -/
theorem datumPiecePass_interchange (X : PassDatum M xfer roots conj keep positive d lxfer hpc R)
    (hhom : SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom (X.V.tensor V₀) ((V₀).tensor X.V) X.ρ)
    (x : Cs.X pieceSort) {A A' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    (Z : Matrix (Fin k × A') (Fin k × A) ℂ)
    (hZ : ∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix A' A' ℂ)) * Z = Z * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix A A ℂ))) :
    ((datumPiecePass X x).submatrix (Equiv.prodAssoc (Fin k) DW X.Y).symm (Equiv.prodAssoc (Fin k) X.Y DW).symm ⊗ₖ
        (1 : Matrix A' A' ℂ)) * passOver (R.carrierPass (X.V.tensor V₀)) Z =
      passOver (R.carrierPass ((V₀).tensor X.V)) Z *
        ((datumPiecePass X x).submatrix (Equiv.prodAssoc (Fin k) DW X.Y).symm (Equiv.prodAssoc (Fin k) X.Y DW).symm ⊗ₖ
          (1 : Matrix A A ℂ)) := by
  have u₀ := R.carrierPass_unitary (X.V.tensor V₀)
  have u₁ := R.carrierPass_unitary ((V₀).tensor X.V)
  set c₀ := R.carrierPass (X.V.tensor V₀)
  set c₁ := R.carrierPass ((V₀).tensor X.V)
  set Rx := datumPiecePass X x
  refine passOver_interchange (frobRegAlg R) u₁.1 u₁.2 u₀.1 u₀.2 (fun w => ?_) hZ
  set Q₀ := c₀ᴴ * ((1 : Matrix (X.Y × DW) (X.Y × DW) ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * c₀
  set Q₁ := c₁ᴴ * ((1 : Matrix (DW × X.Y) (DW × X.Y) ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) * c₁
  have hR := datumPiecePass_rightAct X hhom x w
  rw [afterCarrier_conj_successive, afterCarrier_conj_successive, ← carrierPass_tensor R, ← carrierPass_tensor R] at hR
  change Rx * Q₀.submatrix _ _ = Q₁.submatrix _ _ * Rx at hR
  have hRQ : Rx.submatrix (Equiv.prodAssoc (Fin k) DW X.Y).symm (Equiv.prodAssoc (Fin k) X.Y DW).symm * Q₀ =
      Q₁ * Rx.submatrix (Equiv.prodAssoc (Fin k) DW X.Y).symm (Equiv.prodAssoc (Fin k) X.Y DW).symm := by
    conv_lhs => rw [← submatrix_submatrix_equiv_symm Q₀ (Equiv.prodAssoc (Fin k) X.Y DW) (Equiv.prodAssoc (Fin k) X.Y DW)]
    conv_rhs => rw [← submatrix_submatrix_equiv_symm Q₁ (Equiv.prodAssoc (Fin k) DW X.Y) (Equiv.prodAssoc (Fin k) DW X.Y)]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hR]
  calc c₁ * Rx.submatrix _ _ * c₀ᴴ * ((1 : Matrix (X.Y × DW) (X.Y × DW) ℂ) ⊗ₖ rightMulR (frobRegAlg R) w)
      = c₁ * (Rx.submatrix (Equiv.prodAssoc (Fin k) DW X.Y).symm (Equiv.prodAssoc (Fin k) X.Y DW).symm * Q₀) * c₀ᴴ := by
        simp only [Q₀, Matrix.mul_assoc, u₀.2, Matrix.mul_one]
    _ = c₁ * Q₁ * Rx.submatrix (Equiv.prodAssoc (Fin k) DW X.Y).symm (Equiv.prodAssoc (Fin k) X.Y DW).symm * c₀ᴴ := by
        rw [hRQ]; simp only [Matrix.mul_assoc]
    _ = _ := by
        simp only [Q₁, ← Matrix.mul_assoc, u₁.2, Matrix.one_mul]

end Piece

/-! ### The passage of a product of two lifts through a string, factor by factor -/

section Comp

variable {M xfer roots conj keep positive d lxfer hpc R}
variable {S Y₁ Y₂ : Type} [Fintype S] [DecidableEq S] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

variable (M xfer roots conj keep positive d lxfer hpc R) in
/-- The passage through one more piece, letter by letter ((L1)): `(1_Y ⊗_𝒩 Q)(R ⊗ 1)`, before the regrouping of the
string. -/
def strComp {Y : Type} [Fintype Y] [DecidableEq Y] (Q : Matrix ((Fin k × S) × Y) ((Fin k × Y) × S) ℂ)
    (Rr : Matrix ((Fin k × DW) × Y) ((Fin k × Y) × DW) ℂ) :
    Matrix ((Fin k × DW) × (S × Y)) (((Fin k × Y) × DW) × S) ℂ :=
  CP (V₀) (Q.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
    (Rr ⊗ₖ (1 : Matrix S S ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id

/-- The coordinates of a product beside a string, split after the first factor. -/
def strSrcSplit (Y₁ Y₂ S : Type) : (Fin k × Y₁) × (Y₂ × S) ≃ (Fin k × (Y₁ × Y₂)) × S where
  toFun p := ((p.1.1, (p.1.2, p.2.1)), p.2.2)
  invFun p := ((p.1.1, p.1.2.1), (p.1.2.2, p.2))
  left_inv _ := rfl
  right_inv _ := rfl

variable (M xfer roots conj keep positive d lxfer hpc R) in
/-- **A passage of a product, factor by factor**: `(Q₁ ⊗ 1)(1_{X₁} ⊗_𝒩 Q₂)`. -/
def splitForm (V₁ : (Fp).Carrier Y₁) (Q₁ : Matrix ((Fin k × S) × Y₁) ((Fin k × Y₁) × S) ℂ)
    (Q₂ : Matrix ((Fin k × S) × Y₂) ((Fin k × Y₂) × S) ℂ) :
    Matrix (((Fin k × S) × Y₁) × Y₂) ((Fin k × Y₁) × (Y₂ × S)) ℂ :=
  (Q₁ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)).submatrix id (Equiv.prodAssoc (Fin k × Y₁) S Y₂).symm *
    CP V₁ (Q₂.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)

/-- The rows of a passage through one more piece, regrouped beside the second factor. -/
def compRows (Y₁ Y₂ S : Type) : ((Fin k × DW) × (S × Y₁)) × Y₂ ≃ (Fin k × DW) × (S × (Y₁ × Y₂)) where
  toFun p := (p.1.1, (p.1.2.1, (p.1.2.2, p.2)))
  invFun p := ((p.1, (p.2.1, p.2.2.1)), p.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The columns of a passage through one more piece, split after the first factor. -/
def compCols (Y₁ Y₂ S : Type) : (Fin k × Y₁) × ((Y₂ × DW) × S) ≃ ((Fin k × (Y₁ × Y₂)) × DW) × S where
  toFun p := (((p.1.1, (p.1.2, p.2.1.1)), p.2.1.2), p.2.2)
  invFun p := ((p.1.1.1, p.1.1.2.1), ((p.1.1.2.2, p.1.2), p.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coordinates after the first factor of the product, regrouped. -/
def compMid (Y₁ Y₂ S : Type) : (Fin k × Y₁) × (DW × (S × Y₂)) ≃ ((((Fin k × Y₁) × DW) × S) × Y₂) where
  toFun p := ((((p.1.1, p.1.2), p.2.1), p.2.2.1), p.2.2.2)
  invFun p := ((p.1.1.1.1, p.1.1.1.2), (p.1.1.2, (p.1.2, p.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The columns of the passage of the second factor through one more piece, with `𝒩` first. -/
def compCols₂ (Y₂ S : Type) : Fin k × ((Y₂ × DW) × S) ≃ ((Fin k × Y₂) × DW) × S where
  toFun p := (((p.1, p.2.1.1), p.2.1.2), p.2.2)
  invFun p := (p.1.1.1, ((p.1.1.2, p.1.2), p.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem submatrix_id_equiv_mul {α β γ δ : Type} [Fintype β] [Fintype γ] (A : Matrix α β ℂ) (B : Matrix γ δ ℂ)
    (e : γ ≃ β) : A.submatrix id e * B = A * B.submatrix e.symm id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  exact Fintype.sum_equiv e _ _ fun c => by simp

/-- **The passage of a product of two lifts through one more piece, factor by factor**: from the factorizations of
the passages through the piece and through the rest of the string, and the interchange of the passage of the first
factor through the piece with the passage of the second through the rest. -/
theorem strComp_split (V₁ : (Fp).Carrier Y₁)
    (Q₁ : Matrix ((Fin k × S) × Y₁) ((Fin k × Y₁) × S) ℂ) (Q₂ : Matrix ((Fin k × S) × Y₂) ((Fin k × Y₂) × S) ℂ)
    (Qt : Matrix ((Fin k × S) × (Y₁ × Y₂)) ((Fin k × (Y₁ × Y₂)) × S) ℂ)
    (R₁ : Matrix ((Fin k × DW) × Y₁) ((Fin k × Y₁) × DW) ℂ) (R₂ : Matrix ((Fin k × DW) × Y₂) ((Fin k × Y₂) × DW) ℂ)
    (Rt : Matrix ((Fin k × DW) × (Y₁ × Y₂)) ((Fin k × (Y₁ × Y₂)) × DW) ℂ)
    (hQ : Qt.submatrix (Equiv.prodAssoc (Fin k × S) Y₁ Y₂) (strSrcSplit Y₁ Y₂ S) =
      splitForm M xfer roots conj keep positive d lxfer hpc R V₁ Q₁ Q₂)
    (hR : Rt.submatrix (Equiv.prodAssoc (Fin k × DW) Y₁ Y₂) (strSrcSplit Y₁ Y₂ DW) =
      splitForm M xfer roots conj keep positive d lxfer hpc R V₁ R₁ R₂)
    (hI : ((R₁.submatrix (Equiv.prodAssoc (Fin k) DW Y₁).symm (Equiv.prodAssoc (Fin k) Y₁ DW).symm) ⊗ₖ
        (1 : Matrix (S × Y₂) (S × Y₂) ℂ)) *
        passOver (passComp (R.carrierPass V₁) (cD)) (Q₂.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) =
      passOver (passComp (cD) (R.carrierPass V₁)) (Q₂.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
        ((R₁.submatrix (Equiv.prodAssoc (Fin k) DW Y₁).symm (Equiv.prodAssoc (Fin k) Y₁ DW).symm) ⊗ₖ
          (1 : Matrix (Y₂ × S) (Y₂ × S) ℂ))) :
    (strComp M xfer roots conj keep positive d lxfer hpc R Qt Rt).submatrix (compRows Y₁ Y₂ S) (compCols Y₁ Y₂ S) =
      (strComp M xfer roots conj keep positive d lxfer hpc R Q₁ R₁ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)).submatrix id
          (compMid Y₁ Y₂ S) *
        CP V₁ ((strComp M xfer roots conj keep positive d lxfer hpc R Q₂ R₂).submatrix
          (Equiv.prodAssoc _ _ _).symm (compCols₂ Y₂ S)) := by
  -- the coordinates
  let eBt : (Fin k × (DW × Y₁)) × (Y₂ × S) ≃ (Fin k × DW) × ((Y₁ × Y₂) × S) :=
    ⟨fun p => ((p.1.1, p.1.2.1), ((p.1.2.2, p.2.1), p.2.2)), fun p => ((p.1.1, (p.1.2, p.2.1.1)), (p.2.1.2, p.2.2)),
      fun _ => rfl, fun _ => rfl⟩
  let eA : (Fin k × (DW × Y₁)) × (S × Y₂) ≃ ((Fin k × DW) × (Y₁ × S)) × Y₂ :=
    ⟨fun p => (((p.1.1, p.1.2.1), (p.1.2.2, p.2.1)), p.2.2), fun p => ((p.1.1.1, (p.1.1.2, p.1.2.1)), (p.1.2.2, p.2)),
      fun _ => rfl, fun _ => rfl⟩
  let ζ : (Fin k × (DW × Y₁)) × (S × Y₂) ≃ (Fin k × DW) × ((Y₁ × S) × Y₂) :=
    ⟨fun p => ((p.1.1, p.1.2.1), ((p.1.2.2, p.2.1), p.2.2)), fun p => ((p.1.1, (p.1.2, p.2.1.1)), (p.2.1.2, p.2.2)),
      fun _ => rfl, fun _ => rfl⟩
  let ν : Fin k × (Y₁ × (S × Y₂)) ≃ Fin k × ((Y₁ × S) × Y₂) :=
    ⟨fun p => (p.1, ((p.2.1, p.2.2.1), p.2.2.2)), fun p => (p.1, (p.2.1.1, (p.2.1.2, p.2.2))), fun _ => rfl,
      fun _ => rfl⟩
  let mC : (Fin k × (Y₁ × DW)) × (Y₂ × S) ≃ ((Fin k × Y₁) × (DW × Y₂)) × S :=
    ⟨fun p => (((p.1.1, p.1.2.1), (p.1.2.2, p.2.1)), p.2.2), fun p => ((p.1.1.1, (p.1.1.2, p.1.2.1)), (p.1.2.2, p.2)),
      fun _ => rfl, fun _ => rfl⟩
  let τ : (Fin k × Y₁) × (DW × (S × Y₂)) ≃ (Fin k × (Y₁ × DW)) × (S × Y₂) :=
    ⟨fun p => ((p.1.1, (p.1.2, p.2.1)), p.2.2), fun p => ((p.1.1, p.1.2.1), (p.1.2.2, p.2)), fun _ => rfl,
      fun _ => rfl⟩
  let φC : (Fin k × Y₁) × (DW × (Y₂ × S)) ≃ (Fin k × (Y₁ × DW)) × (Y₂ × S) :=
    ⟨fun p => ((p.1.1, (p.1.2, p.2.1)), p.2.2), fun p => ((p.1.1, p.1.2.1), (p.1.2.2, p.2)), fun _ => rfl,
      fun _ => rfl⟩
  set c₁ := R.carrierPass V₁
  set Q₁' := Q₁.submatrix (Equiv.prodAssoc (Fin k) S Y₁).symm (Equiv.prodAssoc (Fin k) Y₁ S).symm
  set Q₂' := Q₂.submatrix (Equiv.prodAssoc (Fin k) S Y₂).symm (Equiv.prodAssoc (Fin k) Y₂ S).symm
  set R₁' := R₁.submatrix (Equiv.prodAssoc (Fin k) DW Y₁).symm (Equiv.prodAssoc (Fin k) Y₁ DW).symm
  set R₂' := R₂.submatrix (Equiv.prodAssoc (Fin k) DW Y₂).symm (Equiv.prodAssoc (Fin k) Y₂ DW).symm
  set F1 := (CP (V₀) Q₁' ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)).submatrix id eA
  set F2 := passOver (passComp (cD) c₁) Q₂'
  set F3 := R₁' ⊗ₖ (1 : Matrix (Y₂ × S) (Y₂ × S) ℂ)
  set F4 := (CP V₁ ((R₂' ⊗ₖ (1 : Matrix S S ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
    (Equiv.prodAssoc _ _ _).symm)).submatrix (fun p : (Fin k × (Y₁ × DW)) × (Y₂ × S) =>
      ((p.1.1, p.1.2.1), ((p.1.2.2, p.2.1), p.2.2))) id
  set F3' := R₁' ⊗ₖ (1 : Matrix (S × Y₂) (S × Y₂) ℂ)
  set F2' := passOver (passComp c₁ (cD)) Q₂'
  have hQt : Qt = (splitForm M xfer roots conj keep positive d lxfer hpc R V₁ Q₁ Q₂).submatrix
      (Equiv.prodAssoc (Fin k × S) Y₁ Y₂).symm (strSrcSplit Y₁ Y₂ S).symm := by
    rw [← hQ, submatrix_submatrix_equiv_symm]
  have hRt : Rt = (splitForm M xfer roots conj keep positive d lxfer hpc R V₁ R₁ R₂).submatrix
      (Equiv.prodAssoc (Fin k × DW) Y₁ Y₂).symm (strSrcSplit Y₁ Y₂ DW).symm := by
    rw [← hR, submatrix_submatrix_equiv_symm]
  set X1 := (Q₁' ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)).submatrix (Equiv.prodAssoc (Fin k) (S × Y₁) Y₂).symm
    (Equiv.prodAssoc (Fin k) (Y₁ × S) Y₂).symm
  set X2 := (CP V₁ Q₂').submatrix (Equiv.prodAssoc (Fin k) Y₁ (S × Y₂)).symm
    (Equiv.prodAssoc (Fin k) Y₁ (Y₂ × S)).symm
  have e2 : (Qt.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
      (Prod.map id fun p : (S × Y₁) × Y₂ => (p.1.1, (p.1.2, p.2)))
      (Prod.map id fun p : Y₁ × (Y₂ × S) => ((p.1, p.2.1), p.2.2)) =
      X1 * X2.submatrix (Prod.map id fun p : (Y₁ × S) × Y₂ => (p.1.1, (p.1.2, p.2))) (Prod.map id id) := by
    rw [show X2.submatrix (Prod.map id fun p : (Y₁ × S) × Y₂ => (p.1.1, (p.1.2, p.2))) (Prod.map id id) =
      X2.submatrix ν.symm id from rfl, ← submatrix_id_equiv_mul X1 X2 ν, hQt]
    unfold splitForm
    rw [Matrix.submatrix_submatrix, Matrix.submatrix_submatrix,
      ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) Y₁ (S × Y₂)).symm]
    rfl
  have L1 : (CP (V₀) (Qt.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)).submatrix
      (compRows Y₁ Y₂ S) eBt = F1 * F2 := by
    calc (CP (V₀) (Qt.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)).submatrix
          (compRows Y₁ Y₂ S) eBt
        = ((passOver (cD) (Qt.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)).submatrix
            (Prod.map id fun p : (S × Y₁) × Y₂ => (p.1.1, (p.1.2, p.2)))
            (Prod.map id fun p : Y₁ × (Y₂ × S) => ((p.1, p.2.1), p.2.2))).submatrix
            (fun p : ((Fin k × DW) × (S × Y₁)) × Y₂ => (p.1.1, (p.1.2, p.2)))
            (fun p : (Fin k × (DW × Y₁)) × (Y₂ × S) => ((p.1.1, p.1.2.1), (p.1.2.2, p.2))) := rfl
      _ = (CP (V₀) (X1 * X2.submatrix (Prod.map id fun p : (Y₁ × S) × Y₂ => (p.1.1, (p.1.2, p.2)))
            (Prod.map id id))).submatrix
            (fun p : ((Fin k × DW) × (S × Y₁)) × Y₂ => (p.1.1, (p.1.2, p.2)))
            (fun p : (Fin k × (DW × Y₁)) × (Y₂ × S) => ((p.1.1, p.1.2.1), (p.1.2.2, p.2))) := by
          rw [← passOver_submatrix, e2]; rfl
      _ = ((CP (V₀) Q₁' ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)).submatrix (Equiv.prodAssoc (Fin k × DW) (S × Y₁) Y₂).symm
            (Equiv.prodAssoc (Fin k × DW) (Y₁ × S) Y₂).symm *
          ((passOver (passComp (cD) c₁) Q₂').submatrix
            (fun p : (Fin k × DW) × (Y₁ × (S × Y₂)) => ((p.1.1, (p.1.2, p.2.1)), p.2.2))
            (fun p : (Fin k × DW) × (Y₁ × (Y₂ × S)) => ((p.1.1, (p.1.2, p.2.1)), p.2.2))).submatrix
            (Prod.map id fun p : (Y₁ × S) × Y₂ => (p.1.1, (p.1.2, p.2))) (Prod.map id id)).submatrix
            (fun p : ((Fin k × DW) × (S × Y₁)) × Y₂ => (p.1.1, (p.1.2, p.2)))
            (fun p : (Fin k × (DW × Y₁)) × (Y₂ × S) => ((p.1.1, p.1.2.1), (p.1.2.2, p.2))) := by
          rw [carriedPast_mul, carriedPast_kron_assoc, carriedPast_eq_passOver _ _ _ _ _ _ _ _ _ R _ (X2.submatrix _ _),
            passOver_submatrix, ← passOver_passOver]
          rfl
      _ = F1 * F2 := by
          rw [← Matrix.submatrix_mul_equiv _ _ _ ζ]
          rfl
  have hF3 : (((R₁ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)).submatrix id (Equiv.prodAssoc (Fin k × Y₁) DW Y₂).symm) ⊗ₖ
      (1 : Matrix S S ℂ)).submatrix
        (fun p : (Fin k × (DW × Y₁)) × (Y₂ × S) => ((((p.1.1, p.1.2.1), p.1.2.2), p.2.1), p.2.2)) mC = F3 := by
    ext ⟨⟨i, dd, y₁⟩, y₂, s⟩ ⟨⟨j, y₁', dd'⟩, y₂', s'⟩
    simp only [F3, R₁', Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, id,
      mC, Equiv.coe_fn_mk, Equiv.prodAssoc_symm_apply]
    by_cases h1 : y₂ = y₂' <;> by_cases h2 : s = s' <;> simp [h1, h2]
  have L2 : ((Rt ⊗ₖ (1 : Matrix S S ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id).submatrix eBt
      (compCols Y₁ Y₂ S) = F3 * F4 := by
    rw [hRt]
    unfold splitForm
    calc _ = (((((R₁ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)).submatrix id (Equiv.prodAssoc (Fin k × Y₁) DW Y₂).symm) *
          CP V₁ R₂') ⊗ₖ (1 : Matrix S S ℂ))).submatrix
          (fun p : (Fin k × (DW × Y₁)) × (Y₂ × S) => ((((p.1.1, p.1.2.1), p.1.2.2), p.2.1), p.2.2))
          (fun p : (Fin k × Y₁) × ((Y₂ × DW) × S) => (((p.1.1, p.1.2), (p.2.1.1, p.2.1.2)), p.2.2)) := rfl
      _ = F3 * F4 := by
          rw [← kronOne_mul_kronOne, ← Matrix.submatrix_mul_equiv _ _ _ mC, hF3]
          congr 1
          simp only [F4]
          rw [carriedPast_kron_assoc]
          rfl
  have hG3 : (((R₁ ⊗ₖ (1 : Matrix S S ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id) ⊗ₖ
      (1 : Matrix Y₂ Y₂ ℂ)).submatrix eA (compMid Y₁ Y₂ S) = F3'.submatrix id τ := by
    ext ⟨⟨i, dd, y₁⟩, s, y₂⟩ ⟨⟨j, y₁'⟩, dd', s', y₂'⟩
    simp only [F3', R₁', Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, id,
      eA, τ, compMid, Equiv.coe_fn_mk, Equiv.prodAssoc_symm_apply]
    by_cases h1 : y₂ = y₂' <;> by_cases h2 : s = s' <;> simp [h1, h2]
  have hRHS : (strComp M xfer roots conj keep positive d lxfer hpc R Q₁ R₁ ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)).submatrix id
          (compMid Y₁ Y₂ S) *
        CP V₁ ((strComp M xfer roots conj keep positive d lxfer hpc R Q₂ R₂).submatrix
          (Equiv.prodAssoc _ _ _).symm (compCols₂ Y₂ S)) = F1 * F3' * F2' * F4 := by
    unfold strComp
    rw [← kronOne_mul_kronOne, ← Matrix.submatrix_mul_equiv _ _ _ eA, hG3,
      ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) DW (Y₂ × S)).symm, carriedPast_mul]
    have hb : (((R₂ ⊗ₖ (1 : Matrix S S ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id).submatrix
        (Equiv.prodAssoc (Fin k) DW (Y₂ × S)).symm (compCols₂ Y₂ S)) =
        ((R₂' ⊗ₖ (1 : Matrix S S ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
          (Prod.map id fun p : DW × (Y₂ × S) => ((p.1, p.2.1), p.2.2)) (Prod.map id id) := rfl
    rw [hb, show CP V₁ (((R₂' ⊗ₖ (1 : Matrix S S ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm).submatrix (Prod.map id fun p : DW × (Y₂ × S) => ((p.1, p.2.1), p.2.2))
          (Prod.map id id)) = (CP V₁ ((R₂' ⊗ₖ (1 : Matrix S S ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm)).submatrix (Prod.map id fun p : DW × (Y₂ × S) => ((p.1, p.2.1), p.2.2))
          (Prod.map id id) from passOver_submatrix _ _ _ _,
      show CP V₁ ((CP (V₀) Q₂').submatrix (Equiv.prodAssoc (Fin k) DW (S × Y₂)).symm
        (Equiv.prodAssoc (Fin k) DW (Y₂ × S)).symm) = _ from passOver_passOver _ _ _]
    change F1 * F3'.submatrix id τ * (F2'.submatrix τ φC * _) = _
    rw [← Matrix.mul_assoc, Matrix.mul_assoc F1, Matrix.submatrix_mul_equiv F3' F2' id τ φC, Matrix.mul_assoc F1,
      submatrix_id_equiv_mul (F3' * F2') _ φC]
    simp only [Matrix.mul_assoc]
    rfl
  rw [hRHS]
  unfold strComp
  rw [← Matrix.submatrix_mul_equiv _ _ _ eBt, L1, L2, Matrix.mul_assoc F1 F2, ← Matrix.mul_assoc F2, ← hI]
  simp only [Matrix.mul_assoc]

end Comp

section StringTensor

variable {M xfer roots conj keep positive d lxfer hpc R}

set_option quotPrecheck false in
set_option hygiene false in
local notation "SP" => datumStringPass M xfer roots conj keep positive d lxfer hpc R

/-- The passage through a string with a first letter, as the passage through one more piece. -/
theorem datumStringPass_cons_eq (X : PassDatum M xfer roots conj keep positive d lxfer hpc R) (x : Cs.X pieceSort)
    (xs : List (Cs.X pieceSort)) :
    SP X (x :: xs) = (strComp M xfer roots conj keep positive d lxfer hpc R (SP X xs) (datumPiecePass X x)).submatrix
      (liftStringTgtSplit (k := k) X.Y xs.length) (liftStringSrcSplit (k := k) X.Y xs.length) := by
  rw [datumStringPass.eq_2]
  rfl

/-- **The passage of a product of two lifts through a string, factor by factor** ((L1), (L2)):
`R_{X₁X₂,T} = (R_{X₁,T} ⊗ 1)(1_{X₁} ⊗_𝒩 R_{X₂,T})`, for a first factor whose passage through the doubled wire is a map
of carriers. -/
theorem datumStringPass_tensor_split (X₁ X₂ : PassDatum M xfer roots conj keep positive d lxfer hpc R)
    (hhom : SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom (X₁.V.tensor V₀) ((V₀).tensor X₁.V) X₁.ρ) :
    ∀ xs : List (Cs.X pieceSort),
      (SP (X₁.tensor X₂) xs).submatrix (Equiv.prodAssoc (Fin k × strType q (doubledWord xs.length)) X₁.Y X₂.Y)
          (strSrcSplit X₁.Y X₂.Y (strType q (doubledWord xs.length))) =
        splitForm M xfer roots conj keep positive d lxfer hpc R X₁.V (SP X₁ xs) (SP X₂ xs)
  | [] => by
    have hc₁ := (R.carrierPass_unitary X₁.V).1
    have h0 : (SP X₂ []).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
        (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (Matrix.of fun (p : strType q (doubledWord 0) × X₂.Y)
          (r : X₂.Y × strType q (doubledWord 0)) => if p.2 = r.1 then (1 : ℂ) else 0) := by
      ext ⟨i, u, y⟩ ⟨j, y', u'⟩
      simp only [datumStringPass, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
        Equiv.prodAssoc_symm_apply]
      by_cases h1 : i = j <;> by_cases h2 : y = y' <;> simp [h1, h2]
    unfold splitForm
    rw [h0, carriedPast_kron, Matrix.one_kronecker_one, Matrix.mul_one, hc₁]
    ext ⟨⟨⟨i, u⟩, y₁⟩, y₂⟩ ⟨⟨j, y₁'⟩, y₂', u'⟩
    have hS : Fintype.card (strType q (doubledWord 0)) = 1 := rfl
    by_cases h1 : i = j <;> by_cases h2 : y₁ = y₁' <;> by_cases h3 : y₂ = y₂'
    all_goals simp [datumStringPass, strSrcSplit, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_and, Finset.card_univ, hS, h1, h2, h3, Prod.mk.injEq]
    all_goals (intro hh; rw [Prod.mk.injEq] at hh; tauto)
  | x :: xs => by
    have ih := datumStringPass_tensor_split X₁ X₂ hhom xs
    have hR : (datumPiecePass (X₁.tensor X₂) x).submatrix (Equiv.prodAssoc (Fin k × DW) X₁.Y X₂.Y)
        (strSrcSplit X₁.Y X₂.Y DW) =
        splitForm M xfer roots conj keep positive d lxfer hpc R X₁.V (datumPiecePass X₁ x) (datumPiecePass X₂ x) :=
      datumPiecePass_tensor_split X₁ X₂ x
    have hI := datumPiecePass_interchange X₁ hhom x
      ((SP X₂ xs).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)
      (fun z => (datumStringPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R X₂ xs z).symm)
    rw [carrierPass_tensor R, carrierPass_tensor R, ← passComp_eq_successive, ← passComp_eq_successive] at hI
    have core := strComp_split X₁.V (SP X₁ xs) (SP X₂ xs) (SP (X₁.tensor X₂) xs) (datumPiecePass X₁ x)
      (datumPiecePass X₂ x) (datumPiecePass (X₁.tensor X₂) x) ih hR hI
    set e := strAppendEquiv (q := q) [false, true] (doubledWord xs.length)
    let mE : (Fin k × X₁.Y) × (strType q (doubledWord (x :: xs).length) × X₂.Y) ≃
        (Fin k × X₁.Y) × (DW × (strType q (doubledWord xs.length) × X₂.Y)) :=
      Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr e (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
    rw [datumStringPass_cons_eq, datumStringPass_cons_eq, datumStringPass_cons_eq, Matrix.submatrix_submatrix,
      show (⇑(liftStringTgtSplit (k := k) (X₁.tensor X₂).Y xs.length) ∘
        ⇑(Equiv.prodAssoc (Fin k × strType q (doubledWord (x :: xs).length)) X₁.Y X₂.Y)) =
        ⇑(compRows X₁.Y X₂.Y (strType q (doubledWord xs.length))) ∘
          (fun p : ((Fin k × strType q (doubledWord (x :: xs).length)) × X₁.Y) × X₂.Y =>
            (((p.1.1.1, (e p.1.1.2).1), ((e p.1.1.2).2, p.1.2)), p.2)) from funext fun _ => rfl,
      show (⇑(liftStringSrcSplit (k := k) (X₁.tensor X₂).Y xs.length) ∘
        ⇑(strSrcSplit X₁.Y X₂.Y (strType q (doubledWord (x :: xs).length)))) =
        ⇑(compCols X₁.Y X₂.Y (strType q (doubledWord xs.length))) ∘
          (fun p : (Fin k × X₁.Y) × (X₂.Y × strType q (doubledWord (x :: xs).length)) =>
            ((p.1.1, p.1.2), ((p.2.1, (e p.2.2).1), (e p.2.2).2))) from funext fun _ => rfl,
      ← Matrix.submatrix_submatrix, core, ← Matrix.submatrix_mul_equiv _ _ _ mE]
    unfold splitForm
    congr 1
    · calc _ = (CP X₁.V ((strComp M xfer roots conj keep positive d lxfer hpc R (SP X₂ xs) (datumPiecePass X₂ x)).submatrix
            (Equiv.prodAssoc _ _ _).symm (compCols₂ X₂.Y (strType q (doubledWord xs.length))))).submatrix
            (Prod.map id fun p : strType q (doubledWord (x :: xs).length) × X₂.Y => ((e p.1).1, ((e p.1).2, p.2)))
            (Prod.map id fun p : X₂.Y × strType q (doubledWord (x :: xs).length) => ((p.1, (e p.2).1), (e p.2).2)) := rfl
        _ = CP X₁.V (((strComp M xfer roots conj keep positive d lxfer hpc R (SP X₂ xs) (datumPiecePass X₂ x)).submatrix
            (Equiv.prodAssoc _ _ _).symm (compCols₂ X₂.Y (strType q (doubledWord xs.length)))).submatrix
            (Prod.map id fun p : strType q (doubledWord (x :: xs).length) × X₂.Y => ((e p.1).1, ((e p.1).2, p.2)))
            (Prod.map id fun p : X₂.Y × strType q (doubledWord (x :: xs).length) => ((p.1, (e p.2).1), (e p.2).2))) :=
          (passOver_submatrix _ _ _ _).symm
        _ = _ := by congr 1

end StringTensor

/-! ### Lifts read in other coordinates, and the lifts of a concatenation -/

section Reindex

variable {M xfer roots conj keep positive d lxfer hpc R}

set_option quotPrecheck false in
set_option hygiene false in
local notation "SP" => datumStringPass M xfer roots conj keep positive d lxfer hpc R

/-- **Carriers with the same blocks have the same passage of `𝒩`**, read through the identification. -/
theorem carrierPass_of_sameBlocks {Y Y₀ : Type} [Fintype Y] [DecidableEq Y] [Fintype Y₀] [DecidableEq Y₀]
    {W₀ : (Fp).Carrier Y₀} {W : (Fp).Carrier Y} {e : Y₀ ≃ Y} (h : SameBlocks W₀ W e) :
    R.carrierPass W₀ = (R.carrierPass W).submatrix (Prod.map e id) (Prod.map id e) := by
  have hom := frobHom_submatrix h (SameBlocks.refl W) (frobHom_one W)
  have hc := carrierPass_mul_of_hom R hom
  ext ⟨y₀, g⟩ ⟨g', y₀'⟩
  have e1 := congrFun (congrFun hc (e y₀, g)) (g', y₀')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Matrix.one_apply, Equiv.refl_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, e.apply_eq_iff_eq] at e1
  simp only [Matrix.submatrix_apply, Prod.map_apply, id]
  exact e1.symm

/-- **A lift read in other coordinates passes the pieces in those coordinates.** -/
theorem datumPiecePass_reindexEquiv {X X' : PassDatum M xfer roots conj keep positive d lxfer hpc R} (ε : X.Y ≃ X'.Y)
    (hρ : X.ρ = X'.ρ.submatrix (Prod.map id ε) (Prod.map ε id))
    (hc : R.carrierPass X.V = (R.carrierPass X'.V).submatrix (Prod.map ε id) (Prod.map id ε)) (x : Cs.X pieceSort) :
    datumPiecePass X x = (datumPiecePass X' x).submatrix (Prod.map id ε) (Prod.map (Prod.map id ε) id) := by
  unfold datumPiecePass
  rw [hρ, hc, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) ε) (Equiv.refl _))]
  congr 1
  exact passOver_reindexPassage _ ε _

/-- **A lift read in other coordinates passes every string in those coordinates.** -/
theorem datumStringPass_reindexEquiv {X X' : PassDatum M xfer roots conj keep positive d lxfer hpc R} (ε : X.Y ≃ X'.Y)
    (hρ : X.ρ = X'.ρ.submatrix (Prod.map id ε) (Prod.map ε id))
    (hc : R.carrierPass X.V = (R.carrierPass X'.V).submatrix (Prod.map ε id) (Prod.map id ε)) :
    ∀ xs : List (Cs.X pieceSort), SP X xs = (SP X' xs).submatrix (Prod.map id ε) (Prod.map (Prod.map id ε) id)
  | [] => by
    ext ⟨⟨i, u⟩, y⟩ ⟨⟨j, y'⟩, u'⟩
    simp [datumStringPass, ε.apply_eq_iff_eq]
  | x :: xs => by
    rw [datumStringPass_cons_eq, datumStringPass_cons_eq, datumStringPass_reindexEquiv ε hρ hc xs,
      datumPiecePass_reindexEquiv ε hρ hc x]
    unfold strComp
    rw [show ((SP X' xs).submatrix (Prod.map id ε) (Prod.map (Prod.map id ε) id)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
        ((SP X' xs).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
          (Prod.map id (Prod.map id ε)) (Prod.map id (Prod.map ε id)) from rfl,
      carriedPast_eq_passOver _ _ _ _ _ _ _ _ _ R _ (Matrix.submatrix _ _ _), passOver_submatrix,
      show ((datumPiecePass X' x).submatrix (Prod.map id ε) (Prod.map (Prod.map id ε) id) ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm id =
        ((datumPiecePass X' x ⊗ₖ
          (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm id).submatrix (Prod.map id (Prod.map ε id))
            (Prod.map (Prod.map (Prod.map id ε) id) id) from rfl]
    conv_lhs => rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _)]
    conv_rhs => rw [Matrix.submatrix_submatrix, ← Matrix.submatrix_mul_equiv _ _ _
      (Equiv.prodCongr (Equiv.refl (Fin k × DW)) (Equiv.prodCongr ε (Equiv.refl (strType q (doubledWord xs.length)))))]
    rfl

end Reindex

section Words

variable {M xfer roots conj keep positive d lxfer hpc R}

set_option quotPrecheck false in
set_option hygiene false in
local notation "SP" => datumStringPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "wc" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "OW" => PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R

variable (M xfer roots conj keep positive d hpc) in
/-- The passage of a word through the doubled wire, letter by letter, in the form of `liftWordPassDW`. -/
theorem wordDWPass_liftWordPassDW : ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
    wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d)
      (hpc := hpc) U = liftWordPassDW M xfer roots conj keep positive d hpc U
  | [] => rfl
  | B :: U => by
    show dwTensorPass (bundlePassB M xfer roots conj keep positive d B [false, true]) (wordDWPass U) = _
    rw [wordDWPass_liftWordPassDW U]
    ext ⟨s, b, u⟩ ⟨⟨b', u'⟩, s'⟩
    simp [dwTensorPass, liftWordPassDW, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

variable (R) in
/-- **The passage of the lift of a word through the doubled wire is a map of carriers.** -/
theorem ofWord_hom (U : List (LiftObj M xfer roots conj keep positive d hpc)) :
    SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom ((OW U).V.tensor V₀) ((V₀).tensor (OW U).V) (OW U).ρ := by
  change SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom ((wc U).tensor V₀) ((V₀).tensor (wc U))
    (wordDWPass U)
  rw [wordDWPass_liftWordPassDW]
  exact liftWordPassDW_jointHom M xfer roots conj keep positive d lxfer hpc U

/-- The rows of the passage of a concatenation through a string, split after the first word. -/
def appendRows (U V : List (LiftObj M xfer roots conj keep positive d hpc)) (S : Type) :
    ((Fin k × S) × wordL M xfer roots conj keep positive d hpc U) × wordL M xfer roots conj keep positive d hpc V ≃
      (Fin k × S) × wordL M xfer roots conj keep positive d hpc (U ++ V) :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (wA U V).symm)

/-- The columns of the passage of a concatenation through a string, split after the first word. -/
def appendCols (U V : List (LiftObj M xfer roots conj keep positive d hpc)) (S : Type) :
    (Fin k × wordL M xfer roots conj keep positive d hpc U) × (wordL M xfer roots conj keep positive d hpc V × S) ≃
      (Fin k × wordL M xfer roots conj keep positive d hpc (U ++ V)) × S :=
  (strSrcSplit _ _ S).trans (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) (wA U V).symm) (Equiv.refl _))

variable (R) in
/-- **The passage of the lift of a concatenation through a string, factor by factor** ((L1), (L2)):
`R_{UV,T} = (R_{U,T} ⊗ 1)(1_U ⊗_𝒩 R_{V,T})`. -/
theorem datumStringPass_append_split (U V : List (LiftObj M xfer roots conj keep positive d hpc))
    (xs : List (Cs.X pieceSort)) :
    (SP (OW (U ++ V)) xs).submatrix (appendRows U V (strType q (doubledWord xs.length)))
        (appendCols U V (strType q (doubledWord xs.length))) =
      splitForm M xfer roots conj keep positive d lxfer hpc R (wc U) (SP (OW U) xs) (SP (OW V) xs) := by
  have hρ : (OW (U ++ V)).ρ = ((OW U).tensor (OW V)).ρ.submatrix (Prod.map id (wA U V)) (Prod.map (wA U V) id) := by
    change wordDWPass (U ++ V) = (dwTensorPass (wordDWPass U) (wordDWPass V)).submatrix _ _
    rw [dwTensorPass_eq_prodPass, wordDWPass_append]
    rfl
  have hc : R.carrierPass (OW (U ++ V)).V =
      (R.carrierPass ((OW U).tensor (OW V)).V).submatrix (Prod.map (wA U V) id) (Prod.map id (wA U V)) :=
    carrierPass_of_sameBlocks (sameBlocks_wordAppend M xfer roots conj keep positive d lxfer hpc U V)
  rw [datumStringPass_reindexEquiv (X := OW (U ++ V)) (X' := (OW U).tensor (OW V)) (wA U V) hρ hc xs,
    Matrix.submatrix_submatrix]
  have h := datumStringPass_tensor_split (OW U) (OW V) (ofWord_hom R U) xs
  convert h using 2
  · funext p; simp [appendRows]; erw [Equiv.apply_symm_apply]
  · funext p; simp [appendCols, strSrcSplit]; erw [Equiv.apply_symm_apply]

end Words

/-! ### A left-linear map beside a string, and its interchange with the passage of a lift -/

section Beside

variable {M xfer roots conj keep positive d lxfer hpc R}

set_option quotPrecheck false in
set_option hygiene false in
local notation "SP" => datumStringPass M xfer roots conj keep positive d lxfer hpc R

variable (M xfer roots conj keep positive d lxfer hpc R) in
/-- **A map of `𝒩 ⊗ A` into `𝒩 ⊗ A′` beside a string of `N` doubled wires**, `1_T ⊗_𝒩 Z`, carried past the doubled
wires one after the other. -/
def besC {A A' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] :
    (N : ℕ) → Matrix (Fin k × A') (Fin k × A) ℂ →
      Matrix ((Fin k × strType q (doubledWord N)) × A') ((Fin k × strType q (doubledWord N)) × A) ℂ
  | 0, Z => Matrix.of fun p r => Z (p.1.1, p.2) (r.1.1, r.2)
  | N + 1, Z => (CP (V₀) ((besC N Z).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)).submatrix
      (liftStringTgtSplit (k := k) A' N) (liftStringTgtSplit (k := k) A N)

/-- **`1_T ⊗_𝒩 n` is the right multiplication by the entries beside the string, carried past it.** -/
theorem besideStr_eq_besC {A A' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    (n : A' → A → (Fin k → ℂ)) : ∀ N : ℕ,
    besideStr M xfer roots conj keep positive d lxfer hpc R N n =
      besC M xfer roots conj keep positive d lxfer hpc R N (rightMulMat (frobRegAlg R) n)
  | 0 => by
    have hU : ∀ u u' : strType q (doubledWord 0), (1 : Matrix (strType q (doubledWord 0))
        (strType q (doubledWord 0)) ℂ) u u' = 1 := fun u u' => by rw [show u = u' from rfl, Matrix.one_apply_eq]
    ext ⟨⟨i, u⟩, a'⟩ ⟨⟨j, u'⟩, a⟩
    simp [besideStr, besC, numRightString, rightMulMat, Matrix.sum_apply, Matrix.kroneckerMap_apply, hU]
  | N + 1 => by
    rw [besideStr_succ, besideStr_eq_besC n N]
    rfl

theorem besC_mul {A A' A'' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype A'']
    [DecidableEq A''] (Z₁ : Matrix (Fin k × A'') (Fin k × A') ℂ) (Z₂ : Matrix (Fin k × A') (Fin k × A) ℂ) :
    ∀ N : ℕ, besC M xfer roots conj keep positive d lxfer hpc R N (Z₁ * Z₂) =
      besC M xfer roots conj keep positive d lxfer hpc R N Z₁ * besC M xfer roots conj keep positive d lxfer hpc R N Z₂
  | 0 => by
    have hS : Fintype.card (strType q (doubledWord 0)) = 1 := rfl
    ext ⟨⟨i, u⟩, a⟩ ⟨⟨j, u'⟩, b⟩
    simp [besC, Matrix.mul_apply, Fintype.sum_prod_type, hS]
  | N + 1 => by
    simp only [besC]
    rw [besC_mul Z₁ Z₂ N, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc _ _ _).symm, carriedPast_mul,
      Matrix.submatrix_mul_equiv]

end Beside

/-! ### The passage through one more piece interchanges with a left-linear map beside the string -/

section InterComp

variable {M xfer roots conj keep positive d lxfer hpc R}
variable {S Y A A' : Type} [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
  [Fintype A'] [DecidableEq A']

/-- The passage through a piece beside an identity, regrouped. -/
theorem kron_piece_mid (Rr : Matrix ((Fin k × DW) × Y) ((Fin k × Y) × DW) ℂ) :
    (((Rr ⊗ₖ (1 : Matrix S S ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id) ⊗ₖ
      (1 : Matrix A A ℂ)).submatrix
        (fun p : (Fin k × (DW × Y)) × (S × A) => (((p.1.1, p.1.2.1), (p.1.2.2, p.2.1)), p.2.2)) (compMid Y A S) =
      ((Rr.submatrix (Equiv.prodAssoc (Fin k) DW Y).symm (Equiv.prodAssoc (Fin k) Y DW).symm) ⊗ₖ
        (1 : Matrix (S × A) (S × A) ℂ)).submatrix id
        (fun p : (Fin k × Y) × (DW × (S × A)) => ((p.1.1, (p.1.2, p.2.1)), p.2.2)) := by
  ext ⟨⟨i, dd, y⟩, s, a⟩ ⟨⟨j, y'⟩, dd', s', a'⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, id, compMid,
    Equiv.coe_fn_mk, Equiv.prodAssoc_symm_apply]
  by_cases h1 : a = a' <;> by_cases h2 : s = s' <;> simp [h1, h2]

/-- **A passage through one more piece interchanges with a left-linear map beside the string**, from the interchange
along the rest of the string and through the piece. -/
theorem interComp (V₁ : (Fp).Carrier Y) (Q : Matrix ((Fin k × S) × Y) ((Fin k × Y) × S) ℂ)
    (Rr : Matrix ((Fin k × DW) × Y) ((Fin k × Y) × DW) ℂ) (Bt : Matrix ((Fin k × S) × A') ((Fin k × S) × A) ℂ)
    (BX : Matrix ((Fin k × S) × (Y × A')) ((Fin k × S) × (Y × A)) ℂ)
    (hQ : (Q ⊗ₖ (1 : Matrix A' A' ℂ)).submatrix id (Equiv.prodAssoc (Fin k × Y) S A').symm *
        CP V₁ (Bt.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) =
      BX.submatrix (Equiv.prodAssoc (Fin k × S) Y A') (Equiv.prodAssoc (Fin k × S) Y A) *
        (Q ⊗ₖ (1 : Matrix A A ℂ)).submatrix id (Equiv.prodAssoc (Fin k × Y) S A).symm)
    (hI : ((Rr.submatrix (Equiv.prodAssoc (Fin k) DW Y).symm (Equiv.prodAssoc (Fin k) Y DW).symm) ⊗ₖ
        (1 : Matrix (S × A') (S × A') ℂ)) *
        passOver (passComp (R.carrierPass V₁) (cD)) (Bt.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) =
      passOver (passComp (cD) (R.carrierPass V₁)) (Bt.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
        ((Rr.submatrix (Equiv.prodAssoc (Fin k) DW Y).symm (Equiv.prodAssoc (Fin k) Y DW).symm) ⊗ₖ
          (1 : Matrix (S × A) (S × A) ℂ))) :
    (strComp M xfer roots conj keep positive d lxfer hpc R Q Rr ⊗ₖ (1 : Matrix A' A' ℂ)).submatrix id (compMid Y A' S) *
        CP V₁ ((CP (V₀) (Bt.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)).submatrix
          (Equiv.prodAssoc (Fin k) DW (S × A')).symm (Equiv.prodAssoc (Fin k) DW (S × A)).symm) =
      (CP (V₀) (BX.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)).submatrix
          (compRows Y A' S) (compRows Y A S) *
        (strComp M xfer roots conj keep positive d lxfer hpc R Q Rr ⊗ₖ (1 : Matrix A A ℂ)).submatrix id
          (compMid Y A S) := by
  let e1 : (Fin k × (DW × Y)) × (S × A') ≃ ((Fin k × DW) × (Y × S)) × A' :=
    ⟨fun p => (((p.1.1, p.1.2.1), (p.1.2.2, p.2.1)), p.2.2), fun p => ((p.1.1.1, (p.1.1.2, p.1.2.1)), (p.1.2.2, p.2)),
      fun _ => rfl, fun _ => rfl⟩
  let e1A : (Fin k × (DW × Y)) × (S × A) ≃ ((Fin k × DW) × (Y × S)) × A :=
    ⟨fun p => (((p.1.1, p.1.2.1), (p.1.2.2, p.2.1)), p.2.2), fun p => ((p.1.1.1, (p.1.1.2, p.1.2.1)), (p.1.2.2, p.2)),
      fun _ => rfl, fun _ => rfl⟩
  let τ' : (Fin k × Y) × (DW × (S × A')) ≃ (Fin k × (Y × DW)) × (S × A') :=
    ⟨fun p => ((p.1.1, (p.1.2, p.2.1)), p.2.2), fun p => ((p.1.1, p.1.2.1), (p.1.2.2, p.2)), fun _ => rfl,
      fun _ => rfl⟩
  let e3 : (Fin k × Y) × (DW × (S × A)) ≃ (Fin k × (Y × DW)) × (S × A) :=
    ⟨fun p => ((p.1.1, (p.1.2, p.2.1)), p.2.2), fun p => ((p.1.1, p.1.2.1), (p.1.2.2, p.2)), fun _ => rfl,
      fun _ => rfl⟩
  let φD : (Fin k × (DW × Y)) × (S × A') ≃ (Fin k × DW) × (Y × (S × A')) :=
    ⟨fun p => ((p.1.1, p.1.2.1), (p.1.2.2, p.2)), fun p => ((p.1.1, (p.1.2, p.2.1)), p.2.2), fun _ => rfl,
      fun _ => rfl⟩
  set c₁ := R.carrierPass V₁
  set Q' := Q.submatrix (Equiv.prodAssoc (Fin k) S Y).symm (Equiv.prodAssoc (Fin k) Y S).symm
  set Rr' := Rr.submatrix (Equiv.prodAssoc (Fin k) DW Y).symm (Equiv.prodAssoc (Fin k) Y DW).symm
  set Bt' := Bt.submatrix (Equiv.prodAssoc (Fin k) S A').symm (Equiv.prodAssoc (Fin k) S A).symm
  set B1 := CP (V₀) Q' ⊗ₖ (1 : Matrix A' A' ℂ)
  set B1A := CP (V₀) Q' ⊗ₖ (1 : Matrix A A ℂ)
  set B2 := Rr' ⊗ₖ (1 : Matrix (S × A') (S × A') ℂ)
  set B2A := Rr' ⊗ₖ (1 : Matrix (S × A) (S × A) ℂ)
  set B3 := passOver (passComp c₁ (cD)) Bt'
  set B3' := passOver (passComp (cD) c₁) Bt'
  have S1 : (strComp M xfer roots conj keep positive d lxfer hpc R Q Rr ⊗ₖ (1 : Matrix A' A' ℂ)).submatrix id
      (compMid Y A' S) = B1.submatrix id e1 * B2.submatrix id τ' := by
    unfold strComp
    rw [← kronOne_mul_kronOne, ← Matrix.submatrix_mul_equiv _ _ _ e1]
    congr 1
    exact kron_piece_mid Rr
  have S1A : (strComp M xfer roots conj keep positive d lxfer hpc R Q Rr ⊗ₖ (1 : Matrix A A ℂ)).submatrix id
      (compMid Y A S) = B1A.submatrix id e1A * B2A.submatrix id e3 := by
    unfold strComp
    rw [← kronOne_mul_kronOne, ← Matrix.submatrix_mul_equiv _ _ _ e1A]
    congr 1
    exact kron_piece_mid Rr
  have S2 : CP V₁ ((CP (V₀) Bt').submatrix (Equiv.prodAssoc (Fin k) DW (S × A')).symm
      (Equiv.prodAssoc (Fin k) DW (S × A)).symm) = B3.submatrix τ' e3 := passOver_passOver _ _ _
  set K := (Q' ⊗ₖ (1 : Matrix A' A' ℂ)).submatrix (Equiv.prodAssoc (Fin k) (S × Y) A').symm
    (Equiv.prodAssoc (Fin k) (Y × S) A').symm
  set KA := (Q' ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc (Fin k) (S × Y) A).symm
    (Equiv.prodAssoc (Fin k) (Y × S) A).symm
  set W := (CP V₁ Bt').submatrix (Equiv.prodAssoc (Fin k) Y (S × A')).symm (Equiv.prodAssoc (Fin k) Y (S × A)).symm
  set BX'' := BX.submatrix (Equiv.prodAssoc (Fin k) S (Y × A')).symm (Equiv.prodAssoc (Fin k) S (Y × A)).symm
  have hB1 : B1 = (CP (V₀) K).submatrix (Equiv.prodAssoc (Fin k × DW) (S × Y) A')
      (Equiv.prodAssoc (Fin k × DW) (Y × S) A') := by
    rw [carriedPast_kron_assoc]; ext _ _; rfl
  have hB1A : B1A = (CP (V₀) KA).submatrix (Equiv.prodAssoc (Fin k × DW) (S × Y) A)
      (Equiv.prodAssoc (Fin k × DW) (Y × S) A) := by
    rw [carriedPast_kron_assoc]; ext _ _; rfl
  have hB3' : B3' = (CP (V₀) W).submatrix φD
      (fun p : (Fin k × (DW × Y)) × (S × A) => ((p.1.1, p.1.2.1), (p.1.2.2, p.2))) := by
    rw [show CP (V₀) W = B3'.submatrix (fun p => ((p.1.1, (p.1.2, p.2.1)), p.2.2))
      (fun p => ((p.1.1, (p.1.2, p.2.1)), p.2.2)) from passOver_passOver _ _ _]
    ext _ _; rfl
  have hKW : K.submatrix (Prod.map id id) (Prod.map id fun p : Y × (S × A') => ((p.1, p.2.1), p.2.2)) * W =
      ((Q ⊗ₖ (1 : Matrix A' A' ℂ)).submatrix id (Equiv.prodAssoc (Fin k × Y) S A').symm *
        CP V₁ Bt').submatrix (fun p : Fin k × ((S × Y) × A') => (((p.1, p.2.1.1), p.2.1.2), p.2.2))
          (fun p : Fin k × (Y × (S × A)) => ((p.1, p.2.1), p.2.2)) := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) Y (S × A')).symm]
    rfl
  have hstar : B1.submatrix id e1 * B3' =
      (CP (V₀) BX'').submatrix (compRows Y A' S) (compRows Y A S) * B1A.submatrix id e1A := by
    calc B1.submatrix id e1 * B3'
        = ((CP (V₀) K).submatrix id (Prod.map id fun p : Y × (S × A') => ((p.1, p.2.1), p.2.2))).submatrix
            (Equiv.prodAssoc (Fin k × DW) (S × Y) A') φD *
          (CP (V₀) W).submatrix φD
            (fun p : (Fin k × (DW × Y)) × (S × A) => ((p.1.1, p.1.2.1), (p.1.2.2, p.2))) := by
          rw [hB1, hB3']; rfl
      _ = (CP (V₀) (K.submatrix (Prod.map id id) (Prod.map id fun p : Y × (S × A') => ((p.1, p.2.1), p.2.2)) * W)).submatrix
            (Equiv.prodAssoc (Fin k × DW) (S × Y) A')
            (fun p : (Fin k × (DW × Y)) × (S × A) => ((p.1.1, p.1.2.1), (p.1.2.2, p.2))) := by
          rw [Matrix.submatrix_mul_equiv, carriedPast_mul, carriedPast_eq_passOver _ _ _ _ _ _ _ _ _ R _
            (K.submatrix _ _), passOver_submatrix]
          rfl
      _ = (CP (V₀) (BX''.submatrix (Prod.map id fun p : (S × Y) × A' => (p.1.1, (p.1.2, p.2)))
              (Prod.map id fun p : (S × Y) × A => (p.1.1, (p.1.2, p.2))) *
            KA.submatrix (Prod.map id id) (Prod.map id fun p : Y × (S × A) => ((p.1, p.2.1), p.2.2)))).submatrix
            (Equiv.prodAssoc (Fin k × DW) (S × Y) A')
            (fun p : (Fin k × (DW × Y)) × (S × A) => ((p.1.1, p.1.2.1), (p.1.2.2, p.2))) := by
          rw [hKW, hQ, ← Matrix.submatrix_mul_equiv _ _ _
            (⟨fun p => (((p.1, p.2.1.1), p.2.1.2), p.2.2), fun p => (p.1.1.1, ((p.1.1.2, p.1.2), p.2)),
              fun _ => rfl, fun _ => rfl⟩ : Fin k × ((S × Y) × A) ≃ ((Fin k × S) × Y) × A)]
          rfl
      _ = _ := by
          rw [carriedPast_mul, carriedPast_eq_passOver _ _ _ _ _ _ _ _ _ R _ (BX''.submatrix _ _),
            carriedPast_eq_passOver _ _ _ _ _ _ _ _ _ R _ (KA.submatrix _ _), passOver_submatrix, passOver_submatrix,
            ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k × DW) (S × Y) A), hB1A]
          rfl
  rw [S1, S2, S1A, Matrix.mul_assoc, Matrix.submatrix_mul_equiv B2 B3 id τ' e3, hI,
    show (B3' * B2A).submatrix id e3 = B3' * B2A.submatrix id e3 from rfl, ← Matrix.mul_assoc, hstar,
    Matrix.mul_assoc]

end InterComp

section StringInterchange

variable {M xfer roots conj keep positive d lxfer hpc R}

set_option quotPrecheck false in
set_option hygiene false in
local notation "SP" => datumStringPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "BS" => besideStr M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "BC" => besC M xfer roots conj keep positive d lxfer hpc R

/-- **The passage of a lift through a string interchanges with a left-linear map beside the string** (the passage
is a map of right modules, Lemma 15.73 (T0a), letter by letter): `(R_{X,T} ⊗ 1)(1_X ⊗_𝒩 (1_T ⊗_𝒩 n)) =
(1_T ⊗_𝒩 (1_X ⊗_𝒩 n))(R_{X,T} ⊗ 1)`, for a lift whose passage through the doubled wire is a map of carriers. -/
theorem datumStringPass_interchange (X : PassDatum M xfer roots conj keep positive d lxfer hpc R)
    (hhom : SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom (X.V.tensor V₀) ((V₀).tensor X.V) X.ρ)
    {A A' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] (n : A' → A → (Fin k → ℂ)) :
    ∀ xs : List (Cs.X pieceSort),
      (SP X xs ⊗ₖ (1 : Matrix A' A' ℂ)).submatrix id
          (Equiv.prodAssoc (Fin k × X.Y) (strType q (doubledWord xs.length)) A').symm *
        CP X.V ((BS xs.length n).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) =
      (BC xs.length ((CP X.V (rightMulMat (frobRegAlg R) n)).submatrix (Equiv.prodAssoc (Fin k) X.Y A').symm
          (Equiv.prodAssoc (Fin k) X.Y A).symm)).submatrix
          (Equiv.prodAssoc (Fin k × strType q (doubledWord xs.length)) X.Y A')
          (Equiv.prodAssoc (Fin k × strType q (doubledWord xs.length)) X.Y A) *
        (SP X xs ⊗ₖ (1 : Matrix A A ℂ)).submatrix id
          (Equiv.prodAssoc (Fin k × X.Y) (strType q (doubledWord xs.length)) A).symm
  | [] => by
    set M0 := CP X.V (rightMulMat (frobRegAlg R) n)
    have hS : Fintype.card (strType q (doubledWord 0)) = 1 := rfl
    simp only [List.length_nil]
    rw [besideStr_eq_besC, show (BC 0 (rightMulMat (frobRegAlg R) n)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm = (rightMulMat (frobRegAlg R) n).submatrix
          (Prod.map id fun p : strType q (doubledWord 0) × A' => p.2)
          (Prod.map id fun p : strType q (doubledWord 0) × A => p.2) from rfl,
      carriedPast_eq_passOver _ _ _ _ _ _ _ _ _ R _ (Matrix.submatrix _ _ _), passOver_submatrix,
      ← carriedPast_eq_passOver]
    ext ⟨⟨⟨i, u⟩, y⟩, a'⟩ ⟨⟨j, y'⟩, u', a⟩
    simp [datumStringPass, besC, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ite_and, hS]
    rfl
  | x :: xs => by
    have ih := datumStringPass_interchange X hhom n xs
    have hI := datumPiecePass_interchange X hhom x
      ((BS xs.length n).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)
      (fun z => (besideStr_leftLinear M xfer roots conj keep positive d lxfer hpc R xs.length n z).symm)
    rw [carrierPass_tensor R, carrierPass_tensor R, ← passComp_eq_successive, ← passComp_eq_successive] at hI
    have core := interComp X.V (SP X xs) (datumPiecePass X x) (BS xs.length n)
      (BC xs.length ((CP X.V (rightMulMat (frobRegAlg R) n)).submatrix (Equiv.prodAssoc (Fin k) X.Y A').symm
        (Equiv.prodAssoc (Fin k) X.Y A).symm)) ih hI
    set e := strAppendEquiv (q := q) [false, true] (doubledWord xs.length)
    let mE : (Fin k × X.Y) × (strType q (doubledWord (x :: xs).length) × A') ≃
        (Fin k × X.Y) × (DW × (strType q (doubledWord xs.length) × A')) :=
      Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr e (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
    let mR : ((Fin k × strType q (doubledWord (x :: xs).length)) × X.Y) × A ≃
        ((Fin k × DW) × (strType q (doubledWord xs.length) × X.Y)) × A :=
      Equiv.prodCongr (liftStringTgtSplit (k := k) X.Y xs.length) (Equiv.refl _)
    have key : (SP X (x :: xs) ⊗ₖ (1 : Matrix A' A' ℂ)).submatrix id
          (Equiv.prodAssoc (Fin k × X.Y) (strType q (doubledWord (x :: xs).length)) A').symm *
        CP X.V ((BS (x :: xs).length n).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) =
        ((strComp M xfer roots conj keep positive d lxfer hpc R (SP X xs) (datumPiecePass X x) ⊗ₖ
            (1 : Matrix A' A' ℂ)).submatrix id (compMid X.Y A' (strType q (doubledWord xs.length))) *
          CP X.V ((CP (V₀) ((BS xs.length n).submatrix (Equiv.prodAssoc _ _ _).symm
            (Equiv.prodAssoc _ _ _).symm)).submatrix (Equiv.prodAssoc (Fin k) DW (strType q (doubledWord xs.length) × A')).symm
              (Equiv.prodAssoc (Fin k) DW (strType q (doubledWord xs.length) × A)).symm)).submatrix
          (fun p : ((Fin k × strType q (doubledWord (x :: xs).length)) × X.Y) × A' =>
            (((p.1.1.1, (e p.1.1.2).1), ((e p.1.1.2).2, p.1.2)), p.2))
          (fun p : (Fin k × X.Y) × (strType q (doubledWord (x :: xs).length) × A) =>
            (p.1, ((e p.2.1).1, ((e p.2.1).2, p.2.2)))) := by
      rw [← Matrix.submatrix_mul_equiv _ _ _ mE, datumStringPass_cons_eq,
        show BS (x :: xs).length n = (CP (V₀) ((BS xs.length n).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm)).submatrix (liftStringTgtSplit (k := k) A' xs.length)
            (liftStringTgtSplit (k := k) A xs.length) from
          besideStr_succ M xfer roots conj keep positive d lxfer hpc R xs.length n]
      congr 1
      calc _ = CP X.V (((CP (V₀) ((BS xs.length n).submatrix (Equiv.prodAssoc _ _ _).symm
            (Equiv.prodAssoc _ _ _).symm)).submatrix (Equiv.prodAssoc (Fin k) DW (strType q (doubledWord xs.length) × A')).symm
              (Equiv.prodAssoc (Fin k) DW (strType q (doubledWord xs.length) × A)).symm).submatrix
            (Prod.map id fun p : strType q (doubledWord (x :: xs).length) × A' => ((e p.1).1, ((e p.1).2, p.2)))
            (Prod.map id fun p : strType q (doubledWord (x :: xs).length) × A => ((e p.1).1, ((e p.1).2, p.2)))) := by
            congr 1
        _ = _ := passOver_submatrix _ _ _ _
    have key2 : (BC (x :: xs).length ((CP X.V (rightMulMat (frobRegAlg R) n)).submatrix
          (Equiv.prodAssoc (Fin k) X.Y A').symm (Equiv.prodAssoc (Fin k) X.Y A).symm)).submatrix
          (Equiv.prodAssoc (Fin k × strType q (doubledWord (x :: xs).length)) X.Y A')
          (Equiv.prodAssoc (Fin k × strType q (doubledWord (x :: xs).length)) X.Y A) *
        (SP X (x :: xs) ⊗ₖ (1 : Matrix A A ℂ)).submatrix id
          (Equiv.prodAssoc (Fin k × X.Y) (strType q (doubledWord (x :: xs).length)) A).symm =
        ((CP (V₀) ((BC xs.length ((CP X.V (rightMulMat (frobRegAlg R) n)).submatrix
            (Equiv.prodAssoc (Fin k) X.Y A').symm (Equiv.prodAssoc (Fin k) X.Y A).symm)).submatrix
              (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)).submatrix
            (compRows X.Y A' (strType q (doubledWord xs.length))) (compRows X.Y A (strType q (doubledWord xs.length))) *
          (strComp M xfer roots conj keep positive d lxfer hpc R (SP X xs) (datumPiecePass X x) ⊗ₖ
            (1 : Matrix A A ℂ)).submatrix id (compMid X.Y A (strType q (doubledWord xs.length)))).submatrix
          (fun p : ((Fin k × strType q (doubledWord (x :: xs).length)) × X.Y) × A' =>
            (((p.1.1.1, (e p.1.1.2).1), ((e p.1.1.2).2, p.1.2)), p.2))
          (fun p : (Fin k × X.Y) × (strType q (doubledWord (x :: xs).length) × A) =>
            (p.1, ((e p.2.1).1, ((e p.2.1).2, p.2.2)))) := by
      rw [← Matrix.submatrix_mul_equiv _ _ _ mR, datumStringPass_cons_eq]
      rfl
    rw [key, key2, core]

end StringInterchange

/-! ### Maps of right modules beside, and the left multiplications -/

section Helpers

variable {M xfer roots conj keep positive d lxfer hpc R}

set_option quotPrecheck false in
set_option hygiene false in
local notation "BC" => besC M xfer roots conj keep positive d lxfer hpc R

/-- **A map of right modules interchanges with a left-linear map carried past**: `(f ⊗ 1)(1_{Y₀} ⊗_𝒩 Z) =
(1_Y ⊗_𝒩 Z)(f ⊗ 1)`. -/
theorem carriedPast_interchange {Y Y₀ T T' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y₀] [DecidableEq Y₀]
    [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] (V : (Fp).Carrier Y) (V₀' : (Fp).Carrier Y₀)
    (f : Matrix (Fin k × Y) (Fin k × Y₀) ℂ)
    (hf : ∀ w, f * SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V₀') w =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R V) w * f)
    (Z : Matrix (Fin k × T') (Fin k × T) ℂ)
    (hZ : ∀ z, Z * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T' T' ℂ)) * Z) :
    (f ⊗ₖ (1 : Matrix T' T' ℂ)) * CP V₀' Z = CP V Z * (f ⊗ₖ (1 : Matrix T T ℂ)) := by
  have u := R.carrierPass_unitary V
  have u₀ := R.carrierPass_unitary V₀'
  refine passOver_interchange (frobRegAlg R) u.1 u.2 u₀.1 u₀.2 (fun w => ?_) (fun z => (hZ z).symm)
  have h := hf w
  rw [numberedRightAct_eq_conj, numberedRightAct_eq_conj] at h
  calc R.carrierPass V * f * (R.carrierPass V₀')ᴴ * ((1 : Matrix Y₀ Y₀ ℂ) ⊗ₖ rightMulR (frobRegAlg R) w)
      = R.carrierPass V * (f * ((R.carrierPass V₀')ᴴ * ((1 : Matrix Y₀ Y₀ ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) *
          R.carrierPass V₀')) * (R.carrierPass V₀')ᴴ := by
        simp only [Matrix.mul_assoc, u₀.2, Matrix.mul_one]
    _ = R.carrierPass V * (R.carrierPass V)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR (frobRegAlg R) w) *
          (R.carrierPass V * f * (R.carrierPass V₀')ᴴ) := by
        rw [h]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [u.2, Matrix.one_mul]

/-- `1_T ⊗_𝒩 Z` read in other coordinates of the strand beside. -/
theorem besC_submatrix {A A' B B' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B]
    [DecidableEq B] [Fintype B'] [DecidableEq B'] (Z : Matrix (Fin k × A') (Fin k × A) ℂ) (g' : B' → A') (g : B → A) :
    ∀ N : ℕ, BC N (Z.submatrix (Prod.map id g') (Prod.map id g)) = (BC N Z).submatrix (Prod.map id g') (Prod.map id g)
  | 0 => rfl
  | N + 1 => by
    simp only [besC]
    rw [besC_submatrix Z g' g N]
    rw [show ((BC N Z).submatrix (Prod.map id g') (Prod.map id g)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm = ((BC N Z).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm).submatrix (Prod.map id (Prod.map id g')) (Prod.map id (Prod.map id g)) from rfl,
      carriedPast_eq_passOver _ _ _ _ _ _ _ _ _ R _ (Matrix.submatrix _ _ _), passOver_submatrix]
    rfl

/-- `1_T ⊗_𝒩 (Z ⊗ 1)` is `(1_T ⊗_𝒩 Z) ⊗ 1`, regrouped. -/
theorem besC_kron_one {A A' B : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B]
    [DecidableEq B] (Z : Matrix (Fin k × A') (Fin k × A) ℂ) :
    ∀ N : ℕ, BC N ((Z ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) =
      (BC N Z ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
  | 0 => by
    ext ⟨⟨i, u⟩, a', b'⟩ ⟨⟨j, u'⟩, a, b⟩
    rfl
  | N + 1 => by
    simp only [besC]
    rw [besC_kron_one Z N]
    rw [show ((BC N Z ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
        ((((BC N Z).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) ⊗ₖ
          (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
            (Prod.map id fun p : strType q (doubledWord N) × (A' × B) => ((p.1, p.2.1), p.2.2))
            (Prod.map id fun p : strType q (doubledWord N) × (A × B) => ((p.1, p.2.1), p.2.2)) from rfl,
      carriedPast_eq_passOver _ _ _ _ _ _ _ _ _ R _ (Matrix.submatrix _ _ _), passOver_submatrix,
      ← carriedPast_eq_passOver, carriedPast_kron_assoc]
    rfl

/-- **An element of `𝒞` carried past the lifts of a word** is its left multiplication there. -/
theorem carriedPast_leftMulR_inC {O : OuterOpening (shoreFamily M)} {e : Fin k → ℂ}
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (U : List (LiftObj M xfer roots conj keep positive d hpc)) {T : Type} [Fintype T] [DecidableEq T] :
    CP (liftWordCarrier M xfer roots conj keep positive d lxfer hpc U) (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix T T ℂ)) =
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc U)
        (wordL M xfer roots conj keep positive d hpc U) ℂ)) ⊗ₖ (1 : Matrix T T ℂ) := by
  have h := wordRight_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R hC U
  unfold wordRight at h
  rw [carriedPast_kron, hC.1, ← numberedRightAct_eq_conj, h, ← hC.1]

end Helpers

/-! ### The transport respects products over `𝒩` -/

section Product

variable {M xfer roots conj keep positive d lxfer hpc R}

set_option quotPrecheck false in
set_option hygiene false in
local notation "SP" => datumStringPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "BS" => besideStr M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "BC" => besC M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "wc" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "OW" => PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "EN" => entriesOf M xfer roots conj keep positive d lxfer hpc R

/-- `1_T ⊗_𝒩 n` for the entries of a map of left modules is that map beside the string. -/
theorem besideStr_entries_eq_besC {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (N : ℕ)
    (h : Matrix (Fin k × X') (Fin k × X) ℂ)
    (hl : ∀ z, h * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X X ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X' X' ℂ)) * h) :
    BS N (EN h) = BC N h := by
  rw [besideStr_eq_besC, ← eq_rightMulMat_entriesOf M xfer roots conj keep positive d lxfer hpc R h hl]

/-- **The rule along a string for a product over `𝒩` of two maps** (Lemma 15.75 (T2b) (ii); the passage of a product
of two lifts being made factor by factor, (L2)): at a cut `e` of `𝒞`, from the rules for `h₁, h₁′` and `h₂, h₂′`, the
rule holds for `h₁ ⊗_𝒩 h₂` and `h₁′ ⊗_𝒩 h₂′`. -/
theorem strRelW_liftWordProd {O : OuterOpening (shoreFamily M)} (xs : List (Cs.X pieceSort)) {e f : Fin k → ℂ}
    (hC : InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O e)
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hf : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R f)
    {U U' V V' : List (LiftObj M xfer roots conj keep positive d hpc)}
    {h₁ h₁' : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ}
    {h₂ h₂' : Matrix (liftL M xfer roots conj keep positive d hpc k V') (liftL M xfer roots conj keep positive d hpc k V) ℂ}
    (hm₁ : h₁ ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R U U' e)
    (hm₁' : h₁' ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R U U' f)
    (hm₂' : h₂' ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R V V' f)
    (r₁ : StrRelW M xfer roots conj keep positive d lxfer hpc R xs U U' e h₁ h₁')
    (r₂ : StrRelW M xfer roots conj keep positive d lxfer hpc R xs V V' e h₂ h₂') :
    StrRelW M xfer roots conj keep positive d lxfer hpc R xs (U ++ V) (U' ++ V') e
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R h₁ h₂)
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R h₁' h₂') := by
  have L₁ := calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hm₁
  have L₁' := calcW_laws M xfer roots conj keep positive d lxfer hpc hper R hf hm₁'
  have L₂' := calcW_laws M xfer roots conj keep positive d lxfer hpc hper R hf hm₂'
  set N := xs.length
  set Sx := strType q (doubledWord N)
  set LP := liftWordProd M xfer roots conj keep positive d lxfer hpc R h₁ h₂
  set LP' := liftWordProd M xfer roots conj keep positive d lxfer hpc R h₁' h₂'
  have hLP' : ∀ z, LP' * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (WL (U ++ V)) (WL (U ++ V)) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (WL (U' ++ V')) (WL (U' ++ V')) ℂ)) * LP' :=
    fun z => liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R L₁'.1 L₁'.2.1 L₂'.1 z
  unfold StrRelW DatumStrRule at r₁ r₂ ⊢
  rw [besideStr_entries_eq_besC N h₁' L₁'.1] at r₁
  rw [besideStr_entries_eq_besC N h₂' L₂'.1] at r₂
  rw [besideStr_entries_eq_besC N LP' hLP']
  set E := (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL (U ++ V)) (WL (U ++ V)) ℂ)) ⊗ₖ (1 : Matrix Sx Sx ℂ)
  set rr := appendRows (k := k) U' V' Sx
  set rr₀ := appendRows (k := k) U V Sx
  set cc := appendCols (k := k) U V Sx
  set cc' := appendCols (k := k) U' V' Sx
  have hfun : ∀ W W' : List (LiftObj M xfer roots conj keep positive d hpc),
      (⇑(Equiv.prodCongr (liftAppend M xfer roots conj keep positive d hpc (k := k) W W') (Equiv.refl Sx)) ∘
        ⇑(appendCols (k := k) W W' Sx)) = ⇑(Equiv.prodAssoc (Fin k × WL W) (WL W') Sx).symm := by
    intro W W'
    funext p
    simp only [Function.comp, appendCols, strSrcSplit, liftAppend, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.coe_fn_mk, Prod.map, Equiv.coe_refl, id, Equiv.prodAssoc_symm_apply]
    erw [Equiv.apply_symm_apply]
  have F2 : (LP ⊗ₖ (1 : Matrix Sx Sx ℂ)).submatrix cc' cc =
      (h₁ ⊗ₖ (1 : Matrix (WL V' × Sx) (WL V' × Sx) ℂ)) *
        CP (wc U) ((h₂ ⊗ₖ (1 : Matrix Sx Sx ℂ)).submatrix (Equiv.prodAssoc (Fin k) (WL V') Sx).symm
          (Equiv.prodAssoc (Fin k) (WL V) Sx).symm) := by
    have e0 : (LP ⊗ₖ (1 : Matrix Sx Sx ℂ)).submatrix cc' cc =
        (((h₁ ⊗ₖ (1 : Matrix (WL V') (WL V') ℂ)) * CP (wc U) h₂) ⊗ₖ (1 : Matrix Sx Sx ℂ)).submatrix
          (⇑(Equiv.prodCongr (liftAppend M xfer roots conj keep positive d hpc (k := k) U' V') (Equiv.refl Sx)) ∘ ⇑cc')
          (⇑(Equiv.prodCongr (liftAppend M xfer roots conj keep positive d hpc (k := k) U V) (Equiv.refl Sx)) ∘ ⇑cc) := rfl
    rw [e0, hfun, hfun, ← kronOne_mul_kronOne, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc _ _ _).symm,
      kron_assoc_symm_submatrix, Matrix.one_kronecker_one, ← carriedPast_kron_assoc]
  have F3 : E.submatrix cc cc = (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) ⊗ₖ
      (1 : Matrix (WL V × Sx) (WL V × Sx) ℂ) := by
    ext ⟨⟨i, u⟩, v, t⟩ ⟨⟨j, u'⟩, v', t'⟩
    simp only [E, cc, appendCols, strSrcSplit, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.coe_fn_mk,
      Equiv.prodCongr_apply, Prod.map, Equiv.coe_refl, id, Matrix.kroneckerMap_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases h1 : u = u' <;> by_cases h2 : v = v' <;> by_cases h3 : t = t' <;> simp [h1, h2, h3]
  have hfunR : ∀ W W' : List (LiftObj M xfer roots conj keep positive d hpc),
      (Prod.map id ⇑(wordAppend M xfer roots conj keep positive d hpc W W') ∘ ⇑(appendRows (k := k) W W' Sx)) =
        ⇑(Equiv.prodAssoc (Fin k × Sx) (WL W) (WL W')) := by
    intro W W'
    funext p
    simp only [Function.comp, appendRows, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_refl, id,
      Equiv.prodAssoc_apply]
    erw [Equiv.apply_symm_apply]
  set Z₂ := (CP (wc U') h₂').submatrix (Equiv.prodAssoc (Fin k) (WL U') (WL V')).symm
    (Equiv.prodAssoc (Fin k) (WL U') (WL V)).symm
  have F4 : (BC N LP').submatrix rr rr₀ =
      (BC N Z₂).submatrix (Equiv.prodAssoc (Fin k × Sx) (WL U') (WL V')) (Equiv.prodAssoc (Fin k × Sx) (WL U') (WL V)) *
        (BC N h₁' ⊗ₖ (1 : Matrix (WL V) (WL V) ℂ)) := by
    have hX : (h₁' ⊗ₖ (1 : Matrix (WL V') (WL V') ℂ)) * CP (wc U) h₂' =
        CP (wc U') h₂' * (h₁' ⊗ₖ (1 : Matrix (WL V) (WL V) ℂ)) :=
      carriedPast_interchange (wc U') (wc U) h₁' (fun w => L₁'.2.1 w) h₂' (fun z => L₂'.1 z)
    have hLP : LP' = ((CP (wc U') h₂' * (h₁' ⊗ₖ (1 : Matrix (WL V) (WL V) ℂ))).submatrix
        (Equiv.prodAssoc (Fin k) (WL U') (WL V')).symm (Equiv.prodAssoc (Fin k) (WL U) (WL V)).symm).submatrix
          (Prod.map id ⇑(wordAppend M xfer roots conj keep positive d hpc U' V'))
          (Prod.map id ⇑(wordAppend M xfer roots conj keep positive d hpc U V)) := by
      simp only [LP']
      unfold liftWordProd
      rw [hX]
      rfl
    rw [hLP, besC_submatrix, ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) (WL U') (WL V)).symm,
      besC_mul, besC_kron_one, Matrix.submatrix_submatrix, hfunR, hfunR,
      ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k × Sx) (WL U') (WL V))]
    congr 1
  set QV' := (SP (OW V') xs).submatrix (Equiv.prodAssoc (Fin k) Sx (WL V')).symm (Equiv.prodAssoc (Fin k) (WL V') Sx).symm
  set QV := (SP (OW V) xs).submatrix (Equiv.prodAssoc (Fin k) Sx (WL V)).symm (Equiv.prodAssoc (Fin k) (WL V) Sx).symm
  set A1 := (SP (OW U') xs ⊗ₖ (1 : Matrix (WL V') (WL V') ℂ)).submatrix id
    (Equiv.prodAssoc (Fin k × WL U') Sx (WL V')).symm
  set A2 := (SP (OW U') xs ⊗ₖ (1 : Matrix (WL V) (WL V) ℂ)).submatrix id
    (Equiv.prodAssoc (Fin k × WL U') Sx (WL V)).symm
  set AU := (SP (OW U) xs ⊗ₖ (1 : Matrix (WL V) (WL V) ℂ)).submatrix id
    (Equiv.prodAssoc (Fin k × WL U) Sx (WL V)).symm
  set H1a := h₁ ⊗ₖ (1 : Matrix (WL V' × Sx) (WL V' × Sx) ℂ)
  set H1b := h₁ ⊗ₖ (1 : Matrix (Sx × WL V') (Sx × WL V') ℂ)
  set H1c := h₁ ⊗ₖ (1 : Matrix (Sx × WL V) (Sx × WL V) ℂ)
  set H2 := (h₂ ⊗ₖ (1 : Matrix Sx Sx ℂ)).submatrix (Equiv.prodAssoc (Fin k) (WL V') Sx).symm
    (Equiv.prodAssoc (Fin k) (WL V) Sx).symm
  set Lv := leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL V × Sx) (WL V × Sx) ℂ)
  set C' := (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) ⊗ₖ (1 : Matrix (WL V × Sx) (WL V × Sx) ℂ)
  set C'' := (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) ⊗ₖ (1 : Matrix (Sx × WL V) (Sx × WL V) ℂ)
  set B2 := (BC N h₂').submatrix (Equiv.prodAssoc (Fin k) Sx (WL V')).symm (Equiv.prodAssoc (Fin k) Sx (WL V)).symm
  set G := (BC N Z₂).submatrix (Equiv.prodAssoc (Fin k × Sx) (WL U') (WL V')) (Equiv.prodAssoc (Fin k × Sx) (WL U') (WL V))
  set K1 := BC N h₁' ⊗ₖ (1 : Matrix (WL V) (WL V) ℂ)
  have hPV' := datumStringPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R (OW V') xs
  have hPV := datumStringPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R (OW V) xs
  have I1a : CP (wc U') QV' * H1a = H1b * CP (wc U) QV' :=
    (carriedPast_interchange (wc U') (wc U) h₁ (fun w => L₁.2.1 w) QV' hPV').symm
  have hB2 : ∀ z, B2 * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (Sx × WL V) (Sx × WL V) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix (Sx × WL V') (Sx × WL V') ℂ)) * B2 := by
    intro z
    have := besideStr_leftLinear M xfer roots conj keep positive d lxfer hpc R N (EN h₂') z
    rwa [besideStr_entries_eq_besC N h₂' L₂'.1] at this
  have I1b : H1b * CP (wc U) B2 = CP (wc U') B2 * H1c :=
    carriedPast_interchange (wc U') (wc U) h₁ (fun w => L₁.2.1 w) B2 hB2
  have I2 := datumStringPass_interchange (OW U') (ofWord_hom R U') (EN h₂') xs
  rw [besideStr_entries_eq_besC N h₂' L₂'.1,
    ← eq_rightMulMat_entriesOf M xfer roots conj keep positive d lxfer hpc R h₂' L₂'.1] at I2
  change A1 * CP (wc U') B2 = G * A2 at I2
  have hC' : C' = CP (wc U) Lv := (carriedPast_leftMulR_inC hC U).symm
  have inner : QV' * H2 * Lv = B2 * QV * Lv := by
    have hE : Lv = ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL V) (WL V) ℂ)) ⊗ₖ (1 : Matrix Sx Sx ℂ)).submatrix
        (Equiv.prodAssoc (Fin k) (WL V) Sx).symm (Equiv.prodAssoc (Fin k) (WL V) Sx).symm := by
      rw [kron_assoc_symm_submatrix, Matrix.one_kronecker_one]
    simp only [QV', QV, H2, B2]
    rw [hE, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, r₂,
      ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) (WL V) Sx).symm,
      ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodAssoc (Fin k) Sx (WL V)).symm]
  have hcomm : CP (wc U) QV * C' = C'' * CP (wc U) QV :=
    carriedPast_leftLinear M xfer roots conj keep positive d lxfer hpc R (wc U) QV hPV e
  have hgen : ∀ {Rw : Type} [Fintype Rw] [DecidableEq Rw] (X : Matrix Rw ((Fin k × WL U') × Sx) ℂ) (Bm : Matrix Rw ((Fin k × WL U) × Sx) ℂ),
      X * (h₁ ⊗ₖ (1 : Matrix Sx Sx ℂ)) * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) ⊗ₖ
        (1 : Matrix Sx Sx ℂ)) = Bm → (X ⊗ₖ (1 : Matrix (WL V) (WL V) ℂ)).submatrix id
          (Equiv.prodAssoc (Fin k × WL U') Sx (WL V)).symm * H1c * C'' =
        (Bm ⊗ₖ (1 : Matrix (WL V) (WL V) ℂ)).submatrix id (Equiv.prodAssoc (Fin k × WL U) Sx (WL V)).symm := by
    intro Rw _ _ X Bm hX
    rw [← hX, ← kronOne_mul_kronOne, ← kronOne_mul_kronOne,
      ← Matrix.submatrix_mul_equiv _ _ id (Equiv.prodAssoc (Fin k × WL U) Sx (WL V)).symm,
      ← Matrix.submatrix_mul_equiv _ _ id (Equiv.prodAssoc (Fin k × WL U') Sx (WL V)).symm,
      kron_assoc_symm_submatrix, kron_assoc_symm_submatrix, Matrix.one_kronecker_one]
  have hgen2 : (((BC N h₁') * SP (OW U) xs * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) ⊗ₖ
      (1 : Matrix Sx Sx ℂ))) ⊗ₖ (1 : Matrix (WL V) (WL V) ℂ)).submatrix id
        (Equiv.prodAssoc (Fin k × WL U) Sx (WL V)).symm = K1 * AU * C'' := by
    rw [← kronOne_mul_kronOne, ← kronOne_mul_kronOne,
      ← Matrix.submatrix_mul_equiv _ _ id (Equiv.prodAssoc (Fin k × WL U) Sx (WL V)).symm,
      kron_assoc_symm_submatrix, Matrix.one_kronecker_one]
    rfl
  have hU : A2 * H1c * C'' = K1 * AU * C'' := by
    rw [hgen (SP (OW U') xs) _ r₁, hgen2]
  suffices H : (SP (OW (U' ++ V')) xs * (LP ⊗ₖ (1 : Matrix Sx Sx ℂ)) * E).submatrix rr cc =
      (BC N LP' * SP (OW (U ++ V)) xs * E).submatrix rr cc by
    rw [← submatrix_submatrix_equiv_symm (SP (OW (U' ++ V')) xs * (LP ⊗ₖ (1 : Matrix Sx Sx ℂ)) * E) rr cc, H,
      submatrix_submatrix_equiv_symm]
  rw [← Matrix.submatrix_mul_equiv (SP (OW (U' ++ V')) xs * (LP ⊗ₖ (1 : Matrix Sx Sx ℂ))) E rr cc cc,
    ← Matrix.submatrix_mul_equiv (SP (OW (U' ++ V')) xs) (LP ⊗ₖ (1 : Matrix Sx Sx ℂ)) rr cc' cc,
    datumStringPass_append_split R U' V' xs, F2,
    ← Matrix.submatrix_mul_equiv (BC N LP' * SP (OW (U ++ V)) xs) E rr cc cc,
    ← Matrix.submatrix_mul_equiv (BC N LP') (SP (OW (U ++ V)) xs) rr rr₀ cc,
    datumStringPass_append_split R U V xs, F4, F3]
  unfold splitForm
  show A1 * CP (wc U') QV' * (H1a * CP (wc U) H2) * C' = G * K1 * (AU * CP (wc U) QV) * C'
  calc A1 * CP (wc U') QV' * (H1a * CP (wc U) H2) * C'
      = A1 * (CP (wc U') QV' * H1a) * CP (wc U) H2 * C' := by simp only [Matrix.mul_assoc]
    _ = A1 * (H1b * CP (wc U) QV') * CP (wc U) H2 * C' := by rw [I1a]
    _ = A1 * H1b * CP (wc U) (QV' * H2 * Lv) := by
        rw [hC', carriedPast_mul, carriedPast_mul]; simp only [Matrix.mul_assoc]
    _ = A1 * H1b * CP (wc U) (B2 * QV * Lv) := by rw [inner]
    _ = A1 * (H1b * CP (wc U) B2) * CP (wc U) QV * C' := by
        rw [carriedPast_mul, carriedPast_mul, ← hC']; simp only [Matrix.mul_assoc]
    _ = A1 * (CP (wc U') B2 * H1c) * CP (wc U) QV * C' := by rw [I1b]
    _ = G * A2 * H1c * CP (wc U) QV * C' := by rw [← Matrix.mul_assoc A1, I2]
    _ = G * (A2 * H1c * C'') * CP (wc U) QV := by
        rw [Matrix.mul_assoc _ (CP (wc U) QV) C', hcomm]; simp only [Matrix.mul_assoc]
    _ = G * (K1 * AU * C'') * CP (wc U) QV := by rw [hU]
    _ = G * K1 * (AU * CP (wc U) QV) * C' := by simp only [Matrix.mul_assoc]; rw [hcomm]

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

/-- **The transport respects products over `𝒩`** (Lemma 15.75 (T2b) (ii); the passage of a product of two lifts being
made factor by factor, (L2)): along a string with the cuts reached from `e` to `ẽ`, `h₁ ⊗_𝒩 h₂ ↦ h₁′ ⊗_𝒩 h₂′` for maps
`h₁, h₂` of the calculus at `e` and `h₁′, h₂′` at `ẽ` with `h₁ ↦ h₁′`, `h₂ ↦ h₂′`. -/
theorem strRelWProdLaw_of_chain {O : OuterOpening (shoreFamily M)} {xs : List (Cs.X pieceSort)} {e f : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hch : WordChain M xfer roots conj keep positive d lxfer hpc R O xs e f) :
    StrRelWProdLaw M xfer roots conj keep positive d lxfer hpc hper R xs e f := by
  intro U U' V V' h₁ h₁' h₂ h₂' hm₁ hm₂ hm₁' hm₂' r₁ r₂
  have hf := wordChain_end M xfer roots conj keep positive d lxfer hpc R xs e f he hch
  cases xs with
  | nil =>
    have hfe : f = e := hch
    subst hfe
    have L₁ := calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hm₁
    have L₂ := calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hm₂
    have hsame : ∀ {W W' : List (LiftObj M xfer roots conj keep positive d hpc)}
        {g g' : Matrix (liftL M xfer roots conj keep positive d hpc k W') (liftL M xfer roots conj keep positive d hpc k W) ℂ},
        g ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R W W' f →
        g' ∈ calcW M xfer roots conj keep positive d lxfer hpc hper R W W' f →
        StrRelW M xfer roots conj keep positive d lxfer hpc R [] W W' f g g' → g' = g := by
      intro W W' g g' hg hg' hr
      have hn := strW_nil M xfer roots conj keep positive d lxfer hpc R f g
        (calcW_laws M xfer roots conj keep positive d lxfer hpc hper R he hg).1
      have hs := strRelW_sub M xfer roots conj keep positive d lxfer hpc R hr hn
      rw [sub_self] at hs
      exact sub_eq_zero.mp (strW_fst_zero M xfer roots conj keep positive d lxfer hpc hper R (O := O) [] he rfl
        ((calcW M xfer roots conj keep positive d lxfer hpc hper R W W' f).sub_mem hg' hg) hs)
    rw [hsame hm₁ hm₁' r₁, hsame hm₂ hm₂' r₂]
    exact strW_nil M xfer roots conj keep positive d lxfer hpc R f _
      (fun z => liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R L₁.1 L₁.2.1 L₂.1 z)
  | cons x xs =>
    obtain ⟨e', -, -, -, hC, -⟩ := hch
    exact strRelW_liftWordProd hper (x :: xs) hC he hf hm₁ hm₁' hm₂' r₁ r₂

end Product

end SymPlGH.Paper.Section15Steps
