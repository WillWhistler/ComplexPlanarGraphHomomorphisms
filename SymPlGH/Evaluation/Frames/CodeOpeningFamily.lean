module

public import SymPlGH.Evaluation.Frames.CodeOpeningCoordinates
public import SymPlGH.Evaluation.Frames.PassageBraid
public import SymPlGH.Evaluation.Frames.CodeFamily
public import SymPlGH.Core.RestrictedProbePassageLaw
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints
public import SymPlGH.Core.CopyExchangeProjection

/-!
# The code of the first opening as a code family

See Lemma 13.19 (a code is a special commutative dagger Frobenius algebra whose
self-passage is unitary, natural for the COPY maps and the unit, satisfies the braid relations and
fixes the copy map, Lemma 13.9) applied to the code `K` of the first opening (Lemma 17.6).

In the orthonormal basis of copied idempotents of `K` (`CodeOpeningCoordinates.copyCoordinates`),
the passage of `K` through itself is the compression of the crossing of the pair word by the
isometry `ι` onto `K`. It is a `CodeFamily` on one code (`CopyCoordinates.codeFamily`): the
crossing commutes with the projection `P_K` on each wire (naturality for `P_K`), it is natural for
the product and the unit of `K` (naturality for `μ_K`, `η_K`, with the reverse hexagon and the
crossings with the empty word), and it satisfies the braid relation (`Passage.probeHalfBraid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Structural
open scoped Matrix Kronecker

section Compression

variable {Y A B : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]

/-- The compression of a passage by a chart of its carrier, as a matrix product. -/
theorem restrictProbePassage_eq_mul {U : Type} [Fintype U] [DecidableEq U] (J : Matrix Y A ℂ)
    (R : Matrix (Y × U) (U × Y) ℂ) :
    restrictProbePassage J R = (Jᴴ ⊗ₖ (1 : Matrix U U ℂ)) * R * ((1 : Matrix U U ℂ) ⊗ₖ J) := by
  ext ⟨i, a⟩ ⟨b, j⟩
  simp [restrictProbePassage, passageBlock, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Finset.sum_mul]

/-- A passage commuting with a carrier matrix on both carrier legs has blocks commuting with it. -/
theorem passageBlock_commute_of {U : Type} [Fintype U] [DecidableEq U]
    (R : Matrix (Y × U) (U × Y) ℂ) (Q : Matrix Y Y ℂ)
    (h : R * ((1 : Matrix U U ℂ) ⊗ₖ Q) = (Q ⊗ₖ (1 : Matrix U U ℂ)) * R) (a b : U) :
    passageBlock R a b * Q = Q * passageBlock R a b := by
  ext y y'
  have e := congrFun (congrFun h (y, a)) (b, y')
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, passageBlock] at e ⊢
  exact e

/-- A passage natural for the constant vector has the unit row sums of its blocks. -/
theorem passageBlock_rowSum_of_unitNatural {U : Type} [Fintype U] [DecidableEq U]
    (R : Matrix (Y × U) (U × Y) ℂ)
    (h : MatrixPassNatural (unitCarrierPassage (H := Y)) R (Matrix.of fun (_ : U) (_ : Unit) => (1 : ℂ)))
    (a : U) : ∑ b, passageBlock R a b = 1 := by
  ext y y'
  unfold MatrixPassNatural at h
  have e := congrFun (congrFun h (y, a)) ((), y')
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    unitCarrierPassage] at e
  simp [Matrix.sum_apply, passageBlock]
  rw [e, Matrix.one_apply]
  split_ifs <;> simp

/-- Naturality for a map through an isometric natural inclusion cancels the inclusion. -/
theorem matrixPassNatural_cancel {U V W : Type} [Fintype U] [DecidableEq U] [Fintype V]
    [DecidableEq V] [Fintype W] [DecidableEq W]
    {source : Matrix (Y × U) (U × Y) ℂ} {small : Matrix (Y × W) (W × Y) ℂ}
    {big : Matrix (Y × V) (V × Y) ℂ} {J : Matrix V W ℂ} {M : Matrix W U ℂ}
    (iso : Jᴴ * J = 1) (nat : MatrixPassNatural small big J)
    (h : MatrixPassNatural source big (J * M)) : MatrixPassNatural source small M := by
  unfold MatrixPassNatural at nat h ⊢
  have cancel : ((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ J) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, iso, Matrix.one_kronecker_one]
  have lifted : ((1 : Matrix Y Y ℂ) ⊗ₖ J) * (small * (M ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ J) * (((1 : Matrix Y Y ℂ) ⊗ₖ M) * source) := by
    rw [← Matrix.mul_assoc, ← nat, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, h,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  calc small * (M ⊗ₖ (1 : Matrix Y Y ℂ))
      = ((1 : Matrix Y Y ℂ) ⊗ₖ Jᴴ) * (((1 : Matrix Y Y ℂ) ⊗ₖ J) * (small * (M ⊗ₖ (1 : Matrix Y Y ℂ)))) := by
        rw [← Matrix.mul_assoc, cancel, Matrix.one_mul]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ M) * source := by
        rw [lifted, ← Matrix.mul_assoc, cancel, Matrix.one_mul]

end Compression

section Successive

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A matrix `cX` whose entries are the hexagon sums `∑ w, c (z, x) (x0, w) * c (w, y) (y0, z0)` is
    the successive cable passage of `c` with itself. -/
theorem successive_of_hexEntry (c : Matrix (I × I) (I × I) ℂ)
    (cX : Matrix (I × (I × I)) ((I × I) × I) ℂ)
    (hex : ∀ z x y x0 y0 z0 : I, cX (z, (x, y)) ((x0, y0), z0) = ∑ w, c (z, x) (x0, w) * c (w, y) (y0, z0)) :
    cX = successiveCablePassage c c := by
  ext ⟨z, x, y⟩ ⟨⟨x0, y0⟩, z0⟩
  rw [hex]
  rfl

/-- The crossing of a doubled word with the word is the successive passage of the two crossings
(the reverse hexagon). -/
theorem passage_cross_pair_eq {L : Type} {F : Alphabet L} (T : Passage F) (W : Word L) :
    T.c (.tensor W W) W = successiveCablePassage (T.c W W) (T.c W W) :=
  successive_of_hexEntry (T.c W W) (T.c (.tensor W W) W) (hexEntry_of _ _ (T.hexagon_reverse W W W))

end Successive

namespace CodeOpeningCoordinates

namespace CopyCoordinates

variable {F : Alphabet Unit} {T : Passage F} {Kin : CodeOpeningInput T} (B : CopyCoordinates Kin)

local notation "Ip" => Index F.dim pair
local notation "Tc" => T.c pair pair

/-- The crossing of the pair word with the code `K`, the passing word compressed onto `K`. -/
def codePass : Matrix (Ip × Fin B.k) (Fin B.k × Ip) ℂ :=
  ((1 : Matrix Ip Ip ℂ) ⊗ₖ B.iotaᴴ) * Tc * (B.iota ⊗ₖ (1 : Matrix Ip Ip ℂ))

/-- The code inclusion is natural for the code passage. -/
theorem codePass_natural : MatrixPassNatural B.codePass Tc B.iota := by
  unfold MatrixPassNatural codePass
  have nat := T.natural_left Kin.code_mem pair
  calc Tc * (B.iota ⊗ₖ (1 : Matrix Ip Ip ℂ))
      = Tc * ((Kin.code ⊗ₖ (1 : Matrix Ip Ip ℂ)) * (B.iota ⊗ₖ (1 : Matrix Ip Ip ℂ))) := by
        rw [← Matrix.mul_kronecker_mul, B.code_mul_iota, Matrix.one_mul]
    _ = ((1 : Matrix Ip Ip ℂ) ⊗ₖ Kin.code) * Tc * (B.iota ⊗ₖ (1 : Matrix Ip Ip ℂ)) := by
        rw [← Matrix.mul_assoc, nat]
    _ = ((1 : Matrix Ip Ip ℂ) ⊗ₖ B.iota) * (((1 : Matrix Ip Ip ℂ) ⊗ₖ B.iotaᴴ) * Tc *
          (B.iota ⊗ₖ (1 : Matrix Ip Ip ℂ))) := by
        rw [← B.iota_range, show (1 : Matrix Ip Ip ℂ) ⊗ₖ (B.iota * B.iotaᴴ) =
          ((1 : Matrix Ip Ip ℂ) ⊗ₖ B.iota) * ((1 : Matrix Ip Ip ℂ) ⊗ₖ B.iotaᴴ) by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
        simp only [Matrix.mul_assoc]

/-- The code passage intertwines the code projection. -/
theorem codePass_carrier :
    B.codePass * ((1 : Matrix (Fin B.k) (Fin B.k) ℂ) ⊗ₖ Kin.code) =
      (Kin.code ⊗ₖ (1 : Matrix (Fin B.k) (Fin B.k) ℂ)) * B.codePass := by
  have nat := T.natural_right pair Kin.code_mem
  unfold codePass
  calc ((1 : Matrix Ip Ip ℂ) ⊗ₖ B.iotaᴴ) * Tc * (B.iota ⊗ₖ (1 : Matrix Ip Ip ℂ)) *
        ((1 : Matrix (Fin B.k) (Fin B.k) ℂ) ⊗ₖ Kin.code)
      = ((1 : Matrix Ip Ip ℂ) ⊗ₖ B.iotaᴴ) * (Tc * ((1 : Matrix Ip Ip ℂ) ⊗ₖ Kin.code)) *
          (B.iota ⊗ₖ (1 : Matrix Ip Ip ℂ)) := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    _ = (Kin.code ⊗ₖ (1 : Matrix (Fin B.k) (Fin B.k) ℂ)) * (((1 : Matrix Ip Ip ℂ) ⊗ₖ B.iotaᴴ) * Tc *
          (B.iota ⊗ₖ (1 : Matrix Ip Ip ℂ))) := by
        rw [nat]
        simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- Each block of the code passage keeps the code. -/
theorem codePass_keeps (a b : Fin B.k) (v : Fin B.k → ℂ) :
    ∃ w : Fin B.k → ℂ, passageBlock B.codePass a b *ᵥ (B.iota *ᵥ v) = B.iota *ᵥ w := by
  refine ⟨B.iotaᴴ *ᵥ (passageBlock B.codePass a b *ᵥ (B.iota *ᵥ v)), ?_⟩
  have comm := passageBlock_commute_of B.codePass Kin.code B.codePass_carrier a b
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    B.iota_range, ← comm, Matrix.mul_assoc, B.code_mul_iota]

/-- The self-passage of `K` in copy coordinates is the compression of `codePass` by `ι`. -/
theorem restrict_codePass : restrictProbePassage B.iota B.codePass = B.selfPassage := by
  rw [restrictProbePassage_eq_mul, codePass, selfPassage, Matrix.conjTranspose_kronecker]
  simp only [← Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- The product of `K` in copy coordinates. -/
def coordMul : Matrix (Fin B.k) (Fin B.k × Fin B.k) ℂ := B.iotaᴴ * Kin.mul * (B.iota ⊗ₖ B.iota)

/-- The multiplication restricted to the code is the code inclusion composed with the coordinate
    multiplication. -/
theorem mul_iota : Kin.mul * (B.iota ⊗ₖ B.iota) = B.iota * B.coordMul := by
  rw [coordMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, B.iota_range, output Kin]

/-- The adjoint of the code inclusion sends the code vector `e b` to the basis vector at `b`. -/
theorem iota_adjoint_e (b : Fin B.k) : B.iotaᴴ * B.e b = Matrix.single b () (1 : ℂ) := by
  rw [← B.iota_col, ← Matrix.mul_assoc, B.iota_isometry, Matrix.one_mul]

/-- The coordinate multiplication of the first opening is the coordinate copy. -/
theorem coordMul_eq : B.coordMul = (coordinateCopy (C := Fin B.k))ᴴ := by
  have col (b c : Fin B.k) : B.coordMul * Matrix.single (b, c) () (1 : ℂ) =
      if b = c then Matrix.single b () (1 : ℂ) else 0 := by
    rw [coordMul, Matrix.mul_assoc, Matrix.mul_assoc, B.iotaiota_single, B.prod]
    split_ifs
    · exact B.iota_adjoint_e b
    · exact Matrix.mul_zero _
  ext a ⟨b, c⟩
  have e := congrFun (congrFun (col b c) a) ()
  simp only [Matrix.mul_apply, Matrix.single_apply, Fintype.sum_prod_type] at e
  simp [coordinateCopy, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single b (fun x _ hx => by simp [Ne.symm hx]) (by simp),
    Finset.sum_eq_single c (fun y _ hy => by simp [Ne.symm hy]) (by simp)] at e
  simp only [and_true, ↓reduceIte, mul_one] at e
  rw [e]
  by_cases hbc : b = c
  · subst hbc
    by_cases hab : b = a
    · simp [hab]
    · simp [hab]
  · simp only [hbc, ↓reduceIte, Matrix.zero_apply]
    split_ifs with h
    · exact absurd (h.1.trans h.2.symm) hbc
    · rfl

/-- The crossing of the pair word is natural for the product of `K`, compressed on the passing
side. -/
theorem codePass_mulNatural :
    MatrixPassNatural (successiveCablePassage B.codePass B.codePass) B.codePass B.coordMul := by
  have phys : MatrixPassNatural (successiveCablePassage Tc Tc) Tc Kin.mul := by
    unfold MatrixPassNatural
    rw [← passage_cross_pair_eq]
    exact T.natural_left Kin.mul_mem pair
  have comp := phys.mul (B.codePass_natural.kronecker B.codePass_natural)
  rw [B.mul_iota] at comp
  exact matrixPassNatural_cancel B.iota_isometry B.codePass_natural comp

/-- The coordinate unit, the constant vector. -/
def coordUnit : Matrix (Fin B.k) Unit ℂ := Matrix.of fun _ _ => 1

/-- The unit of the first opening is the code inclusion applied to the coordinate unit. -/
theorem unit_eq_iota : Kin.unit = B.iota * B.coordUnit := by
  rw [← B.sum]
  ext x u
  simp [iota, coordUnit, Matrix.mul_apply, Matrix.sum_apply]

/-- The code passage is natural for the unit carrier passage. -/
theorem codePass_unitNatural :
    MatrixPassNatural (unitCarrierPassage (H := Ip)) B.codePass B.coordUnit := by
  have empty : T.c .empty pair = unitCarrierPassage (H := Ip) := by
    ext ⟨x, u⟩ ⟨v, x'⟩
    rw [Passage.c_empty_left]
    simp [unitCarrierPassage, Matrix.one_apply]
  have phys : MatrixPassNatural (unitCarrierPassage (H := Ip)) Tc (B.iota * B.coordUnit) := by
    unfold MatrixPassNatural
    rw [← empty, ← B.unit_eq_iota]
    exact T.natural_left Kin.unit_mem pair
  exact matrixPassNatural_cancel B.iota_isometry B.codePass_natural phys

/-- The self-passage of the code is unitary. -/
theorem selfPassage_unitary :
    B.selfPassageᴴ * B.selfPassage = 1 ∧ B.selfPassage * B.selfPassageᴴ = 1 := by
  rw [B.selfPassage_adjoint]
  exact ⟨B.selfPassage_square, B.selfPassage_square⟩

/-- The self-passage of `K` is natural for the coordinate product. -/
theorem selfPassage_mulNatural :
    MatrixPassNatural (successiveCablePassage B.selfPassage B.selfPassage) B.selfPassage
      (coordinateCopy (C := Fin B.k))ᴴ := by
  have h := B.codePass_mulNatural.restrict_probe_product B.iota B.iota_isometry B.codePass_keeps
  rwa [B.restrict_codePass, B.coordMul_eq] at h

/-- The blocks of the self-passage in each row sum to the identity. -/
theorem selfPassage_rowSum (a : Fin B.k) : ∑ b, passageBlock B.selfPassage a b = 1 := by
  rw [← B.restrict_codePass]
  exact restrictProbePassage_probeUnit B.iota B.iota_isometry _
    (passageBlock_rowSum_of_unitNatural _ B.codePass_unitNatural) a

/-- The self-passage has checkerboard block projections. -/
theorem selfPassage_magic : CheckerboardBlockProjections B.selfPassage :=
  checkerboardBlockProjections_of_copyNatural B.selfPassage B.selfPassage_unitary.1
    B.selfPassage_unitary.2 B.selfPassage_mulNatural B.selfPassage_rowSum

/-- The self-passage blocks satisfy the unit flip relation. -/
theorem selfPassage_unitFlip (a b : Fin B.k) :
    passageBlock B.selfPassage a b *ᵥ (fun _ : Fin B.k => (1 : ℂ)) =
      if a = b then (fun _ : Fin B.k => (1 : ℂ)) else 0 := by
  funext x
  have col := congrFun (congrFun (B.selfPassage_magic.columnSum x) b) a
  simp only [Matrix.sum_apply, passageBlock] at col
  have adj (y : Fin B.k) : B.selfPassage (x, a) (b, y) = star (B.selfPassage (b, y) (x, a)) := by
    conv_lhs => rw [← B.selfPassage_adjoint]
    rfl
  have sum : ∑ y, B.selfPassage (x, a) (b, y) = if a = b then 1 else 0 := by
    simp only [adj, ← star_sum, col, Matrix.one_apply]
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [Matrix.mulVec, dotProduct, mul_one, passageBlock]
  rw [sum]
  split_ifs <;> rfl

/-- The self-passage satisfies the probe half-braid relation. -/
theorem selfPassage_braid : ProbeHalfBraid B.selfPassage B.selfPassage B.selfPassage :=
  probeHalfBraid_compress Tc Kin.code B.iota B.iota_isometry B.iota_range
    (passage_commute_code (Kin := Kin)) (Passage.probeHalfBraid T pair)

/-- The self-passage fixes the copy matrix. -/
theorem selfPassage_fixesCopy :
    B.selfPassage * Frames.copyMatrix (Fin B.k) = Frames.copyMatrix (Fin B.k) := by
  ext ⟨p, q⟩ i
  have h := congrFun (congrFun (B.selfPassage_fix i) (p, q)) ()
  simp only [Matrix.mul_apply, Matrix.single_apply, Fintype.sum_prod_type] at h
  simp only [Matrix.mul_apply, Frames.copyMatrix, Fintype.sum_prod_type]
  simp only [Prod.mk.injEq, and_true] at h
  convert h using 1
  · simp only [@eq_comm _ i]
  · simp only [@eq_comm _ i]

/-- **The code of the first opening is a code family on one code** (Lemma 13.19): in the orthonormal
basis of copied idempotents, the self-passage of `K` is unitary, a magic array, natural for the unit,
self-adjoint, satisfies the braid relation and fixes the copy map. -/
def codeFamily : CodeFamily Unit where
  X _ := Fin B.k
  cross _ _ := B.selfPassage
  unitary _ _ := B.selfPassage_unitary
  magic _ _ := B.selfPassage_magic
  unitFlip _ _ := B.selfPassage_unitFlip
  opposite _ _ := B.selfPassage_adjoint.symm
  braid _ _ _ := B.selfPassage_braid
  fixesCopy _ := B.selfPassage_fixesCopy

end CopyCoordinates

end CodeOpeningCoordinates

end SymPlGH.Evaluation.Frames
