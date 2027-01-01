module

public import SymPlGH.Evaluation.Frames.CodeOpeningFamily
public import SymPlGH.Core.ProbeHalfBraidCableNaturality
public import SymPlGH.Core.ProbeHalfBraidRestriction
public import SymPlGH.Evaluation.Odd.Fine.PairedCrossing

/-!
# Several codes in matrix coordinates as a code family (Theorem 13.16 and Lemma 13.19)

Section 13: consider finitely many codes with unitary self and mixed passages. Here
a nonzero special dagger Frobenius algebra can also be used as a code, with the braid relations,
opposite passages inverse, naturality for the products, units and
their adjoints, and each self-passage fixing `Δ`; with Lemma 13.19 (a carrier passed by the codes), for the
codes of the odd reference
(Lemma 15.17): several codes, each a commutative special dagger Frobenius product on the range
of a projection, with physical crossings between them.

* `MatrixCode`: a commutative special dagger Frobenius product `m`, unit `η`, supported on the
  range of a Hermitian projection `P` (the inputs of `Frames.exists_copyBasis`); its coordinates
  (`MatrixCode.Coordinates`, an orthonormal basis of copied idempotents) and their isometry `ι`
  onto the range of `P`.
* `PassLaws K T`: a physical passage `T` of the code `K` through a carrier is unitary, preserves
  the range of `P` on the passing leg, and is natural for the product and the unit of `K`.
  Compressed on the passing leg by `ι` (`Coordinates.probePass`) it is a unitary magic array.
* `MatrixCodeFamily σ`: codes `code s` with physical crossings `T s t` of `s` through `t`,
  each with `PassLaws`, preserving the range of the carrier code, inverse to the opposite crossing
  on the ranges, with the braid relations and `T s s m† = m†`. Compressed by the coordinates of
  both codes it is a `CodeFamily σ` (`MatrixCodeFamily.codeFamily`).
* `MatrixCodeFamily.Carrier F Y`: physical passages of every code through `Y` with `PassLaws` and
  the braid with the crossings; compressed on the passing leg it is a `CodeFamily.Carrier`
  (`MatrixCodeFamily.Carrier.carrier`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Matrix Kronecker

section CompressProbes

variable {P Q X : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  [Fintype X] [DecidableEq X]

/-- **Compressing both passing codes of a half-braid** along isometric charts carried by their
passages and by their crossing. -/
alias probeHalfBraid_compressProbes := SymPlGH.Evaluation.Odd.Fine.ProbeHalfBraid.compress_probes

end CompressProbes

/-- **A code in matrix coordinates**: a commutative special dagger Frobenius product supported on
the range of a Hermitian projection. -/
structure MatrixCode where
  /-- The physical index set. -/
  H : Type
  [fintype : Fintype H]
  [decEq : DecidableEq H]
  /-- The projection onto the code. -/
  P : Matrix H H ℂ
  /-- The product and the unit. -/
  m : Matrix H (H × H) ℂ
  η : Matrix H Unit ℂ
  idem : P * P = P
  adj : Pᴴ = P
  supp : SupportedUnitalProduct P m η
  frob : SpecialDaggerFrobeniusMatrix m η P
  comm : ∀ x y z, m x (y, z) = m x (z, y)

attribute [instance] MatrixCode.fintype MatrixCode.decEq

/-- **The laws of a physical passage of a code through a carrier**: unitary, preserving the range
of the code on the passing leg, natural for the product and the unit of the code. -/
structure PassLaws (K : MatrixCode) {Y : Type} [Fintype Y] [DecidableEq Y]
    (T : Matrix (Y × K.H) (K.H × Y) ℂ) : Prop where
  iso : Tᴴ * T = 1
  coiso : T * Tᴴ = 1
  support : T * (K.P ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ K.P) * T
  mul : MatrixPassNatural (successiveCablePassage T T) T K.m
  unit : MatrixPassNatural (unitCarrierPassage (H := Y)) T K.η

namespace MatrixCode

variable (K : MatrixCode)

/-- An orthonormal basis of copied idempotents of the code. -/
structure Coordinates where
  k : ℕ
  e : Fin k → Matrix K.H Unit ℂ
  prod : ∀ a b, K.m * columnTensor (e a) (e b) = if a = b then e a else 0
  sum : ∑ a, e a = K.η
  orth : ∀ a b, ((e a)ᴴ * e b) () () = if a = b then 1 else 0
  span : Submodule.span ℂ (Set.range e) = frobeniusSupportedPoints K.P
  copy : ∀ a, K.mᴴ * e a = columnTensor (e a) (e a)

/-- Every code has coordinates. -/
theorem nonempty_coordinates : Nonempty K.Coordinates := by
  obtain ⟨k, e, h1, h2, h3, h4, h5⟩ := SymPlGH.Evaluation.Frames.exists_copyBasis K.P K.m K.η
    K.idem K.adj K.supp K.frob K.comm
  exact ⟨⟨k, e, h1, h2, h3, h4, h5⟩⟩

/-- A choice of coordinates of the code. -/
def coords : K.Coordinates := Classical.choice K.nonempty_coordinates

namespace Coordinates

variable {K} (B : K.Coordinates)

/-- The isometry of the coordinate space onto the code. -/
def iota : Matrix K.H (Fin B.k) ℂ := Matrix.of fun x a => B.e a x ()

/-- The coordinate isometry sends the basis vector `a` to the block unit `e a`. -/
theorem iota_col (a : Fin B.k) : B.iota * Matrix.single a () (1 : ℂ) = B.e a := by
  ext x u; cases u; simp [iota, Matrix.mul_apply, Matrix.single_apply]

/-- The coordinate isometry of a code is an isometry. -/
theorem iota_isometry : B.iotaᴴ * B.iota = 1 := by
  ext a b
  have := B.orth a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, iota, Matrix.of_apply] at this ⊢
  rw [this, Matrix.one_apply]

/-- The code projection fixes the coordinate isometry. -/
theorem P_mul_iota : K.P * B.iota = B.iota := by
  ext x a
  have mem : B.e a ∈ frobeniusSupportedPoints K.P := B.span ▸ Submodule.subset_span ⟨a, rfl⟩
  have := congrFun (congrFun (show K.P * B.e a = B.e a from mem) x) ()
  simpa [iota, Matrix.mul_apply] using this

/-- The adjoint coordinate isometry absorbs the code projection. -/
theorem iota_adjoint_P : B.iotaᴴ * K.P = B.iotaᴴ := by
  have := congrArg Matrix.conjTranspose B.P_mul_iota
  rwa [Matrix.conjTranspose_mul, K.adj] at this

/-- The range projection of the coordinate isometry is the projection of the code. -/
theorem iota_range : B.iota * B.iotaᴴ = K.P := by
  have fixes : ∀ v : Matrix K.H Unit ℂ, K.P * v = v → B.iota * B.iotaᴴ * v = v := by
    intro v hv
    have mem : v ∈ Submodule.span ℂ (Set.range B.e) := B.span ▸ hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp mem
    simp only [Matrix.mul_sum, Matrix.mul_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← B.iota_col]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B.iotaᴴ, iota_isometry, Matrix.one_mul]
  calc B.iota * B.iotaᴴ = B.iota * B.iotaᴴ * K.P := by rw [Matrix.mul_assoc, B.iota_adjoint_P]
    _ = K.P := by
      ext x y
      have := fixes (K.P * Matrix.single y () (1 : ℂ))
        (by rw [← Matrix.mul_assoc, K.idem])
      have := congrFun (congrFun this x) ()
      simpa [Matrix.mul_apply, Matrix.single_apply, Matrix.mul_assoc] using this

/-- The adjoint coordinate isometry sends the block unit `e b` to the basis vector `b`. -/
theorem iota_adjoint_e (b : Fin B.k) : B.iotaᴴ * B.e b = Matrix.single b () (1 : ℂ) := by
  rw [← B.iota_col, ← Matrix.mul_assoc, B.iota_isometry, Matrix.one_mul]

/-- The Kronecker square of the coordinate isometry is an isometry. -/
theorem iotaiota_isometry : (B.iota ⊗ₖ B.iota)ᴴ * (B.iota ⊗ₖ B.iota) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, B.iota_isometry,
    Matrix.one_kronecker_one]

/-- The Kronecker square of the coordinate isometry sends `(c, d)` to the column tensor of `e c`
    and `e d`. -/
theorem iotaiota_single (c d : Fin B.k) :
    (B.iota ⊗ₖ B.iota) * Matrix.single (c, d) () (1 : ℂ) = columnTensor (B.e c) (B.e d) := by
  rw [← columnTensor_single, kronecker_mul_columnTensor, B.iota_col, B.iota_col]

/-- The product of the code in coordinates. -/
def coordMul : Matrix (Fin B.k) (Fin B.k × Fin B.k) ℂ := B.iotaᴴ * K.m * (B.iota ⊗ₖ B.iota)

/-- The code multiplication on coordinates is the coordinate multiplication. -/
theorem mul_iota : K.m * (B.iota ⊗ₖ B.iota) = B.iota * B.coordMul := by
  rw [coordMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, B.iota_range, K.supp.output]

/-- The coordinate multiplication is the COPY product. -/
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

/-- The unit of the code in coordinates, the constant vector. -/
def coordUnit : Matrix (Fin B.k) Unit ℂ := Matrix.of fun _ _ => 1

/-- The code unit is the coordinate isometry applied to the coordinate unit. -/
theorem unit_eq_iota : K.η = B.iota * B.coordUnit := by
  rw [← B.sum]
  ext x u
  simp [iota, coordUnit, Matrix.mul_apply, Matrix.sum_apply]

/-- The coproduct of the code on the coordinate basis is the copy map. -/
theorem iotaiota_copy :
    (B.iota ⊗ₖ B.iota) * Frames.copyMatrix (Fin B.k) = K.mᴴ * B.iota := by
  ext ⟨x, y⟩ c
  have h := congrFun (congrFun (B.copy c) (x, y)) ()
  have lhs : ((B.iota ⊗ₖ B.iota) * Frames.copyMatrix (Fin B.k)) (x, y) c =
      B.e c x () * B.e c y () := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Frames.copyMatrix, Matrix.kronecker_apply,
      iota, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [lhs]
  simp only [Matrix.mul_apply, iota, Matrix.of_apply, columnTensor_apply] at h ⊢
  exact h.symm

section Probe

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The passage of the code through `Y` compressed on the passing leg. -/
def probePass (T : Matrix (Y × K.H) (K.H × Y) ℂ) : Matrix (Y × Fin B.k) (Fin B.k × Y) ℂ :=
  ((1 : Matrix Y Y ℂ) ⊗ₖ B.iotaᴴ) * T * (B.iota ⊗ₖ (1 : Matrix Y Y ℂ))

/-- The probe passage of a passage commuting with the code projection is natural for the coordinate
    isometry. -/
theorem probePass_natural {T : Matrix (Y × K.H) (K.H × Y) ℂ}
    (h : T * (K.P ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ K.P) * T) :
    MatrixPassNatural (B.probePass T) T B.iota := by
  unfold MatrixPassNatural probePass
  calc T * (B.iota ⊗ₖ (1 : Matrix Y Y ℂ))
      = T * ((K.P ⊗ₖ (1 : Matrix Y Y ℂ)) * (B.iota ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [← Matrix.mul_kronecker_mul, B.P_mul_iota, Matrix.one_mul]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ K.P) * T * (B.iota ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [← Matrix.mul_assoc, h]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ B.iota) * (((1 : Matrix Y Y ℂ) ⊗ₖ B.iotaᴴ) * T *
          (B.iota ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [← B.iota_range, show (1 : Matrix Y Y ℂ) ⊗ₖ (B.iota * B.iotaᴴ) =
          ((1 : Matrix Y Y ℂ) ⊗ₖ B.iota) * ((1 : Matrix Y Y ℂ) ⊗ₖ B.iotaᴴ) by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
        simp only [Matrix.mul_assoc]

/-- For a lawful passage, the probe passage is an isometry. -/
theorem probePass_iso {T : Matrix (Y × K.H) (K.H × Y) ℂ} (L : PassLaws K T) :
    (B.probePass T)ᴴ * B.probePass T = 1 := by
  have nat := B.probePass_natural L.support
  unfold MatrixPassNatural at nat
  have isoY : ((1 : Matrix Y Y ℂ) ⊗ₖ B.iota)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ B.iota) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, B.iota_isometry, Matrix.one_kronecker_one]
  have isoX : (B.iota ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * (B.iota ⊗ₖ (1 : Matrix Y Y ℂ)) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, B.iota_isometry, Matrix.one_kronecker_one]
  calc (B.probePass T)ᴴ * B.probePass T
      = (((1 : Matrix Y Y ℂ) ⊗ₖ B.iota) * B.probePass T)ᴴ *
          (((1 : Matrix Y Y ℂ) ⊗ₖ B.iota) * B.probePass T) := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (B.probePass T),
          isoY, Matrix.one_mul]
    _ = (B.iota ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * (Tᴴ * T) * (B.iota ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [← nat, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [L.iso, Matrix.mul_one, isoX]

/-- For a lawful passage, the probe passage is a coisometry. -/
theorem probePass_coiso {T : Matrix (Y × K.H) (K.H × Y) ℂ} (L : PassLaws K T) :
    B.probePass T * (B.probePass T)ᴴ = 1 := by
  have rangeX : (B.iota ⊗ₖ (1 : Matrix Y Y ℂ)) * (B.iota ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ =
      K.P ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      B.iota_range, Matrix.one_mul]
  have fin : ((1 : Matrix Y Y ℂ) ⊗ₖ B.iotaᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ K.P) *
      ((1 : Matrix Y Y ℂ) ⊗ₖ B.iotaᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul, B.iota_adjoint_P, B.iota_isometry, Matrix.one_kronecker_one]
  calc B.probePass T * (B.probePass T)ᴴ
      = ((1 : Matrix Y Y ℂ) ⊗ₖ B.iotaᴴ) * (T * ((B.iota ⊗ₖ (1 : Matrix Y Y ℂ)) *
          (B.iota ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) * Tᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ B.iotaᴴ)ᴴ := by
        simp only [probePass, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ B.iotaᴴ) * (((1 : Matrix Y Y ℂ) ⊗ₖ K.P) * (T * Tᴴ)) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ B.iotaᴴ)ᴴ := by
        rw [rangeX, L.support]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [L.coiso, Matrix.mul_one, fin]

/-- For a lawful passage, the probe passage is natural for the COPY. -/
theorem probePass_copy {T : Matrix (Y × K.H) (K.H × Y) ℂ} (L : PassLaws K T) :
    MatrixPassNatural (successiveCablePassage (B.probePass T) (B.probePass T)) (B.probePass T)
      (coordinateCopy (C := Fin B.k))ᴴ := by
  have nat := B.probePass_natural L.support
  have comp := L.mul.mul (nat.kronecker nat)
  rw [B.mul_iota] at comp
  rw [← B.coordMul_eq]
  exact matrixPassNatural_cancel B.iota_isometry nat comp

/-- For a lawful passage, the rows of the probe passage blocks sum to one. -/
theorem probePass_rowSum {T : Matrix (Y × K.H) (K.H × Y) ℂ} (L : PassLaws K T) (a : Fin B.k) :
    ∑ b, passageBlock (B.probePass T) a b = 1 := by
  have phys : MatrixPassNatural (unitCarrierPassage (H := Y)) T (B.iota * B.coordUnit) := by
    rw [← B.unit_eq_iota]
    exact L.unit
  exact passageBlock_rowSum_of_unitNatural _
    (matrixPassNatural_cancel B.iota_isometry (B.probePass_natural L.support) phys) a

/-- The probe passage of a lawful passage has checkerboard block projections. -/
theorem probePass_magic {T : Matrix (Y × K.H) (K.H × Y) ℂ} (L : PassLaws K T) :
    CheckerboardBlockProjections (B.probePass T) :=
  checkerboardBlockProjections_of_copyNatural _ (B.probePass_iso L) (B.probePass_coiso L)
    (B.probePass_copy L) (B.probePass_rowSum L)

/-- A projection on the carrier commuting with the passage commutes with the compressed one. -/
theorem probePass_carrier {T : Matrix (Y × K.H) (K.H × Y) ℂ} (Q : Matrix Y Y ℂ)
    (h : T * ((1 : Matrix K.H K.H ℂ) ⊗ₖ Q) = (Q ⊗ₖ (1 : Matrix K.H K.H ℂ)) * T) :
    B.probePass T * ((1 : Matrix (Fin B.k) (Fin B.k) ℂ) ⊗ₖ Q) =
      (Q ⊗ₖ (1 : Matrix (Fin B.k) (Fin B.k) ℂ)) * B.probePass T := by
  unfold probePass
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ B.iotaᴴ) * T * (B.iota ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((1 : Matrix (Fin B.k) (Fin B.k) ℂ) ⊗ₖ Q)
      = ((1 : Matrix Y Y ℂ) ⊗ₖ B.iotaᴴ) * (T * ((1 : Matrix K.H K.H ℂ) ⊗ₖ Q)) *
          (B.iota ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    _ = (Q ⊗ₖ (1 : Matrix (Fin B.k) (Fin B.k) ℂ)) * (((1 : Matrix Y Y ℂ) ⊗ₖ B.iotaᴴ) * T *
          (B.iota ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [h]
        simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end Probe

end Coordinates

end MatrixCode

section Restrict

variable {Y Y' U : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype U]
  [DecidableEq U]

/-- A block preserving the range of a chart (`keeps` of `restrictProbePassage_block_slide`). -/
theorem keeps_of_commute (R : Matrix (Y × U) (U × Y) ℂ) (J : Matrix Y Y' ℂ) (Q : Matrix Y Y ℂ)
    (iso : Jᴴ * J = 1) (range : J * Jᴴ = Q)
    (h : R * ((1 : Matrix U U ℂ) ⊗ₖ Q) = (Q ⊗ₖ (1 : Matrix U U ℂ)) * R) (a b : U) (v : Y' → ℂ) :
    ∃ w : Y' → ℂ, passageBlock R a b *ᵥ (J *ᵥ v) = J *ᵥ w := by
  refine ⟨Jᴴ *ᵥ (passageBlock R a b *ᵥ (J *ᵥ v)), ?_⟩
  have comm := passageBlock_commute_of R Q h a b
  have fix : Q * J = J := by rw [← range, Matrix.mul_assoc, iso, Matrix.mul_one]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    range, ← comm, Matrix.mul_assoc, fix]

/-- Compressing a unitary passage on its carrier leg by a chart of a range it preserves keeps it
unitary. -/
theorem restrict_unitary (R : Matrix (Y × U) (U × Y) ℂ) (J : Matrix Y Y' ℂ) (Q : Matrix Y Y ℂ)
    (iso : Jᴴ * J = 1) (range : J * Jᴴ = Q)
    (h : R * ((1 : Matrix U U ℂ) ⊗ₖ Q) = (Q ⊗ₖ (1 : Matrix U U ℂ)) * R)
    (Riso : Rᴴ * R = 1) (Rco : R * Rᴴ = 1) :
    (restrictProbePassage J R)ᴴ * restrictProbePassage J R = 1 ∧
      restrictProbePassage J R * (restrictProbePassage J R)ᴴ = 1 := by
  rw [restrictProbePassage_eq_mul]
  have JQJ : Jᴴ * Q * J = 1 := by
    rw [← range, ← Matrix.mul_assoc Jᴴ J Jᴴ, iso, Matrix.one_mul, iso]
  have outer : (Jᴴ ⊗ₖ (1 : Matrix U U ℂ))ᴴ * (Jᴴ ⊗ₖ (1 : Matrix U U ℂ)) = Q ⊗ₖ (1 : Matrix U U ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_kronecker_mul, range, Matrix.one_mul]
  have inner : ((1 : Matrix U U ℂ) ⊗ₖ J) * ((1 : Matrix U U ℂ) ⊗ₖ J)ᴴ = (1 : Matrix U U ℂ) ⊗ₖ Q := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, range,
      Matrix.one_mul]
  constructor
  · calc ((Jᴴ ⊗ₖ (1 : Matrix U U ℂ)) * R * ((1 : Matrix U U ℂ) ⊗ₖ J))ᴴ *
          ((Jᴴ ⊗ₖ (1 : Matrix U U ℂ)) * R * ((1 : Matrix U U ℂ) ⊗ₖ J))
        = ((1 : Matrix U U ℂ) ⊗ₖ J)ᴴ * (Rᴴ * ((Jᴴ ⊗ₖ (1 : Matrix U U ℂ))ᴴ *
            (Jᴴ ⊗ₖ (1 : Matrix U U ℂ))) * R) * ((1 : Matrix U U ℂ) ⊗ₖ J) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ((1 : Matrix U U ℂ) ⊗ₖ J)ᴴ * (Rᴴ * R * ((1 : Matrix U U ℂ) ⊗ₖ Q)) *
            ((1 : Matrix U U ℂ) ⊗ₖ J) := by
          rw [outer, Matrix.mul_assoc Rᴴ, ← h]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Riso, Matrix.one_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
            JQJ, Matrix.one_kronecker_one]
  · calc (Jᴴ ⊗ₖ (1 : Matrix U U ℂ)) * R * ((1 : Matrix U U ℂ) ⊗ₖ J) *
          ((Jᴴ ⊗ₖ (1 : Matrix U U ℂ)) * R * ((1 : Matrix U U ℂ) ⊗ₖ J))ᴴ
        = (Jᴴ ⊗ₖ (1 : Matrix U U ℂ)) * (R * (((1 : Matrix U U ℂ) ⊗ₖ J) *
            ((1 : Matrix U U ℂ) ⊗ₖ J)ᴴ) * Rᴴ) * (Jᴴ ⊗ₖ (1 : Matrix U U ℂ))ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (Jᴴ ⊗ₖ (1 : Matrix U U ℂ)) * ((Q ⊗ₖ (1 : Matrix U U ℂ)) * (R * Rᴴ)) *
            (Jᴴ ⊗ₖ (1 : Matrix U U ℂ))ᴴ := by
          rw [inner, h]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Rco, Matrix.mul_one, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
            Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, JQJ,
            Matrix.one_kronecker_one]

end Restrict

/-- **Several codes in matrix coordinates with their physical crossings** (Section 13): the crossing
`T s t` of the code `s` through the code `t` satisfies the passage laws of `s`, preserves the range
of `t`, is inverse to the opposite crossing on the ranges, satisfies the braid relations, and the
self-crossing fixes the coproduct. -/
structure MatrixCodeFamily (σ : Type) [Fintype σ] [DecidableEq σ] where
  code : σ → MatrixCode
  T : ∀ s t, Matrix ((code t).H × (code s).H) ((code s).H × (code t).H) ℂ
  laws : ∀ s t, PassLaws (code s) (T s t)
  carrier : ∀ s t, T s t * ((1 : Matrix (code s).H (code s).H ℂ) ⊗ₖ (code t).P) =
    ((code t).P ⊗ₖ (1 : Matrix (code s).H (code s).H ℂ)) * T s t
  opposite : ∀ s t, T t s * ((code t).P ⊗ₖ (code s).P) = (T s t)ᴴ * ((code t).P ⊗ₖ (code s).P)
  braid : ∀ s t u, ProbeHalfBraid (T s t) (T s u) (T t u)
  fixesCopy : ∀ s, T s s * (code s).mᴴ = (code s).mᴴ

namespace MatrixCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : MatrixCodeFamily σ)

/-- The coordinates of the code `s`. -/
abbrev B (s : σ) : (F.code s).Coordinates := (F.code s).coords

/-- The crossing of `s` through `t` in the coordinates of both codes. -/
def cross (s t : σ) : Matrix (Fin (F.B t).k × Fin (F.B s).k) (Fin (F.B s).k × Fin (F.B t).k) ℂ :=
  restrictProbePassage (F.B t).iota ((F.B s).probePass (F.T s t))

/-- The coordinate crossing of two codes is the self-crossing compressed by the coordinate
    isometries. -/
theorem cross_eq (s t : σ) : F.cross s t =
    ((F.B t).iota ⊗ₖ (F.B s).iota)ᴴ * F.T s t * ((F.B s).iota ⊗ₖ (F.B t).iota) := by
  rw [cross, restrictProbePassage_eq_mul, MatrixCode.Coordinates.probePass,
    Matrix.conjTranspose_kronecker]
  simp only [← Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- The self-crossing of two codes carries one support projection to the other. -/
theorem T_support (s t : σ) : F.T s t * ((F.code s).P ⊗ₖ (F.code t).P) =
    ((F.code t).P ⊗ₖ (F.code s).P) * F.T s t := by
  have split : (F.code s).P ⊗ₖ (F.code t).P =
      ((F.code s).P ⊗ₖ (1 : Matrix (F.code t).H (F.code t).H ℂ)) *
        ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ (F.code t).P) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [split, ← Matrix.mul_assoc, (F.laws s t).support, Matrix.mul_assoc, F.carrier s t,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- The self-crossing intertwines the Kronecker coordinate isometries with the coordinate crossing. -/
theorem T_iota (s t : σ) : F.T s t * ((F.B s).iota ⊗ₖ (F.B t).iota) =
    ((F.B t).iota ⊗ₖ (F.B s).iota) * F.cross s t := by
  have fixs : ((F.code s).P ⊗ₖ (F.code t).P) * ((F.B s).iota ⊗ₖ (F.B t).iota) =
      (F.B s).iota ⊗ₖ (F.B t).iota := by
    rw [← Matrix.mul_kronecker_mul, (F.B s).P_mul_iota, (F.B t).P_mul_iota]
  have range : ((F.B t).iota ⊗ₖ (F.B s).iota) * ((F.B t).iota ⊗ₖ (F.B s).iota)ᴴ =
      (F.code t).P ⊗ₖ (F.code s).P := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, (F.B t).iota_range,
      (F.B s).iota_range]
  rw [cross_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, range, ← F.T_support, Matrix.mul_assoc,
    fixs]

/-- The coordinate crossing of two codes is unitary. -/
theorem cross_unitary (s t : σ) :
    (F.cross s t)ᴴ * F.cross s t = 1 ∧ F.cross s t * (F.cross s t)ᴴ = 1 :=
  restrict_unitary _ (F.B t).iota (F.code t).P (F.B t).iota_isometry (F.B t).iota_range
    ((F.B s).probePass_carrier (F.code t).P (F.carrier s t)) ((F.B s).probePass_iso (F.laws s t))
    ((F.B s).probePass_coiso (F.laws s t))

/-- The probe passage blocks preserve the range of the coordinate isometry. -/
theorem probePass_keeps (s t : σ) (a b : Fin (F.B s).k) (v : Fin (F.B t).k → ℂ) :
    ∃ w : Fin (F.B t).k → ℂ, passageBlock ((F.B s).probePass (F.T s t)) a b *ᵥ
      ((F.B t).iota *ᵥ v) = (F.B t).iota *ᵥ w :=
  keeps_of_commute _ (F.B t).iota (F.code t).P (F.B t).iota_isometry (F.B t).iota_range
    ((F.B s).probePass_carrier (F.code t).P (F.carrier s t)) a b v

/-- The coordinate crossing of two codes has checkerboard block projections. -/
theorem cross_magic (s t : σ) : CheckerboardBlockProjections (F.cross s t) :=
  checkerboardBlockProjections_of_copyNatural _ (F.cross_unitary s t).1 (F.cross_unitary s t).2
    (((F.B s).probePass_copy (F.laws s t)).restrict_probe_product (F.B t).iota
      (F.B t).iota_isometry (F.probePass_keeps s t))
    (restrictProbePassage_probeUnit (F.B t).iota (F.B t).iota_isometry _
      ((F.B s).probePass_rowSum (F.laws s t)))

/-- The coordinate crossing of `t` and `s` is the adjoint of the crossing of `s` and `t`. -/
theorem cross_opposite (s t : σ) : F.cross t s = (F.cross s t)ᴴ := by
  have fix : ((F.code t).P ⊗ₖ (F.code s).P) * ((F.B t).iota ⊗ₖ (F.B s).iota) =
      (F.B t).iota ⊗ₖ (F.B s).iota := by
    rw [← Matrix.mul_kronecker_mul, (F.B t).P_mul_iota, (F.B s).P_mul_iota]
  calc F.cross t s = ((F.B s).iota ⊗ₖ (F.B t).iota)ᴴ * (F.T t s *
        (((F.code t).P ⊗ₖ (F.code s).P) * ((F.B t).iota ⊗ₖ (F.B s).iota))) := by
        rw [fix, cross_eq]
        simp only [Matrix.mul_assoc]
    _ = ((F.B s).iota ⊗ₖ (F.B t).iota)ᴴ * ((F.T s t)ᴴ *
        (((F.code t).P ⊗ₖ (F.code s).P) * ((F.B t).iota ⊗ₖ (F.B s).iota))) := by
        rw [← Matrix.mul_assoc (F.T t s), F.opposite s t, Matrix.mul_assoc]
    _ = (F.cross s t)ᴴ := by
        rw [fix, cross_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]

/-- The blocks of the coordinate crossing fix the all-ones vector diagonally. -/
theorem cross_unitFlip (s t : σ) (a b : Fin (F.B s).k) :
    passageBlock (F.cross s t) a b *ᵥ (fun _ : Fin (F.B t).k => (1 : ℂ)) =
      if a = b then (fun _ : Fin (F.B t).k => (1 : ℂ)) else 0 := by
  funext x
  have col := congrFun (congrFun ((F.cross_magic t s).columnSum x) b) a
  simp only [Matrix.sum_apply, passageBlock] at col
  have adj (y : Fin (F.B t).k) : F.cross s t (x, a) (b, y) = star (F.cross t s (b, y) (x, a)) := by
    rw [F.cross_opposite s t]
    simp [Matrix.conjTranspose_apply]
  have sum : ∑ y, F.cross s t (x, a) (b, y) = if a = b then 1 else 0 := by
    simp only [adj, ← star_sum, col, Matrix.one_apply]
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [Matrix.mulVec, dotProduct, mul_one, passageBlock]
  rw [sum]
  split_ifs <;> rfl

/-- The blocks of the probe passage slide through the coordinate isometry to the blocks of the
    coordinate crossing. -/
theorem probePass_slide (s t : σ) (a b : Fin (F.B s).k) :
    passageBlock ((F.B s).probePass (F.T s t)) a b * (F.B t).iota =
      (F.B t).iota * passageBlock (F.cross s t) a b :=
  restrictProbePassage_block_slide (F.B t).iota (F.B t).iota_isometry _ (F.probePass_keeps s t) a b

/-- The coordinate crossings satisfy the half-braid relation. -/
theorem cross_braid (s t u : σ) : ProbeHalfBraid (F.cross s t) (F.cross s u) (F.cross t u) := by
  have h := probeHalfBraid_compressProbes (F.braid s t u) (F.B s).iota (F.B t).iota
    (F.B s).iota_isometry (F.B t).iota_isometry
    ((F.B s).probePass_natural (F.laws s u).support) ((F.B t).probePass_natural (F.laws t u).support)
    (F.T_iota s t)
  exact h.restrict (F.B u).iota (F.B u).iota_isometry (F.probePass_slide s u) (F.probePass_slide t u)

/-- The coordinate self-crossing of a code fixes the COPY matrix. -/
theorem cross_fixesCopy (s : σ) :
    F.cross s s * Frames.copyMatrix (Fin (F.B s).k) = Frames.copyMatrix (Fin (F.B s).k) := by
  rw [cross_eq]
  simp only [Matrix.mul_assoc]
  rw [(F.B s).iotaiota_copy, ← Matrix.mul_assoc (F.T s s), F.fixesCopy, ← (F.B s).iotaiota_copy,
    ← Matrix.mul_assoc, (F.B s).iotaiota_isometry, Matrix.one_mul]

/-- **The codes in coordinates form a code family** (Section 13). -/
def codeFamily : CodeFamily σ where
  X s := Fin (F.B s).k
  cross := F.cross
  unitary := F.cross_unitary
  magic := F.cross_magic
  unitFlip := F.cross_unitFlip
  opposite := F.cross_opposite
  braid := F.cross_braid
  fixesCopy := F.cross_fixesCopy

/-- **A carrier passed by the codes**, physically Lemma 13.19: passages of every code through `Y`
with the passage laws and the braid with the crossings. -/
structure Carrier (Y : Type) [Fintype Y] [DecidableEq Y] where
  pass : ∀ s, Matrix (Y × (F.code s).H) ((F.code s).H × Y) ℂ
  laws : ∀ s, PassLaws (F.code s) (pass s)
  braid : ∀ s t, ProbeHalfBraid (F.T s t) (pass s) (pass t)

namespace Carrier

variable {F} {Y : Type} [Fintype Y] [DecidableEq Y] (C : F.Carrier Y)

/-- The passage of the code `s` through `Y` in the coordinates of `s`. -/
def cpass (s : σ) : Matrix (Y × Fin (F.B s).k) (Fin (F.B s).k × Y) ℂ :=
  (F.B s).probePass (C.pass s)

/-- **The carrier of the code family** (Lemma 13.19). -/
def carrier : F.codeFamily.Carrier Y where
  pass := C.cpass
  unitary s := ⟨(F.B s).probePass_iso (C.laws s), (F.B s).probePass_coiso (C.laws s)⟩
  magic s := (F.B s).probePass_magic (C.laws s)
  braid s t := probeHalfBraid_compressProbes (C.braid s t) (F.B s).iota (F.B t).iota
    (F.B s).iota_isometry (F.B t).iota_isometry
    ((F.B s).probePass_natural (C.laws s).support) ((F.B t).probePass_natural (C.laws t).support)
    (F.T_iota s t)

end Carrier

end MatrixCodeFamily

end SymPlGH.Evaluation.Odd.Codes
