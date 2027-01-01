module

public import SymPlGH.Evaluation.Structural.CodeOpeningInput
public import SymPlGH.Evaluation.Frames.CopyBasis

/-!
# The code of the first opening in copyable coordinates

See Lemma 13.19 applied to the code `K` of the
first opening (Lemma 17.6), which is the range of
the projection `P_K` on the pair word.

The fields of `CodeOpeningInput` give a supported special dagger Frobenius product on the range
of `P_K` (`CodeOpeningInput.supported_unital_product`, `CodeOpeningInput.specialDaggerFrobenius`)
which is commutative (`CodeOpeningInput.mul_symm`), so `exists_copyBasis` gives an orthonormal
basis of copyable idempotents of `K`. The basis gives an isometry `ι` onto `K`
(`CopyCoordinates.iota`), and the crossing of the pair word compressed by `ι ⊗ ι` is the
self-passage of `K` in copy coordinates (`CopyCoordinates.selfPassage`): it is an involution,
self-adjoint, and fixes the copied pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Structural
open scoped Matrix Kronecker

namespace CodeOpeningCoordinates

variable {F : Alphabet Unit} {T : Passage F} (Kin : CodeOpeningInput T)

local notation "X" => Index F.dim pair
local notation "I" => (1 : Matrix (Index F.dim pair) (Index F.dim pair) ℂ)

/-- The code projection absorbs the output of the multiplication. -/
theorem output : Kin.code * Kin.mul = Kin.mul := by
  calc Kin.code * Kin.mul = Kin.code * (Kin.code * Kin.mul * (Kin.code ⊗ₖ Kin.code)) := by
        rw [Kin.mul_support]
    _ = (Kin.code * Kin.code) * Kin.mul * (Kin.code ⊗ₖ Kin.code) := by
        simp only [Matrix.mul_assoc]
    _ = Kin.mul := by rw [Kin.code_idem, Kin.mul_support]

/-- The multiplication absorbs the code projection on its left input. -/
theorem left_input : Kin.mul * (Kin.code ⊗ₖ I) = Kin.mul := by
  conv_lhs => rw [← Kin.mul_support]
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Kin.code_idem, Matrix.mul_one, Kin.mul_support]

/-- The multiplication absorbs the code projection on its right input. -/
theorem right_input : Kin.mul * (I ⊗ₖ Kin.code) = Kin.mul := by
  conv_lhs => rw [← Kin.mul_support]
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Kin.code_idem, Matrix.mul_one, Kin.mul_support]

/-- Inserting the unit on the left after the code projection is `Kin.unit ⊗ₖ Kin.code` after the
    inverse left unitor. -/
theorem insertLeftUnit_mul_code :
    insertLeftUnit Kin.unit * Kin.code =
      (Kin.unit ⊗ₖ Kin.code) * ofEquiv (Equiv.uniqueProd X Unit).symm := by
  ext ⟨u, a⟩ x
  rw [mul_ofEquiv]
  simp [insertLeftUnit, Matrix.mul_apply, Matrix.one_apply]

/-- Inserting the unit on the right after the code projection is `Kin.code ⊗ₖ Kin.unit` after the
    inverse right unitor. -/
theorem insertRightUnit_mul_code :
    insertRightUnit Kin.unit * Kin.code =
      (Kin.code ⊗ₖ Kin.unit) * ofEquiv (Equiv.prodUnique X Unit).symm := by
  ext ⟨a, u⟩ x
  rw [mul_ofEquiv]
  simp [insertRightUnit, Matrix.mul_apply, Matrix.one_apply, mul_comm]

/-- Multiplying by the unit on the left input gives the code projection. -/
theorem leftUnit : Kin.mul * insertLeftUnit Kin.unit = Kin.code := by
  have absorb : (I ⊗ₖ Kin.code) * insertLeftUnit Kin.unit = insertLeftUnit Kin.unit * Kin.code := by
    ext ⟨u, a⟩ x
    simp [insertLeftUnit, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_comm]
  rw [← right_input Kin, Matrix.mul_assoc, absorb, insertLeftUnit_mul_code, ← Matrix.mul_assoc,
    Kin.unit_mul]

/-- Multiplying by the unit on the right input gives the code projection. -/
theorem rightUnit : Kin.mul * insertRightUnit Kin.unit = Kin.code := by
  have absorb : (Kin.code ⊗ₖ I) * insertRightUnit Kin.unit = insertRightUnit Kin.unit * Kin.code := by
    ext ⟨a, u⟩ x
    simp [insertRightUnit, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_comm]
  rw [← left_input Kin, Matrix.mul_assoc, absorb, insertRightUnit_mul_code, ← Matrix.mul_assoc,
    Kin.mul_unit]

/-- A Kronecker product splits as a product with an identity factor on the right. -/
theorem kron_mul_split_left (A : Matrix X (X × X) ℂ) (B : Matrix X X ℂ) :
    A ⊗ₖ B = (A ⊗ₖ I) * ((1 : Matrix (X × X) (X × X) ℂ) ⊗ₖ B) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- A Kronecker product splits as a product with an identity factor on the left. -/
theorem kron_mul_split_right (A : Matrix X X ℂ) (B : Matrix (X × X) X ℂ) :
    A ⊗ₖ B = (A ⊗ₖ (1 : Matrix (X × X) (X × X) ℂ)) * (I ⊗ₖ B) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Moving `1 ⊗ₖ Q` past the associator. -/
theorem one_kron_mul_assoc (Q : Matrix X X ℂ) :
    ((1 : Matrix (X × X) (X × X) ℂ) ⊗ₖ Q) * ofEquiv (Equiv.prodAssoc X X X).symm =
      ofEquiv (Equiv.prodAssoc X X X).symm * (I ⊗ₖ (I ⊗ₖ Q)) := by
  rw [mul_ofEquiv, ofEquiv_mul]
  ext ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩
  simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply, id,
    Equiv.prodAssoc_symm_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- Moving `(Q ⊗ₖ 1) ⊗ₖ 1` past the associator. -/
theorem kron_one_mul_assoc (Q : Matrix X X ℂ) :
    ((Q ⊗ₖ I) ⊗ₖ I) * ofEquiv (Equiv.prodAssoc X X X).symm =
      ofEquiv (Equiv.prodAssoc X X X).symm * (Q ⊗ₖ (1 : Matrix (X × X) (X × X) ℂ)) := by
  rw [mul_ofEquiv, ofEquiv_mul]
  ext ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩
  simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply, id,
    Equiv.prodAssoc_symm_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The adjoint multiplication absorbs the code projection on its second output. -/
theorem adjoint_absorb_right : (I ⊗ₖ Kin.code) * Kin.mulᴴ = Kin.mulᴴ := by
  have := congrArg Matrix.conjTranspose (right_input Kin)
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Kin.code_adjoint] at this

/-- The multiplication of the first opening is associative. -/
theorem assoc :
    Kin.mul * multiplyFirstPair Kin.mul = Kin.mul * (I ⊗ₖ Kin.mul) := by
  have h := congrArg (· * ofEquiv (Equiv.prodAssoc X X X).symm) Kin.mul_assoc
  simp only [Matrix.mul_assoc, ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl, Matrix.mul_one] at h
  have left : Kin.mul * (Kin.mul ⊗ₖ Kin.code) = Kin.mul * (Kin.mul ⊗ₖ I) := by
    rw [show Kin.mul ⊗ₖ Kin.code = (I ⊗ₖ Kin.code) * (Kin.mul ⊗ₖ (1 : Matrix X X ℂ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], ← Matrix.mul_assoc,
      right_input]
  have right : Kin.mul * (Kin.code ⊗ₖ Kin.mul) = Kin.mul * (I ⊗ₖ Kin.mul) := by
    rw [show Kin.code ⊗ₖ Kin.mul = (Kin.code ⊗ₖ I) * ((1 : Matrix X X ℂ) ⊗ₖ Kin.mul) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], ← Matrix.mul_assoc,
      left_input]
  rw [← Matrix.mul_assoc, left, right] at h
  rw [multiplyFirstPair, ← mul_ofEquiv, ← Matrix.mul_assoc]
  exact h

/-- The multiplication of the first opening satisfies the Frobenius relation. -/
theorem frobenius :
    Kin.mulᴴ * Kin.mul = multiplyFirstPair Kin.mul * (I ⊗ₖ Kin.mul)ᴴ := by
  rw [← Kin.frobenius]
  calc (Kin.mul ⊗ₖ Kin.code) * ofEquiv (Equiv.prodAssoc X X X).symm * (Kin.code ⊗ₖ Kin.mulᴴ)
      = (Kin.mul ⊗ₖ I) * (((1 : Matrix (X × X) (X × X) ℂ) ⊗ₖ Kin.code) *
          ofEquiv (Equiv.prodAssoc X X X).symm) * (Kin.code ⊗ₖ Kin.mulᴴ) := by
        rw [kron_mul_split_left]; simp only [Matrix.mul_assoc]
    _ = (Kin.mul ⊗ₖ I) * ofEquiv (Equiv.prodAssoc X X X).symm *
          ((I ⊗ₖ (I ⊗ₖ Kin.code)) * (Kin.code ⊗ₖ Kin.mulᴴ)) := by
        rw [one_kron_mul_assoc]; simp only [Matrix.mul_assoc]
    _ = (Kin.mul ⊗ₖ I) * ofEquiv (Equiv.prodAssoc X X X).symm * (Kin.code ⊗ₖ Kin.mulᴴ) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, adjoint_absorb_right]
    _ = (Kin.mul ⊗ₖ I) * (ofEquiv (Equiv.prodAssoc X X X).symm *
          (Kin.code ⊗ₖ (1 : Matrix (X × X) (X × X) ℂ))) * (I ⊗ₖ Kin.mulᴴ) := by
        rw [kron_mul_split_right]; simp only [Matrix.mul_assoc]
    _ = ((Kin.mul ⊗ₖ I) * ((Kin.code ⊗ₖ I) ⊗ₖ I)) * ofEquiv (Equiv.prodAssoc X X X).symm *
          (I ⊗ₖ Kin.mulᴴ) := by
        rw [← kron_one_mul_assoc]; simp only [Matrix.mul_assoc]
    _ = multiplyFirstPair Kin.mul * (I ⊗ₖ Kin.mul)ᴴ := by
        rw [← Matrix.mul_kronecker_mul, left_input, Matrix.mul_one, multiplyFirstPair, ← mul_ofEquiv,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- The multiplication of the first opening is commutative, entrywise. -/
theorem mul_symm (x y z : X) : Kin.mul x (y, z) = Kin.mul x (z, y) := by
  have h := congrFun (congrFun Kin.mul_comm x) (z, y)
  rw [mul_ofEquiv] at h
  simpa using h

/-- The code product as a supported unital product on the range of `P_K`. -/
theorem supported_unital_product : SupportedUnitalProduct Kin.code Kin.mul Kin.unit where
  output := output Kin
  left_input := left_input Kin
  right_input := right_input Kin
  unitSupport := Kin.unit_support
  leftUnit := leftUnit Kin
  rightUnit := rightUnit Kin
  assoc := assoc Kin

/-- The code product is a special dagger Frobenius algebra on the range of `P_K`. -/
theorem specialDaggerFrobenius : SpecialDaggerFrobeniusMatrix Kin.mul Kin.unit Kin.code where
  leftUnit := leftUnit Kin
  rightUnit := rightUnit Kin
  assoc := assoc Kin
  special := Kin.special
  frobenius := frobenius Kin

/-- **The code of the first opening has an orthonormal basis of copyable idempotents.** -/
theorem exists_copyBasis :
    ∃ (k : ℕ) (e : Fin k → Matrix X Unit ℂ),
      (∀ a b, Kin.mul * columnTensor (e a) (e b) = if a = b then e a else 0) ∧
      (∑ a, e a = Kin.unit) ∧
      (∀ a b, ((e a)ᴴ * e b) () () = if a = b then 1 else 0) ∧
      Submodule.span ℂ (Set.range e) = frobeniusSupportedPoints Kin.code ∧
      (∀ a, Kin.mulᴴ * e a = columnTensor (e a) (e a)) :=
  Frames.exists_copyBasis Kin.code Kin.mul Kin.unit Kin.code_idem Kin.code_adjoint
    (supported_unital_product Kin) (specialDaggerFrobenius Kin) (mul_symm Kin)

/-- The copyable orthonormal basis of the code, as data. -/
structure CopyCoordinates where
  k : ℕ
  e : Fin k → Matrix X Unit ℂ
  prod : ∀ a b, Kin.mul * columnTensor (e a) (e b) = if a = b then e a else 0
  sum : ∑ a, e a = Kin.unit
  orth : ∀ a b, ((e a)ᴴ * e b) () () = if a = b then 1 else 0
  span : Submodule.span ℂ (Set.range e) = frobeniusSupportedPoints Kin.code
  copy : ∀ a, Kin.mulᴴ * e a = columnTensor (e a) (e a)

/-- A choice of copyable orthonormal basis of the code. -/
def copyCoordinates : CopyCoordinates Kin :=
  let h := exists_copyBasis Kin
  let k := Classical.choose h
  let h' := Classical.choose_spec h
  let e := Classical.choose h'
  let p := Classical.choose_spec h'
  ⟨k, e, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩

namespace CopyCoordinates

variable {Kin} (B : CopyCoordinates Kin)

/-- The isometry of the coordinate space of the basis onto the code. -/
def iota : Matrix X (Fin B.k) ℂ := Matrix.of fun x a => B.e a x ()

/-- The column of the code inclusion at index `a` is the basis vector `e a` of the code. -/
theorem iota_col (a : Fin B.k) : B.iota * Matrix.single a () (1 : ℂ) = B.e a := by
  ext x u; cases u; simp [iota, Matrix.mul_apply, Matrix.single_apply]

/-- The code inclusion is an isometry. -/
theorem iota_isometry : B.iotaᴴ * B.iota = 1 := by
  ext a b
  have := B.orth a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, iota, Matrix.of_apply] at this ⊢
  rw [this, Matrix.one_apply]

/-- The code projection fixes the code inclusion. -/
theorem code_mul_iota : Kin.code * B.iota = B.iota := by
  ext x a
  have mem : B.e a ∈ frobeniusSupportedPoints Kin.code := B.span ▸ Submodule.subset_span ⟨a, rfl⟩
  have := congrFun (congrFun (show Kin.code * B.e a = B.e a from mem) x) ()
  simpa [iota, Matrix.mul_apply] using this

/-- The range projection of the code inclusion is the code projection. -/
theorem iota_range : B.iota * B.iotaᴴ = Kin.code := by
  -- every column of `code` lies in the span of the basis, which the projection `ι ι†` fixes
  have fixes : ∀ v : Matrix X Unit ℂ, Kin.code * v = v → B.iota * B.iotaᴴ * v = v := by
    intro v hv
    have mem : v ∈ Submodule.span ℂ (Set.range B.e) := B.span ▸ hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp mem
    simp only [Matrix.mul_sum, Matrix.mul_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← B.iota_col]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B.iotaᴴ, iota_isometry, Matrix.one_mul]
  have adjI : B.iotaᴴ * Kin.code = B.iotaᴴ := by
    have := congrArg Matrix.conjTranspose (B.code_mul_iota)
    rwa [Matrix.conjTranspose_mul, Kin.code_adjoint] at this
  -- `ι ι† = ι ι† code = code`
  calc B.iota * B.iotaᴴ = B.iota * B.iotaᴴ * Kin.code := by rw [Matrix.mul_assoc, adjI]
    _ = Kin.code := by
      ext x y
      have := fixes (Kin.code * Matrix.single y () (1 : ℂ))
        (by rw [← Matrix.mul_assoc, Kin.code_idem])
      have := congrFun (congrFun this x) ()
      simpa [Matrix.mul_apply, Matrix.single_apply, Matrix.mul_assoc] using this

end CopyCoordinates

namespace CopyCoordinates

variable {Kin} (B : CopyCoordinates Kin)

local notation "Tc" => T.c pair pair
local notation "PP" => Kin.code ⊗ₖ Kin.code
local notation "ιι" => B.iota ⊗ₖ B.iota

/-- The self-passage commutes with the projection onto `K ⊗ K`. -/
theorem passage_commute_code : Tc * PP = PP * Tc := by
  have r := T.natural_right pair Kin.code_mem
  have l := T.natural_left Kin.code_mem pair
  have split : PP = (I ⊗ₖ Kin.code) * (Kin.code ⊗ₖ I) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have split' : PP = (Kin.code ⊗ₖ I) * (I ⊗ₖ Kin.code) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  calc Tc * PP = Tc * ((Kin.code ⊗ₖ I) * (I ⊗ₖ Kin.code)) := by rw [← split']
    _ = (I ⊗ₖ Kin.code) * Tc * (I ⊗ₖ Kin.code) := by rw [← Matrix.mul_assoc, l]
    _ = (I ⊗ₖ Kin.code) * ((Kin.code ⊗ₖ I) * Tc) := by rw [Matrix.mul_assoc, r]
    _ = PP * Tc := by rw [← Matrix.mul_assoc, ← split]

/-- The tensor square of the code inclusion is an isometry. -/
theorem iotaiota_isometry : (ιι)ᴴ * ιι = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, B.iota_isometry,
    Matrix.one_kronecker_one]

/-- The range projection of the tensor square of the code inclusion is the tensor square of the
    code projection. -/
theorem iotaiota_range : ιι * (ιι)ᴴ = PP := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, B.iota_range]

/-- The tensor square of the code projection fixes the tensor square of the code inclusion. -/
theorem code_mul_iotaiota : PP * ιι = ιι := by
  rw [← Matrix.mul_kronecker_mul, B.code_mul_iota]

/-- The self-passage of the code in copyable coordinates. -/
def selfPassage : Matrix (Fin B.k × Fin B.k) (Fin B.k × Fin B.k) ℂ := (ιι)ᴴ * Tc * ιι

/-- The self-passage of the code in copyable coordinates squares to the identity. -/
theorem selfPassage_square : B.selfPassage * B.selfPassage = 1 := by
  have inv := Kin.self_involutive
  calc B.selfPassage * B.selfPassage = (ιι)ᴴ * (Tc * ((ιι) * (ιι)ᴴ) * Tc) * ιι := by
        simp only [selfPassage, Matrix.mul_assoc]
    _ = (ιι)ᴴ * (Tc * Tc * PP) * ιι := by
        rw [B.iotaiota_range, Matrix.mul_assoc Tc PP, ← passage_commute_code]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [inv, Matrix.mul_assoc, B.code_mul_iotaiota, B.iotaiota_isometry]

/-- The self-passage of the code in copyable coordinates is self-adjoint. -/
theorem selfPassage_adjoint : B.selfPassageᴴ = B.selfPassage := by
  have unit := T.unitary_left pair pair
  have adj : Tcᴴ * PP = Tc * PP := by
    calc Tcᴴ * PP = Tcᴴ * (Tc * Tc * PP) := by rw [Kin.self_involutive]
      _ = (Tcᴴ * Tc) * (Tc * PP) := by simp only [Matrix.mul_assoc]
      _ = Tc * PP := by rw [unit, Matrix.one_mul]
  have e1 : B.selfPassageᴴ = (ιι)ᴴ * Tcᴴ * ιι := by
    simp only [selfPassage, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have e2 : (ιι)ᴴ * Tcᴴ * ιι = (ιι)ᴴ * (Tcᴴ * PP) * ιι := by
    rw [Matrix.mul_assoc ((ιι)ᴴ) (Tcᴴ * PP), Matrix.mul_assoc Tcᴴ PP, B.code_mul_iotaiota,
      ← Matrix.mul_assoc]
  have e3 : (ιι)ᴴ * (Tc * PP) * ιι = B.selfPassage := by
    rw [Matrix.mul_assoc ((ιι)ᴴ) (Tc * PP), Matrix.mul_assoc Tc PP, B.code_mul_iotaiota,
      ← Matrix.mul_assoc, selfPassage]
  rw [e1, e2, adj, e3]

/-- The tensor square of the code inclusion sends the basis vector `(c, d)` to the tensor of the
    code vectors `e c` and `e d`. -/
theorem iotaiota_single (c d : Fin B.k) :
    ιι * Matrix.single (c, d) () (1 : ℂ) = columnTensor (B.e c) (B.e d) := by
  rw [← columnTensor_single, kronecker_mul_columnTensor, B.iota_col, B.iota_col]

/-- The self-passage fixes the copied basis pairs (`R Δ = Δ` in coordinates). -/
theorem selfPassage_fix (c : Fin B.k) :
    B.selfPassage * Matrix.single (c, c) () (1 : ℂ) = Matrix.single (c, c) () 1 := by
  have h1 : ιι * Matrix.single (c, c) () (1 : ℂ) = Kin.mulᴴ * B.e c := by
    rw [B.iotaiota_single, B.copy]
  rw [selfPassage, Matrix.mul_assoc, Matrix.mul_assoc, h1, ← Matrix.mul_assoc Tc, Kin.self_comul,
    ← h1, ← Matrix.mul_assoc, B.iotaiota_isometry, Matrix.one_mul]


end CopyCoordinates

end CodeOpeningCoordinates

end SymPlGH.Evaluation.Frames
