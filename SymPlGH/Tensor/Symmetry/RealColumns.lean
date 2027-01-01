module

public import SymPlGH.Tensor.Symmetry.RealOpening
public import SymPlGH.Literature.CompactOpeningUnitCopies
public import SymPlGH.Literature.NeutralReconstructionFibreDagger

/-!
# The columns of the words of a range alphabet

Theorem 13.32, evaluating the columns: for a word `U`, `v_U(e_i)` are its adjoined
columns in an ordinary tensor basis.

A word is a range of the coefficients with the identity projection (`wordRange`). Its
fibre is the space of all coordinate vectors, with the standard basis (`stdBasis`). The conjugate
fibre pairs a conjugated vector with a vector by the standard inner product (`cap_conjugate`), so
the states of the standard basis (`wordInto`) and the costates of their conjugates (`wordOut`) pair
to the Kronecker delta (`wordInto_comp_out`), their reverse products sum to the identity of the
word (`sum_wordOut_comp_into`), and each costate is the adjoint of its state
(`wordOut_eq_adjoint`). At a linear functional `ψ` on the opened scalars the matrix of an opened
arrow between words has entries `ψ (w_{U'}(e_j) f v_U(e_i))` (`colMat`); it is the identity on the
identity (`colMat_id`), multiplicative for a multiplicative `ψ` (`colMat_comp`), carries adjoints
to conjugate transposes when `ψ` commutes with the adjoint (`colMat_adjoint`) and reads the image
of a coefficient arrow as its coordinate matrix (`colMat_source_map`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open SymPlGH.ComplexDagger SymPlGH.NeutralReconstruction
open scoped Matrix

universe u v

variable {L : Type} {A : RangeAlphabet L}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : MonoidalDagger C} (R : StrictDaggerReal A d)

variable (A) in
/-- A word as a range with the identity projection. -/
def wordRange (U : Word L) : Ranges A :=
  ⟨(toKaroubi (Obj A.F)).obj ⟨U⟩, (Obj.complexDagger A.F).adjoint_id _⟩

variable (A) in
/-- The standard basis of the fibre of a word. -/
def stdBasis (U : Word L) :
    Module.Basis (Word.Index A.F.dim U) ℂ ((General.fibre A).obj (wordRange A U)) :=
  Module.Basis.ofEquivFun
    { toFun := fun x => x.val
      invFun := fun v => ⟨v, ⟨v, Matrix.one_mulVec v⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The vector of a standard basis element is the unit vector. -/
theorem vec_stdBasis (U : Word L) (i : Word.Index A.F.dim U) :
    General.vec (stdBasis A U i) = Pi.single i 1 := by
  rw [stdBasis, Module.Basis.coe_ofEquivFun]
  rfl

/-- **The conjugate fibre pairs by the standard inner product.** -/
theorem cap_conjugate (Z : Ranges A) (x y : (General.fibre A).obj Z) :
    fibreCap (F := General.fibre A) (ε_ Z (Zᘁ)) ((realDaggerFibre R).vectors.conjugate Z x) y =
      star (General.vec x) ⬝ᵥ General.vec y := by
  rw [General.fibre_parseval]
  exact CoordinateAlgebra.fibreCap_conjugate_eq_sum _ General.fibreBasis
    (fun X i j => CoordinateAlgebra.cap_dualConjugationOfUnitaryFibre General.fibreBasis
      General.fibre_unitaryTensor (rangeDagger A) (fun f => General.fibre_preserves f)
      General.fibre_unitRead X i j) Z x y

/-- The column of a word at a standard basis vector. -/
abbrev wordInto (U : Word L) (i : Word.Index A.F.dim U) :
    Hom (centralImage (realCentral R)) (General.fibre A) (𝟙_ (OldRanges d)) ((centralImage (realCentral R)).obj (wordRange A U)) :=
  sectorState (wordRange A U) (stdBasis A U i)

/-- The costate of a word at the conjugate of a standard basis vector. -/
abbrev wordOut (U : Word L) (i : Word.Index A.F.dim U) :
    Hom (centralImage (realCentral R)) (General.fibre A) ((centralImage (realCentral R)).obj (wordRange A U)) (𝟙_ (OldRanges d)) :=
  sectorCostate (ε_ (wordRange A U) ((wordRange A U)ᘁ))
    ((realDaggerFibre R).vectors.conjugate (wordRange A U) (stdBasis A U i))

/-- Unit vectors are orthonormal. -/
theorem dot_single {α : Type*} [Fintype α] [DecidableEq α] (i j : α) :
    star (Pi.single j (1 : ℂ) : α → ℂ) ⬝ᵥ (Pi.single i 1 : α → ℂ) = if i = j then 1 else 0 := by
  rw [dotProduct_single, mul_one, Pi.star_apply, Pi.single_apply]
  by_cases hij : i = j <;> simp [hij]

/-- Pairing unit vectors through a matrix reads the entry. -/
theorem single_dot_mulVec_single {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (M : Matrix β α ℂ) (i : α) (j : β) :
    star (Pi.single j (1 : ℂ) : β → ℂ) ⬝ᵥ (M *ᵥ Pi.single i 1) = M j i := by
  simp [dotProduct, Pi.single_apply]

/-- The standard basis is orthonormal. -/
theorem stdBasis_inner (U : Word L) (i j : Word.Index A.F.dim U) :
    star (General.vec (stdBasis A U j)) ⬝ᵥ General.vec (stdBasis A U i) = if i = j then 1 else 0 := by
  rw [vec_stdBasis, vec_stdBasis]
  exact dot_single i j

/-- **The columns of a word are orthonormal**: `w_U(e_j) v_U(e_i) = δ_{ij}`. -/
theorem wordInto_comp_out (U : Word L) (i j : Word.Index A.F.dim U) :
    comp (wordInto R U i) (wordOut R U j) =
      source ((if i = j then (1 : ℂ) else 0) • 𝟙 (𝟙_ (OldRanges d))) := by
  rw [sectorState_comp_costate, cap_conjugate, stdBasis_inner]

/-- The conjugates of the standard basis of a word, as a basis of the fibre of its dual. -/
def conjBasis (U : Word L) :
    Module.Basis (Word.Index A.F.dim U) ℂ ((General.fibre A).obj ((wordRange A U)ᘁ)) :=
  Module.Basis.ofEquivFun
    ((CoordinateAlgebra.conjugationFromCoordinates General.fibreBasis (wordRange A U)).symm.trans
      ((stdBasis A U).equivFun.trans (starLinearEquiv ℂ (A := Word.Index A.F.dim U → ℂ))))

/-- The conjugate basis is the conjugate of the standard basis. -/
theorem conjBasis_apply (U : Word L) (i : Word.Index A.F.dim U) :
    conjBasis (A := A) U i = (realDaggerFibre R).vectors.conjugate (wordRange A U) (stdBasis A U i) := by
  rw [conjBasis, Module.Basis.coe_ofEquivFun]
  change CoordinateAlgebra.conjugationFromCoordinates General.fibreBasis (wordRange A U)
      ((stdBasis A U).equivFun.symm (star (Pi.single i 1))) = _
  rw [show star (Pi.single i (1 : ℂ) : Word.Index A.F.dim U → ℂ) = Pi.single i 1 by
      funext j; rw [Pi.star_apply, Pi.single_apply]; split_ifs <;> simp,
    Module.Basis.equivFun_symm_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
    (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, one_smul]
  rfl

/-- The fibre cup of a word is the sum of its standard basis vectors against their
conjugates. -/
theorem word_cupRead (U : Word L) :
    transportedCup (I := General.fibre A) (η_ (wordRange A U) ((wordRange A U)ᘁ)) (1 : ℂ) =
      ∑ i, stdBasis A U i ⊗ₜ[ℂ]
        (realDaggerFibre R).vectors.conjugate (wordRange A U) (stdBasis A U i) := by
  let _ : ExactPairing ((General.fibre A).obj (wordRange A U)) ((General.fibre A).obj ((wordRange A U)ᘁ)) :=
    transportedExactPairing (I := General.fibre A) (wordRange A U) ((wordRange A U)ᘁ)
  have eval (i j : Word.Index A.F.dim U) :
      (ε_ ((General.fibre A).obj (wordRange A U)) ((General.fibre A).obj ((wordRange A U)ᘁ))
        (conjBasis (A := A) U i ⊗ₜ[ℂ] stdBasis A U j) : ℂ) = if i = j then 1 else 0 := by
    change fibreCap (F := General.fibre A) (ε_ (wordRange A U) ((wordRange A U)ᘁ))
      (conjBasis (A := A) U i) (stdBasis A U j) = _
    rw [conjBasis_apply R, cap_conjugate, stdBasis_inner]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  have cup := CoordinateAlgebra.cup_eq_sum_of_evaluation (stdBasis A U) (conjBasis (A := A) U) eval
  refine cup.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [conjBasis_apply R]

/-- **The columns of a word resolve its identity**: `∑ v_U(e_i) w_U(e_i) = 1`. -/
theorem sum_wordOut_comp_into (U : Word L) :
    ∑ i, comp (wordOut R U i) (wordInto R U i) = source (𝟙 ((centralImage (realCentral R)).obj (wordRange A U))) := by
  let e := Fintype.equivFin (Word.Index A.F.dim U)
  have key := sum_sectorCostate_comp_state (C := OldRanges d) (I := centralImage (realCentral R)) (F := General.fibre A)
    (A := wordRange A U) (D := (wordRange A U)ᘁ) (fun k => stdBasis A U (e.symm k))
    (fun k => (realDaggerFibre R).vectors.conjugate (wordRange A U) (stdBasis A U (e.symm k)))
    (by rw [word_cupRead R]; exact (Equiv.sum_comp e.symm _).symm)
  rw [← key]
  exact (Equiv.sum_comp e.symm (fun i => comp (wordOut R U i) (wordInto R U i))).symm

/-- The costate is the adjoint of the column. -/
theorem wordOut_eq_adjoint (U : Word L) (i : Word.Index A.F.dim U) :
    openedAdjoint (oldDagger d) (realDaggerFibre R).vectors (realDaggerFibre R).preserves
      (wordInto R U i) = wordOut R U i :=
  openedAdjoint_sectorState (realDaggerFibre R) _ _

/-- A column followed by the image of a coefficient arrow is the column of the transported
vector. -/
theorem sectorState_comp_source_map {X Y : Ranges A} (a : X ⟶ Y)
    (v : (General.fibre A).obj X) :
    comp (sectorState (I := centralImage (realCentral R)) X v)
        (source ((centralImage (realCentral R)).map a)) =
      sectorState Y ((General.fibre A).map a v) := by
  rw [sectorState, comp_of_source, ← rightUnitor_naturality, of_balance]
  rfl

/-! ## The matrix of an opened arrow between words -/

variable (ψ : Hom (centralImage (realCentral R)) (General.fibre A) (𝟙_ (OldRanges d))
  (𝟙_ (OldRanges d)) →ₗ[ℂ] ℂ)

/-- The matrix of an opened arrow between words at the scalar functional `ψ`: its entry at
`(j, i)` is `ψ (w_{U'}(e_j) f v_U(e_i))`. -/
def colMat {U U' : Word L}
    (f : Hom (centralImage (realCentral R)) (General.fibre A)
      ((centralImage (realCentral R)).obj (wordRange A U))
      ((centralImage (realCentral R)).obj (wordRange A U'))) :
    Matrix (Word.Index A.F.dim U') (Word.Index A.F.dim U) ℂ :=
  Matrix.of fun j i => ψ (comp (comp (wordInto R U i) f) (wordOut R U' j))

/-- The column matrix entry at `(j, i)` is the character of the morphism between the `i`-th
    inclusion and the `j`-th projection. -/
theorem colMat_apply {U U' : Word L}
    (f : Hom (centralImage (realCentral R)) (General.fibre A)
      ((centralImage (realCentral R)).obj (wordRange A U))
      ((centralImage (realCentral R)).obj (wordRange A U'))) (j i) :
    colMat R ψ f j i = ψ (comp (comp (wordInto R U i) f) (wordOut R U' j)) := rfl

omit [SymmetricCategory C] in
/-- Inserting a resolution of the identity between two opened arrows. -/
theorem comp_insert {S : Type*} [Category S] [MonoidalCategory S] {I' : S ⥤ C} [I'.Monoidal]
    {F' : S ⥤ ModuleCat.{0} ℂ} [F'.Monoidal] {W X Y Z T : C} {ι : Type*} [Fintype ι]
    (a : Hom I' F' W X) (f : Hom I' F' X Y) (g : Hom I' F' Y Z) (c : Hom I' F' Z T)
    (o : ι → Hom I' F' Y W) (w : ι → Hom I' F' W Y) (hsum : ∑ j, comp (o j) (w j) = source (𝟙 Y)) :
    comp (comp a (comp f g)) c = ∑ j, comp (comp (comp a f) (o j)) (comp (comp (w j) g) c) := by
  calc _ = comp (comp a (comp (comp f (∑ j, comp (o j) (w j))) g)) c := by rw [hsum, comp_id]
    _ = _ := by simp only [map_sum, LinearMap.sum_apply, comp_assoc]

omit [SymmetricCategory C] in
/-- Replacing the two ends of a composite of three arrows. -/
theorem comp_sandwich {S : Type*} [Category S] [MonoidalCategory S] {I' : S ⥤ C} [I'.Monoidal]
    {F' : S ⥤ ModuleCat.{0} ℂ} [F'.Monoidal] {P Q R T U W P' Q' : C}
    (x : Hom I' F' P Q) (s : Hom I' F' Q R) (m : Hom I' F' R T) (s' : Hom I' F' T U)
    (y : Hom I' F' U W) (L : Hom I' F' P P') (a : Hom I' F' P' R) (b : Hom I' F' T Q')
    (L' : Hom I' F' Q' W) (hin : comp L a = comp x s) (hout : comp b L' = comp s' y) :
    comp (comp x (comp (comp s m) s')) y = comp (comp L (comp (comp a m) b)) L' := by
  calc _ = comp (comp (comp x s) m) (comp s' y) := by simp only [comp_assoc]
    _ = comp (comp (comp L a) m) (comp b L') := by rw [hin, hout]
    _ = _ := by simp only [comp_assoc]

omit [SymmetricCategory C] in
/-- A sum of composites between two opened arrows. -/
theorem comp_sum_between {S : Type*} [Category S] [MonoidalCategory S] {I' : S ⥤ C} [I'.Monoidal]
    {F' : S ⥤ ModuleCat.{0} ℂ} [F'.Monoidal] {W X Y Z : C} {ι : Type*} [Fintype ι]
    (a : Hom I' F' W X) (o : ι → Hom I' F' X Y) (w : ι → Hom I' F' Y X) (c : Hom I' F' X Z) :
    comp (comp a (∑ j, comp (o j) (w j))) c = ∑ j, comp (comp a (o j)) (comp (w j) c) := by
  simp only [map_sum, LinearMap.sum_apply, comp_assoc]

/-- The identity has the identity matrix. -/
theorem colMat_id (hone : ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1) (U : Word L) :
    colMat R ψ (source (𝟙 ((centralImage (realCentral R)).obj (wordRange A U)))) = 1 := by
  ext j i
  rw [colMat_apply, comp_id, wordInto_comp_out, source_smul, map_smul, hone, smul_eq_mul, mul_one,
    Matrix.one_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

/-- **The matrices compose** (the resolution of the identity by the columns and the
multiplicativity of `ψ`). -/
theorem colMat_comp (hmul : ∀ a b, ψ (comp a b) = ψ a * ψ b) {U U' U'' : Word L}
    (f : Hom (centralImage (realCentral R)) (General.fibre A)
      ((centralImage (realCentral R)).obj (wordRange A U))
      ((centralImage (realCentral R)).obj (wordRange A U')))
    (g : Hom (centralImage (realCentral R)) (General.fibre A)
      ((centralImage (realCentral R)).obj (wordRange A U'))
      ((centralImage (realCentral R)).obj (wordRange A U''))) :
    colMat R ψ (comp f g) = colMat R ψ g * colMat R ψ f := by
  ext k i
  rw [colMat_apply, Matrix.mul_apply]
  have expand : comp (comp (wordInto R U i) (comp f g)) (wordOut R U'' k) =
      ∑ j, comp (comp (comp (wordInto R U i) f) (wordOut R U' j))
        (comp (comp (wordInto R U' j) g) (wordOut R U'' k)) := by
    exact comp_insert _ _ _ _ _ _ (sum_wordOut_comp_into R U')
  rw [expand, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hmul, colMat_apply, colMat_apply, mul_comm]

/-- **The matrices of coefficient arrows are their coordinate matrices.** -/
theorem colMat_source_map {U U' : Word L} (hone : ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1)
    (a : wordRange A U ⟶ wordRange A U') :
    colMat R ψ (source ((centralImage (realCentral R)).map a)) = Obj.read a.hom.f := by
  ext j i
  rw [colMat_apply, sectorState_comp_source_map, sectorState_comp_costate, cap_conjugate,
    source_smul, map_smul, hone, smul_eq_mul, mul_one, General.vec_map, vec_stdBasis,
    vec_stdBasis]
  exact single_dot_mulVec_single _ i j

set_option maxHeartbeats 1000000 in
/-- **The matrices carry adjoints to conjugate transposes** (the costates are the adjoints of the
columns, and `ψ` commutes with the adjoint). -/
theorem colMat_adjoint
    (hstar : ∀ a, ψ ((realDaggerFibre R).daggerOpened.adjoint a) = star (ψ a))
    {U U' : Word L}
    (f : Hom (centralImage (realCentral R)) (General.fibre A)
      ((centralImage (realCentral R)).obj (wordRange A U))
      ((centralImage (realCentral R)).obj (wordRange A U'))) :
    colMat R ψ ((realDaggerFibre R).daggerOpened.adjoint f) = (colMat R ψ f)ᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply, colMat_apply, colMat_apply, ← hstar]
  congr 1
  have c1 : ∀ {X Y Z : OldRanges d}
      (a : Hom (centralImage (realCentral R)) (General.fibre A) X Y)
      (b : Hom (centralImage (realCentral R)) (General.fibre A) Y Z),
      (realDaggerFibre R).daggerOpened.adjoint (comp a b) =
        comp ((realDaggerFibre R).daggerOpened.adjoint b)
          ((realDaggerFibre R).daggerOpened.adjoint a) :=
    fun a b => (realDaggerFibre R).daggerOpened.adjoint_comp a b
  have e1 : (realDaggerFibre R).daggerOpened.adjoint (wordInto R U i) = wordOut R U i :=
    wordOut_eq_adjoint R U i
  have e2 : (realDaggerFibre R).daggerOpened.adjoint (wordOut R U' j) = wordInto R U' j := by
    rw [← wordOut_eq_adjoint R U' j]
    exact (realDaggerFibre R).daggerOpened.adjoint_adjoint _
  rw [c1, c1, e1, e2, comp_assoc]

end SymPlGH.Tensor.Symmetry
