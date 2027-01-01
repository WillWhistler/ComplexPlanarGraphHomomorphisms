module

public import SymPlGH.Evaluation.Symmetric.CodeOpening
public import SymPlGH.Decision.Spaces.Bases
public import SymPlGH.Decision.Spaces.Sectors
public import SymPlGH.Literature.CompactOpeningUnitaryFibreInputs

/-!
# The first opening from a physical realization of the literal code category

See Section 17.

The literal code category carries its symmetric, rigid, dagger and semisimple structure, its
orthogonal simple sectors with the unit among them, and its coordinate fibre with orthonormal
coordinates. A physical realization (`CodeRealization`) therefore gives all the data of the first
opening (`CodeRealization.toData`): the conjugate fibre and positivity come from the orthonormal
coordinates, the points of the code are the coordinate vectors, with the coordinate product and the
sum of all points as unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.NeutralReconstruction SymPlGH.NeutralReconstruction.CoordinateAlgebra
open scoped Matrix TensorProduct

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {n : ℕ} {x₀ : Fin n}

/-- The coordinate fibre of the literal code category. -/
abbrev codeFibre (n : ℕ) (x₀ : Fin n) : CodeCategory n x₀ ⥤ ModuleCat.{0} ℂ :=
  fibre n (CodeGen n) (codeGenRead x₀)

namespace CodeRealization

variable (R : CodeRealization Φ Kin n x₀)

/-- The conjugate fibre and unitary comparisons of the realization, from the orthonormal
coordinates of the literal fibre. -/
def daggerFibre : DaggerFibre compDagger Φ.rangeDagger (centralImage R.J) (codeFibre n x₀) :=
  daggerFibreOfUnitaryCoordinates compDagger Φ.rangeDagger (centralImage R.J) (codeFibre n x₀)
    fibreBasis (fun f => fibre_preserves f) fibre_unitaryTensor fibre_unitRead
    R.preserves R.unitUnitary R.tensorUnitary

/-- The coordinate vectors of the code letter: the points of the code. -/
def pointBasis : Module.Basis (Fin n) ℂ ((codeFibre n x₀).obj (codeObject n x₀)) :=
  Module.Basis.ofEquivFun
    { toFun := fun x => x.val
      invFun := fun v => ⟨v, ⟨v, Matrix.one_mulVec v⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit R in
/-- The vector of the point basis element at `a` is the basis vector at `a`. -/
theorem vec_pointBasis (a : Fin n) :
    vec (G := CodeGen n) (t := codeGenRead x₀) (pointBasis (x₀ := x₀) a) = Pi.single a 1 := by
  rw [pointBasis, Module.Basis.coe_ofEquivFun]
  rfl

omit R in
/-- The product of the code reads as the coordinate product of the points (Lemma 17.6). -/
theorem mul_point (a b : Fin n) :
    (Functor.LaxMonoidal.μ (codeFibre n x₀) (codeObject n x₀) (codeObject n x₀) ≫
        (codeFibre n x₀).map (codeMul n x₀)).hom
      (TensorProduct.tmul ℂ (pointBasis a) (pointBasis b)) =
      if a = b then pointBasis a else 0 := by
  have key : (Matrix.of fun i (p : Fin n × Fin n) => if p.1 = i ∧ p.2 = i then (1 : ℂ) else 0) *ᵥ
      (fun p : Fin n × Fin n => (Pi.single a (1 : ℂ) : Fin n → ℂ) p.1 * (Pi.single b (1 : ℂ) : Fin n → ℂ) p.2) =
      if a = b then Pi.single a 1 else 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
    by_cases hab : a = b
    · subst hab
      by_cases hai : a = i
      · subst hai
        simp [Pi.single_apply]
      · simp [Pi.single_apply, hai, Ne.symm hai]
    · simp [Pi.single_apply, hab]
      intro h1 h2
      exact absurd (h1.trans h2.symm) hab
  apply vec_ext
  have hμ : vec (Functor.LaxMonoidal.μ (codeFibre n x₀) (codeObject n x₀) (codeObject n x₀)
      (pointBasis a ⊗ₜ[ℂ] pointBasis b)) =
      fun p : Fin n × Fin n => (Pi.single a (1 : ℂ) : Fin n → ℂ) p.1 * (Pi.single b (1 : ℂ) : Fin n → ℂ) p.2 := by
    funext ⟨c, e⟩
    exact (vec_μ (codeObject n x₀) (codeObject n x₀) (pointBasis a) (pointBasis b) c e).trans
      (by rw [vec_pointBasis, vec_pointBasis])
  change Obj.read (codeMul n x₀).hom.f *ᵥ vec (Functor.LaxMonoidal.μ (codeFibre n x₀)
    (codeObject n x₀) (codeObject n x₀) (pointBasis a ⊗ₜ[ℂ] pointBasis b)) = _
  rw [hμ]
  refine key.trans ?_
  split_ifs
  · exact (vec_pointBasis a).symm
  · rfl

omit R in
/-- The unit of the code reads as the sum of all points (Lemma 17.6). -/
theorem unit_point :
    (Functor.LaxMonoidal.ε (codeFibre n x₀) ≫ (codeFibre n x₀).map (codeUnit n x₀)).hom 1 =
      ∑ a, pointBasis (x₀ := x₀) a := by
  apply (pointBasis (x₀ := x₀)).equivFun.injective
  rw [map_sum]
  have hε : vec (Functor.LaxMonoidal.ε (codeFibre n x₀) (1 : ℂ)) = fun _ => 1 := by
    funext u
    exact vec_ε (1 : ℂ) u
  change Obj.read (codeUnit n x₀).hom.f *ᵥ vec (Functor.LaxMonoidal.ε (codeFibre n x₀) (1 : ℂ)) = _
  have hR : (∑ a, (pointBasis (x₀ := x₀)).equivFun (pointBasis a)) = fun _ : Fin n => (1 : ℂ) := by
    funext j
    simp [Finset.sum_apply, Finsupp.single_apply]
  rw [hε, hR]
  funext i
  change ∑ _u : Unit, (1 : ℂ) * 1 = 1
  simp

omit R in
/-- The named point reads as the coordinate vector of `x₀`. -/
theorem point_point :
    (Functor.LaxMonoidal.ε (codeFibre n x₀) ≫ (codeFibre n x₀).map (codePoint n x₀)).hom 1 =
      pointBasis x₀ := by
  apply (pointBasis (x₀ := x₀)).equivFun.injective
  have hε : vec (Functor.LaxMonoidal.ε (codeFibre n x₀) (1 : ℂ)) = fun _ => 1 := by
    funext u
    exact vec_ε (1 : ℂ) u
  change Obj.read (codePoint n x₀).hom.f *ᵥ vec (Functor.LaxMonoidal.ε (codeFibre n x₀) (1 : ℂ)) = _
  have hR : (pointBasis (x₀ := x₀)).equivFun (pointBasis x₀) = Pi.single x₀ (1 : ℂ) := by
    simp [Finsupp.coe_single]
  have key : (Matrix.of fun (i : Fin n) (_ : Unit) => if i = x₀ then (1 : ℂ) else 0) *ᵥ
      (fun _ => 1) = Pi.single x₀ (1 : ℂ) := by
    funext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hε, hR]
  exact key

/-- The points are orthonormal for the evaluation of conjugated vectors. -/
theorem point_cap (a b : Fin n) :
    fibreCap (F := codeFibre n x₀) (ε_ (codeObject n x₀) ((codeObject n x₀)ᘁ))
      (R.daggerFibre.vectors.conjugate (codeObject n x₀) (pointBasis a)) (pointBasis b) =
      if a = b then 1 else 0 := by
  have h := fibreCap_conjugate_eq_sum
    (dualConjugationOfUnitaryFibre fibreBasis fibre_unitaryTensor compDagger
      (fun f => fibre_preserves f) fibre_unitRead) fibreBasis
    (cap_dualConjugationOfUnitaryFibre fibreBasis fibre_unitaryTensor compDagger
      (fun f => fibre_preserves f) fibre_unitRead) (codeObject n x₀) (pointBasis a) (pointBasis b)
  refine h.trans ?_
  simp only [Module.Basis.coord_apply]
  rw [← fibre_parseval, vec_pointBasis, vec_pointBasis]
  change ∑ x : Fin n, star ((Pi.single a (1 : ℂ) : Fin n → ℂ) x) * (Pi.single b (1 : ℂ) : Fin n → ℂ) x = _
  by_cases hab : a = b
  · subst hab; simp [Pi.single_apply]
  · simp [Pi.single_apply, hab, Ne.symm hab]

/-- The unit vector of the literal fibre has evaluation one against its conjugate. -/
theorem unit_cap :
    fibreCap (F := codeFibre n x₀) (@ExactPairing.evaluation _ _ _ (𝟙_ (CodeCategory n x₀)) _
        (RightRigidCategory.rightDual (𝟙_ (CodeCategory n x₀))).exact)
      (R.daggerFibre.vectors.conjugate (𝟙_ (CodeCategory n x₀))
        ((Functor.LaxMonoidal.ε (codeFibre n x₀)).hom 1))
      ((Functor.LaxMonoidal.ε (codeFibre n x₀)).hom 1) = 1 := by
  have h := fibreCap_conjugate_eq_sum
    (dualConjugationOfUnitaryFibre fibreBasis fibre_unitaryTensor compDagger
      (fun f => fibre_preserves f) fibre_unitRead) fibreBasis
    (cap_dualConjugationOfUnitaryFibre fibreBasis fibre_unitaryTensor compDagger
      (fun f => fibre_preserves f) fibre_unitRead) (𝟙_ (CodeCategory n x₀))
    ((Functor.LaxMonoidal.ε (codeFibre n x₀)).hom 1) ((Functor.LaxMonoidal.ε (codeFibre n x₀)).hom 1)
  refine h.trans ?_
  simp only [Module.Basis.coord_apply]
  rw [← fibre_parseval, show vec (Functor.LaxMonoidal.ε (codeFibre n x₀) (1 : ℂ)) = fun _ => 1 from
    funext (vec_ε 1)]
  simp only [dotProduct, Pi.star_apply, star_one, one_mul]
  change ∑ _u : Unit, (1 : ℂ) = 1
  simp

/-- **The first opening from a physical realization** of the literal code category: the
structure of the literal code category with its orthogonal sectors and the unit
among them, the coordinate fibre with its conjugation from orthonormal coordinates, the points
of the code with the coordinate product and unit, and the code's reader through the code iso. -/
def toData : CodeOpeningData Φ Kin where
  S := CodeCategory n x₀
  J := R.J
  fib := codeFibre n x₀
  passage_forward := R.passage_forward
  passage_reverse := R.passage_reverse
  daggerS := compDagger
  daggerFibre := R.daggerFibre
  fibrePositive := fibrePositive_of_unitaryCoordinates compDagger (codeFibre n x₀) fibreBasis
    (fun f => fibre_preserves f) fibre_unitaryTensor fibre_unitRead
  Sector := SimpleSector (CodeCategory n x₀)
  sector := SimpleSector.obj
  decomposition := sectors.toSectorDecomposition
  unitSector := SimpleSector.ofScalarSimple _ unit_scalarSimple
  unitSector_iso := (SimpleSector.ofScalarSimpleIso _ unit_scalarSimple).symm
  code := codeObject n x₀
  codeIso := R.codeIso
  codeIso_unitary := R.codeIso_unitary
  Point := Fin n
  point := pointBasis
  point_cap := R.point_cap
  unit_cap := R.unit_cap
  mul := codeMul n x₀
  mul_point := mul_point
  unit := codeUnit n x₀
  unit_point := unit_point
  vac := x₀
  pointMap := codePoint n x₀
  pointMap_point := point_point
  mul_real := R.mul_real
  unit_real := R.unit_real
  point_real := R.point_real
  reader := (R.codeIso.hom ▷ Φ.strandRange) ≫ readerRange Φ Kin
  reader_real := rfl

end CodeRealization

end SymPlGH.Evaluation.Symmetric
