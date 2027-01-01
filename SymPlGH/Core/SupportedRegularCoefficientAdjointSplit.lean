module

public import SymPlGH.Core.SupportedRegularCoefficientAlgebra
public import SymPlGH.Core.AlgebraicHermitianNormalization
public import SymPlGH.Core.SplitMatrixBlockEmbedding
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# An adjoint-compatible regular split over the coefficient field

A selected column from each simple block embeds its defining module
in the actual regular carrier. Normalize these column arrays by their
exact Hermitian forms. Their new matrix coordinates carry the physical
adjoint to conjugate transpose.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix

private theorem map_mulVec_injective
    {X I K : Type*} [Field K] [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    (B : Matrix X I K) (independent : Function.Injective B.mulVec) (embed : K →+* ℂ) :
    Function.Injective (B.map embed).mulVec := by
  obtain ⟨g,left⟩ := B.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr independent)
  let C := LinearMap.toMatrix' g
  have prod : C*B=1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one]
    change C.toLin' ∘ₗ B.toLin' = LinearMap.id
    unfold C
    rw [Matrix.toLin'_toMatrix']
    exact left
  have mapped : C.map embed * B.map embed = 1 := by
    rw [← Matrix.map_mul,prod]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  intro x y same
  have result := congrArg (C.map embed).mulVec same
  simpa only [Matrix.mulVec_mulVec,mapped,Matrix.one_mulVec] using result

private def matrixBasisChange {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (T : (Matrix I I K)ˣ) : Matrix I I K ≃ₐ[K] Matrix I I K := by
  let b : Matrix I I K := ↑T
  let c : Matrix I I K := ↑T⁻¹
  have bc : b*c=1 := by change (↑(T*T⁻¹) : Matrix I I K) = 1; simp
  have cb : c*b=1 := by change (↑(T⁻¹*T) : Matrix I I K) = 1; simp
  refine
    { toFun := fun X => c*X*b
      invFun := fun X => b*X*c
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · intro X
    simp only [Matrix.mul_assoc]
    rw [bc,Matrix.mul_one,← Matrix.mul_assoc b c,bc,Matrix.one_mul]
  · intro X
    simp only [Matrix.mul_assoc]
    rw [cb,Matrix.mul_one,← Matrix.mul_assoc c b,cb,Matrix.one_mul]
  · intro X Y
    rw [Matrix.mul_add,Matrix.add_mul]
  · intro X Y
    symm
    calc
      _ = c * (X * (b * (c * (Y*b)))) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc b c,bc,Matrix.one_mul]; simp only [Matrix.mul_assoc]
  · intro u X
    rw [Matrix.mul_smul,Matrix.smul_mul]

variable {K X H : Type*} [Field K] [Algebra K ℂ]
  [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]

local notation "emb" => algebraMap K ℂ

variable {P : Matrix X X ℂ} {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
variable (laws : SupportedUnitalProduct P m η)
variable (E : Matrix X H ℂ) (iso : Eᴴ*E=1) (range : E*Eᴴ=P)
variable (m₀ : Matrix X (X × X) K) (mRead : m₀.map (algebraMap K ℂ) = m)
  (η₀ : Matrix X Unit K) (ηRead : η₀.map (algebraMap K ℂ) = η)

local notation "A" => SupportedRegularAlgebra laws E iso range
local notation "B" => supportedRegularCoefficientAlgebra laws E iso range m₀ mRead η₀ ηRead
local notation "point" => laws.pointChart E iso range

variable (conjugate : K →+* K)
  (readConj : ∀ c, algebraMap K ℂ (conjugate c) = star (algebraMap K ℂ c))

variable {r : ℕ} (d : Fin r → ℕ)
variable (raw : supportedRegularCoefficientAlgebra laws E iso range m₀ mRead η₀ ηRead ≃ₐ[K]
  ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K)

include readConj in
private theorem exists_compatibleSelectedColumn [IsAlgClosed K] (s : Fin r) (b : Fin (d s)) :
    ∃ change : Matrix (Fin (d s)) (Fin (d s)) K ≃ₐ[K] Matrix (Fin (d s)) (Fin (d s)) K,
      ∀ (x y : B), y.val.val = x.val.valᴴ →
        (change (raw y s)).map emb = ((change (raw x s)).map emb)ᴴ := by
  let eval : Matrix X Unit K →ₗ[K] (X → K) :=
    { toFun := fun v x => v x (), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have evalInjective : Function.Injective eval := by
    intro u v same
    ext i j
    cases j
    exact congrFun same i
  let coeff := supportedRegularCoefficientPointLinear laws E iso range m₀ mRead η₀ ηRead
  let line := splitMatrixColumn (K := K) d s b
  let L := eval.comp (coeff.comp (raw.symm.toLinearEquiv.toLinearMap.comp line))
  let W := LinearMap.toMatrix' L
  have independent : Function.Injective W.mulVec := by
    intro x y same
    change L.toMatrix' *ᵥ x = L.toMatrix' *ᵥ y at same
    rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at same
    exact evalInjective.comp ((supportedRegularCoefficientPoint_injective laws E iso range
      m₀ mRead η₀ ηRead).comp (raw.symm.injective.comp (splitMatrixColumn_injective d s b))) same
  let O (x : B) := extendSupportedOperator E x.val.val
  have readVec (u : Fin (d s) → K) :
      W.map emb *ᵥ (emb ∘ u) = fun i => (point (raw.symm (line u)).val).val i () := by
    funext i
    rw [← RingHom.map_mulVec,LinearMap.toMatrix'_mulVec]
    exact congrArg (fun M : Matrix X Unit ℂ => M i ())
      (supportedRegularCoefficientPoint_map laws E iso range m₀ mRead η₀ ηRead (raw.symm (line u)))
  have acts (x : B) : O x * W.map emb = W.map emb * (raw x s).map emb := by
    ext i j
    let u : Fin (d s) → K := Pi.single j 1
    have mappedUnit : emb ∘ u = Pi.single j 1 := by
      funext k
      by_cases same : j=k
      · subst k
        simp [u]
      · simp [u,Pi.single_eq_of_ne (Ne.symm same)]
    have readAct :
        (raw x s).map emb *ᵥ (emb ∘ u) = emb ∘ (raw x s *ᵥ u) := by
      funext k
      exact (RingHom.map_mulVec emb _ _ _).symm
    have readProd : x * raw.symm (line u) = raw.symm (line (raw x s *ᵥ u)) := by
      apply raw.injective
      rw [map_mul,raw.apply_symm_apply,raw.apply_symm_apply]
      exact splitMatrixColumn_mul d s b (raw x) u
    calc
      _ = ((O x * W.map emb) *ᵥ (emb ∘ u)) i := by
        rw [mappedUnit,Matrix.mulVec_single_one,Matrix.col_apply]
      _ = ((W.map emb * (raw x s).map emb) *ᵥ (emb ∘ u)) i := by
        rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,readAct,readVec,readVec,← readProd]
        change (O x * (point (raw.symm (line u)).val).val) i () =
          (point (x * raw.symm (line u)).val).val i ()
        change (O x * (O (raw.symm (line u)) * η)) i () =
          (O (x * raw.symm (line u)) * η) i ()
        rw [← Matrix.mul_assoc,← extendSupportedOperator_mul E iso]
        rfl
      _ = _ := by rw [mappedUnit,Matrix.mulVec_single_one,Matrix.col_apply]
  obtain ⟨T,isometry⟩ := exists_algebraicOrthonormalColumns W emb conjugate readConj
    (map_mulVec_injective W independent emb)
  let change := matrixBasisChange T
  let V := (W * (↑T : Matrix (Fin (d s)) (Fin (d s)) K)).map emb
  have isoV : Vᴴ*V=1 := isometry
  have productChange (M : Matrix (Fin (d s)) (Fin (d s)) K) :
      M * (↑T : Matrix (Fin (d s)) (Fin (d s)) K) =
        (↑T : Matrix (Fin (d s)) (Fin (d s)) K) * change M := by
    change M * (↑T : Matrix (Fin (d s)) (Fin (d s)) K) = (↑T : Matrix (Fin (d s)) (Fin (d s)) K) *
      ((↑T⁻¹ : Matrix (Fin (d s)) (Fin (d s)) K) * M * (↑T : Matrix (Fin (d s)) (Fin (d s)) K))
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc (↑T : Matrix (Fin (d s)) (Fin (d s)) K),
      ← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.one_mul]
  have read (x : B) : Vᴴ * O x * V = (change (raw x s)).map emb := by
    have intertwines : O x * V = V * (change (raw x s)).map emb := by
      unfold V
      rw [Matrix.map_mul,← Matrix.mul_assoc,acts,Matrix.mul_assoc,← Matrix.map_mul,
        productChange,Matrix.map_mul,← Matrix.mul_assoc]
    rw [Matrix.mul_assoc,intertwines,← Matrix.mul_assoc,isoV,Matrix.one_mul]
  refine ⟨change,fun x y same => ?_⟩
  have adjoint : O y = (O x)ᴴ := by
    change extendSupportedOperator E y.val.val = (extendSupportedOperator E x.val.val)ᴴ
    rw [same,extendSupportedOperator_adjoint]
  rw [← read y,← read x,adjoint,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

include readConj in
/-- The smaller coefficient field supplies the split coordinates
with their actual physical adjoint on every block. -/
theorem supportedRegularCoefficientAlgebra_compatibleSplit [IsAlgClosed K]
    (dagger : SpecialDaggerFrobeniusMatrix m η P) :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ a, 0 < d a) ∧
      ∃ chart : B ≃ₐ[K] ∀ a : Fin r, Matrix (Fin (d a)) (Fin (d a)) K,
        ∀ x y : B, y.val.val = x.val.valᴴ → ∀ a,
          (chart y a).map emb = ((chart x a).map emb)ᴴ := by
  obtain ⟨r,d,nonzero,⟨raw⟩⟩ := supportedRegularCoefficientAlgebra_split
    laws E iso range m₀ mRead η₀ ηRead dagger conjugate readConj
  have blocks (a : Fin r) := exists_compatibleSelectedColumn laws E iso range m₀ mRead η₀ ηRead
    conjugate readConj d raw a ⟨0,Nat.pos_of_ne_zero (nonzero a).out⟩
  choose changes compatible using blocks
  exact ⟨r,d,fun a => Nat.pos_of_ne_zero (nonzero a).out,
    raw.trans (AlgEquiv.piCongrRight changes),fun x y same a => compatible a x y same⟩

end SymPlGH.CopyPartition
