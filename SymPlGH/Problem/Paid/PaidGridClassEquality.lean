module

public import SymPlGH.Problem.Paid.PaidGramSupportResources
public import SymPlGH.Problem.Paid.PaidNormalizedOriginalGram
public import SymPlGH.Problem.Ising.IsingTensorInverse

/-!
# Paid equality of grid coordinates

The proportional rows of the lifted invertible Ising tensor
are exactly its coordinate fibres. The normalized paid Gram
and its squared modulus adjoin the indicator of that relation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Boolean (Cube)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open scoped Classical Matrix

variable {X Y : Type} {d : ℕ}

/-- The surjective column chart exposes the whole invertible
tensor. Row proportionality of the lifted table then identifies
exactly the selected grid site, irrespective of its copy label. -/
theorem gridClass_proportional_iff (A : Matrix X Y ℂ)
    (s : X → Cube d) (t : Y → Cube d) (onto : Function.Surjective t)
    (κ : Fin d → ℂ) (regular : ∀ j, κ j ^ 2 ≠ 1)
    (scale : ℂ) (scaleLive : scale ≠ 0)
    (read : ∀ x y, A x y = scale * cubeCoordinateProduct κ (s x) (t y))
    (x x' : X) : FlatRowsProportional A x x' ↔ s x = s x' := by
  constructor
  · rintro ⟨factor,_,proportional⟩
    let T := Matrix.of (cubeCoordinateProduct κ)
    have isUnit : IsUnit T := cubeCoordinateProduct_matrix_isUnit κ regular
    have ratio (u : Cube d) : T (s x) u = factor * T (s x') u := by
      obtain ⟨v,rfl⟩ := onto u
      have h := proportional v
      rw [read,read] at h
      apply mul_left_cancel₀ scaleLive
      exact h.trans (by simp only [T,Matrix.of_apply]; ac_rfl)
    have vec : Pi.single (s x) (1 : ℂ) ᵥ* T = Pi.single (s x') factor ᵥ* T := by
      rw [Matrix.single_vecMul,Matrix.single_vecMul,one_smul]
      exact funext ratio
    have oneSite := (Matrix.vecMul_injective_iff_isUnit.mpr isUnit) vec
    have value := congrFun oneSite (s x)
    by_contra different
    rw [Pi.single_eq_same, Pi.single_eq_of_ne different] at value
    exact one_ne_zero value
  · intro same
    refine ⟨1,one_ne_zero,fun y => ?_⟩
    rw [read,read,same,one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The equality of grid sites is appended to a jointly paid
typed roster. The input cross label has the stated tensor read
and a costed query for the full original roster. -/
theorem exists_paidGridClassEquality
    {Q W : Type} {q b u dt : ℕ} {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W}
    {oracle : Q → W}
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (P : Fin u → Fin dt → Prop)
    (source : Fin b) (row col : Fin dt) (placed : B source row col)
    (s : D row → Cube d) (t : D col → Cube d) (onto : Function.Surjective t)
    (κ : Fin d → ℂ) (regular : ∀ j, κ j ^ 2 ≠ 1)
    (scale : ℂ) (scaleLive : scale ≠ 0)
    (read : ∀ (x : D row) (y : D col), F.complexEmbedding (M source x.val y.val) =
      scale * cubeCoordinateProduct κ (s x) (t y))
    (paid : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B P qbits wbits oracle) :
    let same : Fin dt → Fin dt → Prop := fun x y => x = row ∧ y = row
    ∃ (G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K) (H : Matrix (Fin q) (Fin q) G.K),
      (∀ z, G.intoQbar (φ z) = F.intoQbar z) ∧
      (∀ (x y : D row), gramUnitIndicator (gramModulusSquare H) x.val y.val =
        if s x = s y then 1 else 0) ∧
      Nonempty (DomainProductQuery G.planarHomBasis
        (appendOne (appendOne (appendOne (fun l i j => φ (M l i j)) H)
          (gramModulusSquare H)) (gramUnitIndicator (gramModulusSquare H)))
        (fun l i => φ (U l i)) (fun _ => 1)
        D (appendOne (appendOne (appendOne B same) same) same) P qbits wbits oracle) := by
  obtain ⟨G,φ,H,embed,readH,⟨access⟩⟩ :=
    exists_paidNormalizedHermitianRowGram F M U D B P source row col placed paid
  let same : Fin dt → Fin dt → Prop := fun x y => x = row ∧ y = row
  let M' := appendOne (fun l i j => φ (M l i j)) H
  let B' := appendOne B same
  let U' : Fin u → Fin q → G.K := fun l i => φ (U l i)
  let wide : Matrix (Fin q) (D col) ℂ := fun i y => F.complexEmbedding (M source i y.val)
  let A : Matrix (D row) (D col) ℂ := fun x y => wide x.val y
  let g := Fin.last b
  have gTag : B' g row row := by
    rw [show B' g = same from appendOne_aux _ _]
    exact ⟨rfl,rfl⟩
  have gRead : M' g = H := appendOne_aux _ _
  have add := gramModulusAndIndicatorAppendStructuredFiniteQuery G.planarHomBasis M' U'
    D B' P g row gTag wide G.complexEmbedding (by rw [gRead]; exact readH)
  rw [gRead] at add
  refine ⟨G,φ,H,embed,fun x y => ?_,⟨access.comp add⟩⟩
  have live (z : D row) : ∃ v, wide z.val v ≠ 0 := by
    obtain ⟨v,eq⟩ := onto (s z)
    refine ⟨v,?_⟩
    show F.complexEmbedding (M source z.val v.val) ≠ 0
    rw [read,eq]
    simpa [cubeCoordinateProduct] using scaleLive
  have indicator := gramUnitIndicator_eq_of_live wide H G.complexEmbedding readH x.val y.val
    (live x) (live y)
  have equivalent : FlatRowsProportional wide x.val y.val ↔ s x = s y :=
    gridClass_proportional_iff A s t onto κ regular scale scaleLive read x y
  rw [indicator]
  exact if_congr equivalent rfl rfl

end SymPlGH.TwoSorted
