module

public import SymPlGH.Evaluation.Symmetric.FermionQueerStar
public import SymPlGH.Evaluation.Symmetric.FermionSuperCompLinear
public import SymPlGH.Paper.EdgeCalculus

/-!
# Lemma 17.18: the adjoint of `𝒜₀`

In the coordinates of Lemma 17.16 at a face label `b`, the coordinate space of the wire `𝒜₀` between
`b` and `b` is read through orthonormal even and odd points `U`, `V` of `𝒜₀` that resolve it: the
component map `x ↦ x_b` (`superComp`) of the coordinates of the points is a linear bijection from the
coordinate superalgebra `A` of the points onto the coordinate space `𝒜₀^b`. It carries the product of
`A` to the product `∇` of the coordinates, the unit to the unit `u`, the parity of `A` to the parity
of the coordinates, and the inner product of `A` to that of the coordinates up to the positive factor
`|s|²`; and it carries the star of `A` to `x ↦ x†`, the image of `∇^* u` under `⟨x, ·⟩` on its first
factor (`fibreStar`).

`adjoint_of_zero_algebra`: these identifications, and in them the statements of Lemma 17.18:
(ii) `∇^* u` is symmetric and `⟨u, x y⟩ = ⟨u, y x⟩`; (iii) `x†` is also the image of `∇^* u` under
`⟨x, ·⟩` on its second factor, and the left multiplication by `x` has as adjoint the left
multiplication by `x†` (and likewise on the right); (iv) `x ↦ x†` is an involution that reverses
products, `⟨x, y⟩ = ⟨u, x† y⟩`, and `y ↦ ⟨u, y⟩` is a trace that is positive on `x† x` for `x ≠ 0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre RegularFibre)
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.GeneratedReading
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn gradingOp)
open SymPlGH.Paper.EdgeCalculus
open scoped Kronecker

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
  (Mv : FermionMove P f ε) {L : Type} {F : Alphabet L} (R : GeneratedReading d F) (Lf : LeftFermion Mv)
  {N : Word L} {m m' : ℕ} {U : Fin m → (𝟙_ Q ⟶ R.w N)} {V : Fin m' → (f ⟶ R.w N)}
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  (μ : F.homSpan (.tensor N N) N) {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}

/-- **Lemma 17.18 (the adjoint of `𝒜₀`)**, at every face label `b`, in the coordinates read through
orthonormal super points `U`, `V` of `𝒜₀` that resolve it, with structure constants `M` and unit
coordinates `e`, the coordinate superalgebra `A` of the points (`A.mul`, `A.u`, `A.γ` read `s M`,
`s⁻¹ e` and the parities of the points), the product `μ` and the unit `η` of `𝒜₀`. -/
theorem adjoint_of_zero_algebra
    (hu : ∀ i i', U i' ≫ d.adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hw : ∀ j j', V j' ≫ d.adjoint (V j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _)
    (hee : ∀ i j, (λ_ (𝟙_ Q)).inv ≫ (U i ⊗ₘ U j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
    (heo : ∀ i j, (λ_ f).inv ≫ (U i ⊗ₘ V j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inr j) (.inr k) • V k)
    (hoe : ∀ i j, (ρ_ f).inv ≫ (V i ⊗ₘ U j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inl j) (.inr k) • V k)
    (hoo : ∀ i j, ε.inv ≫ (V i ⊗ₘ V j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inr j) (.inl k) • U k)
    (hshape : ∀ a b k, M a b k ≠ 0 → ptPar a + ptPar b = ptPar k)
    (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))
    (htot : ∀ (b : J₀) (t : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, t)),
      h ≫ ((∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j) ▷ P.obj (b, t)) = h)
    (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (ptPar k) * x (eqv k))
    (hs : s ≠ 0) (η : F.homSpan .empty N) {e : Fin m ⊕ Fin m' → ℂ}
    (hη : R.e₀.inv ≫ R.G η = ∑ k, e (.inl k) • U k) (he : ∀ j, e (.inr j) = 0)
    (hue : ∀ k, A.u (eqv k) = s⁻¹ * e k)
    (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
    (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
    (hF : μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) *
      (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))))
    (b : J₀) :
    -- the coordinates of `𝒜₀` at `b` are the coordinate superalgebra: a linear bijection
    Function.Bijective (R.superCompLin Mv Lf U V eqv s b) ∧
    -- carrying the product, the unit and the parity
    (∀ x y, (R.fermionFibre Mv).pairFibre.leftMul μ (R.superComp Mv Lf U V eqv s x b) b
        (R.superComp Mv Lf U V eqv s y b) = R.superComp Mv Lf U V eqv s (A.mul x y) b) ∧
    R.superComp Mv Lf U V eqv s A.u b = (R.fermionFibre Mv).pairFibre.unitVec η b ∧
    (∀ x, gradingOp ((R.fermionFibre Mv).pairPar N b b) *ᵥ R.superComp Mv Lf U V eqv s x b =
      R.superComp Mv Lf U V eqv s (A.γ *ᵥ x) b) ∧
    -- and the inner product up to `|s|²`
    (∀ x y, star (R.superComp Mv Lf U V eqv s x b) ⬝ᵥ R.superComp Mv Lf U V eqv s y b =
      (star s * s) * FinSuperStarAlgebra.inner x y) ∧
    -- `x†` of the coordinates is the star of `A`
    (∀ x, (R.fermionFibre Mv).pairFibre.fibreStar μ η (R.superComp Mv Lf U V eqv s x b) =
      R.superComp Mv Lf U V eqv s (cupDagger A x) b) ∧
    -- (ii) the cup `∇^* u` is symmetric, and `⟨u, x y⟩ = ⟨u, y x⟩`
    (∀ i j, cupA A (i, j) = cupA A (j, i)) ∧
    (∀ x y, A.τ (A.mul x y) = A.τ (A.mul y x)) ∧
    -- (iii) the two factors give the same `x†`; adjoints of the multiplications
    (∀ x, cupDaggerR A x = cupDagger A x) ∧
    (∀ x, ((R.fermionFibre Mv).pairFibre.leftMulMat μ (R.superComp Mv Lf U V eqv s x b) b)ᴴ =
      (R.fermionFibre Mv).pairFibre.leftMulMat μ (R.superComp Mv Lf U V eqv s (cupDagger A x) b) b) ∧
    (∀ x y z, FinSuperStarAlgebra.inner (A.mul x y) z = FinSuperStarAlgebra.inner y (A.mul (cupDagger A x) z)) ∧
    (∀ x y z, FinSuperStarAlgebra.inner (A.mul y x) z = FinSuperStarAlgebra.inner y (A.mul z (cupDagger A x))) ∧
    -- (iv) an involution reversing products; the trace and its positivity
    (∀ x, cupDagger A (cupDagger A x) = x) ∧
    (∀ x y, cupDagger A (A.mul x y) = A.mul (cupDagger A y) (cupDagger A x)) ∧
    (∀ x y, FinSuperStarAlgebra.inner x y = A.τ (A.mul (cupDagger A x) y)) ∧
    (∀ x, x ≠ 0 → 0 < (A.τ (A.mul (cupDagger A x) x)).re) := by
  obtain ⟨hR, htr, hinv, hrev, hin, hl, hr, hpos⟩ := adjoint_of_A0 A
  refine ⟨⟨fun x y hxy => ?_, fun v => ?_⟩, fun x y => ?_, ?_, fun x => ?_, fun x y => ?_, fun x => ?_,
    cupA_symm A, htr, hR, fun x => ?_, hl, hr, hinv, hrev, hin, hpos⟩
  · have h0 : R.superComp Mv Lf U V eqv s (x - y) b = 0 := by
      show R.superCompLin Mv Lf U V eqv s b (x - y) = 0
      rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (R.superComp_eq_zero Mv Lf eqv s hu hw hs _ b h0)
  · obtain ⟨x, hx⟩ := R.exists_superComp Mv Lf U V eqv s hs htot b v
    exact ⟨x, hx.symm⟩
  · exact (R.leftMul_superComp Mv Lf μ U V hee heo hoe hoo hshape eqv s hmulA x y b)
  · exact R.superComp_unit Mv Lf U V eqv s hs η hη he hue b
  · exact R.superComp_gradingOp Mv Lf U V eqv s hγ x b
  · exact R.dot_superComp Mv Lf hu hw eqv s x y b
  · rw [cupDagger_eq_sstar]
    exact R.fibreStar_superComp Mv Lf hu hw eqv s μ hee heo hoe hoo hshape hmulA htot hs η hηL hηR hF x b
  · rw [cupDagger_eq_sstar]
    exact R.leftMulMat_superComp_conjTranspose Mv Lf hu hw eqv s μ hee heo hoe hoo hshape hmulA htot hs x b

end SymPlGH.Paper.Section17Steps
