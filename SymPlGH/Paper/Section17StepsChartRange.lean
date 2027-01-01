module

public import SymPlGH.Evaluation.Symmetric.FermionSuperVecUnits

/-!
# The chart of matrix-unit vectors from super points, for summands of any number

On the range of a projection resolved by the points, the components of matrix units `c_{ipq}` of `r'` summands of size
`B` of the coordinate algebra, none with zero diagonal and of total dimension the dimension of the algebra, are
matrix-unit vectors whose chart is injective with image the range (`unitChart_superComp_range_units`): the form of
`unitChart_superComp_range` for the two halves of the Clifford summands kept apart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open scoped Kronecker ComplexOrder
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre RegularFibre)
open SymPlGH.Evaluation.Ordinary.TypedRecord (BlockAlg)
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn gradingOp)

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}

namespace GeneratedReading

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
  (Mv : FermionMove P f ε) {L : Type} {F : Alphabet L} (R : GeneratedReading d F) (Lf : LeftFermion Mv)
  {N : Word L} {m m' : ℕ} {U : Fin m → (𝟙_ Q ⟶ R.w N)} {V : Fin m' → (f ⟶ R.w N)}
  (hu : ∀ i i', U i' ≫ d.adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
  (hw : ∀ j j', V j' ≫ d.adjoint (V j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _)
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  (μ : F.homSpan (.tensor N N) N) {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
  (hee : ∀ i j, (λ_ (𝟙_ Q)).inv ≫ (U i ⊗ₘ U j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
  (heo : ∀ i j, (λ_ f).inv ≫ (U i ⊗ₘ V j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inr j) (.inr k) • V k)
  (hoe : ∀ i j, (ρ_ f).inv ≫ (V i ⊗ₘ U j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inl j) (.inr k) • V k)
  (hoo : ∀ i j, ε.inv ≫ (V i ⊗ₘ V j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inr j) (.inl k) • U k)
  (hshape : ∀ a b k, M a b k ≠ 0 → ptPar a + ptPar b = ptPar k)
  (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))
  (htot : ∀ (b : J₀) (t : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, t)),
    h ≫ ((∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j) ▷ P.obj (b, t)) = h)

set_option hygiene false in
set_option hygiene false in
local notation "Rp" => (R.fermionFibre Mv).pairFibre

include hu hw in
/-- **The chart of matrix-unit vectors of `r'` summands is injective with image the range**, for matrix units `c` of
the coordinate algebra with no zero diagonal and `A.N = r' B²`. -/
theorem unitChart_superComp_range_units (hs : s ≠ 0) (pr : R.w N ⟶ R.w N)
    (hres : ∀ (b : J₀) (t : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, t)), h ≫ (pr ▷ P.obj (b, t)) = h →
      h ≫ ((∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j) ▷ P.obj (b, t)) = h)
    (hU : ∀ i, U i ≫ pr = U i) (hV : ∀ j, V j ≫ pr = V j) {η : F.homSpan .empty N} {r' B : ℕ}
    {c : Fin r' → Fin B → Fin B → Fin A.N → ℂ}
    (hx : RegularFibre.VecUnits ((Rp).mulFam μ) ((Rp).cupVec μ η) ((Rp).unitVec η)
      (fun l p q b => R.superComp Mv Lf U V eqv s (c l p q) b))
    (hne : ∀ i, ∑ p, c i p p ≠ 0) (hN : A.N = r' * B ^ 2) (b : J₀) :
    Function.Injective ((Rp).unitChart (fun l p q b => R.superComp Mv Lf U V eqv s (c l p q) b) b) ∧
      ∀ v : (Rp).Idx N b b → ℂ, (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P pr a c) b b *ᵥ v = v ↔
        ∃ X, (Rp).unitChart (fun l p q b => R.superComp Mv Lf U V eqv s (c l p q) b) b X = v := by
  let φ : BlockAlg (Fin r') B →ₗ[ℂ] (Fin A.N → ℂ) :=
    { toFun := fun X => ∑ i, ∑ p, ∑ q, X i p q • c i p q
      map_add' := fun X Y => by
        simp only [Pi.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a X => by
        simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hφ : ∀ X, (Rp).unitChart (fun l p q b => R.superComp Mv Lf U V eqv s (c l p q) b) b X =
      R.superCompLin Mv Lf U V eqv s b (φ X) := fun X => by
    rw [RegularFibre.unitChart_apply]
    show _ = R.superCompLin Mv Lf U V eqv s b (∑ i, ∑ p, ∑ q, X i p q • c i p q)
    simp only [map_sum, map_smul]
    rfl
  have hinjC : Function.Injective (R.superCompLin Mv Lf U V eqv s b) := fun x y hxy => by
    have h0 : R.superComp Mv Lf U V eqv s (x - y) b = 0 := by
      rw [← R.superCompLin_apply Mv Lf U V eqv s, map_sub, sub_eq_zero]
      exact hxy
    exact sub_eq_zero.mp (R.superComp_eq_zero Mv Lf eqv s hu hw hs (x - y) b h0)
  have hz : ∀ i, ∑ p, R.superComp Mv Lf U V eqv s (c i p p) b ≠ 0 := fun i h0 => by
    have h1 : R.superCompLin Mv Lf U V eqv s b (∑ p, c i p p) = 0 := by
      rw [map_sum]
      exact h0
    exact hne i (hinjC (h1.trans (map_zero _).symm))
  have hinj := (Rp).unitChart_injective hx b ((Rp).vecUnits_ne_zero hx b hz)
  have hinjφ : Function.Injective φ := fun X Y h => hinj (by rw [hφ, hφ, h])
  have hdim : Module.finrank ℂ (BlockAlg (Fin r') B) = Module.finrank ℂ (Fin A.N → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hN, Module.finrank_pi_fintype]
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
    ring
  have hsurjφ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinjφ
  refine ⟨hinj, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · obtain ⟨y, rfl⟩ := R.exists_superComp_range Mv Lf U V eqv s hs pr hres b v hv
    obtain ⟨X, hX⟩ := hsurjφ y
    exact ⟨X, by rw [hφ, hX, R.superCompLin_apply Mv Lf U V eqv s]⟩
  · rintro ⟨X, rfl⟩
    rw [hφ, R.superCompLin_apply Mv Lf U V eqv s]
    exact R.superComp_fix Mv Lf U V eqv s pr hU hV _ b


end GeneratedReading

end SymPlGH.Evaluation.Symmetric
