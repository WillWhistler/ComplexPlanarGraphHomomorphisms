module

public import SymPlGH.Paper.PrintedFirstA2S13a
public import SymPlGH.Evaluation.Symmetric.FrobeniusClosureTrace

/-!
# Theorem 13.32 with clause (a)(iii)

* `UnitarySuperFibre.even_of_cups_exchanged`: in signed coordinates of a scalar calculus, a wire
  whose cups are exchanged by its passage is even (Theorem 13.32(a)(iii)).
* `theorem_13_32_printed_full`: Theorem 13.32, clauses (a)(i)–(iv), (b) and (c).
-/

@[expose] public section

noncomputable section

universe u v w

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory Limits MonoidalCategory Matrix OrderedCoordinateMatrix
open SymPlGH.CompactOpening
open scoped Kronecker

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

theorem ofEquiv_mul_ofEquiv_symm {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : ofEquiv e * ofEquiv e.symm = (1 : Matrix β β ℂ) := by
  ext y y'
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm y')]
  · simp [ofEquiv, Matrix.one_apply]
  · intro x _ hx
    simp only [ofEquiv, Matrix.of_apply, hx, ite_false, mul_zero]
  · simp

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **A wire whose cups are exchanged by its passage is even** (Theorem 13.32(a)(iii)): in signed
coordinates, if cups `R : 𝟙 → Xb ⊗ X` and `Rb : 𝟙 → X ⊗ Xb` satisfy the two snake equations and the
passage of `Xb` through `X` carries `R` to `Rb`, then the parity of `X` is trivial. -/
theorem UnitarySuperFibre.even_of_cups_exchanged {d : MonoidalDagger C}
    (unitaryBraiding : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (Fib : UnitarySuperFibre C d) (X Xb : C) (R : 𝟙_ C ⟶ Xb ⊗ X) (Rb : 𝟙_ C ⟶ X ⊗ Xb)
    (snake : (λ_ X).inv ≫ (Rb ▷ X) ≫ (α_ X Xb X).hom ≫ (X ◁ d.adjoint R) ≫ (ρ_ X).hom = 𝟙 X)
    (snake' : (λ_ Xb).inv ≫ (R ▷ Xb) ≫ (α_ Xb X Xb).hom ≫ (Xb ◁ d.adjoint Rb) ≫ (ρ_ Xb).hom = 𝟙 Xb)
    (exchanged : R ≫ (β_ Xb X).hom = Rb) : Fib.γ X = 1 := by
  have ex : Rb ≫ (β_ X Xb).hom = R := by
    rw [← exchanged, Category.assoc, SymmetricCategory.symmetry, Category.comp_id]
  have closure : ∀ f : X ⟶ X, R ≫ (Xb ◁ f) ≫ d.adjoint R = Rb ≫ (f ▷ Xb) ≫ d.adjoint Rb := by
    intro f
    rw [← ex, d.adjoint_comp, unitaryBraiding]
    simp only [Category.assoc]
    rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id_assoc]
  obtain ⟨w, hw1, -, hRb, hR⟩ := Fib.positiveBends X Xb R Rb snake snake' closure
  set e := ofEquiv (finCongr Fib.unit_dim)
  have E : e * ofEquiv (finCongr Fib.unit_dim).symm = 1 := ofEquiv_mul_ofEquiv_symm _
  set g := Fib.γ X
  set h := Fib.γ Xb
  set c := ordinaryCup w
  -- the passage of the cups
  have mR : Fib.map R = Fib.map (β_ X Xb).hom * Fib.map Rb := by rw [← ex, Fib.map_comp]
  rw [hR, hRb, ← Matrix.mul_assoc, ← Matrix.mul_assoc (Fib.map (β_ X Xb).hom), Fib.braiding] at mR
  have c1 : Fib.J Xb X * ordinaryCup' w = Fib.J Xb X * superFlipFin g h * c := by
    have := congrArg (· * ofEquiv (finCongr Fib.unit_dim).symm) mR
    simp only [Matrix.mul_assoc, E, Matrix.mul_one] at this
    simpa only [Matrix.mul_assoc] using this
  have c2 : ordinaryCup' w = superFlipFin g h * c := by
    have := congrArg ((Fib.J Xb X)ᴴ * ·) c1
    simp only [← Matrix.mul_assoc, (Fib.j_unitary Xb X).1, Matrix.one_mul] at this
    exact this
  -- the cup is even
  have ev := Fib.even Rb
  rw [Fib.unit_even, Matrix.mul_one, hRb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Fib.J_even] at ev
  have c3 : c = (g ⊗ₖ h) * c := by
    have := congrArg (fun M => (Fib.J X Xb)ᴴ * (M * ofEquiv (finCongr Fib.unit_dim).symm)) ev
    simp only [Matrix.mul_assoc, E, Matrix.mul_one] at this
    simp only [← Matrix.mul_assoc, (Fib.j_unitary X Xb).1, Matrix.one_mul] at this
    exact this
  -- the flip of the cup
  have swap : ordinaryCup' w = ofEquiv (Equiv.prodComm (Fin (Fib.n X)) (Fin (Fib.n Xb))) * c := by
    ext ⟨j, i⟩ k
    rw [Matrix.mul_apply, Finset.sum_eq_single (i, j)]
    · simp [ofEquiv, ordinaryCup, ordinaryCup', c]
    · intro x _ hx
      have hne : (j, i) ≠ x.swap := by
        intro hh; apply hx; obtain ⟨x1, x2⟩ := x; simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hh
        rw [hh.1, hh.2]
      simp only [ofEquiv, Matrix.of_apply, Equiv.prodComm_apply, hne, ite_false, zero_mul]
    · simp
  set A : Matrix (Fin (Fib.n X) × Fin (Fib.n Xb)) (Fin (Fib.n X) × Fin (Fib.n Xb)) ℂ :=
    g ⊗ₖ (1 : Matrix (Fin (Fib.n Xb)) (Fin (Fib.n Xb)) ℂ)
  set B : Matrix (Fin (Fib.n X) × Fin (Fib.n Xb)) (Fin (Fib.n X) × Fin (Fib.n Xb)) ℂ :=
    (1 : Matrix (Fin (Fib.n X)) (Fin (Fib.n X)) ℂ) ⊗ₖ h
  have AB : A * B = g ⊗ₖ h := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have AA : A * A = 1 := by
    rw [← Matrix.mul_kronecker_mul, Fib.involution, Matrix.mul_one, Matrix.one_kronecker_one]
  have hB : B * c = A * c := by
    calc B * c = (A * A) * B * c := by rw [AA, Matrix.one_mul]
      _ = A * ((A * B) * c) := by simp only [Matrix.mul_assoc]
      _ = A * c := by rw [AB, ← c3]
  have flip : c = (1 / 2 : ℂ) • (1 + A + B - g ⊗ₖ h) * c := by
    have := c2
    rw [swap, superFlipFin, Matrix.mul_assoc] at this
    have := congrArg (ofEquiv (Equiv.prodComm (Fin (Fib.n X)) (Fin (Fib.n Xb))).symm * ·) this
    have hP := ofEquiv_mul_ofEquiv_symm (Equiv.prodComm (Fin (Fib.n X)) (Fin (Fib.n Xb))).symm
    rw [Equiv.symm_symm] at hP
    simp only [← Matrix.mul_assoc, hP, Matrix.one_mul] at this
    exact this
  have hA : A * c = c := by
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, hB, ← c3]
      at flip
    have h2 : (2 : ℂ) • c = (2 : ℂ) • (A * c) := by
      conv_lhs => rw [flip]
      rw [smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul, two_smul]
      abel
    exact (smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h2).symm
  -- read in the entries: `w gᵀ = w`
  have wg : w * gᵀ = w := by
    ext j i
    have := congrFun (congrFun hA (i, j)) 0
    simp only [A, c, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, ordinaryCup, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have : gᵀ = 1 := by
    calc gᵀ = wᴴ * w * gᵀ := by rw [hw1, Matrix.one_mul]
      _ = 1 := by rw [Matrix.mul_assoc, wg, hw1]
  rw [← Matrix.transpose_transpose g, this, Matrix.transpose_one]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem UnitarySuperFibre.map_whiskerRight_general {d : MonoidalDagger C} (Fib : UnitarySuperFibre C d)
    {X : C} (Xb : C) (f : X ⟶ X) :
    Fib.map (f ▷ Xb) = Fib.J X Xb * (Fib.map f ⊗ₖ (1 : Matrix (Fin (Fib.n Xb)) (Fin (Fib.n Xb)) ℂ)) *
      (Fib.J X Xb)ᴴ := by
  have h := Fib.j_natural f (𝟙 Xb)
  rw [tensorHom_id, Fib.map_id] at h
  rw [← h, Matrix.mul_assoc, (Fib.j_unitary X Xb).2, Matrix.mul_one]

/-- **Closed values by positive cups are traces** (Theorem 13.32(a)(ii)): in signed coordinates, for
cups `R`, `Rb` satisfying the two snake equations and giving every map of `X` to itself the same closed
value on the left and on the right, the closed value of a map `f` is the trace of its matrix. -/
theorem UnitarySuperFibre.closure_eq_trace_of_cups {d : MonoidalDagger C}
    (Fib : UnitarySuperFibre C d) (X Xb : C) (R : 𝟙_ C ⟶ Xb ⊗ X) (Rb : 𝟙_ C ⟶ X ⊗ Xb)
    (snake : (λ_ X).inv ≫ (Rb ▷ X) ≫ (α_ X Xb X).hom ≫ (X ◁ d.adjoint R) ≫ (ρ_ X).hom = 𝟙 X)
    (snake' : (λ_ Xb).inv ≫ (R ▷ Xb) ≫ (α_ Xb X Xb).hom ≫ (Xb ◁ d.adjoint Rb) ≫ (ρ_ Xb).hom = 𝟙 Xb)
    (closure : ∀ f : X ⟶ X, R ≫ (Xb ◁ f) ≫ d.adjoint R = Rb ≫ (f ▷ Xb) ≫ d.adjoint Rb)
    (f : X ⟶ X) :
    Rb ≫ (f ▷ Xb) ≫ d.adjoint Rb = (Fib.map f).trace • 𝟙 (𝟙_ C) ∧
      R ≫ (Xb ◁ f) ≫ d.adjoint R = (Fib.map f).trace • 𝟙 (𝟙_ C) := by
  suffices key : Rb ≫ (f ▷ Xb) ≫ d.adjoint Rb = (Fib.map f).trace • 𝟙 (𝟙_ C) from
    ⟨key, (closure f).trans key⟩
  obtain ⟨w, wiso, -, h1, -⟩ := Fib.positiveBends X Xb R Rb snake snake' closure
  have hJ := (Fib.j_unitary X Xb).1
  let y : Fin (Fib.n (X ⊗ Xb)) → ℂ := fun r => Fib.map Rb r Fib.unitIdx
  let v0 : Fin (Fib.n X) × Fin (Fib.n Xb) → ℂ := fun ij => w ij.2 ij.1
  have hy0 : y = Fib.J X Xb *ᵥ v0 := funext fun r => by
    change Fib.map Rb r Fib.unitIdx = _
    rw [h1]
    have h0 : (0 : Fin 1) = (finCongr Fib.unit_dim) Fib.unitIdx := Subsingleton.elim _ _
    rw [Matrix.mul_apply, Fin.sum_univ_one, ofEquiv_apply]
    simp only [h0, ↓reduceIte, mul_one]
    rfl
  have hentry : ∀ M : Matrix (Fin (Fib.n (X ⊗ Xb))) (Fin (Fib.n (X ⊗ Xb))) ℂ,
      ((Fib.map Rb)ᴴ * M * Fib.map Rb) Fib.unitIdx Fib.unitIdx = star y ⬝ᵥ (M *ᵥ y) := by
    intro M
    simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, y, Pi.star_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have hv : (Fib.map f ⊗ₖ (1 : Matrix (Fin (Fib.n Xb)) (Fin (Fib.n Xb)) ℂ)) *ᵥ v0 =
      fun ab => ∑ c, Fib.map f ab.1 c * w ab.2 c := by
    funext ab
    obtain ⟨a, b⟩ := ab
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, v0,
      mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h3 : ∀ j k, ∑ i, star (w i j) * w i k = if j = k then 1 else 0 := fun j k => by
    have := congrFun (congrFun wiso j) k
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this
  apply Fib.injective
  ext i j
  have hi := Fib.eq_unitIdx i
  have hj := Fib.eq_unitIdx j
  subst hi hj
  rw [Fib.map_comp, Fib.map_comp, Fib.map_adjoint, map_smul, Fib.map_id,
    Fib.map_whiskerRight_general Xb f, hentry]
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
  have hMy : (Fib.J X Xb * (Fib.map f ⊗ₖ (1 : Matrix (Fin (Fib.n Xb)) (Fin (Fib.n Xb)) ℂ)) *
      (Fib.J X Xb)ᴴ) *ᵥ y =
      Fib.J X Xb *ᵥ ((Fib.map f ⊗ₖ (1 : Matrix (Fin (Fib.n Xb)) (Fin (Fib.n Xb)) ℂ)) *ᵥ v0) := by
    rw [hy0, mulVec_mulVec, Matrix.mul_assoc (Fib.J X Xb * _) (Fib.J X Xb)ᴴ (Fib.J X Xb), hJ,
      Matrix.mul_one, ← mulVec_mulVec]
  rw [hMy, hy0]
  change SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra.inner (Fib.J X Xb *ᵥ v0)
    (Fib.J X Xb *ᵥ ((Fib.map f ⊗ₖ (1 : Matrix (Fin (Fib.n Xb)) (Fin (Fib.n Xb)) ℂ)) *ᵥ v0)) = _
  rw [SymPlGH.Algebra.SuperStar.inner_unitary _ hJ, hv]
  simp only [SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra.inner, dotProduct, Fintype.sum_prod_type,
    Pi.star_apply, v0]
  calc ∑ a, ∑ b, star (w b a) * ∑ c, Fib.map f a c * w b c
      = ∑ a, ∑ c, Fib.map f a c * ∑ b, star (w b a) * w b c := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = (Fib.map f).trace := by
        simp only [h3, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rfl

end SymPlGH.Evaluation.Symmetric

namespace SymPlGH.Paper

open CategoryTheory Limits MonoidalCategory Matrix
open SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix

/-- **Theorem 13.32** (signed coordinates). (a) A scalar calculus has signed coordinates: a
faithful unitary symmetric functor into super Hilbert spaces whose positive bends are the ordinary
cups (`UnitarySuperFibreStatement`: (i) relations are verified on matrices, (ii) cups with equal
closed values on both sides are carried to standard cups up to a unitary: there is a unitary `w` from
the conjugate of the space of `X` to the space of its dual with `s ↦ ∑_i e_i ⊗ w ē_i` and
`r ↦ ∑_i w ē_i ⊗ e_i` (through the identification `J` of the space of a juxtaposition with the tensor
product), so that the closed value of a map by them is the trace of its matrix); (iii) in signed coordinates a wire
whose cups are exchanged by its passage is even; (iv) algebraic coordinates for finitely many
generators whose Gram traces are algebraic; (b) two systems of ordinary coordinates with the same
closed values are carried to each other by a unitary; (c) a vector fixed by every unitary carrying
the coordinates to themselves is a linear combination of tensors of the calculus. -/
theorem theorem_13_32_printed_full :
    (∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
      [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
      (d : MonoidalDagger C) (Fib : UnitarySuperFibre C d) (X Xb : C) (R : 𝟙_ C ⟶ Xb ⊗ X)
      (Rb : 𝟙_ C ⟶ X ⊗ Xb),
        (λ_ X).inv ≫ (Rb ▷ X) ≫ (α_ X Xb X).hom ≫ (X ◁ d.adjoint R) ≫ (ρ_ X).hom = 𝟙 X →
        (λ_ Xb).inv ≫ (R ▷ Xb) ≫ (α_ Xb X Xb).hom ≫ (Xb ◁ d.adjoint Rb) ≫ (ρ_ Xb).hom = 𝟙 Xb →
        (∀ f : X ⟶ X, R ≫ (Xb ◁ f) ≫ d.adjoint R = Rb ≫ (f ▷ Xb) ≫ d.adjoint Rb) →
        (∃ w : Matrix (Fin (Fib.n Xb)) (Fin (Fib.n X)) ℂ, wᴴ * w = 1 ∧ w * wᴴ = 1 ∧
          Fib.map Rb = Fib.J X Xb * ordinaryCup w * ofEquiv (finCongr Fib.unit_dim) ∧
          Fib.map R = Fib.J Xb X * ordinaryCup' w * ofEquiv (finCongr Fib.unit_dim)) ∧
        ∀ f : X ⟶ X, Rb ≫ (f ▷ Xb) ≫ d.adjoint Rb = (Fib.map f).trace • 𝟙 (𝟙_ C) ∧
          R ≫ (Xb ◁ f) ≫ d.adjoint R = (Fib.map f).trace • 𝟙 (𝟙_ C)) ∧
    (∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
      [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
      (d : MonoidalDagger C), (∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv) →
      ∀ (Fib : UnitarySuperFibre C d) (X Xb : C) (R : 𝟙_ C ⟶ Xb ⊗ X) (Rb : 𝟙_ C ⟶ X ⊗ Xb),
        (λ_ X).inv ≫ (Rb ▷ X) ≫ (α_ X Xb X).hom ≫ (X ◁ d.adjoint R) ≫ (ρ_ X).hom = 𝟙 X →
        (λ_ Xb).inv ≫ (R ▷ Xb) ≫ (α_ Xb X Xb).hom ≫ (Xb ◁ d.adjoint Rb) ≫ (ρ_ Xb).hom = 𝟙 Xb →
        R ≫ (β_ Xb X).hom = Rb → Fib.γ X = 1) ∧
    Evaluation.Symmetric.UnitarySuperFibreStatement.{u, v} ∧
    (∀ {S : Evaluation.Odd.Overlap.SiteAlphabet} {G : AlgebraicCoordinates.GradedGenerators S}
      (L : PlanarCounting.Statement.ExactFieldPresentation),
      (∀ (U V : List (Fin S.types)) (d d' : AlgebraicCoordinates.Diagram G U V),
        IsAlgebraic ℚ (((d.omega)ᴴ * d'.omega).trace)) →
      ∃ (L' : PlanarCounting.Statement.ExactFieldPresentation) (ι : L.K →+* L'.K)
        (conj' : L'.K →+* L'.K)
        (wv : ∀ k, Evaluation.Odd.Overlap.SiteMatrix L'.K S (G.src k) (G.tgt k)),
        (∀ c, L'.complexEmbedding (ι c) = L.complexEmbedding c) ∧
        (∀ c, L'.complexEmbedding (conj' c) = starRingEnd ℂ (L'.complexEmbedding c)) ∧
        (∀ (U V : List (Fin S.types)) (d d' : AlgebraicCoordinates.Diagram G U V),
          (((d.read conj' wv).map L'.complexEmbedding)ᴴ * (d'.read conj' wv).map
            L'.complexEmbedding).trace =
            ((d.omega)ᴴ * d'.omega).trace) ∧
        ∀ (U V : List (Fin S.types)) (s : Finset (AlgebraicCoordinates.Diagram G U V))
          (c : AlgebraicCoordinates.Diagram G U V → ℂ),
          ∑ d ∈ s, c d • d.omega = 0 ↔ ∑ d ∈ s,
            c d • (d.read conj' wv).map L'.complexEmbedding = 0) ∧
    Decision.Spaces.UnitaryComparisonStatement ∧ Decision.Spaces.FixedTensorsStatement :=
  ⟨fun _ _ _ _ _ _ _ _ _ Fib X Xb R Rb s s' cl => ⟨Fib.positiveBends X Xb R Rb s s' cl,
      fun f => Fib.closure_eq_trace_of_cups X Xb R Rb s s' cl f⟩,
    fun _ _ _ _ _ _ _ _ _ hβ Fib X Xb R Rb s s' ex =>
      Fib.even_of_cups_exchanged hβ X Xb R Rb s s' ex, theorem_13_32_printed_core⟩

/-- **Theorem 13.32 (signed coordinates).** The printed statement: `theorem_13_32_printed_full`. -/
alias theorem_13_32_printed := theorem_13_32_printed_full

end SymPlGH.Paper
