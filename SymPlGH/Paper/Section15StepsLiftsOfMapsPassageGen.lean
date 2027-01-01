module

public import SymPlGH.Paper.Section15StepsLiftsOfMapsGen
public import SymPlGH.Paper.Section15StepsLiftsReadoutGen
public import SymPlGH.Paper.Section15StepsLiftsEncodingMoritaGen
public import SymPlGH.Paper.Section15StepsLiftsEncodingGen

/-!
# Section 15.11, Lemma 15.43: the lifts of maps commute with the passages, for charts with any leg

At a place `p_c` and charts `K` of the shore whose legs obey the laws at the place (`LegPlaceLaws`): the sandwich
of a passage through a string and the two encodings of a lift are natural in the object, and the lifts of maps
commute with the passages through every string (L2).

* `stringSandwich_natGen`, `liftEncoding_adj_naturalGen`, `liftEncodingR_naturalGen`.
* `isLiftOf_passageGen`.

Paper: Lemma 15.43.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

variable {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- The sandwich of a passage through a string is natural in the object when the passage is. -/
theorem stringSandwich_natGen (f : Matrix Xo' Xo ℂ) (T : List Bool)
    (Dm : Matrix ((((Gm × (G × strType q T)) × Gh)) × Xo) (Xo × ((Gm × (G × strType q T)) × Gh)) ℂ)
    (Dm' : Matrix ((((Gm × (G × strType q T)) × Gh)) × Xo') (Xo' × ((Gm × (G × strType q T)) × Gh)) ℂ)
    (hD : Dm' * (f ⊗ₖ (1 : Matrix ((Gm × (G × strType q T)) × Gh) ((Gm × (G × strType q T)) × Gh) ℂ)) =
      ((1 : Matrix ((Gm × (G × strType q T)) × Gh) ((Gm × (G × strType q T)) × Gh) ℂ) ⊗ₖ f) * Dm) :
    stringSandwichGen (K := K) (M := M) (pc := pc) Dm' *
        (((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ)))) *
        stringSandwichGen (K := K) (M := M) (pc := pc) Dm := by
  have hpt := nat_apply hD
  ext ⟨u', h₁, x', m₁⟩ ⟨⟨h, x, m⟩, u⟩
  simp only [stringSandwichGen, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_four_out (A := Xo') (B := G) (C := strType q [false]) (D := G) (E := strType q [true]),
    sum_four_out (A := Xo) (B := G) (C := strType q [false]) (D := G) (E := strType q [true])]
  refine Finset.sum_congr rfl fun (h' : G) _ => Finset.sum_congr rfl fun (t' : strType q [false]) _ =>
    Finset.sum_congr rfl fun (g'' : G) _ => Finset.sum_congr rfl fun (t'' : strType q [true]) _ => ?_
  have e := hpt ((((g'', t''), u'), h₁)) x' x ((m, u), (h', t'))
  calc ∑ ξ, star (capVecGen M K sort pc (h, g'', t'')) * capVecGen M K sort pc ((h', t'), m₁) *
          Dm' ((((g'', t''), u'), h₁), x') (ξ, (m, u), h', t') * f ξ x
      = star (capVecGen M K sort pc (h, g'', t'')) * capVecGen M K sort pc ((h', t'), m₁) *
          ∑ ξ, Dm' ((((g'', t''), u'), h₁), x') (ξ, (m, u), h', t') * f ξ x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = star (capVecGen M K sort pc (h, g'', t'')) * capVecGen M K sort pc ((h', t'), m₁) *
          ∑ y, f x' y * Dm ((((g'', t''), u'), h₁), y) (x, (m, u), h', t') := by rw [e]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- The encoding of the target lift against `1 ⊗ f ⊗ 1`: `A'^* (1 ⊗ f ⊗ 1) = f^♮ A^*`, from the `φ` clause. -/
theorem liftEncoding_adj_naturalGen {Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX}
    {Y' : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ} {fl : Matrix Y'.Λ.L Y.Λ.L ℂ}
    (h : Y'.Λ.φ * (f ⊗ₖ (1 : Matrix Gm Gm ℂ)) = (1 : Matrix Gm Gm ℂ) ⊗ₖ fl * Y.Λ.φ) :
    (liftEncodingGen (K := K) Y')ᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) = fl * (liftEncodingGen (K := K) Y)ᴴ := by
  have hpt := phi_clause_apply h
  ext x' ⟨⟨g, t⟩, ξ, a₀⟩
  simp only [liftEncodingGen, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, star_sum, star_mul', star_star, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_three_out (A := Xo') (B := G) (C := strType q [true]),
    sum_three_out (A := Y.Λ.L) (B := G) (C := strType q [true])]
  refine Finset.sum_congr rfl fun (x₁ : G) _ => Finset.sum_congr rfl fun (x₂ : strType q [true]) _ => ?_
  have e := hpt (x₁, x₂) x' ξ a₀
  calc _ = star (capVecGen M K sort pc ((g, t), x₁, x₂)) * ∑ x, Y'.Λ.φ ((x₁, x₂), x') (x, a₀) * f x ξ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = star (capVecGen M K sort pc ((g, t), x₁, x₂)) * ∑ l, fl x' l * Y.Λ.φ ((x₁, x₂), l) (ξ, a₀) := by rw [e]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- The second encoding against `1 ⊗ f ⊗ 1`: `(1 ⊗ f ⊗ 1) B = B' f^♮`, from the `ψ` clause. -/
theorem liftEncodingR_naturalGen {Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX}
    {Y' : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ} {fl : Matrix Y'.Λ.L Y.Λ.L ℂ}
    (h : Y'.Λ.ψ * (fl ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (1 : Matrix Gh Gh ℂ) ⊗ₖ f * Y.Λ.ψ) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) * liftEncodingRGen (K := K) Y = liftEncodingRGen (K := K) Y' * fl := by
  have hpt := psi_clause_apply h
  ext ⟨⟨g, t⟩, x', a₀⟩ l
  simp only [liftEncodingRGen, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_three_out (A := Xo) (B := G) (C := strType q [false]),
    sum_three_out (A := Y'.Λ.L) (B := G) (C := strType q [false])]
  refine Finset.sum_congr rfl fun (x₁ : G) _ => Finset.sum_congr rfl fun (x₂ : strType q [false]) _ => ?_
  have e := hpt (g, t) x' l (x₁, x₂)
  calc _ = capVecGen M K sort pc ((x₁, x₂), a₀) * ∑ x, f x' x * Y.Λ.ψ ((g, t), x) (l, x₁, x₂) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = capVecGen M K sort pc ((x₁, x₂), a₀) * ∑ x, Y'.Λ.ψ ((g, t), x') (x, x₁, x₂) * fl x l := by rw [e]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The lifts of maps commute with the passages through every string** (L2):
`R_{X', T} (f^♮ ⊗ 1) = (1 ⊗ f^♮) R_{X, T}`, when `f` commutes with the passages through `T⁺`. -/
theorem isLiftOf_passageGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) {Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX}
    {Y' : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ} {fl : Matrix Y'.Λ.L Y.Λ.L ℂ}
    (h : IsLiftOfGen Y Y' f fl) (T : List Bool)
    (hT : cX' T * (f ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) =
      ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ f) * cX T) :
    Y'.R T * (fl ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ fl) * Y.R T := by
  obtain ⟨hP, hQ, -, -, hgram⟩ := isPlace_legsGen hpc L
  have hS := stringSandwich_natGen (K := K) (pc := pc) f T _ _ (liftStringPass_natGen (K := K) f T hT)
  rw [stringSandwich_liftStringPassGen (K := K) Y' hP T, stringSandwich_liftStringPassGen (K := K) Y hP T] at hS
  have hA := liftEncoding_adj_naturalGen h.2.1
  have hB := liftEncodingR_naturalGen h.2.2
  have k1 : (liftEncodingGen (K := K) Y')ᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ) *
      (((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      fl ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ) *
        ((liftEncodingGen (K := K) Y)ᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, hA, Matrix.mul_kronecker_mul]
  have k2 : (1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) *
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ liftEncodingRGen (K := K) Y) =
      (1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ liftEncodingRGen (K := K) Y' *
        ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ fl) := by
    rw [← Matrix.mul_kronecker_mul, hB, Matrix.mul_kronecker_mul]
  refine cancel_encodings (liftEncodingGen (K := K) Y) (liftEncodingRGen (K := K) Y') (legSize M) (shore_size_ne_zero M)
    (liftEncoding_gramGen (K := K) L Y _ hgram hP) (liftEncodingR_gramGen (K := K) Y' _ hgram hQ) ?_
  simp only [Matrix.mul_assoc] at hS ⊢
  rw [k1, ← Matrix.mul_assoc ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Gm Gm ℂ)))), k2] at hS
  simp only [Matrix.mul_assoc] at hS
  exact hS

end Shores

end SymPlGH.Paper.Section15Steps
