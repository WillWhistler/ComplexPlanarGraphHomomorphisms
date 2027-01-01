module

public import SymPlGH.Paper.Section15StepsLiftsLiftedUnitProduct

/-!
# Section 15.11, Lemma 15.58: a lifted product carries the lifted unit vector to itself

The statement of `liftedProduct_unit` (Lemma 15.50) for an arbitrary vector `v` of the object in place of the vector of
ones: if a map `f : X ⊗ X → X` (read through a juxtaposition `j`) carries `v ⊗ v` to `v`, its lift `μ^♮ = μl U^*`
carries the product `u ⊗_𝒩 u` of the lifts of `v` to the lift of `v` (`liftedProduct_unit_vec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

section Product

variable {Xo Xo2 : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo2] [DecidableEq Xo2]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX2 : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo2)
    (Xo2 × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

theorem liftedProduct_phi_vec (Pw : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (P2 : PlaceLift (M := M) (sort := sort) (pc := pc) Xo2 cX2) (j : Matrix (Xo × Xo) Xo2 ℂ)
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (f : Matrix Xo Xo2 ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
    (hprod : IsProductLift Pw Pw P2 j U) (hμ : IsLiftOf P2 Pw f μl)
    (v : Xo → ℂ) (w2 : Xo2 → ℂ) (hf1 : f *ᵥ w2 = v) (hj1 : jᴴ *ᵥ (fun p : Xo × Xo => v p.1 * v p.2) = w2)
    (ul : Matrix Pw.Λ.L G ℂ) (hul : IsLiftedVector Pw v ul) (y : G × strType q [true] → ℂ)
    (hy : legMs (q := q) sort pc *ᵥ y = y) :
    Pw.Λ.φ *ᵥ (fun p : Xo × (G × strType q [true]) => v p.1 * y p.2) =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Pw.Λ.bim.l *ᵥ
        (fun p => y p.1 * ((μl * Uᴴ) *ᵥ (fun q : Pw.Λ.L × Pw.Λ.L =>
          (ul *ᵥ (shoreFamily M).frameUnit sort) q.1 * (ul *ᵥ (shoreFamily M).frameUnit sort) q.2)) p.2) := by
  set w := ul *ᵥ (shoreFamily M).frameUnit sort with hw
  set Bml := balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Pw.Λ.bim.l
    with hBml
  set z := Bml *ᵥ (fun p : (G × strType q [true]) × Pw.Λ.L => y p.1 * w p.2) with hz
  have hV2 : ∀ y' : G × strType q [true] → ℂ, legMs (q := q) sort pc *ᵥ y' = y' →
      Pw.Λ.φ *ᵥ (fun p : Xo × (G × strType q [true]) => v p.1 * y' p.2) =
      Bml *ᵥ (fun p => y' p.1 * w p.2) := fun y' hy' => phi_lifted_mulVec Pw v ul hul y' hy'
  -- (a)–(d): through the lifted product and the juxtaposition
  have ha : (fun p : Xo × (G × strType q [true]) => v p.1 * y p.2) =
      (f ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *ᵥ
        (fun p : Xo2 × (G × strType q [true]) => w2 p.1 * y p.2) := by
    rw [kron_mulVec_prodVec f _ w2 y, hf1, Matrix.one_mulVec]
  have hc : (fun p : Xo2 × (G × strType q [true]) => w2 p.1 * y p.2) =
      (jᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *ᵥ
        (fun p : (Xo × Xo) × (G × strType q [true]) => (fun r : Xo × Xo => v r.1 * v r.2) p.1 * y p.2) := by
    rw [kron_mulVec_prodVec jᴴ _ (fun r : Xo × Xo => v r.1 * v r.2) y, hj1, Matrix.one_mulVec]
  have hd : P2.Λ.φ * (jᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Uᴴ) *
        ((Pw.Λ.φ ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pw.Λ.φ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) := by
    rw [← hprod.2.2.2.2.2.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      hprod.1, Matrix.one_kronecker_one, Matrix.one_mul]
  have hzexp : z = ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
      fun q : (G × strType q [true]) × Pw.Λ.L =>
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *ᵥ y) q.1 *
          (Pw.Λ.bim.l (Pi.single p.2 1) *ᵥ w) q.2 := by
    rw [hz, hBml, balanceWith_mulVec_prod]
  -- the second padding
  have hA2 : ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pw.Λ.φ).submatrix (Equiv.prodAssoc Xo (G × strType q [true]) Pw.Λ.L)
      (Equiv.prodAssoc Xo Xo (G × strType q [true])) *ᵥ
      (fun p : (Xo × Xo) × (G × strType q [true]) => (fun r : Xo × Xo => v r.1 * v r.2) p.1 * y p.2) =
      fun p : (Xo × (G × strType q [true])) × Pw.Λ.L => v p.1.1 * z (p.1.2, p.2) := by
    rw [Matrix.submatrix_mulVec_equiv]
    have e : (fun p : (Xo × Xo) × (G × strType q [true]) => (fun r : Xo × Xo => v r.1 * v r.2) p.1 * y p.2) ∘
        (Equiv.prodAssoc Xo Xo (G × strType q [true])).symm =
        fun r : Xo × (Xo × (G × strType q [true])) =>
          v r.1 * (fun t : Xo × (G × strType q [true]) => v t.1 * y t.2) r.2 := by
      funext ⟨x, x', m⟩; simp [mul_assoc]
    rw [e, kron_mulVec_prodVec (1 : Matrix Xo Xo ℂ) Pw.Λ.φ v
      (fun t : Xo × (G × strType q [true]) => v t.1 * y t.2), Matrix.one_mulVec, hV2 y hy]
    funext ⟨⟨x, m⟩, l⟩
    rfl
  -- the first padding, through the right action
  have hφr : ∀ η, Pw.Λ.φ *ᵥ (fun t : Xo × (G × strType q [true]) =>
      v t.1 * (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η *ᵥ y) t.2) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Pw.Λ.bim.r η) *ᵥ z := by
    intro η
    have e : (fun t : Xo × (G × strType q [true]) =>
        v t.1 * (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η *ᵥ y) t.2) =
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) *ᵥ
          (fun t : Xo × (G × strType q [true]) => v t.1 * y t.2) := by
      rw [kron_mulVec_prodVec (1 : Matrix Xo Xo ℂ)
        (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) v y,
        Matrix.one_mulVec]
    have hφr0 : Pw.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) η) =
        ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Pw.Λ.bim.r η) * Pw.Λ.φ := Pw.Λ.φ_right η
    rw [e, Matrix.mulVec_mulVec, hφr0, ← Matrix.mulVec_mulVec, hz, ← hV2 y hy]
  have hA1 : (Pw.Λ.φ ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)).submatrix
      (Equiv.prodAssoc (G × strType q [true]) Pw.Λ.L Pw.Λ.L).symm id *ᵥ
      (fun p : (Xo × (G × strType q [true])) × Pw.Λ.L => v p.1.1 * z (p.1.2, p.2)) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
        balanceWith sort Pw.Λ.bim.r Pw.Λ.bim.l) *ᵥ
        (fun r : (G × strType q [true]) × (Pw.Λ.L × Pw.Λ.L) => z (r.1, r.2.1) * w r.2.2) := by
    rw [submatrix_id_mulVec']
    have e : (fun p : (Xo × (G × strType q [true])) × Pw.Λ.L => v p.1.1 * z (p.1.2, p.2)) =
        ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
          fun r : (Xo × (G × strType q [true])) × Pw.Λ.L =>
            (fun t : Xo × (G × strType q [true]) => v t.1 *
              (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *ᵥ y) t.2) r.1 *
            (Pw.Λ.bim.l (Pi.single p.2 1) *ᵥ w) r.2 := by
      funext r
      rw [hzexp, Finset.sum_apply, Finset.mul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, Matrix.mulVec_sum]
    rw [Finset.sum_congr rfl fun p _ => by
      rw [Matrix.mulVec_smul, kron_mulVec_prodVec Pw.Λ.φ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)
        (fun t : Xo × (G × strType q [true]) => v t.1 *
          (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *ᵥ y) t.2)
        (Pw.Λ.bim.l (Pi.single p.2 1) *ᵥ w), Matrix.one_mulVec, hφr]]
    unfold balanceWith
    rw [sum_smul_kronecker_right, Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec, one_kron_kron_mulVec]
    funext r
    erw [Function.comp_apply, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => rfl
  have hUb : Uᴴ * balanceWith sort Pw.Λ.bim.r Pw.Λ.bim.l = Uᴴ := by
    rw [← hprod.2.1, ← Matrix.mul_assoc, hprod.1, Matrix.one_mul]
  have hμl : ∀ η, μl * Uᴴ * (Pw.Λ.bim.l η ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) = Pw.Λ.bim.l η * (μl * Uᴴ) := by
    intro η
    rw [Matrix.mul_assoc, adjoint_carries_left_pair (M := M) Pw.Λ.bim P2.Λ.bim U hprod.2.2.1 η, ← Matrix.mul_assoc,
      (hμ.1 η).1, Matrix.mul_assoc]
  have hG : ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (μl * Uᴴ)) *ᵥ
      (fun r : (G × strType q [true]) × (Pw.Λ.L × Pw.Λ.L) => z (r.1, r.2.1) * w r.2.2) =
      Bml *ᵥ (fun p => y p.1 * ((μl * Uᴴ) *ᵥ (fun q : Pw.Λ.L × Pw.Λ.L => w q.1 * w q.2)) p.2) := by
    have e : (fun r : (G × strType q [true]) × (Pw.Λ.L × Pw.Λ.L) => z (r.1, r.2.1) * w r.2.2) =
        ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
          fun r : (G × strType q [true]) × (Pw.Λ.L × Pw.Λ.L) =>
            (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) (Pi.single p.1 1) *ᵥ y) r.1 *
            (fun t : Pw.Λ.L × Pw.Λ.L => (Pw.Λ.bim.l (Pi.single p.2 1) *ᵥ w) t.1 * w t.2) r.2 := by
      funext r
      rw [hzexp]
      simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
    rw [e, Matrix.mulVec_sum, hBml, balanceWith_mulVec_prod]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mulVec_smul, kron_mulVec_prodVec (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)
      (μl * Uᴴ) _ (fun t : Pw.Λ.L × Pw.Λ.L => (Pw.Λ.bim.l (Pi.single p.2 1) *ᵥ w) t.1 * w t.2), Matrix.one_mulVec,
      show (fun t : Pw.Λ.L × Pw.Λ.L => (Pw.Λ.bim.l (Pi.single p.2 1) *ᵥ w) t.1 * w t.2) =
        (Pw.Λ.bim.l (Pi.single p.2 1) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) *ᵥ (fun t : Pw.Λ.L × Pw.Λ.L => w t.1 * w t.2) by
        rw [kron_mulVec_prodVec, Matrix.one_mulVec],
      Matrix.mulVec_mulVec, hμl, ← Matrix.mulVec_mulVec]
  rw [ha, Matrix.mulVec_mulVec, hμ.2.1, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_mulVec (M := P2.Λ.φ), hd,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA2, hA1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc μl, hUb,
    hG]

theorem liftedProduct_unit_vec (hpc : IsPlace M sort pc) (Pw : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (P2 : PlaceLift (M := M) (sort := sort) (pc := pc) Xo2 cX2) (j : Matrix (Xo × Xo) Xo2 ℂ)
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (f : Matrix Xo Xo2 ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
    (hprod : IsProductLift Pw Pw P2 j U) (hμ : IsLiftOf P2 Pw f μl)
    (v : Xo → ℂ) (w2 : Xo2 → ℂ) (hf1 : f *ᵥ w2 = v) (hj1 : jᴴ *ᵥ (fun p : Xo × Xo => v p.1 * v p.2) = w2)
    (ul : Matrix Pw.Λ.L G ℂ) (hul : IsLiftedVector Pw v ul) :
    μl * Uᴴ * unitPair ul = ul := by
  have hμl : ∀ η, μl * Uᴴ * (Pw.Λ.bim.l η ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) = Pw.Λ.bim.l η * (μl * Uᴴ) := by
    intro η
    rw [Matrix.mul_assoc, adjoint_carries_left_pair (M := M) Pw.Λ.bim P2.Λ.bim U hprod.2.2.1 η, ← Matrix.mul_assoc,
      (hμ.1 η).1, Matrix.mul_assoc]
  have hl₁ : ∀ η, μl * Uᴴ * unitPair ul * listLeft (shoreFamily M) sort η = Pw.Λ.bim.l η * (μl * Uᴴ * unitPair ul) := by
    intro η
    rw [Matrix.mul_assoc, unitPair_listLeft Pw.Λ.bim.l ul (fun η => (hul.1 η).1), ← Matrix.mul_assoc, hμl,
      Matrix.mul_assoc]
  refine eq_of_padding hpc Pw v _ ul hl₁ (fun η => (hul.1 η).1) ?_ hul.2.1
  -- the padding, on columns
  have hint : ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (μl * Uᴴ * unitPair ul)) *
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]))
        (listLeft (shoreFamily M) sort) =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) Pw.Λ.bim.l *
        ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (μl * Uᴴ * unitPair ul)) :=
    balanceWith_intertwine_right _ _ _ _ (fun g => hl₁ _)
  rw [hint]
  have hPm : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
      obtain ⟨lnum, -⟩ := hpc
      exact ⟨N - 1, by have := lnum.isLt; omega⟩
    exact (isPlace_legs hpc).1
  rw [phi_vecIns_legMs Pw hPm v]
  ext i m₀
  set y : G × strType q [true] → ℂ := legMs (q := q) sort pc *ᵥ Pi.single m₀ 1 with hy
  have hyy : legMs (q := q) sort pc *ᵥ y = y := by rw [hy, Matrix.mulVec_mulVec, hPm]
  have hv := liftedProduct_phi_vec Pw P2 j U f μl hprod hμ v w2 hf1 hj1 ul hul y hyy
  have hcol : ∀ {R : Type} [Fintype R] (A : Matrix R (G × strType q [true]) ℂ) (r : R),
      (A * legMs (q := q) sort pc) r m₀ = (A *ᵥ y) r := by
    intro R _ A r
    rw [hy, Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol, hcol, ← Matrix.mulVec_mulVec y Pw.Λ.φ]
  have hVy : (Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
      v p.1 * if p.2 = m then (1 : ℂ) else 0) *ᵥ y =
      fun p : Xo × (G × strType q [true]) => v p.1 * y p.2 := by
    funext p
    simp [Matrix.mulVec, dotProduct]
  have hins : (Matrix.of fun (p : (G × strType q [true]) × G) (m : G × strType q [true]) =>
      if p.1 = m then (1 : ℂ) else 0) *ᵥ y = fun p => y p.1 * (shoreFamily M).frameUnit sort p.2 := by
    funext p
    simp [Matrix.mulVec, dotProduct, CodeFamily.frameUnit]
  rw [hVy, hv]
  conv_rhs => rw [← Matrix.mulVec_mulVec, hins, ← Matrix.mulVec_mulVec,
    kron_mulVec_prodVec (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) (μl * Uᴴ * unitPair ul)
      y ((shoreFamily M).frameUnit sort), Matrix.one_mulVec, ← Matrix.mulVec_mulVec _ (μl * Uᴴ),
      unitPair_mulVec_one]

end Product

end SymPlGH.Paper.Section15Steps
