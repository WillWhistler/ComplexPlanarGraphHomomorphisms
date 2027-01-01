module

public import SymPlGH.Paper.Section15StepsLiftsOfMaps
public import SymPlGH.Paper.Section15StepsLiftsHostSandwichGen
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, Lemma 15.43: lifts of maps, for charts with any leg

At a place `p_c` and charts `K` of the shore whose legs obey the laws at the place (`LegPlaceLaws`): the legs are
idempotent with the traces `m` against the basis of `𝒩` and `ev ev^* = m`; the partial traces of `φ φ^*` and
`ψ^* ψ` are `m 1`; `φ` and `ψ` are partial isometries; a lift of a map is unique, and lifting respects adjoints
(L2), a map that commutes with the passages through the host has a lift, and the passages through the host and
through the padded strings are natural in the object.

* `isPlace_legsGen`, `lift_ptrL_phiGen`, `lift_ptrR_psiGen`, `lift_phi_partialGen`, `lift_psi_partialGen`.
* `isLiftOf_uniqueGen`, `isLiftOf_adjointGen`, `isLiftOf_liftOfMapGen`.
* `liftHostPass_applyGen`, `liftHost_natGen`, `liftStringPass_natGen`, `liftHostPass_natGen`.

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

/-- **The legs at a place**, for charts `K` with the laws of the legs: idempotent, with the traces `m` against the
basis of `𝒩`, and `ev ev^* = m`. -/
theorem isPlace_legsGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) :
    legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc ∧
    legHs K sort pc * legHs K sort pc = legHs K sort pc ∧
    (∀ e, (legMs (q := q) sort pc *
      adjRight (shoreFamily M) sort (K.strCarrier [true]) (Pi.single e 1)).trace = legSize M) ∧
    (∀ e, (adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single e 1) *
      legHs K sort pc).trace = legSize M) ∧
    legCap K sort pc * (legCap K sort pc)ᴴ = legSize M • 1 :=
  ⟨L.legMs_idem, L.legHs_idem, L.legM_trace, L.legH_trace, L.legCap_gram⟩

variable {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

theorem lift_ptrL_phiGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) :
    ptrL (Y.Λ.φ * Y.Λ.φᴴ) = legSize M • 1 := by
  rw [Y.Λ.φ_range]
  exact ptrL_balance sort _ _ Y.Λ.bim.isLeftActionOf _ (isPlace_legsGen hpc L).2.2.1

theorem lift_ptrR_psiGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) :
    ptrR (Y.Λ.ψᴴ * Y.Λ.ψ) = legSize M • 1 := by
  rw [Y.Λ.ψ_source]
  exact ptrR_balance sort _ _ Y.Λ.bim.isRightActionOf _ (isPlace_legsGen hpc L).2.2.2.1

theorem lift_phi_partialGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) :
    Y.Λ.φ * Y.Λ.φᴴ * Y.Λ.φ = Y.Λ.φ :=
  fixed_of_partialIsometry _ (by rw [Y.Λ.φ_source, ← Matrix.mul_kronecker_mul, Matrix.one_mul, (isPlace_legsGen hpc L).1])

theorem lift_psi_partialGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) :
    Y.Λ.ψ * Y.Λ.ψᴴ * Y.Λ.ψ = Y.Λ.ψ := by
  have h := fixed_of_partialIsometry Y.Λ.ψᴴ (by
    rw [conjTranspose_conjTranspose, Y.Λ.ψ_range, ← mul_kronecker_mul, Matrix.one_mul, (isPlace_legsGen hpc L).2.1])
  have e := congrArg conjTranspose h
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using e

/-- **A lift of a map is unique** (L2). -/
theorem isLiftOf_uniqueGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) {Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX}
    {Y' : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ} {fl fl' : Matrix Y'.Λ.L Y.Λ.L ℂ}
    (h : IsLiftOfGen Y Y' f fl) (h' : IsLiftOfGen Y Y' f fl') : fl = fl' :=
  cancel_phi Y.Λ.φ (legSize M) (shore_size_ne_zero M) (lift_ptrL_phiGen hpc L Y) (h.2.1.symm.trans h'.2.1)

/-- **Lifting respects adjoints** (L2): the adjoint of a lift of `f` is a lift of `f^*`. -/
theorem isLiftOf_adjointGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) {Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX}
    {Y' : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ} {fl : Matrix Y'.Λ.L Y.Λ.L ℂ}
    (h : IsLiftOfGen Y Y' f fl) : IsLiftOfGen Y' Y fᴴ flᴴ := by
  obtain ⟨hP, hQ, -, -, -⟩ := isPlace_legsGen hpc L
  obtain ⟨hb, hc1, hc2⟩ := h
  have hbA := bimodHom_adjoint sort hb
  have hφP : Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) = Y.Λ.φ := by
    rw [← Y.Λ.φ_source, ← Matrix.mul_assoc, lift_phi_partialGen hpc L Y]
  have hQψ : (legHs K sort pc ⊗ₖ (1 : Matrix Xo' Xo' ℂ)) * Y'.Λ.ψ = Y'.Λ.ψ := by
    rw [← Y'.Λ.ψ_range, lift_psi_partialGen hpc L Y']
  have hc1A : (fᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * Y'.Λ.φᴴ = Y.Λ.φᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ flᴴ) := by
    have k := congrArg conjTranspose hc1
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] using k
  have hc2A : (flᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) * Y'.Λ.ψᴴ = Y.Λ.ψᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ fᴴ) := by
    have k := congrArg conjTranspose hc2
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] using k
  have hQψ' : (legHs K sort pc ⊗ₖ (1 : Matrix Xo' Xo' ℂ)) * Y'.Λ.ψ = Y'.Λ.ψ := hQψ
  refine ⟨hbA, ?_, ?_⟩
  · conv_lhs => rw [← hφP, Matrix.mul_assoc, ← kron_one_comm, ← Y'.Λ.φ_source, ← Matrix.mul_assoc (fᴴ ⊗ₖ _), hc1A,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Y.Λ.φ_range, Matrix.mul_assoc (legMs (q := q) sort pc ⊗ₖ _),
      balanceWith_hetero_right sort _ _ _ _ (fun η => (hbA η).1), ← Matrix.mul_assoc, kron_one_comm,
      Matrix.mul_assoc ((1 : Matrix Gm Gm ℂ) ⊗ₖ flᴴ), ← Y'.Λ.φ_range, Matrix.mul_assoc, lift_phi_partialGen hpc L Y']
  · symm
    conv_lhs => rw [← hQψ', ← Matrix.mul_assoc, ← kron_one_comm, ← Y.Λ.ψ_range, Matrix.mul_assoc Y.Λ.ψ Y.Λ.ψᴴ,
      ← hc2A, ← Matrix.mul_assoc, Matrix.mul_assoc (Y.Λ.ψ * _), Y'.Λ.ψ_source, Matrix.mul_assoc Y.Λ.ψ,
      ← Matrix.mul_assoc (flᴴ ⊗ₖ _),
      ← balanceWith_hetero_left sort _ _ _ _ (fun η => (hbA η).2), Matrix.mul_assoc (balanceWith _ _ _),
      kron_one_comm, ← Matrix.mul_assoc (balanceWith _ _ _), ← Y.Λ.ψ_source, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, lift_psi_partialGen hpc L Y]


/-- The entries of the passage through the host, `D_host = (1_M ⊗ ψ)(φ ⊗ 1_H)` (60b). -/
theorem liftHostPass_applyGen (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (a : Gm) (h : Gh) (x' x : Xo) (a₀ : Gm) (h₀ : Gh) :
    liftHostPassGen (K := K) (M := M) (sort := sort) cX ((a, h), x') (x, (a₀, h₀)) =
      ∑ l, Y.Λ.ψ (h, x') (l, h₀) * Y.Λ.φ (a, l) (x, a₀) := by
  rw [liftHostPass_eqGen Y hP]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, ite_mul, mul_ite, one_mul,
    zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and]

/-- **The naturality through the host, entrywise**: `D_{X'} (f ⊗ 1) = (1 ⊗ f) D_X` read through (60b). -/
theorem liftHost_natGen (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (Y' : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo' cX')
    (f : Matrix Xo' Xo ℂ)
    (hD : liftHostPassGen (K := K) (M := M) (sort := sort) cX' * (f ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) =
      ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ f) * liftHostPassGen (K := K) (M := M) (sort := sort) cX)
    (a : Gm) (h : Gh) (x' : Xo') (x₀ : Xo) (a₀ : Gm) (h₀ : Gh) :
    ∑ l', Y'.Λ.ψ (h, x') (l', h₀) * (Y'.Λ.φ * (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) (a, l') (x₀, a₀) =
      ∑ l, (((1 : Matrix Gh Gh ℂ) ⊗ₖ f) * Y.Λ.ψ) (h, x') (l, h₀) * Y.Λ.φ (a, l) (x₀, a₀) := by
  have e := congrFun (congrFun hD ((a, h), x')) (x₀, (a₀, h₀))
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, liftHostPass_applyGen hP Y,
    liftHostPass_applyGen hP Y'] at e
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.mul_sum, Finset.sum_mul] at e ⊢
  rw [Finset.sum_comm] at e
  convert e using 2 with l _ <;> first
    | (refine Finset.sum_congr rfl fun _ _ => ?_; ring)
    | (rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_; ring)

/-- **The lift of a map that commutes with the passages through the host** (L2): `f^♮ = m⁻¹ ∂_M (φ' (f ⊗ 1) φ^*)`
is a lift of `f`. -/
theorem isLiftOf_liftOfMapGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (Y' : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo' cX') (f : Matrix Xo' Xo ℂ)
    (hD : liftHostPassGen (K := K) (M := M) (sort := sort) cX' * (f ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) =
      ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ f) * liftHostPassGen (K := K) (M := M) (sort := sort) cX) :
    IsLiftOfGen Y Y' f (liftOfMap Y.Λ.φ (Y'.Λ.φ * (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) (legSize M)) := by
  obtain ⟨hP, hQ, -, -, -⟩ := isPlace_legsGen hpc L
  have hm : legSize M ≠ 0 := shore_size_ne_zero M
  set fl := liftOfMap Y.Λ.φ (Y'.Λ.φ * (f ⊗ₖ (1 : Matrix Gm Gm ℂ))) (legSize M) with hfl
  have hφ'P : Y'.Λ.φ * ((1 : Matrix Xo' Xo' ℂ) ⊗ₖ legMs (q := q) sort pc) = Y'.Λ.φ := by
    rw [← Y'.Λ.φ_source, ← Matrix.mul_assoc, lift_phi_partialGen hpc L Y']
  have hQψ : (legHs K sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ = Y.Λ.ψ := by
    rw [← Y.Λ.ψ_range, lift_psi_partialGen hpc L Y]
  have hα : Y'.Λ.φ * (f ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (Y.Λ.φᴴ * Y.Λ.φ) = Y'.Λ.φ * (f ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    rw [Y.Λ.φ_source, Matrix.mul_assoc, kron_one_comm, ← Matrix.mul_assoc, hφ'P]
  have hβ : Y'.Λ.ψ * Y'.Λ.ψᴴ * ((1 : Matrix Gh Gh ℂ) ⊗ₖ f * Y.Λ.ψ) = (1 : Matrix Gh Gh ℂ) ⊗ₖ f * Y.Λ.ψ := by
    rw [Y'.Λ.ψ_range, ← Matrix.mul_assoc, kron_one_comm, Matrix.mul_assoc, hQψ]
  obtain ⟨hc1, hc2⟩ := liftOfMap_spec Y.Λ.φ Y'.Λ.ψ (Y'.Λ.φ * (f ⊗ₖ (1 : Matrix Gm Gm ℂ)))
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ f * Y.Λ.ψ) (legSize M) (legSize M) hm hm (lift_ptrL_phiGen hpc L Y) (lift_ptrR_psiGen hpc L Y')
    (lift_phi_partialGen hpc L Y) (lift_psi_partialGen hpc L Y') hα hβ (liftHost_natGen hP Y Y' f hD)
  rw [← hfl] at hc1 hc2
  refine ⟨fun η => ⟨?_, ?_⟩, hc1, hc2⟩
  · refine cancel_psi Y'.Λ.ψ (legSize M) hm (lift_ptrR_psiGen hpc L Y') ?_
    have e1 : (fl * Y.Λ.bim.l η) ⊗ₖ (1 : Matrix Gh Gh ℂ) =
        (fl ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have e2 : (Y'.Λ.bim.l η * fl) ⊗ₖ (1 : Matrix Gh Gh ℂ) =
        (Y'.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (fl ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hl : Y.Λ.ψ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ := Y.Λ.ψ_left η
    have hl' : Y'.Λ.ψ * (Y'.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Xo' Xo' ℂ)) * Y'.Λ.ψ := Y'.Λ.ψ_left η
    rw [e1, e2]
    conv_lhs => rw [← Matrix.mul_assoc, hc2, Matrix.mul_assoc, hl, ← Matrix.mul_assoc, ← kron_one_comm,
      Matrix.mul_assoc, ← hc2, ← Matrix.mul_assoc, ← hl', Matrix.mul_assoc]
  · refine cancel_phi Y.Λ.φ (legSize M) hm (lift_ptrL_phiGen hpc L Y) ?_
    have e1 : (1 : Matrix Gm Gm ℂ) ⊗ₖ (fl * Y.Λ.bim.r η) =
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ fl) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.r η) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have e2 : (1 : Matrix Gm Gm ℂ) ⊗ₖ (Y'.Λ.bim.r η * fl) =
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y'.Λ.bim.r η) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ fl) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hr : Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight (shoreFamily M) sort (K.strCarrier [true]) η) =
        (1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.r η * Y.Λ.φ := Y.Λ.φ_right η
    have hr' : Y'.Λ.φ * ((1 : Matrix Xo' Xo' ℂ) ⊗ₖ adjRight (shoreFamily M) sort (K.strCarrier [true]) η) =
        (1 : Matrix Gm Gm ℂ) ⊗ₖ Y'.Λ.bim.r η * Y'.Λ.φ := Y'.Λ.φ_right η
    rw [e1, e2]
    conv_lhs => rw [Matrix.mul_assoc, ← hr, ← Matrix.mul_assoc, ← hc1, Matrix.mul_assoc, kron_one_comm,
      ← Matrix.mul_assoc, hr', Matrix.mul_assoc, hc1]
    rw [Matrix.mul_assoc]

/-- The passage through a string, read on `M ⊗ U ⊗ H`, is natural in the object when the passage through the padded
string is. -/
theorem liftStringPass_natGen (f : Matrix Xo' Xo ℂ) (T : List Bool)
    (hT : cX' T * (f ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) =
      ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ f) * cX T) :
    liftStringPassGen (K := K) (M := M) (sort := sort) cX' T *
        (f ⊗ₖ (1 : Matrix ((Gm × (G × strType q T)) × Gh) ((Gm × (G × strType q T)) × Gh) ℂ)) =
      ((1 : Matrix ((Gm × (G × strType q T)) × Gh) ((Gm × (G × strType q T)) × Gh) ℂ) ⊗ₖ f) *
        liftStringPassGen (K := K) (M := M) (sort := sort) cX T := by
  unfold liftStringPassGen
  simp only [Matrix.mul_assoc]
  rw [← kron_one_comm, ← Matrix.mul_assoc (cX' T), hT, Matrix.mul_assoc, ← Matrix.mul_assoc (_ ⊗ₖ (1 : Matrix Xo' Xo' ℂ)),
    kron_one_comm, Matrix.mul_assoc]

/-- The passage through the host, read on `M ⊗ H`, is natural in the object when the passage through the host
is. -/
theorem liftHostPass_natGen (f : Matrix Xo' Xo ℂ)
    (h₀ : cX' [] * (f ⊗ₖ (1 : Matrix (G × strType q (padded [])) (G × strType q (padded [])) ℂ)) =
      ((1 : Matrix (G × strType q (padded [])) (G × strType q (padded [])) ℂ) ⊗ₖ f) * cX []) :
    liftHostPassGen (K := K) (M := M) (sort := sort) cX' * (f ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) =
      ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ f) * liftHostPassGen (K := K) (M := M) (sort := sort) cX := by
  unfold liftHostPassGen
  simp only [Matrix.mul_assoc]
  rw [← kron_one_comm, ← Matrix.mul_assoc (cX' []), h₀, Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ ⊗ₖ (1 : Matrix Xo' Xo' ℂ)), kron_one_comm, Matrix.mul_assoc]

end Shores

end SymPlGH.Paper.Section15Steps
