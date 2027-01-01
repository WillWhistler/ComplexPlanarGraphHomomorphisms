module

public import SymPlGH.Paper.Section15StepsLiftsRuleL3Place

/-!
# Section 15.11, Lemma 15.43, rule (L3): the second leg and the identification `p_c X^♮ = p_c 𝒩 ⊗ X`

At a place `p = p_c`, for an object `X` with its passages `c_T` through the strings `T^c` returning to the place,
which pass the junctions at the place, and a lift `X^♮` with `φ (1 ⊗ Q_V) = B (Q_V ⊗ 1)(1 ⊗ w) c_V` (`phi_corner`),
put `v = l(p) w`. With the cut passage `C = c_V (1 ⊗ Q_V)`, a partial isometry from `X ⊗ V^c` onto `V^c ⊗ X`:

* `phi_cut_witness`: `φ C^* = (P ⊗ 1) B (1 ⊗ v)`.
* `psi_corner_of`: **(Ψc)** `ψ (v ⊗ 1)(1 ⊗ Q_W) = (Q_W ⊗ 1) c_{Vᵛ}`; the second leg is the passage of `X` through
  `(Vᵛ)^c`. It is read off the passage through the host on the cut corners, cut by `C^*`, by the partial trace over
  the leg `M`.
* `placeIso`: the map `W : 𝒩 ⊗ X → X^♮`, `W (η ⊗ x) = l(η) v x`, with `placeIso_left` (it carries the left action
  of `𝒩` on itself to that on the lift), `placeIso_gram` (`W^* W = l(p) ⊗ 1`), `placeIso_range` (`W W^* = l(p)`
  on the lift) and `placeIso_place` (`W (p ⊗ x) = l(p) v x`).
* `psi_corner`, `phi_cut_corner`, `placeIso_corner`: the same for the corner map `w` of `phi_corner`. **At its own
  place the lift is the object itself**, `p X^♮ = p 𝒩 ⊗ X`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Mt Zt Lt Xt Rr : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Zt] [DecidableEq Zt] [Fintype Lt]
  [DecidableEq Lt] [Fintype Xt] [DecidableEq Xt] [Fintype Rr] [DecidableEq Rr]

theorem kron_assoc_eq {A B C A' B' C' : Type} (X : Matrix A A' ℂ) (Y : Matrix B B' ℂ) (Z : Matrix C C' ℂ) :
    (X ⊗ₖ Y) ⊗ₖ Z = (X ⊗ₖ (Y ⊗ₖ Z)).submatrix (Equiv.prodAssoc A B C) (Equiv.prodAssoc A' B' C') := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp [mul_assoc]

theorem sub_rows_mul {m n o p : Type} [Fintype n] (P : Matrix m n ℂ) (Q : Matrix n p ℂ) (e : o → m) :
    P.submatrix e id * Q = (P * Q).submatrix e id := by
  ext i j
  simp [Matrix.mul_apply]

/-- The map `1 ⊗ Y` on `M ⊗ (Z ⊗ X)`, read with the first two factors grouped on the target. -/
abbrev legR (Y : Matrix (Zt × Xt) Rr ℂ) : Matrix ((Mt × Zt) × Xt) (Mt × Rr) ℂ :=
  ((1 : Matrix Mt Mt ℂ) ⊗ₖ Y).submatrix (Equiv.prodAssoc Mt Zt Xt) id

theorem legR_mul_left (N : Matrix Zt Zt ℂ) (Y : Matrix (Zt × Xt) Rr ℂ) :
    legR (Mt := Mt) ((N ⊗ₖ (1 : Matrix Xt Xt ℂ)) * Y) =
      (((1 : Matrix Mt Mt ℂ) ⊗ₖ N) ⊗ₖ (1 : Matrix Xt Xt ℂ)) * legR (Mt := Mt) Y := by
  ext ⟨⟨a, z⟩, x⟩ ⟨a', r⟩
  simp only [legR, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_apply, id, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **A map of the first two factors, then `1 ⊗ ψ'`, on `M ⊗ (L ⊗ Z)`**: the term of the passage through the host. -/
theorem host_term (ψ : Matrix (Zt × Xt) (Lt × Zt) ℂ) (K : Matrix Mt Mt ℂ) (l : Matrix Lt Lt ℂ) (lZ : Matrix Zt Zt ℂ)
    (v : Matrix Lt Xt ℂ) (Q2 : Matrix Zt Zt ℂ)
    (hψ : ψ * (l ⊗ₖ (1 : Matrix Zt Zt ℂ)) = (lZ ⊗ₖ (1 : Matrix Xt Xt ℂ)) * ψ) :
    legR (Mt := Mt) ψ * ((K ⊗ₖ (l * v)) ⊗ₖ Q2).submatrix (Equiv.prodAssoc Mt Lt Zt).symm
          (Equiv.prodAssoc Mt Xt Zt).symm =
      ((K ⊗ₖ lZ) ⊗ₖ (1 : Matrix Xt Xt ℂ)) * legR (Mt := Mt) (ψ * (v ⊗ₖ Q2)) := by
  have e1 : (l * v) ⊗ₖ Q2 = (l ⊗ₖ (1 : Matrix Zt Zt ℂ)) * (v ⊗ₖ Q2) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have e3 : K ⊗ₖ ((lZ ⊗ₖ (1 : Matrix Xt Xt ℂ)) * (ψ * (v ⊗ₖ Q2))) =
      (K ⊗ₖ (lZ ⊗ₖ (1 : Matrix Xt Xt ℂ))) * ((1 : Matrix Mt Mt ℂ) ⊗ₖ (ψ * (v ⊗ₖ Q2))) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [kronecker_assoc', legR, legR, sub_rows_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, e1, ← Matrix.mul_assoc, hψ,
    Matrix.mul_assoc, e3, kron_assoc_eq, submatrix_mul_equiv]

theorem sub_sum_smul {ι m n m' n' : Type} [Fintype ι] (c : ι → ℂ) (X : ι → Matrix m n ℂ) (e : m' → m) (f : n' → n) :
    (∑ i, c i • X i).submatrix e f = ∑ i, c i • (X i).submatrix e f := by
  ext a b
  simp [Matrix.sum_apply]

/-- **The partial trace over the leg `M`** of `(T ⊗ 1)(1 ⊗ Y)`: `(∂_M T ⊗ 1) Y`. -/
theorem ptrL_host_cancel (T : Matrix (Mt × Zt) (Mt × Zt) ℂ) (Y₁ Y₂ : Matrix (Zt × Xt) Rr ℂ)
    (h : (T ⊗ₖ (1 : Matrix Xt Xt ℂ)) * legR (Mt := Mt) Y₁ = (T ⊗ₖ (1 : Matrix Xt Xt ℂ)) * legR (Mt := Mt) Y₂) :
    (ptrL T ⊗ₖ (1 : Matrix Xt Xt ℂ)) * Y₁ = (ptrL T ⊗ₖ (1 : Matrix Xt Xt ℂ)) * Y₂ := by
  have key : ∀ Y : Matrix (Zt × Xt) Rr ℂ, (ptrL T ⊗ₖ (1 : Matrix Xt Xt ℂ)) * Y = Matrix.of fun i j =>
      ∑ a, ((T ⊗ₖ (1 : Matrix Xt Xt ℂ)) * legR (Mt := Mt) Y) ((a, i.1), i.2) (a, j) := by
    intro Y
    ext ⟨z, x⟩ j
    simp only [ptrL, legR, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id,
      Equiv.prodAssoc_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [key, key, h]

theorem phi_cut_kron (φ : Matrix (Mt × Lt) (Xt × Mt) ℂ) (Q1 : Matrix Mt Mt ℂ) (Q2 : Matrix Zt Zt ℂ)
    (Cs : Matrix (Xt × Mt) (Mt × Xt) ℂ) :
    (φ ⊗ₖ (1 : Matrix Zt Zt ℂ)).submatrix (Equiv.prodAssoc Mt Lt Zt).symm (Equiv.prodAssoc Xt Mt Zt).symm *
        (((1 : Matrix Xt Xt ℂ) ⊗ₖ (Q1 ⊗ₖ Q2)) *
          (Cs ⊗ₖ (1 : Matrix Zt Zt ℂ)).submatrix (Equiv.prodAssoc Xt Mt Zt).symm (Equiv.prodAssoc Mt Xt Zt).symm) =
      ((φ * (((1 : Matrix Xt Xt ℂ) ⊗ₖ Q1) * Cs)) ⊗ₖ Q2).submatrix (Equiv.prodAssoc Mt Lt Zt).symm
        (Equiv.prodAssoc Mt Xt Zt).symm := by
  rw [← kronecker_assoc', submatrix_mul_equiv, submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

/-- **The successive passage `c_V` then `c_W`, cut by `C^*` on the first leg**, when `c_V C^* = Q ⊗ 1`. -/
theorem succ_mul_cut (cV : Matrix (Mt × Xt) (Xt × Mt) ℂ) (cW : Matrix (Zt × Xt) (Xt × Zt) ℂ)
    (Cs : Matrix (Xt × Mt) (Mt × Xt) ℂ) (Q1 : Matrix Mt Mt ℂ) (hS : cV * Cs = Q1 ⊗ₖ (1 : Matrix Xt Xt ℂ)) :
    successiveCarrierPassage cV cW *
        (Cs ⊗ₖ (1 : Matrix Zt Zt ℂ)).submatrix (Equiv.prodAssoc Xt Mt Zt).symm (Equiv.prodAssoc Mt Xt Zt).symm =
      ((Q1 ⊗ₖ (1 : Matrix Zt Zt ℂ)) ⊗ₖ (1 : Matrix Xt Xt ℂ)) * legR (Mt := Mt) cW := by
  have key : successiveCarrierPassage cV cW *
      (Cs ⊗ₖ (1 : Matrix Zt Zt ℂ)).submatrix (Equiv.prodAssoc Xt Mt Zt).symm (Equiv.prodAssoc Mt Xt Zt).symm =
      Matrix.of fun (i : (Mt × Zt) × Xt) (j : Mt × (Xt × Zt)) =>
        ∑ x', (cV * Cs) (i.1.1, x') (j.1, j.2.1) * cW (i.1.2, i.2) (x', j.2.2) := by
    ext ⟨⟨m, h⟩, x₁⟩ ⟨m₀, ⟨x₀, h₀⟩⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, successiveCarrierPassage_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul,
      Finset.mul_sum]
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [key, hS]
  ext ⟨⟨m, h⟩, x₁⟩ ⟨m₀, ⟨x₀, h₀⟩⟩
  simp only [legR, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Equiv.prodAssoc_apply, id, Matrix.one_apply, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

theorem corner_rhs (K : Matrix (Mt × Zt) (Mt × Zt) ℂ) (Q1 : Matrix Mt Mt ℂ) (Q2 : Matrix Zt Zt ℂ)
    (cW : Matrix (Zt × Xt) Rr ℂ) (hQ : Q1 * Q1 = Q1) :
    ((K * (Q1 ⊗ₖ Q2)) ⊗ₖ (1 : Matrix Xt Xt ℂ)) *
        (((Q1 ⊗ₖ (1 : Matrix Zt Zt ℂ)) ⊗ₖ (1 : Matrix Xt Xt ℂ)) * legR (Mt := Mt) cW) =
      ((K * (Q1 ⊗ₖ (1 : Matrix Zt Zt ℂ))) ⊗ₖ (1 : Matrix Xt Xt ℂ)) *
        legR (Mt := Mt) ((Q2 ⊗ₖ (1 : Matrix Xt Xt ℂ)) * cW) := by
  rw [legR_mul_left, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  congr 2
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hQ]
    simp only [Matrix.mul_one, Matrix.one_mul]

theorem legR_mul_left' (T : Matrix (Mt × Zt) (Mt × Zt) ℂ) (N : Matrix Zt Zt ℂ) (Y : Matrix (Zt × Xt) Rr ℂ) :
    (T ⊗ₖ (1 : Matrix Xt Xt ℂ)) * legR (Mt := Mt) ((N ⊗ₖ (1 : Matrix Xt Xt ℂ)) * Y) =
      ((T * ((1 : Matrix Mt Mt ℂ) ⊗ₖ N)) ⊗ₖ (1 : Matrix Xt Xt ℂ)) * legR (Mt := Mt) Y := by
  rw [legR_mul_left, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- An idempotent self-adjoint `a` and `r` that commute: `a r` is an idempotent self-adjoint fixed by `a`. -/
theorem proj_prod_facts {n : Type} [Fintype n] [DecidableEq n] {a r : Matrix n n ℂ} (ha : a * a = a) (ha' : aᴴ = a)
    (hr : r * r = r) (hr' : rᴴ = r) (hc : a * r = r * a) :
    (a * r) * (a * r) = a * r ∧ (a * r)ᴴ = a * r ∧ a * (a * r) = a * r ∧ (a * r) * a = a * r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc r, ← hc, Matrix.mul_assoc, hr, ← Matrix.mul_assoc, ha]
  · rw [Matrix.conjTranspose_mul, ha', hr', hc]
  · rw [← Matrix.mul_assoc, ha]
  · rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, ha]

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "QV" => returning (shoreKindCharts M) sort pc [true]
local notation "QW" => returning (shoreKindCharts M) sort pc [false]
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort

section Corner

/-- **The cut corner strings at a place**: `Q_V = P r(p)` and `Q_W = l(p) Q_H` are self-adjoint idempotents, fixed by
`P` and by `l(p)`. -/
theorem corner_cut_facts (hpc : IsPlace M sort pc) :
    QV * QV = QV ∧ QVᴴ = QV ∧ Pm * QV = QV ∧ QV * Pm = QV ∧ QW * QW = QW ∧ QWᴴ = QW ∧ lH pc * QW = QW := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  have hV : QV = Pm * rM pc := rfl
  have hW : QW = lH pc * Qh := rfl
  obtain ⟨a1, a2, a3, a4⟩ := proj_prod_facts (hl (strType q [true])).1 (hl (strType q [true])).2
    (hr (strType q [true]) (KindCharts.strCarrier (shoreKindCharts M) [true])).1
    (hr (strType q [true]) (KindCharts.strCarrier (shoreKindCharts M) [true])).2
    (adjLeft_adjRight_comm _ _ (KindCharts.strCarrier (shoreKindCharts M) [true]) pc pc)
  obtain ⟨b1, b2, b3, -⟩ := proj_prod_facts (hl (strType q [false])).1 (hl (strType q [false])).2
    (hr (strType q [false]) (KindCharts.strCarrier (shoreKindCharts M) [false])).1
    (hr (strType q [false]) (KindCharts.strCarrier (shoreKindCharts M) [false])).2
    (adjLeft_adjRight_comm _ _ (KindCharts.strCarrier (shoreKindCharts M) [false]) pc pc)
  rw [hV, hW]
  exact ⟨a1, a2, a3, a4, b1, b2, b3⟩

/-- `B (Q_V ⊗ 1) = (P ⊗ 1) B (1 ⊗ l(p))`: the cut of the first leg passes to the place on a left module. -/
theorem balance_cut {X : Type} [Fintype X] [DecidableEq X] (lX : (Gs → ℂ) → Matrix X X ℂ)
    (hl : IsLeftActionOf sort lX) :
    balanceWith sort rM lX * (QV ⊗ₖ (1 : Matrix X X ℂ)) =
      (Pm ⊗ₖ (1 : Matrix X X ℂ)) * balanceWith sort rM lX * ((1 : Matrix Gm Gm ℂ) ⊗ₖ lX pc) := by
  have hV : QV ⊗ₖ (1 : Matrix X X ℂ) = (Pm ⊗ₖ (1 : Matrix X X ℂ)) * (rM pc ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]; rfl
  have hc := balanceWith_commute_left (sort := sort) (rX := rM) (lX' := lX) (A := Pm)
    (fun η => adjLeft_adjRight_comm _ _ _ _ _)
  have hb := balanceWith_balance (isRightActionOf_adjRight (sort := sort)
    (KindCharts.strCarrier (shoreKindCharts M) [true])) hl pc
  rw [hV, ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, hb, Matrix.mul_assoc]

/-- **`φ` against the cut passage**: with `C = c_V (1 ⊗ Q_V)`, `C C^* = Q_V ⊗ 1`, and `(Φc)`,
`φ C^* = (P ⊗ 1) B (1 ⊗ l(p) w)`. -/
theorem phi_cut_witness (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (cV : Matrix (Gm × Xo) (Xo × Gm) ℂ)
    (hC : (cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) * (cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ = QV ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (w : Matrix Y.Λ.L Xo ℂ)
    (hphi : Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) = balanceWith sort rM Y.Λ.bim.l *
      (QV ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ w) * cV) :
    Y.Λ.φ * (cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ =
      (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort rM Y.Λ.bim.l *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ (Y.Λ.bim.l pc * w)) := by
  obtain ⟨hQQ, hQh, -, -, -, -, -⟩ := corner_cut_facts hpc
  have hQ1 : ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) = (1 : Matrix Xo Xo ℂ) ⊗ₖ QV := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hQQ]
  have hCh : (cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ = ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) * cVᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hQh]
  have hS : cV * (((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) * cVᴴ) = QV ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
    rw [← hC, hCh, Matrix.mul_assoc cV, ← Matrix.mul_assoc ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV), hQ1]
  have hwQ : ((1 : Matrix Gm Gm ℂ) ⊗ₖ w) * (QV ⊗ₖ (1 : Matrix Xo Xo ℂ)) =
      (QV ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ w) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  have hQL : (QV ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (QV ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) =
      QV ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ) := by
    rw [← Matrix.mul_kronecker_mul, hQQ, Matrix.mul_one]
  have hbc := balance_cut (pc := pc) Y.Λ.bim.l Y.Λ.bim.isLeftActionOf
  calc Y.Λ.φ * (cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ
      = Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) * (((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) * cVᴴ) := by
        rw [hCh, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV), hQ1]
    _ = balanceWith sort rM Y.Λ.bim.l * (QV ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
          (((1 : Matrix Gm Gm ℂ) ⊗ₖ w) * (QV ⊗ₖ (1 : Matrix Xo Xo ℂ))) := by
        rw [hphi]; simp only [Matrix.mul_assoc, hS]
    _ = balanceWith sort rM Y.Λ.bim.l * (QV ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ w) := by
        rw [hwQ, ← Matrix.mul_assoc (balanceWith sort rM Y.Λ.bim.l * (QV ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ))),
          Matrix.mul_assoc (balanceWith sort rM Y.Λ.bim.l), hQL]
    _ = _ := by
        rw [hbc, Matrix.mul_assoc _ ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.l pc), ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **The passage through the host on the cut corners, read through `(P ⊗ 1) B (1 ⊗ v)`**: the balance moves past
`1 ⊗ ψ` to the leg `H`. -/
theorem host_lhs (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (v : Matrix Y.Λ.L Xo ℂ) (Q2 : Matrix Gh Gh ℂ) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.ψ).submatrix (Equiv.prodAssoc Gm Gh Xo) id *
        ((((Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort rM Y.Λ.bim.l) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ v)) ⊗ₖ
          Q2).submatrix (Equiv.prodAssoc Gm Y.Λ.L Gh).symm (Equiv.prodAssoc Gm Xo Gh).symm =
      (((Pm ⊗ₖ (1 : Matrix Gh Gh ℂ)) * balanceWith sort rM lH) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ (Y.Λ.ψ * (v ⊗ₖ Q2))).submatrix (Equiv.prodAssoc Gm Gh Xo) id := by
  unfold balanceWith
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, sum_smul_kronecker_left, sub_sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [host_term _ _ _ _ _ _ (Y.Λ.ψ_left _)]

/-- `∂_M ((P ⊗ 1) B (1 ⊗ l(p))) = m l(p)`. -/
theorem ptrL_cut (hpc : IsPlace M sort pc) {X : Type} [Fintype X] [DecidableEq X] (lX : (Gs → ℂ) → Matrix X X ℂ)
    (hl : IsLeftActionOf sort lX) :
    ptrL ((Pm ⊗ₖ (1 : Matrix X X ℂ)) * balanceWith sort rM lX * ((1 : Matrix Gm Gm ℂ) ⊗ₖ lX pc)) =
      legSize M • lX pc := by
  rw [ptrL_mul_one_kron, ptrL_balance sort _ _ hl _ (isPlace_legs hpc).2.2.1, Matrix.smul_mul, Matrix.one_mul]

/-- **(Ψc) The second leg at the own place** (Lemma 15.43, (L3)): with `v = l(p) w` from `(Φc)`,
`ψ (v ⊗ 1)(1 ⊗ Q_W) = (Q_W ⊗ 1) c_{Vᵛ}`. The passage through the host on the cut corners, cut by `C^*`, gives
`(T ⊗ 1)(1 ⊗ ψ (w ⊗ Q_W)) = (T ⊗ 1)(1 ⊗ (Q_W ⊗ 1) c_{Vᵛ})` with `T = (P ⊗ 1) B (1 ⊗ l(p))`, and the partial
trace over `M` is `∂_M T = m l(p)`. -/
theorem psi_corner_of (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hj : cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ cornerCut M sort pc) =
      (cornerCut M sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]))
    (hpad : cX [] = cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ E))
    (hC : (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) * (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ =
      QV ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (w : Matrix Y.Λ.L Xo ℂ)
    (hphi : Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) = balanceWith sort rM Y.Λ.bim.l *
      (QV ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ w) * cp [true]) :
    Y.Λ.ψ * ((Y.Λ.bim.l pc * w) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) =
      (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cp [false] := by
  obtain ⟨hQQ, hQh, -, -, hWW, hWh, hlW⟩ := corner_cut_facts hpc
  set cV := cp [true] with hcV
  set Cm := cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) with hCm
  have hQ1 : ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) = (1 : Matrix Xo Xo ℂ) ⊗ₖ QV := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hQQ]
  have hCh : Cmᴴ = ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) * cVᴴ := by
    rw [hCm, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hQh]
  have hS : cV * Cmᴴ = QV ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
    rw [← hC, hCh, Matrix.mul_assoc cV, ← Matrix.mul_assoc ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV), hQ1]
  have hQC : ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) * Cmᴴ = Cmᴴ := by
    rw [hCh, ← Matrix.mul_assoc, hQ1]
  have hA := phi_cut_witness hpc Y cV hC w hphi
  have hB : εEᴴ * εE = balanceWith sort rM lH :=
    strConcat_adjoint_mul (K := shoreKindCharts M) (sort := sort) [true] [false]
  have hk := congrArg (fun Z => Z * (Cmᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Xo Gm Gh).symm
    (Equiv.prodAssoc Gm Xo Gh).symm) (host_corner hpc Y cp hj hpad)
  simp only [Matrix.mul_assoc] at hk
  rw [phi_cut_kron, hQC, hA, host_lhs, succ_mul_cut _ _ _ _ hS, cornerCut, ← Matrix.mul_assoc εEᴴ, hB,
    corner_rhs _ _ _ _ hQQ, balance_cut lH (isLeftActionOf_adjLeft (sort := sort) (Y := strType q [false]))] at hk
  have hψl : Y.Λ.ψ * (Y.Λ.bim.l pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (lH pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ :=
    Y.Λ.ψ_left pc
  have hv : Y.Λ.ψ * ((Y.Λ.bim.l pc * w) ⊗ₖ QW) =
      (lH pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (Y.Λ.ψ * (w ⊗ₖ QW)) := by
    rw [show (Y.Λ.bim.l pc * w) ⊗ₖ QW = (Y.Λ.bim.l pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (w ⊗ₖ QW) by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], ← Matrix.mul_assoc, hψl, Matrix.mul_assoc]
  rw [hv, legR_mul_left'] at hk
  have h2 := ptrL_host_cancel _ _ _ hk
  rw [ptrL_cut hpc lH (isLeftActionOf_adjLeft (sort := sort) (Y := strType q [false])), Matrix.smul_kronecker,
    Matrix.smul_mul, Matrix.smul_mul] at h2
  have h3 := smul_right_injective _ (shore_size_ne_zero M) h2
  rw [← hv, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hlW, Matrix.mul_one] at h3
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, h3]

end Corner

section Iso

/-- **The identification `W : 𝒩 ⊗ X → X^♮`** of the lift at its own place: `W (η ⊗ x) = l(η) v x`. -/
def placeIso (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (v : Matrix Y.Λ.L Xo ℂ) :
    Matrix Y.Λ.L (Gs × Xo) ℂ :=
  Matrix.of fun k p => (Y.Λ.bim.l (Pi.single p.1 1) * v) k p.2

/-- The insertion `x ↦ e_g ⊗ x`. -/
def colIns (g : Gs) : Matrix (Gs × Xo) Xo ℂ := Matrix.of fun p x => if p.1 = g ∧ p.2 = x then 1 else 0

theorem placeIso_colIns (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (v : Matrix Y.Λ.L Xo ℂ) (g : Gs) :
    placeIso Y v * colIns g = Y.Λ.bim.l (Pi.single g 1) * v := by
  ext k x
  simp only [placeIso, colIns, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (g, x)]
  · simp
  · intro b _ hb
    exact ite_eq_right_iff.2 fun h => absurd (Prod.ext h.1 h.2) hb
  · simp

theorem mul_placeIso (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (v : Matrix Y.Λ.L Xo ℂ)
    (N : Matrix Y.Λ.L Y.Λ.L ℂ) :
    N * placeIso Y v = Matrix.of fun k p => (N * Y.Λ.bim.l (Pi.single p.1 1) * v) k p.2 := by
  ext k ⟨g, x⟩
  simp only [placeIso, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem placeIso_mul_kron (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (v : Matrix Y.Λ.L Xo ℂ)
    (N : Matrix Gs Gs ℂ) :
    placeIso Y v * (N ⊗ₖ (1 : Matrix Xo Xo ℂ)) =
      Matrix.of fun k p => (Y.Λ.bim.l (N *ᵥ Pi.single p.1 1) * v) k p.2 := by
  ext k ⟨g, x⟩
  show _ = (Y.Λ.bim.l (N *ᵥ Pi.single g 1) * v) k x
  rw [(Y.Λ.bim.isLeftActionOf).expand (N *ᵥ Pi.single g 1)]
  simp only [placeIso, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Matrix.sum_mul, Matrix.sum_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Pi.single_apply]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **`W` carries the left action of `𝒩` on itself to that on the lift**: `W (L_η ⊗ 1) = l(η) W`. -/
theorem placeIso_left (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (v : Matrix Y.Λ.L Xo ℂ)
    (η : Gs → ℂ) :
    placeIso Y v * (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) = Y.Λ.bim.l η * placeIso Y v := by
  rw [placeIso_mul_kron, mul_placeIso]
  ext k ⟨g, x⟩
  simp only [Matrix.of_apply]
  rw [listLeft_mulVec, (Y.Λ.bim.isLeftActionOf).mul]

/-- **The scalar of the Gram blocks**: `Tr(R_iᴴ Q_V R_j) = m L_p(i, j)`. -/
theorem corner_gram_trace (hpc : IsPlace M sort pc) (i j : Gs) :
    ((rM (Pi.single i 1))ᴴ * QV * rM (Pi.single j 1)).trace =
      legSize M * listLeft (shoreFamily M) sort pc i j := by
  obtain ⟨-, -, hcen⟩ := isPlace_facts hpc
  obtain ⟨η', h⟩ := listRight_star (shoreFamily M) sort (Pi.single i 1)
  have hR : (rM (Pi.single i 1))ᴴ = rM η' := adjRight_respects sort _ _ _ h
  have hr := isRightActionOf_adjRight (sort := sort) (KindCharts.strCarrier (shoreKindCharts M) [true])
  have hV : QV = Pm * rM pc := rfl
  have hcomm : rM η' * Pm = Pm * rM η' := (adjLeft_adjRight_comm _ _ _ pc η').symm
  rw [hR, hV, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, Matrix.mul_assoc, ← hr.mul, ← hr.mul,
    hr.expand, Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, (isPlace_legs hpc).2.2.1, smul_eq_mul]
  rw [← Finset.sum_mul, mul_comm]
  congr 1
  rw [← listRight_mulVec_frameProd M sort, ← h]
  have hrow : ∀ b, ∑ a, star (listRight (shoreFamily M) sort (Pi.single i 1) b a) = if b = i then 1 else 0 := by
    intro b
    rw [← star_sum, listRight_single_rowSum]
    split_ifs <;> simp
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← hcen]
  simp only [CodeFamily.frameProd, listLeft, leftMulM, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The Gram blocks of `W`**: `m (l(e_i) v)ᴴ (l(e_j) v) = Tr(R_iᴴ Q_V R_j) 1`, from
`(A (R_i ⊗ 1))ᴴ (A (R_j ⊗ 1))` with `A = φ C^*`, traced over `M` in two ways. -/
theorem corner_block (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (cV : Matrix (Gm × Xo) (Xo × Gm) ℂ)
    (hC : (cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) * (cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ = QV ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (v : Matrix Y.Λ.L Xo ℂ)
    (hA : Y.Λ.φ * (cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ =
      (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort rM Y.Λ.bim.l * ((1 : Matrix Gm Gm ℂ) ⊗ₖ v))
    (i j : Gs) :
    legSize M • ((Y.Λ.bim.l (Pi.single i 1) * v)ᴴ * (Y.Λ.bim.l (Pi.single j 1) * v)) =
      ((rM (Pi.single i 1))ᴴ * QV * rM (Pi.single j 1)).trace • (1 : Matrix Xo Xo ℂ) := by
  obtain ⟨-, -, -, hQP, -, -, -⟩ := corner_cut_facts hpc
  set Cm := cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) with hCm
  obtain ⟨A, hAdef⟩ : ∃ A, A = Y.Λ.φ * Cmᴴ := ⟨_, rfl⟩
  have hAA : Aᴴ * A = QV ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
    have hCP : Cm * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) = Cm := by
      rw [hCm, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hQP]
    rw [hAdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc
      Y.Λ.φᴴ, Y.Λ.φ_source, ← Matrix.mul_assoc, hCP, hC]
  have hAR : ∀ k, A * (rM (Pi.single k 1) ⊗ₖ (1 : Matrix Xo Xo ℂ)) =
      Y.Λ.φ * Y.Λ.φᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ (Y.Λ.bim.l (Pi.single k 1) * v)) := by
    intro k
    have hb := balanceWith_balance (isRightActionOf_adjRight (sort := sort)
      (KindCharts.strCarrier (shoreKindCharts M) [true])) Y.Λ.bim.isLeftActionOf (Pi.single k 1)
    rw [hAdef, hA, Y.Λ.φ_range, Matrix.mul_assoc, show ((1 : Matrix Gm Gm ℂ) ⊗ₖ v) *
        (rM (Pi.single k 1) ⊗ₖ (1 : Matrix Xo Xo ℂ)) = (rM (Pi.single k 1) ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ v) by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
        Matrix.one_mul],
      ← Matrix.mul_assoc, Matrix.mul_assoc (Pm ⊗ₖ _), hb, ← Matrix.mul_assoc, Matrix.mul_assoc _ (_ ⊗ₖ _),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hDD : (Y.Λ.φ * Y.Λ.φᴴ)ᴴ * (Y.Λ.φ * Y.Λ.φᴴ) = Y.Λ.φ * Y.Λ.φᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      lift_phi_partial hpc Y]
  have k1 : ptrL ((A * (rM (Pi.single i 1) ⊗ₖ (1 : Matrix Xo Xo ℂ)))ᴴ *
      (A * (rM (Pi.single j 1) ⊗ₖ (1 : Matrix Xo Xo ℂ)))) =
      ((rM (Pi.single i 1))ᴴ * QV * rM (Pi.single j 1)).trace • (1 : Matrix Xo Xo ℂ) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hAA, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.mul_one, ← Matrix.mul_assoc, ptrL_kron]
  have k2 : ptrL ((A * (rM (Pi.single i 1) ⊗ₖ (1 : Matrix Xo Xo ℂ)))ᴴ *
      (A * (rM (Pi.single j 1) ⊗ₖ (1 : Matrix Xo Xo ℂ)))) =
      legSize M • ((Y.Λ.bim.l (Pi.single i 1) * v)ᴴ * (Y.Λ.bim.l (Pi.single j 1) * v)) := by
    rw [hAR, hAR, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Y.Λ.φ * Y.Λ.φᴴ)ᴴ, hDD,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_assoc, ptrL_mul_one_kron,
      ptrL_one_kron_mul, lift_ptrL_phi hpc Y, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [← k1, ← k2]

/-- **The initial projection of `W`** (Lemma 15.43, (L3)): `W^* W = L_p ⊗ 1`. -/
theorem placeIso_gram (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (cV : Matrix (Gm × Xo) (Xo × Gm) ℂ)
    (hC : (cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) * (cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ = QV ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (v : Matrix Y.Λ.L Xo ℂ)
    (hA : Y.Λ.φ * (cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ =
      (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort rM Y.Λ.bim.l * ((1 : Matrix Gm Gm ℂ) ⊗ₖ v)) :
    (placeIso Y v)ᴴ * placeIso Y v = listLeft (shoreFamily M) sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  have hb := corner_block hpc Y cV hC v hA i j
  rw [corner_gram_trace hpc] at hb
  have hX : (Y.Λ.bim.l (Pi.single i 1) * v)ᴴ * (Y.Λ.bim.l (Pi.single j 1) * v) =
      listLeft (shoreFamily M) sort pc i j • (1 : Matrix Xo Xo ℂ) :=
    smul_right_injective _ (shore_size_ne_zero M) (by show legSize M • _ = legSize M • _; rw [hb, smul_smul])
  have e := congrFun (congrFun hX x) y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul] at e
  simp only [placeIso, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply]
  rw [e]

/-- **The final projection of `W`** (Lemma 15.43, (L3)): `W W^* = l(p)`, so that `p X^♮ = p 𝒩 ⊗ X`. With
`F = W W^*`, `F W = W` gives `(1 ⊗ F) A = A` for `A = φ C^* = (P ⊗ 1) B (1 ⊗ v)`; and `A A^* = (1 ⊗ l(p)) φ φ^*`,
traced over `M`, gives `F l(p) = l(p)`. -/
theorem placeIso_range (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (cV : Matrix (Gm × Xo) (Xo × Gm) ℂ)
    (hC : (cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) * (cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ = QV ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hC' : (cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ * (cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) =
      (1 : Matrix Xo Xo ℂ) ⊗ₖ QV)
    (v : Matrix Y.Λ.L Xo ℂ)
    (hA : Y.Λ.φ * (cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ =
      (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort rM Y.Λ.bim.l * ((1 : Matrix Gm Gm ℂ) ⊗ₖ v))
    (hv : Y.Λ.bim.l pc * v = v) (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc) :
    placeIso Y v * (placeIso Y v)ᴴ = Y.Λ.bim.l pc := by
  obtain ⟨hl, -, hcen⟩ := isPlace_facts hpc
  have hlm := (Y.Λ.bim.isLeftActionOf).mul
  have hLh : (listLeft (shoreFamily M) sort pc)ᴴ = listLeft (shoreFamily M) sort pc := by
    ext a b
    have k := congrFun (congrFun (hl Unit).2 (a, ())) (b, ())
    simpa [adjLeft, Matrix.conjTranspose_apply] using k
  have heh : (Y.Λ.bim.l pc)ᴴ = Y.Λ.bim.l pc := Y.Λ.bim.l_adj pc pc hLh
  have heW : Y.Λ.bim.l pc * placeIso Y v = placeIso Y v := by
    rw [mul_placeIso]
    ext k ⟨g, x⟩
    simp only [placeIso, Matrix.of_apply]
    rw [← hlm, hcen, hlm, Matrix.mul_assoc, hv]
  have hgram := placeIso_gram hpc Y cV hC v hA
  have hFW : placeIso Y v * (placeIso Y v)ᴴ * placeIso Y v = placeIso Y v := by
    rw [Matrix.mul_assoc, hgram, placeIso_left, heW]
  have hFcol : ∀ k, placeIso Y v * (placeIso Y v)ᴴ * (Y.Λ.bim.l (Pi.single k 1) * v) =
      Y.Λ.bim.l (Pi.single k 1) * v := by
    intro k
    rw [← placeIso_colIns Y v k, ← Matrix.mul_assoc, hFW]
  have hφP : Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) = Y.Λ.φ := by
    rw [← Y.Λ.φ_source, ← Matrix.mul_assoc, lift_phi_partial hpc Y]
  have hφr : Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ rM pc) = ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.r pc) * Y.Λ.φ :=
    Y.Λ.φ_right pc
  generalize hCm : cV * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) = Cm at hC hC' hA
  have hFA : ((1 : Matrix Gm Gm ℂ) ⊗ₖ (placeIso Y v * (placeIso Y v)ᴴ)) * (Y.Λ.φ * Cmᴴ) = Y.Λ.φ * Cmᴴ := by
    rw [hA]
    unfold balanceWith
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, hFcol]
  have hAA : Y.Λ.φ * Cmᴴ * (Y.Λ.φ * Cmᴴ)ᴴ = ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.l pc) * (Y.Λ.φ * Y.Λ.φᴴ) := by
    rw [Matrix.conjTranspose_mul Y.Λ.φ Cmᴴ, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Cmᴴ Cm, hC', show QV = Pm * rM pc from rfl, show (1 : Matrix Xo Xo ℂ) ⊗ₖ (Pm * rM pc) =
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pm) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ rM pc) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hφP, hφr, ← hlr, Matrix.mul_assoc]
  have hF2 : ((1 : Matrix Gm Gm ℂ) ⊗ₖ (placeIso Y v * (placeIso Y v)ᴴ * Y.Λ.bim.l pc)) * (Y.Λ.φ * Y.Λ.φᴴ) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.l pc) * (Y.Λ.φ * Y.Λ.φᴴ) := by
    have k := congrArg (fun Z => Z * (Y.Λ.φ * Cmᴴ)ᴴ) hFA
    rw [Matrix.mul_assoc, hAA, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at k
    exact k
  have k3 := congrArg ptrL hF2
  rw [ptrL_one_kron_mul, ptrL_one_kron_mul, lift_ptrL_phi hpc Y, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_one] at k3
  have hFe := smul_right_injective _ (shore_size_ne_zero M) (show legSize M • _ = legSize M • _ from k3)
  have hWe : (placeIso Y v)ᴴ * Y.Λ.bim.l pc = (placeIso Y v)ᴴ := by
    rw [← heh, ← Matrix.conjTranspose_mul, heW]
  rw [← hFe, Matrix.mul_assoc, hWe]

/-- `W (p ⊗ x) = l(p) v x`: the rectangular map of the place in (L3). -/
theorem placeIso_place (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (v : Matrix Y.Λ.L Xo ℂ) :
    placeIso Y v * Matrix.of (fun (p : Gs × Xo) (x : Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0) =
      Y.Λ.bim.l pc * v := by
  ext k x
  rw [(Y.Λ.bim.isLeftActionOf).expand pc]
  simp only [placeIso, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.sum_mul, Matrix.sum_apply,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Iso

section AtCorner

/-- **(Ψc) The second leg at the own place** (Lemma 15.43, (L3)): with `w` the corner map of `(Φc)` and
`v = l(p) w`, `ψ (v ⊗ 1)(1 ⊗ Q_W) = (Q_W ⊗ 1) c_{Vᵛ}`. -/
theorem psi_corner (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hj : cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ cornerCut M sort pc) =
      (cornerCut M sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]))
    (hpad : cX [] = cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ E))
    (hC : (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) * (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ =
      QV ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (c₀ : ℝ) (hc : 0 < c₀)
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = (c₀ : ℂ) • 1) :
    Y.Λ.ψ * ((Y.Λ.bim.l pc * cornerW Y c₀ (cp [false])) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) =
      (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cp [false] :=
  psi_corner_of hpc Y cp hj hpad hC _ (phi_corner hpc Y cp hj hpad c₀ hc hgram)

/-- `φ C^* = (P ⊗ 1) B (1 ⊗ l(p) w)` for the corner map `w` of `(Φc)`. -/
theorem phi_cut_corner (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hj : cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ cornerCut M sort pc) =
      (cornerCut M sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]))
    (hpad : cX [] = cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ E))
    (hC : (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) * (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ =
      QV ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (c₀ : ℝ) (hc : 0 < c₀)
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = (c₀ : ℂ) • 1) :
    Y.Λ.φ * (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ =
      (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort rM Y.Λ.bim.l *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false]))) :=
  phi_cut_witness hpc Y (cp [true]) hC _ (phi_corner hpc Y cp hj hpad c₀ hc hgram)

/-- **At its own place the lift is the object itself** (Lemma 15.43, (L3)): the map
`W = placeIso Y (l(p) w)`, `W (η ⊗ x) = l(η) l(p) w x`, satisfies `W^* W = L_p ⊗ 1`, `W W^* = l(p)`,
`W (L_η ⊗ 1) = l(η) W` and `W (p ⊗ x) = l(p) w x`. -/
theorem placeIso_corner (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hj : cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ cornerCut M sort pc) =
      (cornerCut M sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]))
    (hpad : cX [] = cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ E))
    (hC : (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) * (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ =
      QV ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hC' : (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV))ᴴ * (cp [true] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) =
      (1 : Matrix Xo Xo ℂ) ⊗ₖ QV)
    (c₀ : ℝ) (hc : 0 < c₀)
    (hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = (c₀ : ℂ) • 1)
    (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc) :
    (placeIso Y (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false])))ᴴ * placeIso Y (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false])) =
        listLeft (shoreFamily M) sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ) ∧
      placeIso Y (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false])) *
        (placeIso Y (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false])))ᴴ = Y.Λ.bim.l pc ∧
      (∀ η, placeIso Y (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false])) *
        (listLeft (shoreFamily M) sort η ⊗ₖ (1 : Matrix Xo Xo ℂ)) =
          Y.Λ.bim.l η * placeIso Y (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false]))) ∧
      placeIso Y (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false])) *
        Matrix.of (fun (p : Gs × Xo) (x : Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0) =
          Y.Λ.bim.l pc * cornerW Y c₀ (cp [false]) := by
  obtain ⟨-, -, -, hpp, -, -, -, -, -⟩ := place_data hpc
  have hlm := (Y.Λ.bim.isLeftActionOf).mul
  have hv : Y.Λ.bim.l pc * (Y.Λ.bim.l pc * cornerW Y c₀ (cp [false])) = Y.Λ.bim.l pc * cornerW Y c₀ (cp [false]) := by
    rw [← Matrix.mul_assoc, ← hlm, hpp]
  have hA := phi_cut_corner hpc Y cp hj hpad hC c₀ hc hgram
  refine ⟨placeIso_gram hpc Y _ hC _ hA, placeIso_range hpc Y _ hC hC' _ hA hv hlr, placeIso_left Y _, ?_⟩
  rw [placeIso_place, hv]

end AtCorner

end SymPlGH.Paper.Section15Steps
