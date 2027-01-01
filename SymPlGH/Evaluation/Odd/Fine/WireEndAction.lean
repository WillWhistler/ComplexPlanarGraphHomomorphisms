module

public import SymPlGH.Evaluation.Odd.Fine.BimModuleFlat
public import SymPlGH.Evaluation.Odd.Chains.BimEnd
public import SymPlGH.Evaluation.Odd.Chains.WireModule

@[expose] public section

attribute [local simp] Function.swap

/-!
# The endomorphism algebra of a wire acting on the wire, in coordinates (Section 15)

Section 15 (`C:= S Sᵛ`, with the product contracting the adjacent `Sᵛ S` by
`m^(-1/2) ev`; the module traces are standard; `d = k^(-1/2)
ev_M` and `E_z = M Mᵛ`).

For a bimodule `M` over the reference and `E = M Mᵛ` with `d = c⁻¹ ev` (`BimCat.dualEnd M c`), a vector `v` of the
balanced product `M ⊗ Mᵛ` acts on `M` through the action `E M → M` of contracting `Mᵛ M` by `d`
(`EndAlgebra.wireAct`) as `c⁻¹` times the operator of its Kronecker coordinates (`actVec_wireAct_dualEnd`):
`v = ∑ v_(s t) e_s ⊗ ē_t` acts as `c⁻¹ (v_(s t))_(s t)`. The computation runs on the words of the letters `M`, `Mᵛ`:
the balancing projection of `(M Mᵛ) M` moves `l(b_l)` across, the evaluation reads `r(b_i)`, the right unitor reads
`r(b_i)` again, and `∑ r(b_i) V r(b_i) = V` on the balanced range while `∑ l(b_l)² = 1`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.OrderedCoordinateMatrix SymPlGH.Decision.Spaces.Pair
  SymPlGH.Decision.Spaces.Pair.BalObj SymPlGH.Decision.Spaces
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

section Kron

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A vector of the pair `M ⊗ Mᵛ` as an operator of `M`**: `v ↦ (v(s, t))_(s t)`. -/
def vecOp (v : Matrix (ι × ι) Unit ℂ) : Matrix ι ι ℂ := Matrix.of fun s t => v (s, t) ()

/-- The entry of the operator of a pair vector `v` at `(s, t)` is `v (s, t)`. -/
theorem vecOp_apply (v : Matrix (ι × ι) Unit ℂ) (s t : ι) : vecOp v s t = v (s, t) () := rfl

/-- The vector-to-operator map is additive over finite sums. -/
theorem vecOp_sum {n : Type} [Fintype n] (v : n → Matrix (ι × ι) Unit ℂ) : vecOp (∑ i, v i) = ∑ i, vecOp (v i) := by
  ext s t
  simp only [vecOp_apply, Matrix.sum_apply]

/-- `(A ⊗ Bᵀ) vec(V) = vec(A V B)`. -/
theorem vecOp_kron_mul (A B : Matrix ι ι ℂ) (v : Matrix (ι × ι) Unit ℂ) :
    vecOp ((A ⊗ₖ Bᵀ) * v) = A * vecOp v * B := by
  ext s t
  simp only [vecOp_apply, Matrix.mul_apply, kroneckerMap_apply, transpose_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Kron
/-- Flattening commutes with scalar multiplication. -/
theorem bflat_smul' {L : Type} {A : L → BimCat F} {X Y : BalObj A} (c : ℂ) (f : X ⟶ Y) :
    bflat (c • f) = c • bflat f := by
  change bQ Y * (c • mat (hom f)) * (bQ X)ᴴ = c • (bQ Y * mat (hom f) * (bQ X)ᴴ)
  rw [Matrix.mul_smul, Matrix.smul_mul]


namespace BimCat

variable (M : BimCat F)

/-- The isometric coordinates of `M ⊗ Mᵛ` in the Kronecker coordinates `M × M`. -/
def pairE : Matrix (M.bim.ι × M.bim.ι) ((M ⊗ dualObj M).bim.ι) ℂ := (bc M (dualObj M)).E

/-- The pair embedding is an isometry. -/
theorem pairE_iso : (pairE M)ᴴ * pairE M = 1 := (bc M (dualObj M)).iso

/-- **The evaluation followed by the right unitor, in coordinates**: `(1 ⊗ ev)` after the reassociation and the right
action send `u ⊗ 1` to `∑_i r(b_i) U r(b_i)` for the operator `U` of `u`. -/
theorem actR_evW_assocW_vecLeft (u : Matrix (M.bim.ι × M.bim.ι) Unit ℂ) :
    actR M * ((show Matrix (M.bim.ι × Fin F.k) (M.bim.ι × (M.bim.ι × M.bim.ι)) ℂ from M.evW) *
      ((show Matrix (M.bim.ι × (M.bim.ι × M.bim.ι)) ((M.bim.ι × M.bim.ι) × M.bim.ι) ℂ from M.assocW) *
        (vecLeft u : Matrix ((M.bim.ι × M.bim.ι) × M.bim.ι) M.bim.ι ℂ))) =
      ∑ i, M.bim.right (op (F.b i)) * vecOp u * M.bim.right (op (F.b i)) := by
  change actR M * (((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ M.dualEvFlat) *
      (ofEquiv (Equiv.prodAssoc M.bim.ι M.bim.ι M.bim.ι) * vecLeft u)) = _
  rw [ofEquiv_mul]
  ext m s
  simp only [actR, dualEvFlat, Matrix.mul_apply, of_apply, kroneckerMap_apply, famRows_apply, submatrix_apply,
    Equiv.prodAssoc_symm_apply, id_eq, vecLeft_apply, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sum_apply, vecOp_apply]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have key : ∀ x : M.bim.ι, (∑ x₁, ∑ x₂, if x = x₁ then M.bim.right (op (F.b i)) x₂ s * u (x₁, x₂) () else 0) =
      ∑ x₂, M.bim.right (op (F.b i)) x₂ s * u (x, x₂) () := fun x => by
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  simp only [key, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The Kronecker coordinates of the balanced product `M ⊗ Mᵛ` are balanced: `Π E = E`. -/
theorem balTD_mul_E :
    (∑ l, M.bim.right (op (F.b l)) ⊗ₖ (M.bim.right (op (F.b l)))ᵀ) *
      pairE M =
      pairE M := by
  have hQ : bQ (M.wT ⊗ M.wD) = pairE M := by
    change ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) * pairE M = _
    rw [one_kronecker_one, Matrix.one_mul]
  have h : bP (dualLetters M) (M.wT ⊗ M.wD).word * bQ (M.wT ⊗ M.wD) = bQ (M.wT ⊗ M.wD) := by
    rw [← bQ_range, Matrix.mul_assoc, bQ_iso, Matrix.mul_one]
  rw [hQ] at h
  have hP := M.bP_TD
  change bP (dualLetters M) (M.wT ⊗ M.wD).word = _ at hP
  rw [hP] at h
  exact h

/-- The balanced map of the triple tensor `T ⊗ D ⊗ T` is the pair evaluation tensored with the
    identity, applied to the balancing isometry. -/
theorem bQ_TDT : bQ ((M.wT ⊗ M.wD) ⊗ M.wT) = (pairE M ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) *
    (show Matrix ((M ⊗ dualObj M).bim.ι × M.bim.ι) (Fin (bc (M ⊗ dualObj M) M).d) ℂ from
      (bc (M ⊗ dualObj M) M).E) := by
  change ((((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) * pairE M) ⊗ₖ
    (1 : Matrix M.bim.ι M.bim.ι ℂ)) * (show Matrix ((M ⊗ dualObj M).bim.ι × M.bim.ι)
      (Fin (bc (M ⊗ dualObj M) M).d) ℂ from (bc (M ⊗ dualObj M) M).E) = _
  rw [one_kronecker_one, Matrix.one_mul]

/-- **A vector of `M ⊗ Mᵛ` acts on `M` as `c⁻¹` times its operator** (Section 15): the action of
`E = M Mᵛ` with `d = c⁻¹ ev` on `M` sends `v` to `c⁻¹ (v_(s t))_(s t)`. -/
theorem actVec_wireAct_dualEnd (c : ℂ) (x : Matrix ((M ⊗ dualObj M).bim.ι) Unit ℂ) :
    actVec (A := M ⊗ dualObj M) (S := M) (M.dualEnd c).wireAct x =
      c⁻¹ • vecOp (pairE M * x) := by
  set E₁ : Matrix (M.bim.ι × M.bim.ι) ((M ⊗ dualObj M).bim.ι) ℂ := pairE M with hE₁
  set v : Matrix (M.bim.ι × M.bim.ι) Unit ℂ := E₁ * x with hv
  set eW : Matrix (M.bim.ι × Fin F.k) (M.bim.ι × (M.bim.ι × M.bim.ι)) ℂ := M.evW with heW
  set aW : Matrix (M.bim.ι × (M.bim.ι × M.bim.ι)) ((M.bim.ι × M.bim.ι) × M.bim.ι) ℂ := M.assocW with haW
  set P3 : Matrix ((M.bim.ι × M.bim.ι) × M.bim.ι) ((M.bim.ι × M.bim.ι) × M.bim.ι) ℂ :=
    bP (dualLetters M) wTDT with hP3
  set B : Matrix M.bim.ι ((M.bim.ι × M.bim.ι) × M.bim.ι) ℂ :=
    bflat (A := dualLetters M) (X := (M.wT ⊗ M.wD) ⊗ M.wT) (Y := M.wT) (M.dualEnd c).wireAct with hB
  -- the flat reading of the action
  have hw : B = c⁻¹ • (actR M * (eW * (aW * P3))) := by
    have h : bflat (A := dualLetters M) (X := (M.wT ⊗ M.wD) ⊗ M.wT) (Y := M.wT) (M.dualEnd c).wireAct =
        c⁻¹ • (bflat (ρ_ M.wT).hom * (M.evW * (M.assocW * bP (dualLetters M) wTDT))) := by
      change bflat ((α_ M.wT M.wD M.wT).hom ≫ (M.wT ◁ (c⁻¹ • M.evB)) ≫ (ρ_ M.wT).hom) = _
      rw [bflat_comp, bflat_comp, MonoidalLinear.whiskerLeft_smul, bflat_smul', flat_ev_whisker, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, bP_mul_bflat, flat_assoc]
    rw [M.flat_rightUnitor] at h
    exact h
  set Lf : Matrix M.bim.ι ((M ⊗ dualObj M).bim.ι × M.bim.ι) ℂ :=
    leftFlatAct (A := M ⊗ dualObj M) (S := M) (M.dualEnd c).wireAct with hLf
  have hflat : actVec (A := M ⊗ dualObj M) (S := M) (M.dualEnd c).wireAct x =
      B * (vecLeft v : Matrix ((M.bim.ι × M.bim.ι) × M.bim.ι) M.bim.ι ℂ) := by
    set E₂ : Matrix ((M ⊗ dualObj M).bim.ι × M.bim.ι) (Fin (bc (M ⊗ dualObj M) M).d) ℂ :=
      (bc (M ⊗ dualObj M) M).E with hE₂
    set Wm : Matrix M.bim.ι (Fin (bc (M ⊗ dualObj M) M).d) ℂ := mat (M.dualEnd c).wireAct with hWm
    have hb : B = Lf * (E₁ᴴ ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) := by
      have e1 : B = (1 : Matrix M.bim.ι M.bim.ι ℂ) * Wm * (((pairE M) ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) * E₂)ᴴ := by
        rw [hB]
        unfold bflat
        rw [bQ_TDT]
        rfl
      have e2 : Lf = Wm * E₂ᴴ := rfl
      rw [e1, e2, Matrix.one_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_assoc,
        hE₁]
    have hx : E₁ᴴ * v = x := by rw [hv, ← Matrix.mul_assoc, hE₁, pairE_iso M, Matrix.one_mul]
    calc actVec (A := M ⊗ dualObj M) (S := M) (M.dualEnd c).wireAct x =
        Lf * (vecLeft x : Matrix ((M ⊗ dualObj M).bim.ι × M.bim.ι) M.bim.ι ℂ) := rfl
      _ = Lf * (vecLeft (E₁ᴴ * v) :
            Matrix ((M ⊗ dualObj M).bim.ι × M.bim.ι) M.bim.ι ℂ) := by rw [hx]
      _ = Lf * ((E₁ᴴ ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) *
            (vecLeft v : Matrix ((M.bim.ι × M.bim.ι) × M.bim.ι) M.bim.ι ℂ)) := by
          rw [kron_one_mul_vecLeft]
      _ = B * (vecLeft v : Matrix ((M.bim.ι × M.bim.ι) × M.bim.ι) M.bim.ι ℂ) := by
          rw [hb, Matrix.mul_assoc]
  -- the balancing of the three letters moves `l(b_l)` across
  have hbal : P3 * (vecLeft v : Matrix ((M.bim.ι × M.bim.ι) × M.bim.ι) M.bim.ι ℂ) =
      ∑ l, vecLeft (((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (M.bim.left (F.b l))ᵀ) * v) * M.bim.left (F.b l) := by
    have hT := M.bP_TDT
    change P3 = _ at hT
    rw [hT, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [kron_mul_vecLeft, Matrix.mul_assoc ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (M.bim.left (F.b l))ᵀ), hv,
      ← Matrix.mul_assoc _ E₁, balTD_mul_E]
  -- the evaluation and the right unitor
  have hev : ∀ l, actR M * (eW * (aW * (vecLeft ((((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ
      (M.bim.left (F.b l))ᵀ) * v : Matrix (M.bim.ι × M.bim.ι) Unit ℂ)) :
        Matrix ((M.bim.ι × M.bim.ι) × M.bim.ι) M.bim.ι ℂ))) =
      ∑ i, M.bim.right (op (F.b i)) * (vecOp v * M.bim.left (F.b l)) * M.bim.right (op (F.b i)) := by
    intro l
    rw [heW, haW, actR_evW_assocW_vecLeft, vecOp_kron_mul, Matrix.one_mul]
  have hPi : ∑ i, M.bim.right (op (F.b i)) * vecOp v * M.bim.right (op (F.b i)) = vecOp v := by
    have h : (∑ l, M.bim.right (op (F.b l)) ⊗ₖ (M.bim.right (op (F.b l)))ᵀ) * v = v := by
      rw [hv, ← Matrix.mul_assoc, balTD_mul_E]
    have h' := congrArg vecOp h
    rw [Matrix.sum_mul, vecOp_sum] at h'
    simpa only [vecOp_kron_mul] using h'
  rw [hflat, hw, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hbal, Matrix.mul_sum,
    Matrix.mul_sum, Matrix.mul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  calc ∑ l, actR M * (eW * (aW * ((vecLeft ((((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ
        (M.bim.left (F.b l))ᵀ) * v : Matrix (M.bim.ι × M.bim.ι) Unit ℂ)) :
          Matrix ((M.bim.ι × M.bim.ι) × M.bim.ι) M.bim.ι ℂ) * M.bim.left (F.b l))))
      = ∑ l, (∑ i, M.bim.right (op (F.b i)) * (vecOp v * M.bim.left (F.b l)) *
          M.bim.right (op (F.b i))) * M.bim.left (F.b l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← hev l]
        simp only [Matrix.mul_assoc]
    _ = ∑ i, M.bim.right (op (F.b i)) * vecOp v * M.bim.right (op (F.b i)) *
          ∑ l, M.bim.left (F.b l) * M.bim.left (F.b l) := by
        simp only [Matrix.sum_mul, Matrix.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (M.bim.left (F.b l)) (M.bim.right (op (F.b i))), M.bim.commute, Matrix.mul_assoc]
    _ = vecOp v := by rw [M.sum_left_sq]; simpa only [Matrix.mul_one] using hPi

end BimCat

end SymPlGH.Evaluation.Odd.Fine
