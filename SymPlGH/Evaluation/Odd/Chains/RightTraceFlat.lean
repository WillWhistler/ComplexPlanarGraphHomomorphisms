module

public import SymPlGH.Evaluation.Odd.Chains.CutAction
public import SymPlGH.Evaluation.Odd.Chains.KronCol
public import SymPlGH.Evaluation.Odd.Chains.CutWire
public import SymPlGH.Evaluation.Odd.Chains.BimEnd
public import SymPlGH.Evaluation.Odd.Fine.BalFrobenius
public import SymPlGH.Evaluation.Odd.Fine.LetterEnds

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right trace of an action on a wire, in coordinates (Section 15)

Lemma 15.16 and its proof (the right-action curry `j : N → Mᵛ M`, multiplied by `h_R^(1/2)`, is an isometry,
since `Tr_M(r_n^* r_(n')) = h_R^(-1) <n, n'>_N`).

For a bimodule `M` over the reference, a bimodule `N` and a map `r : M ⊗ N → M`, the right trace
`t = d ((1 ⊗ r)(d^* ⊗ 1))` of `r` over the cut endomorphism algebra `E = M Mᵛ` with `d = c⁻¹ ev_M`
(`EndAlgebra.rightTrace (M.dualEnd c) r`) has the matrix
`t_(i, ν) = (c̄ c)⁻¹ Tr_M(r_M(b_i) r_ν)`, where `r_ν = r(· ⊗ e_ν)` read through the balanced
coordinates of `M ⊗ N` (`mat_rightTrace_dualEnd`): the trace of the right action of `ν` on `M`
against the basis of the reference. The computation runs in the word category of the three
letters `Mᵛ`, `M`, `N`, where the flat reading turns the unitor into the left action, the
associator into the permutation of the coordinates and the evaluation into `ev_(i, (s, t)) =
r_M(b_i)_(s t)`; the balancing of `r` moves `l_N(b_j)` to `r_M(b_j)`, and `∑_j r_M(b_j)^2 = 1`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Pair.BalObj SymPlGH.Decision.Spaces
open SymPlGH.OrderedCoordinateMatrix SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The coordinate identity behind the right trace: with `∑_j R_j^2 = 1`, self-adjoint `R_j`, and
`r` balanced (`r (1 ⊗ L_j) = r (R_j ⊗ 1)`), `ev (1 ⊗ r) α (ev^* ⊗ 1) λ^{-1}` reads `Tr(R_i r_ν)`. -/
theorem traceFlat_entry {ι ν κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [DecidableEq κ]
    (R : κ → Matrix ι ι ℂ) (L : κ → Matrix ν ν ℂ) (rF : Matrix ι (ι × ν) ℂ)
    (hR : ∀ j, (R j)ᴴ = R j) (hsum : ∑ j, R j * R j = 1)
    (hbal : ∀ j, rF * ((1 : Matrix ι ι ℂ) ⊗ₖ L j) = rF * (R j ⊗ₖ (1 : Matrix ν ν ℂ))) :
    famRows R * (((1 : Matrix ι ι ℂ) ⊗ₖ rF) * (ofEquiv (Equiv.prodAssoc ι ι ν) *
      (((famRows R)ᴴ ⊗ₖ (1 : Matrix ν ν ℂ)) * actLHF L))) =
      Matrix.of fun i n => ∑ t, ∑ t', R i t t' * rF t' (t, n) := by
  have hb : ∀ j t' t n, ∑ ν', rF t' (t, ν') * L j ν' n = ∑ t'', rF t' (t'', n) * R j t'' t := by
    intro j t' t n
    have h := congrFun (congrFun (hbal j) t') (t, n)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h
    rw [← h, Finset.sum_comm]
    simp
  have hs : ∀ a b, ∑ j, ∑ t, R j a t * starRingEnd ℂ (R j b t) = if a = b then 1 else 0 := by
    intro a b
    have h := congrFun (congrFun hsum a) b
    rw [Matrix.sum_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    have e := congrFun (congrFun (hR j) t) b
    rw [Matrix.conjTranspose_apply] at e
    exact e
  have hY : ∀ s t' n, (((1 : Matrix ι ι ℂ) ⊗ₖ rF) * (ofEquiv (Equiv.prodAssoc ι ι ν) *
      (((famRows R)ᴴ ⊗ₖ (1 : Matrix ν ν ℂ)) * actLHF L))) (s, t') n =
      ∑ j, ∑ t, starRingEnd ℂ (R j s t) * ∑ t'', rF t' (t'', n) * R j t'' t := by
    intro s t' n
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      ofEquiv_apply, Matrix.conjTranspose_apply, famRows_apply, actLHF, Matrix.of_apply,
      Equiv.prodAssoc_apply, Prod.mk.injEq, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ite_and]
    simp
    calc ∑ x, ∑ x₂, rF t' (x, x₂) * ∑ j, starRingEnd ℂ (R j s x) * L j x₂ n
        = ∑ j, ∑ x, starRingEnd ℂ (R j s x) * ∑ x₂, rF t' (x, x₂) * L j x₂ n := by
          have e : ∀ f : ι → ν → κ → ℂ, ∑ x, ∑ x₂, ∑ j, f x x₂ j = ∑ j, ∑ x, ∑ x₂, f x x₂ j := by
            intro f
            calc ∑ x, ∑ x₂, ∑ j, f x x₂ j = ∑ x, ∑ j, ∑ x₂, f x x₂ j :=
                  Finset.sum_congr rfl fun x _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
          simp only [Finset.mul_sum]
          rw [e]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun x₂ _ => by ring
      _ = _ := by simp_rw [hb]
  ext i n
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hY, famRows_apply, Matrix.of_apply]
  calc ∑ s, ∑ t', R i s t' * ∑ j, ∑ t, starRingEnd ℂ (R j s t) * ∑ t'', rF t' (t'', n) * R j t'' t
      = ∑ s, ∑ t', R i s t' * ∑ t'', rF t' (t'', n) * ∑ j, ∑ t, R j t'' t * starRingEnd ℂ (R j s t) := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t' _ => ?_
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        have e : ∀ (f : κ → ι → ι → ℂ), ∑ t'', ∑ j, ∑ t, f j t t'' = ∑ j, ∑ t, ∑ t'', f j t t'' := by
          intro f
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
        simp only [Finset.mul_sum]
        rw [e]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun t'' _ => by ring
    _ = ∑ s, ∑ t', R i s t' * rF t' (s, n) := by
        simp_rw [hs]
        simp

namespace BimCat

/-- The three letters `Mᵛ`, `M`, `N` of the right trace. -/
def traceLetters (M N : BimCat F) : Fin 3 → BimCat F := ![dualObj M, M, N]

/-- **The flat right action** of `r : M ⊗ N → M`: its matrix read on the Kronecker coordinates
through the balanced coordinates of `M ⊗ N`. -/
def flatAct {M N : BimCat F} (r : M ⊗ N ⟶ M) : Matrix M.bim.ι (M.bim.ι × N.bim.ι) ℂ :=
  (show Matrix M.bim.ι (Fin (bc M N).d) ℂ from mat r) * (bc M N).Eᴴ

section Words

variable (M N : BimCat F)

private theorem bflat_mul_bP' {X Y : BalObj (traceLetters M N)} (f : X ⟶ Y) :
    bflat f * bP (traceLetters M N) X.word = bflat f := by
  unfold bflat
  rw [← bQ_range, show bQ Y * mat (hom f) * (bQ X)ᴴ * (bQ X * (bQ X)ᴴ) =
    bQ Y * mat (hom f) * ((bQ X)ᴴ * bQ X) * (bQ X)ᴴ by simp only [Matrix.mul_assoc], bQ_iso,
    Matrix.mul_one]

private theorem bP_mul_bflat' {X Y : BalObj (traceLetters M N)} (f : X ⟶ Y) :
    bP (traceLetters M N) Y.word * bflat f = bflat f := by
  unfold bflat
  rw [← bQ_range, show bQ Y * (bQ Y)ᴴ * (bQ Y * mat (hom f) * (bQ X)ᴴ) =
    bQ Y * ((bQ Y)ᴴ * bQ Y) * mat (hom f) * (bQ X)ᴴ by simp only [Matrix.mul_assoc], bQ_iso,
    Matrix.mul_one]

private theorem bP_MN : bP (traceLetters M N) (.tensor (.letter 1) (.letter 2)) =
    M.bim.balancing N.bim F.toSeparability := by
  simp only [bP, BimTree.P, BimTree.R, BimTree.L, Matrix.mul_one]
  rfl

private theorem bP_EN : bP (traceLetters M N) (Word.empty.tensor (.letter 2)) =
    (actL N)ᴴ * actL N := by
  rw [actL_adj_mul]
  simp only [bP, BimTree.P, BimTree.R, BimTree.L, Matrix.mul_one]
  rfl

private theorem bQ_MN : bQ (⟨.tensor (.letter 1) (.letter 2)⟩ : BalObj (traceLetters M N)) =
    (bc M N).E := by
  simp [bQ, BimTree.Q]
  rfl

private theorem bQ_letter (a : Fin 3) :
    bQ (⟨.letter a⟩ : BalObj (traceLetters M N)) = 1 := rfl

private theorem bQ_empty : bQ (⟨.empty⟩ : BalObj (traceLetters M N)) = 1 := rfl

private theorem bflat_letter_empty (a : Fin 3)
    (f : (⟨.letter a⟩ : BalObj (traceLetters M N)) ⟶ ⟨.empty⟩) : bflat f = mat (hom f) := by
  unfold bflat
  rw [bQ_letter, bQ_empty, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]

end Words

/-- **The matrix of the right trace** (Step 5(iii)): `t_(i, ν) = (c̄ c)⁻¹ Tr_M(r_M(b_i) r_ν)`. -/
theorem mat_rightTrace_dualEnd (M : BimCat F) {N : FrobeniusAlgebra (bimMonoidalDagger (F := F))}
    (r : M ⊗ N.obj ⟶ M) (c : ℂ) :
    mat (EndAlgebra.rightTrace (M.dualEnd c) r) = (star c * c)⁻¹ •
      Matrix.of fun i ν => ∑ t, ∑ t', M.bim.right (op (F.b i)) t t' * flatAct r t' (t, ν) := by
  set A := traceLetters M N.obj
  let ev : (⟨.tensor (.letter 0) (.letter 1)⟩ : BalObj A) ⟶ ⟨.empty⟩ := M.dualEv
  let r' : (⟨.tensor (.letter 1) (.letter 2)⟩ : BalObj A) ⟶ ⟨.letter 1⟩ := r
  let wD : BalObj A := ⟨.letter 0⟩
  let wM : BalObj A := ⟨.letter 1⟩
  let wN : BalObj A := ⟨.letter 2⟩
  have hev : bflat ev = M.dualEvFlat := M.evB_flat
  have hr : bflat r' = flatAct r := by
    unfold bflat
    rw [bQ_MN, bQ_letter, Matrix.one_mul]
    rfl
  have e : mat (EndAlgebra.rightTrace (M.dualEnd c) r) =
      bflat ((λ_ wN).inv ≫ ((BalObj.monoidalDagger A).adjoint ((c⁻¹ : ℂ) • ev) ▷ wN) ≫
        (α_ wD wM wN).hom ≫ (wD ◁ r') ≫ ((c⁻¹ : ℂ) • ev)) := by
    rw [bflat_letter_empty]
    rfl
  -- the five flat factors
  have f1 : bflat (λ_ wN).inv = (actL N.obj)ᴴ := by
    have e1 : (λ_ wN).inv = (BalObj.monoidalDagger A).adjoint (λ_ wN).hom := rfl
    rw [e1, bflat_adjoint, bflat_leftUnitor]
    have hL : bActL wN = actL N.obj := by
      unfold bActL
      rw [bQ_letter, one_kronecker_one, conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
      rfl
    have k : (actL N.obj * ((actL N.obj)ᴴ * actL N.obj))ᴴ = (actL N.obj)ᴴ := by
      rw [← Matrix.mul_assoc, actL_mul_adj, Matrix.one_mul]
    rw [hL, bP_EN]
    exact k
  have a1 : bP A (Word.empty.tensor wN.word) * bflat (λ_ wN).inv = bflat (λ_ wN).inv :=
    bP_mul_bflat' M N.obj (λ_ wN).inv
  have a2 : bP A ((wD.word.tensor wM.word).tensor wN.word) *
      bflat ((BalObj.monoidalDagger A).adjoint ((c⁻¹ : ℂ) • ev) ▷ wN) =
      bflat ((BalObj.monoidalDagger A).adjoint ((c⁻¹ : ℂ) • ev) ▷ wN) :=
    bP_mul_bflat' M N.obj ((BalObj.monoidalDagger A).adjoint ((c⁻¹ : ℂ) • ev) ▷ wN)
  have a3 : bflat ((c⁻¹ : ℂ) • ev) * bP A (wD.word.tensor wM.word) = bflat ((c⁻¹ : ℂ) • ev) :=
    bflat_mul_bP' M N.obj ((c⁻¹ : ℂ) • ev)
  have a2' : ∀ {n : Type} [Fintype n] (Z : Matrix (balIx A (Word.empty.tensor wN.word)) n ℂ),
      bP A ((wD.word.tensor wM.word).tensor wN.word) *
        (bflat ((BalObj.monoidalDagger A).adjoint ((c⁻¹ : ℂ) • ev) ▷ wN) * Z) =
      bflat ((BalObj.monoidalDagger A).adjoint ((c⁻¹ : ℂ) • ev) ▷ wN) * Z := by
    intro n _ Z; rw [← Matrix.mul_assoc, a2]
  have a1' : ∀ {m : Type} (Y : Matrix m (balIx A ((⟨Word.empty⟩ : BalObj A).word.tensor wN.word)) ℂ),
      Y * bP A ((⟨Word.empty⟩ : BalObj A).word.tensor wN.word) * bflat (λ_ wN).inv =
      Y * bflat (λ_ wN).inv := by
    intro m Y; rw [Matrix.mul_assoc, a1]
  have a3' : ∀ {n : Type} [Fintype n] (Z : Matrix (balIx A (wD.word.tensor (⟨.letter 1⟩ : BalObj A).word)) n ℂ),
      bflat ((c⁻¹ : ℂ) • ev) * (bP A (wD.word.tensor (⟨.letter 1⟩ : BalObj A).word) * Z) =
      bflat ((c⁻¹ : ℂ) • ev) * Z := by
    intro n _ Z; rw [← Matrix.mul_assoc, a3]
  rw [e]
  simp only [bflat_comp]
  rw [bflat_associator]
  simp only [Matrix.mul_assoc]
  rw [a2', ← MonoidalCategory.tensorHom_id, bflat_tensor', a1',
    ← MonoidalCategory.id_tensorHom, bflat_tensor]
  simp only [Matrix.mul_assoc]
  rw [a3',
    bflat_id, bflat_id, Fine.bP_letter, Fine.bP_letter, hr, f1, bflat_adjoint, Fine.bflat_smul, hev]
  have hbP : flatAct r * M.bim.balancing N.obj.bim F.toSeparability = flatAct r := by
    have h := bflat_mul_bP' M N.obj r'
    rw [hr, bP_MN] at h
    exact h
  have hbal : ∀ j, flatAct r * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.obj.bim.left (F.b j)) =
      flatAct r * (M.bim.right (op (F.b j)) ⊗ₖ (1 : Matrix N.obj.bim.ι N.obj.bim.ι ℂ)) := by
    intro j
    rw [← hbP, Matrix.mul_assoc, Matrix.mul_assoc,
      ← RefBimodule.balancing_right_eq_left M.bim N.obj.bim F.toSeparability (F.b j)]
  have hent := traceFlat_entry (fun j => M.bim.right (op (F.b j))) (fun j => N.obj.bim.left (F.b j))
    (flatAct r) (right_b_adj M) M.sum_right_sq hbal
  have hk : (star c⁻¹ * c⁻¹ : ℂ) = (star c * c)⁻¹ := by rw [_root_.mul_inv_rev, star_inv₀, mul_comm]
  change (c⁻¹ • M.dualEvFlat) * (((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ flatAct r) *
    (ofEquiv (Equiv.prodAssoc M.bim.ι M.bim.ι N.obj.bim.ι) *
      (((c⁻¹ • M.dualEvFlat)ᴴ ⊗ₖ (1 : Matrix N.obj.bim.ι N.obj.bim.ι ℂ)) * (actL N.obj)ᴴ))) = _
  rw [conjTranspose_smul, smul_kronecker]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hk, BimCat.actL_adj_eq]
  exact congrArg _ hent

/-- **The flat action of a cut action**: `r = (ι ▷ N) ≫ r_W ≫ ι^*` reads `ι^* r_W (ι ⊗ 1)`. -/
theorem flatAct_cutAct {M W : BimCat F} {N : FrobeniusAlgebra (bimMonoidalDagger (F := F))}
    (ι : M ⟶ W) (rW : W ⊗ N.obj ⟶ W) :
    flatAct (cutAct (d := bimMonoidalDagger (F := F)) (N := N) ι rW) =
      (mat ι)ᴴ * flatAct rW * (mat ι ⊗ₖ (1 : Matrix N.obj.bim.ι N.obj.bim.ι ℂ)) := by
  have hb : (mat ι ⊗ₖ (1 : Matrix N.obj.bim.ι N.obj.bim.ι ℂ)) * M.bim.balancing N.obj.bim F.toSeparability =
      W.bim.balancing N.obj.bim F.toSeparability * (mat ι ⊗ₖ (1 : Matrix N.obj.bim.ι N.obj.bim.ι ℂ)) := by
    simp only [RefBimodule.balancing, Matrix.mul_sum, Matrix.sum_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, ι.right_comm]
  have hE : ((bc W N.obj).E)ᴴ * W.bim.balancing N.obj.bim F.toSeparability = ((bc W N.obj).E)ᴴ := by
    rw [← (bc W N.obj).range, ← Matrix.mul_assoc, (bc W N.obj).iso, Matrix.one_mul]
  rw [Matrix.mul_assoc (mat ι)ᴴ (flatAct rW),
    show flatAct rW * (mat ι ⊗ₖ (1 : Matrix N.obj.bim.ι N.obj.bim.ι ℂ)) =
      (show Matrix W.bim.ι (Fin (bc W N.obj).d) ℂ from mat rW) *
        ((bc W N.obj).Eᴴ * (mat ι ⊗ₖ (1 : Matrix N.obj.bim.ι N.obj.bim.ι ℂ))) from Matrix.mul_assoc _ _ _]
  change (show Matrix M.bim.ι (Fin (bc M N.obj).d) ℂ from ((mat ι)ᴴ *
      (show Matrix W.bim.ι (Fin (bc W N.obj).d) ℂ from mat rW)) *
      ((bc W N.obj).Eᴴ * (mat ι ⊗ₖ (1 : Matrix N.obj.bim.ι N.obj.bim.ι ℂ)) * (bc M N.obj).E)) *
      (bc M N.obj).Eᴴ = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, (bc M N.obj).range, hb,
    ← Matrix.mul_assoc ((bc W N.obj).E)ᴴ, hE]

/-- **A map out of a balanced product is right linear in its flat reading**:
`r_W(b) r = r (1 ⊗ r_N(b))`. -/
theorem flatAct_right {W N : BimCat F} (r : W ⊗ N ⟶ W) (b : Kᵐᵒᵖ) :
    W.bim.right b * flatAct r = flatAct r * ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ N.bim.right b) := by
  set Rm : Matrix W.bim.ι (Fin (bc W N).d) ℂ := mat r with hRm
  have hr : Rm * (((bc W N).E)ᴴ * ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ N.bim.right b) * (bc W N).E) =
      W.bim.right b * Rm := r.right_comm b
  have hc := RefBimodule.balancing_right_comm W.bim N.bim F.toSeparability (unop b)
  rw [op_unop] at hc
  have hE : ((bc W N).E)ᴴ * ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ N.bim.right b) =
      ((bc W N).E)ᴴ * ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ N.bim.right b) * (bc W N).E * ((bc W N).E)ᴴ := by
    calc ((bc W N).E)ᴴ * ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ N.bim.right b)
        = (((bc W N).E)ᴴ * W.bim.balancing N.bim F.toSeparability) *
            ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ N.bim.right b) := by
          rw [← (bc W N).range, ← Matrix.mul_assoc, (bc W N).iso, Matrix.one_mul]
      _ = ((bc W N).E)ᴴ * (((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ N.bim.right b) *
            W.bim.balancing N.bim F.toSeparability) := by rw [Matrix.mul_assoc, hc]
      _ = _ := by rw [← (bc W N).range]; simp only [Matrix.mul_assoc]
  change W.bim.right b * (Rm * ((bc W N).E)ᴴ) =
    Rm * ((bc W N).E)ᴴ * ((1 : Matrix W.bim.ι W.bim.ι ℂ) ⊗ₖ N.bim.right b)
  rw [Matrix.mul_assoc Rm, hE, ← Matrix.mul_assoc Rm, hr, Matrix.mul_assoc]

/-- **The right trace of a cut action is a multiple of the counit** (Section 15), from the
trace identity on the uncut wire: if `Tr_W(r_W(b_i) l(z) r_W(e_ν)) = h^{-1} ε_(i ν)` for the counit
`ε = N.unit^*`, then `(c̄ c h) • t = ε` for the right trace `t` of the cut action over `E = M Mᵛ`,
`M = zW`, `d = c⁻¹ ev_M`. -/
theorem rightTrace_cut_eq_counit (z : K) (hz : ∀ a, z * a = a * z) (W : BimCat F) (hidem : z * z = z)
    (hstar : star z = z) {c : ℂ} (hc : c ≠ 0) {N : FrobeniusAlgebra (bimMonoidalDagger (F := F))}
    (rW : W ⊗ N.obj ⟶ W) {h : ℂ} (hh : h ≠ 0)
    (htrW : ∀ i ν, (W.bim.right (op (F.b i)) * W.bim.left z * (flatAct rW * kronCol W.bim.ι (basisCol ν))).trace =
      h⁻¹ * mat (adj N.unit) i ν) :
    (star c * c * h) • EndAlgebra.rightTrace (cutEnd z hz W hidem hstar c)
        (cutAct (d := bimMonoidalDagger (F := F)) (N := N) (cutι z hz W hidem hstar) rW) =
      adj N.unit := by
  apply mat_injective
  set ι := cutι z hz W hidem hstar
  have hrange : mat ι * (mat ι)ᴴ = W.bim.left z := by
    have e := congrArg mat (cutι_range (z := z) (hz := hz) (W := W) (hidem := hidem) (hstar := hstar))
    rw [mat_comp, mat_adj, mat_unitLeft] at e
    exact e
  have hcc : star c * c ≠ 0 := mul_ne_zero (star_ne_zero.mpr hc) hc
  rw [mat_smul]
  erw [mat_rightTrace_dualEnd]
  rw [smul_smul]
  ext i ν
  have key : ((cutObj z hz W hidem hstar).bim.right (op (F.b i)) *
      (flatAct (cutAct (d := bimMonoidalDagger (F := F)) (N := N) ι rW) *
        kronCol (cutObj z hz W hidem hstar).bim.ι (basisCol ν))).trace =
      (W.bim.right (op (F.b i)) * W.bim.left z * (flatAct rW * kronCol W.bim.ι (basisCol ν))).trace := by
    have hr : mat ι * (cutObj z hz W hidem hstar).bim.right (op (F.b i)) =
        W.bim.right (op (F.b i)) * mat ι := ι.right_comm _
    erw [flatAct_cutAct (N := N) ι rW]
    rw [Matrix.mul_assoc _ _ (kronCol _ (basisCol ν)), kron_mul_kronCol]
    calc ((cutObj z hz W hidem hstar).bim.right (op (F.b i)) *
          ((mat ι)ᴴ * flatAct rW * (kronCol W.bim.ι (basisCol ν) * mat ι))).trace
        = (mat ι * (cutObj z hz W hidem hstar).bim.right (op (F.b i)) * (mat ι)ᴴ *
            (flatAct rW * kronCol W.bim.ι (basisCol ν))).trace := by
          rw [show (cutObj z hz W hidem hstar).bim.right (op (F.b i)) *
              ((mat ι)ᴴ * flatAct rW * (kronCol W.bim.ι (basisCol ν) * mat ι)) =
              ((cutObj z hz W hidem hstar).bim.right (op (F.b i)) * (mat ι)ᴴ * flatAct rW *
                kronCol W.bim.ι (basisCol ν)) * mat ι by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hr, Matrix.mul_assoc _ (mat ι), hrange]
  rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  erw [trace_flatAct_eq]
  erw [key, htrW]
  have hs : star c ≠ 0 := star_ne_zero.mpr hc
  field_simp

end BimCat

end SymPlGH.Evaluation.Odd.Chains
