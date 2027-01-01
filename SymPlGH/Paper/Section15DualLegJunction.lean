module

public import SymPlGH.Paper.Section15BundlesLabelsActMul

/-!
# Lemma 15.68 for the dual leg: the action of the object of `J′` at the junction of the doubled wire `V Vᵛ`

In the dual set-up the leg is `Vᵛ`, and the doubled wire of the dual leg is our `V Vᵛ`. A fine class acts on the
dual leg by the transpose of its matrix on `V`, so a coordinate `w` of `𝖢′` (the loops in the order of `J′`) has the
matrix `ŵ′ = ŵᵀ` on the dual leg (`dualLoopHat`). The action of a vector of the object at the junction is the
recipe of `â` with these matrices (`dualHatAct`): in our coordinates it is the transpose of `â`, the sum of the
actions `ŵ₁ ⊗ ŵ₂ᵀ` of the coordinates.

* `dualHatAct_eq_transpose`, `dualHatAct_eq_coord_sum`: the action is `âᵀ`, the sum of `ŵ₁ ⊗ ŵ₂ᵀ`;
* `dualHat_kron_mul`, `dualHatAct_pairsMul₀`: it is multiplicative for the product `m₀` of `J′`, the second factor
  acting first;
* `DualLoopsPassPsi`: the loops pass the lift `Λ′` of the dual set-up across `ψ′`, on `𝒩 ⊗ V`;
* `liftDualReadK_loopHat`, `liftDualReadK_dualHatAct`: then the loops pass the reads of `Λ′`.

Paper: Lemma 15.68; Lemma 15.17(a); Lemma 15.61.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Hat

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]

/-- **The matrix of a coordinate of `𝖢′` on the dual leg**: `ŵ′ = ŵᵀ`, a fine class acting on `Vᵛ` by the transpose
of its matrix on `V`. -/
def dualLoopHat (w : stringWire d (loopWord false)) : Matrix (Fin q) (Fin q) ℂ :=
  (loopHat d false w)ᵀ

/-- **The action `a′` of a vector of the object of `J′` at the junction of the doubled wire of the dual leg**
(Lemma 15.68 for the dual leg): the recipe of `â` with the matrices `ŵ′` of the dual leg, each coordinate `w₁ ⊗ w₂`
acting on `V Vᵛ` by `ŵ₁′` from the right on the first letter and `ŵ₂′` from the left on the second. -/
def dualHatAct (ι : Matrix (stringWire d (pairWord false)) Xo ℂ) (x : Xo) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun o i => ∑ z, ι z x * dualLoopHat d (pairSplit d false z).1 i.1 o.1 *
    dualLoopHat d (pairSplit d false z).2 o.2 i.2

/-- **`a′` is the transpose of the action of the pairs**: `a′(x) = â(x)ᵀ`. -/
theorem dualHatAct_eq_transpose (ι : Matrix (stringWire d (pairWord false)) Xo ℂ) (x : Xo) :
    dualHatAct d ι x = (pairHatAct d false ι x)ᵀ := by
  ext o i
  simp only [dualHatAct, dualLoopHat, pairHatAct, Matrix.of_apply, Matrix.transpose_apply]

/-- **`a′` is the sum of the actions of the coordinates**: `a′(x) = Σ_t ι(t, x) ŵ₁(t) ⊗ ŵ₂(t)ᵀ`. -/
theorem dualHatAct_eq_coord_sum (ι : Matrix (stringWire d (pairWord false)) Xo ℂ) (x : Xo) :
    dualHatAct d ι x =
      ∑ t, ι t x • (loopHat d false (pairSplit d false t).1 ⊗ₖ (loopHat d false (pairSplit d false t).2)ᵀ) := by
  rw [dualHatAct_eq_transpose, pairHatAct_eq_coord_sum, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.transpose_smul]
  congr 1

/-- The transpose of a Kronecker product is the Kronecker product of the transposes. -/
theorem kronecker_transpose_hat {m n p r : Type} (A : Matrix m n ℂ) (B : Matrix p r ℂ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := by
  ext a c
  simp [Matrix.kroneckerMap_apply, Matrix.transpose_apply]

/-- **The products of the actions of the coordinates on the dual leg** (the transpose of `hat_kron_mul`):
`(ŵ' ⊗ eᵀ)(ŵ₁(t) ⊗ ŵ₂(t)ᵀ) = Σ_y m(y₁; w', t₁) m(y₂; t₂, e) ŵ₁(y) ⊗ ŵ₂(y)ᵀ`. -/
theorem dualHat_kron_mul (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL)
    (t : stringWire d (pairWord false)) (w' e : stringWire d (loopWord false)) :
    (loopHat d false w' ⊗ₖ (loopHat d false e)ᵀ) *
        (loopHat d false (pairSplit d false t).1 ⊗ₖ (loopHat d false (pairSplit d false t).2)ᵀ) =
      ∑ y, (loopMul d false (pairSplit d false y).1 (w', (pairSplit d false t).1) *
          loopMul d false (pairSplit d false y).2 ((pairSplit d false t).2, e)) •
        (loopHat d false (pairSplit d false y).1 ⊗ₖ (loopHat d false (pairSplit d false y).2)ᵀ) := by
  have h := congrArg Matrix.transpose (hat_kron_mul d F G false t w' e)
  simp only [Matrix.transpose_mul, kronecker_transpose_hat, Matrix.transpose_transpose, Matrix.transpose_sum,
    Matrix.transpose_smul] at h
  exact h

/-- **`a′` carries the product of `J′` to the product of the actions** (Lemma 15.68 for the dual leg, the transpose of
`pairHatAct_pairsMul₀`): `Σ_x m₀(x; k, x') a′(x) = Σ_{x, z, w'} ι(z, x') c((w', x), (k, z₁)) (ŵ' ⊗ ŵ₂(z)ᵀ) a′(x)`,
the actions of the coordinates now multiplying `a′` from the left. -/
theorem dualHatAct_pairsMul₀ (F : MaskedDoubleHadamardForm CR) (G : MaskedDoubleHadamardForm CL)
    {ι : Matrix (stringWire d (pairWord false)) Xo ℂ} (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d false)
    (k x' : Xo) :
    ∑ x, pairsMul₀ d false ι x (k, x') • dualHatAct d ι x =
      ∑ x, ∑ z, ∑ w', (ι z x' * (((1 : Matrix (stringWire d (loopWord false)) (stringWire d (loopWord false)) ℂ) ⊗ₖ
          ιᴴ) * stringCross d (pairWord false) (loopWord false) *
          (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord false)) (stringWire d (loopWord false)) ℂ)))
          (w', x) (k, (pairSplit d false z).1)) •
        ((loopHat d false w' ⊗ₖ (loopHat d false (pairSplit d false z).2)ᵀ) * dualHatAct d ι x) := by
  have h := congrArg Matrix.transpose (pairHatAct_pairsMul₀ d F G false hι hp k x')
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_mul, kronecker_transpose_hat,
    Matrix.transpose_transpose] at h
  simp only [dualHatAct_eq_transpose]
  exact h

end Hat

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} {M : pair.ShoreMatrices C finite S.charts}
  (d : FineCodeData M.X S.charts.right S.charts.left)
  {K' : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q}
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix (((shoreFamily M).Tup bundleSort × strType q (padded T)) × Xo)
    (Xo × ((shoreFamily M).Tup bundleSort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Vd" => strType q [false]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]

/-- **The read of the lift of the dual set-up**: `T′_{l, x}(c, p) = Σ_g ψ̃′((g, c), x; l, p)`, the lift carried past
the first letter of the doubled wire of the dual leg by `ψ′`, the lists read by `𝟙^*`, at the letter `x`. -/
def liftDualReadK (Λ' : LiftAt K' bundleSort pc Xo cX) (l : Λ'.L) (x : Xo) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun c p => ∑ g : G, (Λ'.ψ * freeR (F := shoreFamily M) Vd Λ'.bim.r) ((g, (c, ())), x) (l, (p, ()))

/-- **The loops pass the lift of the dual set-up across `ψ′`** (Lemma 15.68 for the dual leg): on `𝒩 ⊗ V`, the first
letter of the doubled wire of the dual leg, the right action `ρ(ŵ′)` of a coordinate of `𝖢′` after `ψ′` is `ψ′`
after letting the coordinate pass the object by `c`, `ψ′_a (1 ⊗ ρ(ŵ′)) = Σ_{k, w'} c((w', a), (k, w)) ρ(ŵ'′) ψ′_k`. -/
def DualLoopsPassPsi (Λ' : LiftAt K' bundleSort pc Xo cX)
    (cross : Matrix (stringWire d (loopWord false) × Xo) (Xo × stringWire d (loopWord false)) ℂ) : Prop :=
  ∀ (w : stringWire d (loopWord false)) (a : Xo),
    psiRowOf Λ'.ψ a * ((1 : Matrix Λ'.L Λ'.L ℂ) ⊗ₖ (vdualAct (dualLoopHat d w) : Matrix Gh Gh ℂ)) =
      ∑ k, ∑ w', passageBlock cross a k w' w • ((vdualAct (dualLoopHat d w') : Matrix Gh Gh ℂ) * psiRowOf Λ'.ψ k)

/-- The right action of a matrix on the letter `Vᵛ` passes the free module on the right of the lift of the dual
set-up. -/
theorem vdualAct_freeR_K (Λ' : LiftAt K' bundleSort pc Xo cX) (A : Matrix (Fin q) (Fin q) ℂ) :
    ((1 : Matrix Λ'.L Λ'.L ℂ) ⊗ₖ (vdualAct A : Matrix Gh Gh ℂ)) * freeR (F := shoreFamily M) Vd Λ'.bim.r =
      freeR (F := shoreFamily M) Vd Λ'.bim.r *
        ((1 : Matrix Λ'.L Λ'.L ℂ) ⊗ₖ Matrix.of fun (e p : Vd) => A p.1 e.1) := by
  rw [freeR, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, vdualAct_insH]

/-- **The loops pass the reads of the lift of the dual set-up** (Lemma 15.68 for the dual leg):
`T′_{h, x} ŵ = Σ_{k, w'} c((w', x), (k, w)) ŵ' T′_{h, k}`. -/
theorem liftDualReadK_loopHat (Λ' : LiftAt K' bundleSort pc Xo cX)
    {cross : Matrix (stringWire d (loopWord false) × Xo) (Xo × stringWire d (loopWord false)) ℂ}
    (hpass : DualLoopsPassPsi d Λ' cross) (w : stringWire d (loopWord false)) (h : Λ'.L) (x : Xo) :
    liftDualReadK Λ' h x * loopHat d false w =
      ∑ k, ∑ w', passageBlock cross x k w' w • (loopHat d false w' * liftDualReadK Λ' h k) := by
  have key := congrArg (· * freeR (F := shoreFamily M) Vd Λ'.bim.r) (hpass w x)
  simp only [Matrix.sum_mul, Matrix.smul_mul] at key
  rw [Matrix.mul_assoc, vdualAct_freeR_K, ← Matrix.mul_assoc] at key
  simp only [Matrix.mul_assoc (vdualAct _)] at key
  ext c p
  have kE := fun g : G => congrFun (congrFun key (g, (c, ()))) (h, (p, ()))
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at kE
  have sVd : ∀ f : Vd → ℂ, ∑ e, f e = ∑ e : Fin q, f (e, ()) := fun f =>
    Fintype.sum_equiv (Equiv.prodPUnit (Fin q)) _ _ fun _ => rfl
  have E1 : ∀ (N : Matrix Gh (Λ'.L × Vd) ℂ) (k₀ : Gh),
      (N * ((1 : Matrix Λ'.L Λ'.L ℂ) ⊗ₖ Matrix.of fun (e p : Vd) => dualLoopHat d w p.1 e.1)) k₀ (h, (p, ())) =
        ∑ e : Fin q, N k₀ (h, (e, ())) * loopHat d false w e p := by
    intro N k₀
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single h]
    · rw [sVd]; simp [dualLoopHat]
    · intro l _ hl; exact Finset.sum_eq_zero fun e _ => by simp [Matrix.one_apply, hl]
    · simp
  have E2 : ∀ (w' : stringWire d (loopWord false)) (N : Matrix Gh (Λ'.L × Vd) ℂ) (g : G),
      ((vdualAct (dualLoopHat d w') : Matrix Gh Gh ℂ) * N) (g, (c, ())) (h, (p, ())) =
        ∑ i : Fin q, loopHat d false w' c i * N (g, (i, ())) (h, (p, ())) := by
    intro w' N g
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single g]
    · rw [sVd]; simp [vdualAct, dualLoopHat]
    · intro g' _ hg; exact Finset.sum_eq_zero fun e _ => by simp [vdualAct, Ne.symm hg]
    · simp
  simp only [E1, E2] at kE
  calc (liftDualReadK Λ' h x * loopHat d false w) c p
      = ∑ g : G, ∑ e : Fin q, (Λ'.ψ * freeR (F := shoreFamily M) Vd Λ'.bim.r) ((g, (c, ())), x) (h, (e, ())) *
          loopHat d false w e p := by
        simp only [Matrix.mul_apply, liftDualReadK, Matrix.of_apply, Finset.sum_mul]
        exact Finset.sum_comm
    _ = ∑ g : G, ∑ k, ∑ w', passageBlock cross x k w' w *
          ∑ i : Fin q, loopHat d false w' c i *
            (Λ'.ψ * freeR (F := shoreFamily M) Vd Λ'.bim.r) ((g, (i, ())), k) (h, (p, ())) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        have k1 := kE g
        simp only [psiRowOf, Matrix.mul_apply, Matrix.of_apply] at k1 ⊢
        exact k1
    _ = _ := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          liftDualReadK, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun w' _ => ?_
        refine Finset.sum_comm.trans ?_
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring

/-- **The reads of the lift of the dual set-up pass the action `a′`** (Lemma 15.68 for the dual leg):
`(T′_{h, x} ⊗ 1) a′(x') = Σ_{k, z, w'} ι(z, x') c((w', x), (k, z₁)) (ŵ' ⊗ ŵ₂(z)ᵀ) (T′_{h, k} ⊗ 1)`. -/
theorem liftDualReadK_dualHatAct (Λ' : LiftAt K' bundleSort pc Xo cX)
    {cross : Matrix (stringWire d (loopWord false) × Xo) (Xo × stringWire d (loopWord false)) ℂ}
    (hpass : DualLoopsPassPsi d Λ' cross) (ι : Matrix (stringWire d (pairWord false)) Xo ℂ) (h : Λ'.L) (x x' : Xo) :
    (liftDualReadK Λ' h x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * dualHatAct d ι x' =
      ∑ k, ∑ z, ∑ w', (ι z x' * passageBlock cross x k w' (pairSplit d false z).1) •
        ((loopHat d false w' ⊗ₖ (loopHat d false (pairSplit d false z).2)ᵀ) *
          (liftDualReadK Λ' h k ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) := by
  rw [dualHatAct_eq_coord_sum, Matrix.mul_sum]
  simp only [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    liftDualReadK_loopHat d Λ' hpass _ h x, ← sum_kron_const, Matrix.smul_kronecker, Matrix.mul_one,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

end Lift

end SymPlGH.Paper.Section15Steps
