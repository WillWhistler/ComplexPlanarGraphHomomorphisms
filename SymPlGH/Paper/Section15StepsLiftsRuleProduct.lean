module

public import SymPlGH.Paper.Section15StepsLiftsProductPassage

/-!
# Section 15.11, Lemma 15.43 (8b), rule (L2): the lift of a product

At a place of the distinguished classes, for a juxtaposition `X'' = X ⊗ X'` of objects of grade zero (by the unitary
`j`) and lifts `Y`, `Y'`, `Y''` of the three objects, the lift `U` of `j` identifies `X''^♮` with the product
`X^♮ ⊗_𝒩 X'^♮` of the lifts over `𝒩`: it is onto the product, carries the two actions, makes the passages through
every string letter by letter, and carries the paddings to those of the product (`rule_L2_product_shore`).

* `prodLift_passage`: `(1 ⊗ U) R_{X'', T} = (R_{X, T} ⊗ 1)(1 ⊗ R_{X', T}) (U ⊗ 1)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}

section Fixed

variable {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {Xo Xo' Xo'' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo'] [Fintype Xo'']
  [DecidableEq Xo'']
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cX'' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo'')
    (Xo'' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {j : Matrix (Xo × Xo') Xo'' ℂ}
  {Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX} {Y' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo' cX'} {Y'' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo'' cX''}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- The adjoint of `U` carries the left action of the product back to that of `X''^♮`. -/
theorem prodLift_adj_left (hpc : IsPlace M sort pc) (hj : JuxtPass cX cX' cX'' j) (η : G → ℂ) :
    (prodLift j Y Y' Y'')ᴴ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) =
      Y''.Λ.bim.l η * (prodLift j Y Y' Y'')ᴴ := by
  obtain ⟨θ, hθ⟩ := listLeft_star (shoreFamily M) sort η
  have hθ' : (listLeft (shoreFamily M) sort θ)ᴴ = listLeft (shoreFamily M) sort η := by
    rw [← hθ, conjTranspose_conjTranspose]
  have e₁ : (Y.Λ.bim.l θ)ᴴ = Y.Λ.bim.l η := Y.Λ.bim.l_adj θ η hθ'
  have e₂ : (Y''.Λ.bim.l θ)ᴴ = Y''.Λ.bim.l η := Y''.Λ.bim.l_adj θ η hθ'
  have k := congrArg conjTranspose (prodLift_left (Y := Y) (Y' := Y') (Y'' := Y'') hpc hj θ)
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, e₁, e₂] at k
  exact k.symm

/-- **`(1 ⊗ U) R_{X'', T} = (R_{X, T} ⊗ 1)(1 ⊗ R_{X', T}) (U ⊗ 1)`**: the passage of the juxtaposition is made
letter by letter. -/
theorem prodLift_passage (hpc : IsPlace M sort pc) (hj : JuxtPass cX cX' cX'' j) (T : List Bool) :
    (1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ prodLift j Y Y' Y'' * Y''.R T =
      passProd (Y.R T) (Y'.R T) * (prodLift j Y Y' Y'' ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
  obtain ⟨hP, hQ, hM, hH, -⟩ := isPlace_legs hpc
  have hm : legSize M ≠ 0 := shore_size_ne_zero M
  set U := prodLift j Y Y' Y'' with hU
  set Rp := passProd (Y.R T) (Y'.R T) with hRp
  have hspec := prodLift_spec hpc hj Y Y' Y''
  rw [← hU] at hspec
  have hrange : U * Uᴴ = prodBal Y Y' := prodLift_range hpc hj
  set Rh := (1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Uᴴ * Rp *
    (U ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) with hRh
  -- the left action
  have hRhl : ∀ η, Rh * (Y''.Λ.bim.l η ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      (adjLeft (Y := strType q T) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Y''.Λ.L Y''.Λ.L ℂ)) * Rh := by
    intro η
    have e1 : U ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ) *
        (Y''.Λ.bim.l η ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
        ((Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
          (U ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, prodLift_left hpc hj η]
    rw [hRh, Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ Rp, hRp, prodPass_left,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← kron_one_comm]
    simp only [Matrix.mul_assoc]
  -- fixed by the product over `𝒩`
  have hRht : balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y''.Λ.bim.l * Rh =
      Rh := by
    have hb := balanceWith_hetero_right sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T))
      (fun η => Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) Y''.Λ.bim.l Uᴴ (fun η => prodLift_adj_left hpc hj η)
    rw [hRh, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hb, Matrix.mul_assoc _ _ Rp, hRp, prodPass_target]
  -- the paddings agree
  have hψ : Y''.Λ.ψ * (Uᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (1 : Matrix Gh Gh ℂ) ⊗ₖ jᴴ * (prodPsi Y Y' * (prodBal Y Y' ⊗ₖ (1 : Matrix Gh Gh ℂ))) := by
    have h1 : Y''.Λ.ψ = (1 : Matrix Gh Gh ℂ) ⊗ₖ jᴴ * (prodPsi Y Y' * (U ⊗ₖ (1 : Matrix Gh Gh ℂ))) := by
      rw [hspec.2, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hj.1, Matrix.one_kronecker_one,
        Matrix.one_mul]
    rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hrange]
  have hraw : rawPad Y''.Λ.ψ Rh Y''.Λ.φ = rawPad Y''.Λ.ψ (Y''.R T) Y''.Λ.φ := by
    have hc := rawPad_conj (Mt := Gm) (Ht := Gh) (prodPsi Y Y') (prodBal Y Y') Rp 1 (prodPhi Y Y')
    rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.one_mul, prodPass_bal] at hc
    rw [hRh, rawPad_conj, hψ, ← hspec.1, rawPad_objects, ← hc, rawPad_prod_juxt hP hj Y Y' T, rawPad_lift hP Y'' T]
  have hpad : padGen (padConc (shoreKindCharts M) sort T) Y''.Λ.ψ Y''.Λ.φ Rh =
      padGen (padConc (shoreKindCharts M) sort T) Y''.Λ.ψ Y''.Λ.φ (Y''.R T) := by
    unfold padGen
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, padA_eq_rawPad, ← Matrix.mul_assoc, padA_eq_rawPad, hraw]
  have hRhR : Rh = Y''.R T := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
      obtain ⟨lnum, rnum, hl, hr, -⟩ := hpc
      have hne : lnum ≠ rnum := fun e => by rw [e, hr] at hl; exact Bool.noConfusion hl
      refine ⟨N - 1, ?_⟩
      have h1 : lnum.val ≠ rnum.val := fun e => hne (Fin.ext e)
      have := lnum.isLt
      have := rnum.isLt
      omega
    exact liftMap_eq_of_padGen Y''.Λ (legSize M) (legSize M) (mul_ne_zero hm hm) hM hH T hRhl
      (Y''.isPass T).2.2.1 hRht (isLiftPassage_target_succ Y''.Λ (Y''.isPass T)) hpad
  rw [← hRhR, hRh, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hrange,
    hRp, prodPass_bal]

/-- **The lift of a product of maps on the paddings**: `(1 ⊗ (f^♮ ⊗ f'^♮)) φ_Π = φ_{Π₁} ((f ⊗ f') ⊗ 1)`. -/
theorem prodPhi_lift {Xo₁ Xo₁' : Type} [Fintype Xo₁] [DecidableEq Xo₁] [Fintype Xo₁'] [DecidableEq Xo₁']
    {cX₁ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo₁)
      (Xo₁ × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {cX₁' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo₁')
      (Xo₁' × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {Y₁ : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁ cX₁} {Y₁' : PlaceLift (M := M) (sort := sort) (pc := pc) Xo₁' cX₁'}
    {f : Matrix Xo₁ Xo ℂ} {f' : Matrix Xo₁' Xo' ℂ} {fl : Matrix Y₁.Λ.L Y.Λ.L ℂ}
    {fl' : Matrix Y₁'.Λ.L Y'.Λ.L ℂ} (hfl : IsLiftOf Y Y₁ f fl) (hfl' : IsLiftOf Y' Y₁' f' fl') :
    (1 : Matrix Gm Gm ℂ) ⊗ₖ (fl ⊗ₖ fl') * prodPhi Y Y' = prodPhi Y₁ Y₁' * ((f ⊗ₖ f') ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  have h₁ : ∀ k y, ∑ x, f x y • phiBlk Y₁.Λ.φ k x = ∑ l, fl k l • phiBlk Y.Λ.φ l y := fun k y => by
    rw [← phiBlk_mapX, ← phiBlk_mapL, hfl.2.1]
  have h₂ : ∀ k y, ∑ x, f' x y • phiBlk Y₁'.Λ.φ k x = ∑ l, fl' k l • phiBlk Y'.Λ.φ l y := fun k y => by
    rw [← phiBlk_mapX, ← phiBlk_mapL, hfl'.2.1]
  refine phiBlk_ext fun ⟨k, k'⟩ ⟨y, y'⟩ => ?_
  rw [phiBlk_mapL, phiBlk_mapX, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [phiBlk_prodPhi, Matrix.kroneckerMap_apply]
  have e₁ : ∑ x, ∑ x', (f x y * f' x' y') • (phiBlk Y₁.Λ.φ k x * phiBlk Y₁'.Λ.φ k' x') =
      (∑ x, f x y • phiBlk Y₁.Λ.φ k x) * ∑ x', f' x' y' • phiBlk Y₁'.Λ.φ k' x' := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e₂ : ∑ l, ∑ l', (fl k l * fl' k' l') • (phiBlk Y.Λ.φ l y * phiBlk Y'.Λ.φ l' y') =
      (∑ l, fl k l • phiBlk Y.Λ.φ l y) * ∑ l', fl' k' l' • phiBlk Y'.Λ.φ l' y' := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [e₁, e₂, h₁, h₂]

end Fixed

/-- **Rule (L2), the lift of a product** (Lemma 15.43): at a place of the distinguished classes, for every
juxtaposition `X'' = X ⊗ X'` of objects of grade zero and every three lifts, the lift of `j` identifies `X''^♮`
with `X^♮ ⊗_𝒩 X'^♮`. -/
theorem rule_L2_product_shore {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {X X' X'' : GradeZeroRange M d sort pc FP} (Y : Lifted X) (Y' : Lifted X') (Y'' : Lifted X'') :
    rule_L2_product Y Y' Y'' := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  intro j hj'
  have hj := hj'.juxtPass
  refine ⟨prodLift j Y Y' Y'', prodLift_iso hpc hj, prodLift_range hpc hj, fun η => prodLift_left hpc hj η,
    fun η => prodLift_right hpc hj η, fun T => ?_, prodLift_phi_pad hpc hj, prodLift_psi_pad hpc hj⟩
  rw [prodPass_eq]
  exact prodLift_passage hpc hj T

/-- **Rule (L2), the lift of a product of maps** (Lemma 15.43): at a place of the distinguished classes,
`(f ⊗ f')^♮ = f^♮ ⊗_𝒩 f'^♮`, read through the identifications `U`, `U₁` of the lifts of the juxtapositions with the
products of the lifts. -/
theorem rule_L2_tensor_shore {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    {X X' X'' X₁ X₁' X₁'' : GradeZeroRange M d sort pc FP} (Y : Lifted X) (Y' : Lifted X') (Y'' : Lifted X'')
    (Y₁ : Lifted X₁) (Y₁' : Lifted X₁') (Y₁'' : Lifted X₁'') : rule_L2_tensor Y Y' Y'' Y₁ Y₁' Y₁'' := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  intro j j₁ U U₁ f f' fl fl' Fl hj hj₁ hU hU₁ _ _ hfl hfl' hFl
  refine cancel_phi Y''.Λ.φ (legSize M) (shore_size_ne_zero M) (lift_ptrL_phi hpc Y'') ?_
  have hφU : (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ U * Y''.Λ.φ =
      prodPhi Y Y' * (j ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ)) := by
    have k := hU.2.2.2.2.2.1
    rw [← prodPhi_eq_kron] at k
    rw [← k, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hj.1, Matrix.one_kronecker_one,
      Matrix.mul_one]
  have hφU₁ : (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ U₁ * Y₁''.Λ.φ =
      prodPhi Y₁ Y₁' * (j₁ ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ)) := by
    have k := hU₁.2.2.2.2.2.1
    rw [← prodPhi_eq_kron] at k
    rw [← k, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hj₁.1, Matrix.one_kronecker_one,
      Matrix.mul_one]
  have e1 : (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ (U₁ * Fl) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ U₁) *
        ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ Fl) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have e2 : (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ ((fl ⊗ₖ fl') * U) =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ (fl ⊗ₖ fl')) *
        ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q [true])
        (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) ℂ) ⊗ₖ U) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [e1, e2, Matrix.mul_assoc, ← hFl.2.1, ← Matrix.mul_assoc, hφU₁, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, ← Matrix.mul_assoc j₁, ← Matrix.mul_assoc j₁, hj₁.2.1, Matrix.one_mul, Matrix.mul_assoc,
    hφU, ← Matrix.mul_assoc, prodPhi_lift hfl hfl', Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

end SymPlGH.Paper.Section15Steps
