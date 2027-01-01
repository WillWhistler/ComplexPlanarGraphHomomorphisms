module

public import SymPlGH.Paper.Section15PiecesT2_1572TpLift
public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftPassCore
public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd

/-!
# Lemma 15.75 (T2a): the transport through one piece is passed by every lift

At the family of Lemma 15.67(a), for a map `g` of the lifts and a piece `Y`, every lift `Z^♮` passes `Ψ`, the
closure of `Ψ` by the cup and the cap, and so the transport `cl_Y(Ψ)`: by the Yang–Baxter relation of `Z`, the bundle
and the doubled wire, the passage of `g` and of the piece, and the passage of the cup.

* `strand_yb`: the Yang–Baxter relation of a lift `Z`, a bundle and the doubled wire, read on the strands;
* `strand_cupPass`: the strand of `Z` passes the cup of the doubled wire beside a bundle;
* `piecePsi_liftPasses`, `tpCup_liftPasses`: **every lift passes `Ψ` and its closure**;
* `pieceTransport_passed`: **the transport is passed by every lift** (the fourth condition of a map of the lifts).

Paper: Lemma 15.75 (T2a), the proof, *the transport through one piece*; Lemma 15.57; Lemma 15.76, (15.arcpass).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρD" Z:max => bundlePassB M xfer roots conj keep positive d Z [false, true]

set_option quotPrecheck false in
set_option hygiene false in
local notation "KX" Z:max B:max => bundleCross M xfer roots conj keep positive d Z B

theorem tpSum3_rev {α β γ M' : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M']
    (f : α → β → γ → M') : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [actPass_sum3_rot]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

include lxfer in
/-- **The Yang–Baxter relation of a lift `Z`, a bundle `X̲` and the doubled wire**, on the strands: passing `Z` through
`Vᵛ V ⊗ X̲` after `R̲_{X,Vᵛ V}` is `R̲_{X,Vᵛ V}` after passing `Z` through `X̲ ⊗ Vᵛ V`. -/
theorem strand_yb (B Z : LiftObj M xfer roots conj keep positive d hpc) :
    successiveCarrierPassage (ρD Z) (KX Z B) * ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ ρD B) =
      (ρD B ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * successiveCarrierPassage (KX Z B) (ρD Z) := by
  set C := bundleCross M xfer roots conj keep positive d B Z
  have hK : KX Z B = Cᴴ := Corner.bundleCross_eq_conjTranspose M xfer roots conj keep positive d Z B lxfer
  have hC := Corner.bundleCross_unitary M xfer roots conj keep positive d B Z lxfer
  have hyb : (ρD Z ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
        (Equiv.prodAssoc DW Z.L B.L).symm (Equiv.prodAssoc Z.L DW B.L).symm *
      ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ ρD B) *
      (C ⊗ₖ (1 : Matrix DW DW ℂ)).submatrix (Equiv.prodAssoc Z.L B.L DW).symm (Equiv.prodAssoc B.L Z.L DW).symm =
    ((1 : Matrix DW DW ℂ) ⊗ₖ C) *
      (ρD B ⊗ₖ (1 : Matrix Z.L Z.L ℂ)).submatrix (Equiv.prodAssoc DW B.L Z.L).symm (Equiv.prodAssoc B.L DW Z.L).symm *
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ ρD Z) := bundle_yb M xfer roots conj keep positive d B Z lxfer [false, true]
  set X := (ρD Z ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix
        (Equiv.prodAssoc DW Z.L B.L).symm (Equiv.prodAssoc Z.L DW B.L).symm * ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ ρD B)
  set Y := (ρD B ⊗ₖ (1 : Matrix Z.L Z.L ℂ)).submatrix (Equiv.prodAssoc DW B.L Z.L).symm
      (Equiv.prodAssoc B.L DW Z.L).symm * ((1 : Matrix B.L B.L ℂ) ⊗ₖ ρD Z)
  have h1 : (C ⊗ₖ (1 : Matrix DW DW ℂ)).submatrix (Equiv.prodAssoc Z.L B.L DW).symm (Equiv.prodAssoc B.L Z.L DW).symm *
      (Cᴴ ⊗ₖ (1 : Matrix DW DW ℂ)).submatrix (Equiv.prodAssoc B.L Z.L DW).symm (Equiv.prodAssoc Z.L B.L DW).symm = 1 := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hC.2, Matrix.mul_one, Matrix.one_kronecker_one,
      Matrix.submatrix_one_equiv]
  have h2 : ((1 : Matrix DW DW ℂ) ⊗ₖ Cᴴ) * ((1 : Matrix DW DW ℂ) ⊗ₖ C) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hC.1, Matrix.mul_one, Matrix.one_kronecker_one]
  have hX : ((1 : Matrix DW DW ℂ) ⊗ₖ Cᴴ) * X =
      Y * (Cᴴ ⊗ₖ (1 : Matrix DW DW ℂ)).submatrix (Equiv.prodAssoc B.L Z.L DW).symm (Equiv.prodAssoc Z.L B.L DW).symm := by
    calc ((1 : Matrix DW DW ℂ) ⊗ₖ Cᴴ) * X
        = ((1 : Matrix DW DW ℂ) ⊗ₖ Cᴴ) * (X * (C ⊗ₖ (1 : Matrix DW DW ℂ)).submatrix (Equiv.prodAssoc Z.L B.L DW).symm
            (Equiv.prodAssoc B.L Z.L DW).symm) * (Cᴴ ⊗ₖ (1 : Matrix DW DW ℂ)).submatrix
            (Equiv.prodAssoc B.L Z.L DW).symm (Equiv.prodAssoc Z.L B.L DW).symm := by
          rw [Matrix.mul_assoc _ (X * _), Matrix.mul_assoc X, h1, Matrix.mul_one]
      _ = _ := by
          have hyb' : X * (C ⊗ₖ (1 : Matrix DW DW ℂ)).submatrix (Equiv.prodAssoc Z.L B.L DW).symm
              (Equiv.prodAssoc B.L Z.L DW).symm = ((1 : Matrix DW DW ℂ) ⊗ₖ C) * Y := by
            rw [hyb, Matrix.mul_assoc]
          rw [hyb', ← Matrix.mul_assoc ((1 : Matrix DW DW ℂ) ⊗ₖ Cᴴ), h2, Matrix.one_mul]
  rw [hK]
  ext ⟨⟨t, b⟩, z⟩ ⟨z₀, ⟨b₀, t₀⟩⟩
  have e := congrFun (congrFun hX (t, (b, z))) (z₀, (b₀, t₀))
  simp only [X, Y, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, successiveCarrierPassage_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum] at e ⊢
  refine Eq.trans ?_ (e.trans ?_)
  · rw [tpSum3_rev]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

include lxfer in
/-- **The strand of a lift passes the cup of the doubled wire**, in coordinates:
`Σ_{s', z₁} R̲(s₁, z₁; z₀, σ s') R̲(s₂, z₂; z₁, s') = [s₁ = σ s₂] [z₂ = z₀]`. -/
theorem strand_cupId (Z : LiftObj M xfer roots conj keep positive d hpc) (s₁ s₂ : DW) (z₂ z₀ : Z.L) :
    ∑ s', ∑ z₁, (ρD Z) (s₁, z₁) (z₀, dwSwap s') * (ρD Z) (s₂, z₂) (z₁, s') =
      if s₁ = dwSwap s₂ ∧ z₂ = z₀ then 1 else 0 := by
  obtain ⟨y₁, y₂, ⟨⟩⟩ := s₁
  obtain ⟨y₃, y₄, ⟨⟩⟩ := s₂
  have e := congrFun (bundle_fixes_doubledCup M xfer roots conj keep positive d lxfer hpc Z z₂ z₀) (y₁, y₂, y₃, y₄, ())
  have hsum4 : ∀ f : strType q (doubledWord 2) → ℂ, ∑ x, f x = ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, f (x₁, x₂, x₃, x₄, ()) := by
    intro f
    change ∑ x : Fin q × (Fin q × (Fin q × (Fin q × Unit))), f x = _
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  have hsplit : ∀ x₁ x₂ x₃ x₄ : Fin q,
      passageBlock (bundlePassB M xfer roots conj keep positive d Z (doubledWord 2)) z₂ z₀ (y₁, y₂, y₃, y₄, ())
        (x₁, x₂, x₃, x₄, ()) =
      ∑ h, (ρD Z) ((y₁, y₂, ()), h) (z₀, (x₁, x₂, ())) * (ρD Z) ((y₃, y₄, ()), z₂) (h, (x₃, x₄, ())) :=
    fun x₁ x₂ x₃ x₄ => bundle_append_block M xfer roots conj keep positive d hpc Z [false, true] [false, true] z₂ z₀
      (y₁, y₂, y₃, y₄, ()) (x₁, x₂, x₃, x₄, ())
  simp only [Matrix.mulVec, dotProduct] at e
  rw [hsum4] at e
  simp only [hsplit, doubledCup, Matrix.of_apply] at e
  simp only [mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero] at e
  have hsum2 : ∀ f : DW → ℂ, ∑ x, f x = ∑ x₁, ∑ x₂, f (x₁, x₂, ()) := by
    intro f
    change ∑ x : Fin q × (Fin q × Unit), f x = _
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  rw [hsum2]
  simp only [dwSwap, Equiv.coe_fn_mk]
  rw [Finset.sum_comm, e]
  by_cases h1 : y₁ = y₄ <;> by_cases h2 : y₂ = y₃ <;> by_cases h3 : z₂ = z₀ <;> simp [h1, h2, h3] <;>
    intro h <;> first | exact h1 (congrArg (fun p : DW => p.1) h) | exact h2 (congrArg (fun p : DW => p.2.1) h)

/-- The cup of the doubled wire beside a bundle, on the strands: `x ↦ Σ_s σ(s) ⊗ s ⊗ x`. -/
def cupStrand (X : Type) [DecidableEq X] : Matrix (DW × (DW × X)) X ℂ :=
  Matrix.of fun p x => if p.2.2 = x ∧ p.1 = dwSwap p.2.1 then 1 else 0

include lxfer in
/-- **The strand of a lift passes the cup of the doubled wire beside a bundle.** -/
theorem strand_cupPass (B Z : LiftObj M xfer roots conj keep positive d hpc) :
    successiveCarrierPassage (ρD Z) (successiveCarrierPassage (ρD Z) (KX Z B)) *
        ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ cupStrand (q := q) B.L) =
      (cupStrand (q := q) B.L ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * KX Z B := by
  ext ⟨⟨s₁, s₂, b⟩, z⟩ ⟨z₀, b₀⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, successiveCarrierPassage_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, cupStrand, Matrix.of_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_eq_single z₀ (fun x _ hx => by simp [hx]) (by simp)]
  simp only [if_true, sum2_ite_comp, Finset.mul_sum]
  rw [actPass_sum3_rot]
  simp only [← mul_assoc]
  simp only [← Finset.sum_mul]
  simp only [strand_cupId M xfer roots conj keep positive d lxfer hpc Z, ite_and, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

set_option quotPrecheck false in
set_option hygiene false in
local notation "cZ" Z:max => R.carrierPass (bundleJointCarrier lxfer Wc Z)

theorem liftStrandPass_conjTranspose' {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (ρ : Matrix (V × U) (U × V) ℂ) :
    liftStrandPass (k := k) ρᴴ = (liftStrandPass (k := k) ρ)ᴴ := by
  unfold liftStrandPass
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

include lxfer in
theorem crossZ_unitary (B Z : LiftObj M xfer roots conj keep positive d hpc) :
    (KX Z B)ᴴ * KX Z B = 1 ∧ KX Z B * (KX Z B)ᴴ = 1 :=
  Corner.bundleCross_unitary M xfer roots conj keep positive d Z B lxfer

include lxfer in
/-- **A map of the lifts is passed by every lift**, in the form of (15.arcpass): `R_{Z,X′}(1_Z ⊗_𝒩 g) = (g ⊗ 1) R_{Z,X}`. -/
theorem liftPasses_of_isLiftMap {B B' : LiftObj M xfer roots conj keep positive d hpc}
    {g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ} (hg : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g)
    (Z : LiftObj M xfer roots conj keep positive d hpc) :
    LiftPasses (cZ Z) (KX Z B') (KX Z B) g := by
  have h4 := hg.2.2.2 Z
  have hK : ∀ Bx : LiftObj M xfer roots conj keep positive d hpc, KX Z Bx =
      (bundleCross M xfer roots conj keep positive d Bx Z)ᴴ := fun Bx =>
    Corner.bundleCross_eq_conjTranspose M xfer roots conj keep positive d Z Bx lxfer
  have uB := liftStrandPass_unitary (k := k) _ (Corner.bundleCross_unitary M xfer roots conj keep positive d B Z lxfer).1
    (Corner.bundleCross_unitary M xfer roots conj keep positive d B Z lxfer).2
  have uB' := liftStrandPass_unitary (k := k) _ (Corner.bundleCross_unitary M xfer roots conj keep positive d B' Z lxfer).1
    (Corner.bundleCross_unitary M xfer roots conj keep positive d B' Z lxfer).2
  unfold LiftPasses
  rw [hK, hK, liftStrandPass_conjTranspose', liftStrandPass_conjTranspose']
  set L := liftStrandPass (k := k) (bundleCross M xfer roots conj keep positive d B Z)
  set L' := liftStrandPass (k := k) (bundleCross M xfer roots conj keep positive d B' Z)
  change L' * (g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) = passOver (cZ Z) g * L at h4
  calc L'ᴴ * passOver (cZ Z) g = L'ᴴ * (passOver (cZ Z) g * L) * Lᴴ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, uB.2, Matrix.mul_one]
    _ = (g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * Lᴴ := by
        rw [← h4, ← Matrix.mul_assoc, uB'.1, Matrix.one_mul]

include lxfer in
/-- **The field `4` of a map of the lifts from the form of (15.arcpass).** -/
theorem passed_of_liftPasses {B B' : LiftObj M xfer roots conj keep positive d hpc}
    {g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ} (Z : LiftObj M xfer roots conj keep positive d hpc)
    (h : LiftPasses (cZ Z) (KX Z B') (KX Z B) g) :
    liftPass M xfer roots conj keep positive d hpc (k := k) B' Z * (g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (bundleJointCarrier lxfer Wc Z) g *
        liftPass M xfer roots conj keep positive d hpc (k := k) B Z := by
  have hK : ∀ Bx : LiftObj M xfer roots conj keep positive d hpc, KX Z Bx =
      (bundleCross M xfer roots conj keep positive d Bx Z)ᴴ := fun Bx =>
    Corner.bundleCross_eq_conjTranspose M xfer roots conj keep positive d Z Bx lxfer
  have uB := liftStrandPass_unitary (k := k) _ (Corner.bundleCross_unitary M xfer roots conj keep positive d B Z lxfer).1
    (Corner.bundleCross_unitary M xfer roots conj keep positive d B Z lxfer).2
  have uB' := liftStrandPass_unitary (k := k) _ (Corner.bundleCross_unitary M xfer roots conj keep positive d B' Z lxfer).1
    (Corner.bundleCross_unitary M xfer roots conj keep positive d B' Z lxfer).2
  unfold LiftPasses at h
  rw [hK, hK, liftStrandPass_conjTranspose', liftStrandPass_conjTranspose'] at h
  set L := liftStrandPass (k := k) (bundleCross M xfer roots conj keep positive d B Z)
  set L' := liftStrandPass (k := k) (bundleCross M xfer roots conj keep positive d B' Z)
  change L' * (g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) = passOver (cZ Z) g * L
  calc L' * (g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) = L' * ((g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) * Lᴴ) * L := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, uB.1, Matrix.mul_one]
    _ = passOver (cZ Z) g * L := by
        rw [← h, ← Matrix.mul_assoc, uB'.2, Matrix.one_mul]

theorem succ_unitary {U X Y : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {l : Matrix (X × U) (U × X) ℂ} {r : Matrix (Y × U) (U × Y) ℂ}
    (hl : lᴴ * l = 1 ∧ l * lᴴ = 1) (hr : rᴴ * r = 1 ∧ r * rᴴ = 1) :
    (successiveCarrierPassage l r)ᴴ * successiveCarrierPassage l r = 1 ∧
      successiveCarrierPassage l r * (successiveCarrierPassage l r)ᴴ = 1 :=
  successiveCarrierPassage_unitary l r hl.1 hl.2 hr.1 hr.2

variable {B B' : LiftObj M xfer roots conj keep positive d hpc}

/-- **Every lift passes the piece placed after a bundle.** -/
theorem liftPieceProj_liftPasses (Z : LiftObj M xfer roots conj keep positive d hpc) (x : Cs.X pieceSort) :
    LiftPasses (cZ Z) (successiveCarrierPassage (KX Z B) (ρD Z)) (successiveCarrierPassage (KX Z B) (ρD Z))
      ((liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x).submatrix
        (Equiv.prodAssoc (Fin k) B.L DW).symm (Equiv.prodAssoc (Fin k) B.L DW).symm) := by
  have hHom := carrierPass_mul_of_hom R (bundleCross_jointHom M xfer roots conj keep positive d lxfer hpc Z B)
  rw [carrierPass_tensor, carrierPass_tensor, ← passComp_eq_successive, ← passComp_eq_successive] at hHom
  exact LiftPasses.cons (R.carrierPass_unitary _) (R.carrierPass_unitary _) hHom
    (pieceProj_arcPassLift M xfer roots conj keep positive d lxfer hpc R (κ := Unit) () x Z)

/-- **Every lift passes the passage of a bundle through the doubled wire** (the Yang–Baxter relation). -/
theorem liftDoubledPass_liftPasses (Z : LiftObj M xfer roots conj keep positive d hpc) :
    LiftPasses (cZ Z) (successiveCarrierPassage (ρD Z) (KX Z B)) (successiveCarrierPassage (KX Z B) (ρD Z))
      ((liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B).submatrix
        (Equiv.prodAssoc (Fin k) DW B.L).symm (Equiv.prodAssoc (Fin k) B.L DW).symm) := by
  have e : (liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B).submatrix
      (Equiv.prodAssoc (Fin k) DW B.L).symm (Equiv.prodAssoc (Fin k) B.L DW).symm =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρD B := by
    ext ⟨i, t, b⟩ ⟨i', b', t'⟩
    rfl
  rw [e]
  exact LiftPasses.oneKron (R.carrierPass_unitary _).1 (strand_yb M xfer roots conj keep positive d lxfer hpc B Z)

/-- **Every lift passes the passage of a lift through a piece.** -/
theorem piecePass_liftPasses (Z : LiftObj M xfer roots conj keep positive d hpc) (x : Cs.X pieceSort) :
    LiftPasses (cZ Z) (successiveCarrierPassage (ρD Z) (KX Z B)) (successiveCarrierPassage (KX Z B) (ρD Z))
      ((piecePass M xfer roots conj keep positive d lxfer hpc R B x).submatrix
        (Equiv.prodAssoc (Fin k) DW B.L).symm (Equiv.prodAssoc (Fin k) B.L DW).symm) := by
  have e : (piecePass M xfer roots conj keep positive d lxfer hpc R B x).submatrix
      (Equiv.prodAssoc (Fin k) DW B.L).symm (Equiv.prodAssoc (Fin k) B.L DW).symm =
      (liftDoubledPass M xfer roots conj keep positive d hpc (k := k) B).submatrix
        (Equiv.prodAssoc (Fin k) DW B.L).symm (Equiv.prodAssoc (Fin k) B.L DW).symm *
      (liftPieceProj M xfer roots conj keep positive d lxfer hpc R B x).submatrix
        (Equiv.prodAssoc (Fin k) B.L DW).symm (Equiv.prodAssoc (Fin k) B.L DW).symm := by
    rw [Matrix.submatrix_mul_equiv]
    rfl
  rw [e]
  exact (liftDoubledPass_liftPasses M xfer roots conj keep positive d lxfer hpc R Z).mul
    (R.carrierPass_unitary _).2 (liftPieceProj_liftPasses M xfer roots conj keep positive d lxfer hpc R Z x)

include lxfer in
theorem strands_unitary (Z Bx : LiftObj M xfer roots conj keep positive d hpc) :
    ((successiveCarrierPassage (ρD Z) (KX Z Bx))ᴴ * successiveCarrierPassage (ρD Z) (KX Z Bx) = 1 ∧
      successiveCarrierPassage (ρD Z) (KX Z Bx) * (successiveCarrierPassage (ρD Z) (KX Z Bx))ᴴ = 1) ∧
    ((successiveCarrierPassage (KX Z Bx) (ρD Z))ᴴ * successiveCarrierPassage (KX Z Bx) (ρD Z) = 1 ∧
      successiveCarrierPassage (KX Z Bx) (ρD Z) * (successiveCarrierPassage (KX Z Bx) (ρD Z))ᴴ = 1) :=
  ⟨succ_unitary (bundlePassB_unitary M xfer roots conj keep positive d Z [false, true])
      (crossZ_unitary M xfer roots conj keep positive d lxfer hpc Bx Z),
    succ_unitary (crossZ_unitary M xfer roots conj keep positive d lxfer hpc Bx Z)
      (bundlePassB_unitary M xfer roots conj keep positive d Z [false, true])⟩

include lxfer in
/-- **Every lift passes `Ψ = R_{X′,Y} (g ⊗ 1) R_{X,Y}^*`.** -/
theorem piecePsi_liftPasses (x : Cs.X pieceSort) {g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ}
    (hg : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g) (Z : LiftObj M xfer roots conj keep positive d hpc) :
    LiftPasses (cZ Z) (successiveCarrierPassage (ρD Z) (KX Z B')) (successiveCarrierPassage (ρD Z) (KX Z B))
      ((piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g).submatrix
        (Equiv.prodAssoc (Fin k) DW B'.L).symm (Equiv.prodAssoc (Fin k) DW B.L).symm) := by
  have hc := (R.carrierPass_unitary (bundleJointCarrier lxfer Wc Z)).2
  have h1 := piecePass_liftPasses M xfer roots conj keep positive d lxfer hpc R (B := B') Z x
  have h2 := (liftPasses_of_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R hg Z).head (ρD Z)
  have h3 := (piecePass_liftPasses M xfer roots conj keep positive d lxfer hpc R (B := B) Z x).adjoint
    (strands_unitary M xfer roots conj keep positive d lxfer hpc Z B).1
    (strands_unitary M xfer roots conj keep positive d lxfer hpc Z B).2
  have e : (piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g).submatrix
      (Equiv.prodAssoc (Fin k) DW B'.L).symm (Equiv.prodAssoc (Fin k) DW B.L).symm =
      (piecePass M xfer roots conj keep positive d lxfer hpc R B' x).submatrix
        (Equiv.prodAssoc (Fin k) DW B'.L).symm (Equiv.prodAssoc (Fin k) B'.L DW).symm *
      ((g ⊗ₖ (1 : Matrix DW DW ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
      ((piecePass M xfer roots conj keep positive d lxfer hpc R B x).submatrix
        (Equiv.prodAssoc (Fin k) DW B.L).symm (Equiv.prodAssoc (Fin k) B.L DW).symm)ᴴ := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl
  rw [e]
  exact (h1.mul hc h2).mul hc h3

/-- **Every lift passes the closure of `Ψ` by the cup and the cap.** -/
theorem tpCup_liftPasses (x : Cs.X pieceSort) {g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ}
    (hg : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g) (Z : LiftObj M xfer roots conj keep positive d hpc) :
    LiftPasses (cZ Z) (KX Z B') (KX Z B)
      (tpCup (R.carrierPass V₀) dwSwap (piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g)) := by
  have hc := (R.carrierPass_unitary (bundleJointCarrier lxfer Wc Z)).2
  have hP := (piecePsi_liftPasses M xfer roots conj keep positive d lxfer hpc hper R x hg Z).cons
    (R.carrierPass_unitary V₀) (R.carrierPass_unitary (bundleJointCarrier lxfer Wc Z))
    (passComp_bundle_hom M xfer roots conj keep positive d lxfer hpc Wc R Z)
  have hcup : ∀ Bx : LiftObj M xfer roots conj keep positive d hpc,
      LiftPasses (cZ Z) (successiveCarrierPassage (ρD Z) (successiveCarrierPassage (ρD Z) (KX Z Bx))) (KX Z Bx)
        ((cupBesideNum (k := k) dwSwap Bx.L).submatrix (Equiv.prodAssoc (Fin k) DW (DW × Bx.L)).symm id) := by
    intro Bx
    have e : (cupBesideNum (k := k) dwSwap Bx.L).submatrix (Equiv.prodAssoc (Fin k) DW (DW × Bx.L)).symm id =
        (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ cupStrand (q := q) Bx.L := by
      ext ⟨i, s₁, s₂, b⟩ ⟨i', b'⟩
      simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id, cupBesideNum, cupStrand, Matrix.of_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases h1 : i = i' <;> by_cases h2 : b = b' <;> by_cases h3 : s₁ = dwSwap s₂ <;> simp [h1, h2, h3]
    rw [e]
    exact LiftPasses.oneKron (R.carrierPass_unitary _).1 (strand_cupPass M xfer roots conj keep positive d lxfer hpc Bx Z)
  have hcap := (hcup B').adjoint
    (succ_unitary (bundlePassB_unitary M xfer roots conj keep positive d Z [false, true])
      (succ_unitary (bundlePassB_unitary M xfer roots conj keep positive d Z [false, true])
        (crossZ_unitary M xfer roots conj keep positive d lxfer hpc B' Z)))
    (crossZ_unitary M xfer roots conj keep positive d lxfer hpc B' Z)
  have e : tpCup (R.carrierPass V₀) dwSwap (piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g) =
      ((cupBesideNum (k := k) dwSwap B'.L).submatrix (Equiv.prodAssoc (Fin k) DW (DW × B'.L)).symm id)ᴴ *
        (passOver (R.carrierPass V₀) ((piecePsi M xfer roots conj keep positive d lxfer hpc R B B' x g).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)).submatrix
          (Equiv.prodAssoc (Fin k) DW (DW × B'.L)).symm (Equiv.prodAssoc (Fin k) DW (DW × B.L)).symm *
        ((cupBesideNum (k := k) dwSwap B.L).submatrix (Equiv.prodAssoc (Fin k) DW (DW × B.L)).symm id) := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl
  rw [e]
  exact (hcap.mul hc hP).mul hc (hcup B)

/-- **The transport through one piece is passed by every lift** (Lemma 15.75, the proof: the passages `R_{X,Y}`,
`R_{X′,Y}` by the Yang–Baxter relation, `g` by hypothesis, and the cup and the cap of the piece). -/
theorem pieceTransport_passed (x : Cs.X pieceSort) {g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ}
    (hg : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g) (Z : LiftObj M xfer roots conj keep positive d hpc) :
    liftPass M xfer roots conj keep positive d hpc (k := k) B' Z *
        (pieceTransport M xfer roots conj keep positive d lxfer hpc R B B' x g ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (bundleJointCarrier lxfer Wc Z)
          (pieceTransport M xfer roots conj keep positive d lxfer hpc R B B' x g) *
        liftPass M xfer roots conj keep positive d hpc (k := k) B Z := by
  rw [pieceTransport_eq_tpCup]
  exact passed_of_liftPasses M xfer roots conj keep positive d lxfer hpc R Z
    (tpCup_liftPasses M xfer roots conj keep positive d lxfer hpc hper R x hg Z)

end SymPlGH.Paper.Section15Steps
