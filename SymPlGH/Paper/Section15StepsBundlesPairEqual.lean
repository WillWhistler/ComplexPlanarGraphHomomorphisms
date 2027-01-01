module

public import SymPlGH.Paper.Section15StepsBundlesPairRealised
public import SymPlGH.Paper.Section15StepsBundlesEqualRealisable

/-!
# Section 15.11, Lemma 15.58: where the two pairs of labels are equal

For two bundles `X̲`, `Y̲` (`BundleData` `B`, `B'`), read in the product `X^♮₁ ⊗_{𝒪 ⊗ 𝒪'} Y^♮₂` of their lifts at the
first and at the second numbers of `𝒪 ⊗ 𝒪'` through `J_{X,Y}`, the projection `Δ` "the two pairs of labels are equal"
(a realisable central projection, `equalLabels`) cuts out of `X̲ ⊗ Y̲` the product `X^♮ ⊗_𝒪 Y^♮` of the two lifts at one
place: `J^* (r(Δ) ⊗ 1) J = Σ_q r(e_q) ⊗ l(e_q)` (proof of Lemma 15.58).

* `counit_of_unitAcross`: a unitary passage carrying the unit across carries the counit across;
* `pairJ_cut_core`: the cut of `J^* (r(c) ⊗ 1) J` by a central element with diagonal multiplication, as algebra;
* `Corner.bundle_equalLabels_cut`: **the part of `X̲ ⊗ Y̲` where the two pairs of labels are equal is
  `X^♮ ⊗_𝒪 Y^♮`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]

/-- **A unitary passage that carries the unit across carries the counit across**: `∑_j τ((y, j), (a, y')) = [y = y']`. -/
theorem counit_of_unitAcross (τ : Matrix (W × R) (R × W) ℂ) (hu : τᴴ * τ = 1) (h : UnitAcross τ) (y : W) (a : R)
    (y' : W) : ∑ j, τ (y, j) (a, y') = if y = y' then 1 else 0 := by
  set u : Matrix (W × R) Unit ℂ := Matrix.of fun p _ => if p.1 = y then 1 else 0 with hudef
  set v : Matrix (R × W) Unit ℂ := Matrix.of fun q _ => if q.2 = y then 1 else 0 with hvdef
  have hv : τ * v = u := by
    ext ⟨w, r⟩ k
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hvdef, hudef, of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact h w r y
  have key : uᴴ * τ = vᴴ := by rw [← hv, conjTranspose_mul, Matrix.mul_assoc, hu, Matrix.mul_one]
  have e := congrFun (congrFun key ()) (a, y')
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [hudef, hvdef, conjTranspose_apply, of_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at e
  simpa [eq_comm] using e

section Ones

variable {F : CodeFamily Bool} {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool) {Lx Ly : Type} [Fintype Lx]
  [DecidableEq Lx] [Fintype Ly] [DecidableEq Ly]

/-- `U_X` read on the inserted unit: `ι^* U_X (x ⊗ e_q) = P_q x`. -/
theorem onesIns_pairUR (r : (F.Tup (CodeFamily.appendSort t s) → ℂ) → Matrix (Lx × F.Tup t) (Lx × F.Tup t) ℂ)
    (rX : (F.Tup s → ℂ) → Matrix Lx Lx ℂ)
    (hUR : ∀ x o x' q, pairUR (CodeFamily.appendSort t s) r (pairOnesIns t Lx) (x, o) (x', q) =
      if o = (F.tupSplit t s q).2 then rX (Pi.single (F.tupSplit t s q).1 1) x x' else 0) :
    (pairOnesIns t Lx)ᴴ * pairUR (CodeFamily.appendSort t s) r (pairOnesIns t Lx) =
      Matrix.of fun x q => rX (Pi.single (F.tupSplit t s q.2).1 1) x q.1 := by
  have e : ∀ p x, (pairOnesIns t Lx : Matrix (Lx × F.Tup t) Lx ℂ) p x = if p.1 = x then 1 else 0 := fun _ _ => rfl
  ext x ⟨x', q⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, e, of_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hUR, Finset.sum_ite_eq', Finset.sum_ite_irrel,
    Finset.sum_const_zero]

/-- `U_Y` read on the inserted unit, through the counit of `τ`: `ι^* U_Y (e_q ⊗ y) = Q_q y`. -/
theorem onesIns_pairUL (l : (F.Tup (CodeFamily.appendSort s s) → ℂ) → Matrix (Ly × F.Tup s) (Ly × F.Tup s) ℂ)
    (τ : Matrix (Ly × F.Tup s) (F.Tup s × Ly) ℂ) (lY : (F.Tup s → ℂ) → Matrix Ly Ly ℂ) (hτ : τᴴ * τ = 1)
    (hu : UnitAcross τ)
    (hUL : ∀ p q y', pairUL (CodeFamily.appendSort s s) l (pairOnesIns s Ly) p (q, y') =
      (tauCol s τ (F.tupSplit s s q).1 * lY (Pi.single (F.tupSplit s s q).2 1)) p y') :
    (pairOnesIns s Ly)ᴴ * pairUL (CodeFamily.appendSort s s) l (pairOnesIns s Ly) =
      Matrix.of fun y q => lY (Pi.single (F.tupSplit s s q.1).2 1) y q.2 := by
  have e : ∀ p y, (pairOnesIns s Ly : Matrix (Ly × F.Tup s) Ly ℂ) p y = if p.1 = y then 1 else 0 := fun _ _ => rfl
  ext y ⟨q, y'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, e, of_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hUL, Finset.sum_ite_eq']
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  set a := (F.tupSplit s s q).1
  set L := lY (Pi.single (F.tupSplit s s q).2 1)
  calc ∑ j, (tauCol s τ a * L) (y, j) y' = ∑ j, ∑ y'', τ (y, j) (a, y'') * L y'' y' :=
        Finset.sum_congr rfl fun j _ => Matrix.mul_apply
    _ = ∑ y'', (∑ j, τ (y, j) (a, y'')) * L y'' y' :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm)
    _ = ∑ y'', (if y = y'' then (1 : ℂ) else 0) * L y'' y' :=
        Finset.sum_congr rfl fun y'' _ => by rw [counit_of_unitAcross τ hτ hu]
    _ = L y y' := by simp

end Ones

end Generic

section Cut

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)
  {X Y Lx Ly : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Lx] [DecidableEq Lx]
  [Fintype Ly] [DecidableEq Ly]

/-- **The cut of `J^* J` by a central element with diagonal multiplication** (proof of Lemma 15.58, as algebra):
`J^* (r(Δ) ⊗ 1) J = Σ_c D(c) P_c ⊗ Q_c` for `J = (U_X ⊗ U_Y) V` the identification of the product, `R_Δ` the
diagonal `D`. -/
theorem pairJ_cut_core {r : (F.Tup sort → ℂ) → Matrix X X ℂ} {l : (F.Tup sort → ℂ) → Matrix Y Y ℂ}
    (hr : IsRightActionOf sort r) (ιX : Matrix X Lx ℂ) (ιY : Matrix Y Ly ℂ) (P : F.Tup sort → Matrix Lx Lx ℂ)
    (Q : F.Tup sort → Matrix Ly Ly ℂ) (Δ D : F.Tup sort → ℂ) (hD : listRight F sort Δ = Matrix.diagonal D)
    (hDs : ∀ a, star (D a) = D a)
    (hcomm : (r Δ ⊗ₖ (1 : Matrix Y Y ℂ)) * balanceWith sort r l = balanceWith sort r l * (r Δ ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hiso : (pairJ sort r l ιX ιY P Q)ᴴ * pairJ sort r l ιX ιY P Q = 1)
    (hrange : pairJ sort r l ιX ιY P Q * (pairJ sort r l ιX ιY P Q)ᴴ = balanceWith sort r l)
    (hJ : pairJ sort r l ιX ιY P Q = balanceWith sort r l * (ιX ⊗ₖ ιY))
    (hIX : ιXᴴ * pairUR sort r ιX = Matrix.of fun x q => P q.2 x q.1)
    (hIY : ιYᴴ * pairUL sort l ιY = Matrix.of fun y q => Q q.1 y q.2)
    (hsupp : ∀ c a b, F.frameMul sort c (a, b) ≠ 0 → P c = P a ∧ Q c = Q b)
    (hPP : ∀ a, P a * P a = P a) (hQQ : ∀ b, Q b * Q b = Q b)
    (hunit : ∀ z x, ∑ y, F.frameMul sort z (x, y) = if z = x then 1 else 0) :
    (pairJ sort r l ιX ιY P Q)ᴴ * (r Δ ⊗ₖ (1 : Matrix Y Y ℂ)) * pairJ sort r l ιX ιY P Q =
      ∑ c, D c • (P c ⊗ₖ Q c) := by
  set J := pairJ sort r l ιX ιY P Q with hJdef
  set bal := balanceWith sort r l with hbaldef
  have hbalh : balᴴ = bal := by rw [← hrange, conjTranspose_mul, conjTranspose_conjTranspose]
  have hbJ : bal * J = J := by rw [← hrange, Matrix.mul_assoc, hiso, Matrix.mul_one]
  have e1 : Jᴴ * (r Δ ⊗ₖ (1 : Matrix Y Y ℂ)) * J =
      (ιX ⊗ₖ ιY)ᴴ * ((r Δ ⊗ₖ (1 : Matrix Y Y ℂ)) * J) := by
    have hJh : Jᴴ = (ιX ⊗ₖ ιY)ᴴ * bal := by rw [hJ, conjTranspose_mul, hbalh]
    calc Jᴴ * (r Δ ⊗ₖ (1 : Matrix Y Y ℂ)) * J = (ιX ⊗ₖ ιY)ᴴ * (bal * (r Δ ⊗ₖ (1 : Matrix Y Y ℂ))) * J := by
          rw [hJh, Matrix.mul_assoc ((ιX ⊗ₖ ιY)ᴴ)]
      _ = (ιX ⊗ₖ ιY)ᴴ * ((r Δ ⊗ₖ (1 : Matrix Y Y ℂ)) * (bal * J)) := by
          rw [← hcomm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hbJ]
  have e2 : (ιX ⊗ₖ ιY)ᴴ * ((r Δ ⊗ₖ (1 : Matrix Y Y ℂ)) * J) =
      ((ιXᴴ * pairUR sort r ιX * ((1 : Matrix Lx Lx ℂ) ⊗ₖ Matrix.diagonal D)) ⊗ₖ (ιYᴴ * pairUL sort l ιY)) *
        pairV sort P Q := by
    calc (ιX ⊗ₖ ιY)ᴴ * ((r Δ ⊗ₖ (1 : Matrix Y Y ℂ)) * J)
        = ((ιXᴴ ⊗ₖ ιYᴴ) * ((r Δ * pairUR sort r ιX) ⊗ₖ pairUL sort l ιY)) * pairV sort P Q := by
          rw [hJdef, pairJ, pairK, conjTranspose_kronecker, ← Matrix.mul_assoc (r Δ ⊗ₖ (1 : Matrix Y Y ℂ)),
            ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = ((ιXᴴ * (pairUR sort r ιX * ((1 : Matrix Lx Lx ℂ) ⊗ₖ Matrix.diagonal D))) ⊗ₖ (ιYᴴ * pairUL sort l ιY)) *
            pairV sort P Q := by
          rw [← mul_kronecker_mul, ← pairUR_intertwine hr ιX Δ, hD]
      _ = _ := by rw [← Matrix.mul_assoc ιXᴴ]
  rw [e1, e2, hIX, hIY]
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, of_apply, diagonal_apply, Matrix.one_apply,
    pairV, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hterm : ∀ c a b, ∑ x₁, ∑ y₁, P a x x₁ * D a * Q b y y₁ *
      (star (F.frameMul sort c (a, b)) * P c x₁ x' * Q c y₁ y') =
      D a * star (F.frameMul sort c (a, b)) * (P c x x' * Q c y y') := by
    intro c a b
    by_cases hm : F.frameMul sort c (a, b) = 0
    · simp [hm]
    · obtain ⟨hPc, hQc⟩ := hsupp c a b hm
      have hP' : ∑ x₁, P a x x₁ * P c x₁ x' = P c x x' := by
        rw [hPc, ← Matrix.mul_apply, hPP]
      have hQ' : ∑ y₁, Q b y y₁ * Q c y₁ y' = Q c y y' := by
        rw [hQc, ← Matrix.mul_apply, hQQ]
      calc ∑ x₁, ∑ y₁, P a x x₁ * D a * Q b y y₁ * (star (F.frameMul sort c (a, b)) * P c x₁ x' * Q c y₁ y')
          = D a * star (F.frameMul sort c (a, b)) * ((∑ x₁, P a x x₁ * P c x₁ x') * (∑ y₁, Q b y y₁ * Q c y₁ y')) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y₁ _ => by ring
        _ = _ := by rw [hP', hQ']
  have hu' : ∀ c a, ∑ b, D a * star (F.frameMul sort c (a, b)) * (P c x x' * Q c y y') =
      D a * star (if c = a then (1 : ℂ) else 0) * (P c x x' * Q c y y') := by
    intro c a
    rw [← hunit c a, star_sum, Finset.mul_sum, Finset.sum_mul]
  calc ∑ x₁, ∑ a, ∑ b, ∑ y₁, P a x x₁ * D a * Q b y y₁ *
        ∑ c, star (F.frameMul sort c (a, b)) * P c x₁ x' * Q c y₁ y'
      = ∑ x₁, ∑ a, ∑ b, ∑ y₁, ∑ c, P a x x₁ * D a * Q b y y₁ *
          (star (F.frameMul sort c (a, b)) * P c x₁ x' * Q c y₁ y') :=
        Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun y₁ _ => Finset.mul_sum _ _ _
    _ = ∑ c, ∑ x₁, ∑ a, ∑ b, ∑ y₁, P a x x₁ * D a * Q b y y₁ *
          (star (F.frameMul sort c (a, b)) * P c x₁ x' * Q c y₁ y') := join_sum5_last _
    _ = ∑ c, ∑ a, ∑ b, ∑ x₁, ∑ y₁, P a x x₁ * D a * Q b y y₁ *
          (star (F.frameMul sort c (a, b)) * P c x₁ x' * Q c y₁ y') :=
        Finset.sum_congr rfl fun c _ => join_sum3_first _
    _ = ∑ c, ∑ a, ∑ b, D a * star (F.frameMul sort c (a, b)) * (P c x x' * Q c y y') :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm c a b
    _ = ∑ c, ∑ a, D a * star (if c = a then (1 : ℂ) else 0) * (P c x x' * Q c y y') :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => hu' c a
    _ = ∑ c, D c * (P c x x' * Q c y y') := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single c]
        · simp
        · intro a _ ha; simp [Ne.symm ha]
        · simp

end Cut

section Central

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}

/-- **The two multiplications by a central element agree.** -/
theorem listRight_eq_listLeft_of_central {c : F.Tup sort → ℂ}
    (hc : ∀ η, F.frameProd sort c η = F.frameProd sort η c) : listRight F sort c = listLeft F sort c := by
  ext k' k
  have e := congrFun (hc (Pi.single k 1)) k'
  simp only [CodeFamily.frameProd, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at e
  simp only [listRight, listLeft, rightMulM, leftMulM, of_apply]
  rw [Finset.sum_comm] at e
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  rw [← e]

end Central

namespace Corner

section Bundles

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "G4" => CodeFamily.Tup (shoreFamily M) bundleSort4

/-- **"The two pairs of labels are equal"**, on `𝒪 ⊗ 𝒪'`: the realisable central projection `Δ` (`equalLabels`). -/
abbrev pairEqualLabels : G4 → ℂ := equalLabels (F := shoreFamily M)

/-- The diagonal of `Δ`: `1` where the labels of the two pairs agree. -/
abbrev pairEqualDiag (w : G4) : ℂ :=
  if ((shoreFamily M).tupSplit bundleSort bundleSort w).1 = ((shoreFamily M).tupSplit bundleSort bundleSort w).2
  then 1 else 0

theorem listRight_pairEqualLabels :
    listRight (shoreFamily M) bundleSort4 (pairEqualLabels M) = Matrix.diagonal (pairEqualDiag M) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  show listRight (shoreFamily M) pairPairSort (equalLabels (F := shoreFamily M)) = Matrix.diagonal (pairEqualDiag M)
  rw [listRight_eq_listLeft_of_central (equalLabels_central hM)]
  refine (listLeft_equalLabels_diag hM).trans ?_
  congr 1
  funext w
  rw [← (shoreFamily M).tupJoin_tupSplit bundleSort bundleSort w]
  generalize ((shoreFamily M).tupSplit bundleSort bundleSort w).1 = a
  generalize ((shoreFamily M).tupSplit bundleSort bundleSort w).2 = b
  simp only [pairEqualDiag, (shoreFamily M).tupSplit_tupJoin]
  show SymPlGH.Evaluation.Odd.Codes.slotPoint (shoreFamily M) pairPairSort 2 (a 0) ((shoreFamily M).tupJoin bundleSort bundleSort a b) *
    SymPlGH.Evaluation.Odd.Codes.slotPoint (shoreFamily M) pairPairSort 3 (a 1) ((shoreFamily M).tupJoin bundleSort bundleSort a b) = _
  simp only [SymPlGH.Evaluation.Odd.Codes.slotPoint]
  change ((if b 0 = a 0 then (1 : ℂ) else 0) * if b 1 = a 1 then 1 else 0) = _
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl, if_pos rfl, if_pos rfl, mul_one]
  · have hne : ¬ (b 0 = a 0 ∧ b 1 = a 1) := fun h => hab (bundleTup_ext _ _ h.1.symm h.2.symm)
    rw [if_neg hab]
    by_cases h0 : b 0 = a 0
    · have h1 : ¬ b 1 = a 1 := fun h1 => hne ⟨h0, h1⟩
      rw [if_neg h1, mul_zero]
    · rw [if_neg h0, zero_mul]

/-- The balance over `𝒪` of two actions of `𝒪` at the shores: `Σ_q r(e_q) ⊗ l(e_q)`. -/
theorem balanceWith_bundleSort {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (rX : (G → ℂ) → Matrix X X ℂ) (lY : (G → ℂ) → Matrix Y Y ℂ) :
    balanceWith bundleSort rX lY = ∑ g : G, rX (bpt g) ⊗ₖ lY (bpt g) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hco : ∀ g g' : G, coUnit ((shoreFamily M).frameMul bundleSort) ((shoreFamily M).frameUnit bundleSort) (g, g') =
      if g = g' then 1 else 0 := by
    intro g g'
    simp only [coUnit, frameMul_bundleSort hM, CodeFamily.frameUnit, mul_one, apply_ite star, star_one, star_zero,
      ite_and]
    by_cases h : g = g'
    · subst h; simp
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun c _ => by
        by_cases h1 : g = c
        · subst h1; rw [if_pos rfl, if_neg (fun h2 => h h2.symm)]
        · rw [if_neg h1]
  rw [balanceWith, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single g]
  · rw [hco, if_pos rfl, one_smul]
  · intro g' _ hg; rw [hco, if_neg (Ne.symm hg), zero_smul]
  · simp

/-- **The diagonal sum is the balance over `𝒪`**: `Σ_c [c₁ = c₂] P_c ⊗ Q_c = Σ_q r(e_q) ⊗ l(e_q)`. -/
theorem sum_pairEqualDiag {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {rX : (G → ℂ) → Matrix X X ℂ} {lY : (G → ℂ) → Matrix Y Y ℂ} (hr : IsRightActionOf bundleSort rX)
    (hl : IsLeftActionOf bundleSort lY) :
    ∑ c, pairEqualDiag M c • (bundleFamP rX c ⊗ₖ bundleFamQ lY c) = balanceWith bundleSort rX lY := by
  rw [balanceWith_bundleSort M, (shoreFamily M).sum_tupJoin bundleSort bundleSort]
  simp only [pairEqualDiag, bundleFamP, bundleFamQ, (shoreFamily M).tupSplit_tupJoin, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **A central element commutes with the balance**, acting on the first factor. -/
theorem balance_comm_central {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {N : ℕ}
    {sort : Fin N → Bool} {r : ((shoreFamily M).Tup sort → ℂ) → Matrix X X ℂ}
    (l : ((shoreFamily M).Tup sort → ℂ) → Matrix Y Y ℂ) (hr : IsRightActionOf sort r)
    {c : (shoreFamily M).Tup sort → ℂ} (hc : ∀ η, (shoreFamily M).frameProd sort c η = (shoreFamily M).frameProd sort η c) :
    (r c ⊗ₖ (1 : Matrix Y Y ℂ)) * balanceWith sort r l = balanceWith sort r l * (r c ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  simp only [balanceWith, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, ← hr.mul, hc]

/-- **`r(Δ)` on the first factor** of `X^♮₁ ⊗ Y^♮₂`. -/
abbrev bundleEqualCut : Matrix ((B.L × G) × (B'.L × G)) ((B.L × G) × (B'.L × G)) ℂ :=
  B.first.Λ.bim.r (pairEqualLabels M) ⊗ₖ (1 : Matrix (B'.L × G) (B'.L × G) ℂ)

include xfer roots conj keep positive in
/-- **Lemma 15.58, the equal labels**: the part of `X̲ ⊗ Y̲` on which the two pairs of labels are equal, read in the
product of the two lifts over `𝒪 ⊗ 𝒪'` through `J_{X,Y}` and cut by `Δ`, is the product `X^♮ ⊗_𝒪 Y^♮` of the two
lifts at the place of `𝒪`: `J^* (r(Δ) ⊗ 1) J = Σ_q r(e_q) ⊗ l(e_q)`. -/
theorem bundle_equalLabels_cut :
    (bundlePairIso M xfer roots conj keep positive d B B')ᴴ * bundleEqualCut M xfer roots conj keep positive d B B' *
        bundlePairIso M xfer roots conj keep positive d B B' =
      balanceWith bundleSort B.base.Λ.bim.r B'.base.Λ.bim.l := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨hrt, -, -, hra⟩ := longer_actions M xfer roots conj keep positive d bundleSort bundleSort hpc B.X B.hk
    B.i B.hi B.hii
  obtain ⟨-, hlt', hla', -⟩ := longer_actions M xfer roots conj keep positive d bundleSort bundleSort hpc B'.X B'.hk
    B'.i B'.hi B'.hii
  have hτ := longer_tau_unitary M xfer roots conj keep positive d bundleSort bundleSort
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc B'.X B'.hk B'.i B'.hi B'.hii
  have hτu := (unitAcross_iff _).2 (longer_tau_passage M xfer roots conj keep positive d bundleSort bundleSort
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc B'.X B'.hk B'.i B'.hi B'.hii).1
  have hla2 : ∀ a, B'.second.Λ.bim.l ((shoreFamily M).appendedConst bundleSort bundleSort (Pi.single a 1)) =
      passLeftAct ((shoreFamily M).frameMul bundleSort)
        (longTau M bundleSort bundleSort (longerPassN M xfer roots conj keep positive d bundleSort bundleSort hpc B'.X)
          B'.i) (Pi.single a 1) := by
    intro a
    show B'.first.Λ.bim.l ((pairBraid M)ᴴ *ᵥ (shoreFamily M).appendedConst bundleSort bundleSort (Pi.single a 1)) = _
    rw [pairBraid_tail]
    exact hlt' _
  have hlt2 : ∀ b, B'.second.Λ.bim.l (tailVec (shoreFamily M) bundleSort bundleSort (Pi.single b 1)) =
      B'.base.Λ.bim.l (Pi.single b 1) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ) := by
    intro b
    show B'.first.Λ.bim.l ((pairBraid M)ᴴ *ᵥ tailVec (shoreFamily M) bundleSort bundleSort (Pi.single b 1)) = _
    rw [pairBraid_ac]
    exact hla' _
  obtain ⟨hJ, hJJ⟩ := bundlePairIso_spec M xfer roots conj keep positive d B B'
  have hJb := bundlePairIso_eq_balance (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (B := B) (B' := B')
  have hIX := onesIns_pairUR (F := shoreFamily M) bundleSort bundleSort B.first.Λ.bim.r B.base.Λ.bim.r
    (fun x o x' q => pairUR_long_apply bundleSort bundleSort B.first.Λ.bim.isRightActionOf B.base.Λ.bim.r
      (fun b => hrt _) (fun a => hra _) x o x' q)
  have hIY := onesIns_pairUL (F := shoreFamily M) bundleSort B'.second.Λ.bim.l _ B'.base.Λ.bim.l hτ.2 hτu
    (fun p q y' => pairUL_long_apply bundleSort B'.second.Λ.bim.isLeftActionOf _ B'.base.Λ.bim.l hla2 hlt2 p q y')
  have hsupp : ∀ c a b, (shoreFamily M).frameMul bundleSort4 c (a, b) ≠ 0 →
      bundleFamP B.base.Λ.bim.r c = bundleFamP B.base.Λ.bim.r a ∧
        bundleFamQ B'.base.Λ.bim.l c = bundleFamQ B'.base.Λ.bim.l b := by
    intro c a b h
    obtain ⟨h1, h2⟩ := frameMul_bundle4_support hM c a b h
    simp only [bundleFamP, bundleFamQ, h1, h2, and_self]
  have hPP : ∀ a, bundleFamP B.base.Λ.bim.r a * bundleFamP B.base.Λ.bim.r a = bundleFamP B.base.Λ.bim.r a := by
    intro a; simp only [bundleFamP, rightAct_single_mul hM B.base.Λ.bim.isRightActionOf, if_true]
  have hQQ : ∀ b, bundleFamQ B'.base.Λ.bim.l b * bundleFamQ B'.base.Λ.bim.l b = bundleFamQ B'.base.Λ.bim.l b := by
    intro b; simp only [bundleFamQ, leftAct_single_mul hM B'.base.Λ.bim.isLeftActionOf, if_true]
  have hDs : ∀ a, star (pairEqualDiag M a) = pairEqualDiag M a := by
    intro a; simp only [pairEqualDiag]; split_ifs <;> simp
  exact (pairJ_cut_core bundleSort4 B.first.Λ.bim.isRightActionOf (pairOnesIns bundleSort B.L)
    (pairOnesIns bundleSort B'.L) (bundleFamP B.base.Λ.bim.r) (bundleFamQ B'.base.Λ.bim.l) (pairEqualLabels M)
    (pairEqualDiag M) (listRight_pairEqualLabels M) hDs
    (balance_comm_central M _ B.first.Λ.bim.isRightActionOf (equalLabels_central hM)) hJ hJJ hJb hIX hIY hsupp
    hPP hQQ ((shoreFamily M).frame_mul_unit bundleSort4)).trans
    (sum_pairEqualDiag M B.base.Λ.bim.isRightActionOf B'.base.Λ.bim.isLeftActionOf)

end Bundles

end Corner

end SymPlGH.Paper.Section15Steps
