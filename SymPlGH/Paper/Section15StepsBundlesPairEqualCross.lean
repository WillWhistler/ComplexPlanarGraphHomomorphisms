module

public import SymPlGH.Paper.Section15StepsBundlesCrossRealised
public import SymPlGH.Paper.Section15StepsBundlesPlacePartBase
public import SymPlGH.Paper.Section15StepsBundlesCoarseCrossYBAssembly
public import SymPlGH.Paper.Section15StepsBundlesCoarseCable

/-!
# Section 15.11, Lemma 15.58 ((11c) Equal labels): where the labels are equal, `R̲_{X,Y}` is the passage at one place

On the part `X^♮ ⊗_𝒪 Y^♮` of `X̲ ⊗ Y̲` where the two pairs of labels are equal (the range of the balance
`π_= = B_{X,Y}` over `𝒪`, Lemma 15.58 (a)), the passage `R̲_{X,Y}` of one bundle through another is the passage
`c_{X,Y}` (15.liftcross) of the two lifts at the one place of `𝒪`, read through the realisation `ρ_Y` of the second:
`R̲_{X,Y} π_= = π'_= R̲_{X,Y} = c_{X,Y}`; in particular `R̲_{X,Y}` carries `X^♮ ⊗_𝒪 Y^♮` onto `Y^♮ ⊗_𝒪 X^♮`.

The proof reads both passages on the free module `(𝒪 ⊗ T_Y) ⊗_𝒪 X̲`: with `z = c ρ_Y` (`bundleRealPass`) and its
coarse slices `G_a = z(· ⊗ e_a)`,
`(ρ_Y ⊗ 1) c_{X,Y} = R_{X,T_Y} (1 ⊗ ρ_Y) = freeLA ∑_a (1 ⊗ r_X(e_a)) R̲_{X,T_Y} (1 ⊗ G_a)
  = freeLA ∑_a (G_a ⊗ l_X(e_a)) R̲_{X,Y} = (ρ_Y ⊗ 1) π'_= R̲_{X,Y}`,
the third equality being the passage of one bundle through another read through `z`
(`bundleCross_compress_tau`), contracted by `K = (τ_X w_X)^*`, `w_X(x) = ∑_q e_q ⊗ l_X(e_q) x` (`baseW`).

* `cross_balance_of_free`: the generic computation on the free module;
* `kron_left_cancel`, `cross_restrict_of_eq`: the cancellation of the realisation, and the restriction;
* `unitAcross_rowSum`, `tau_baseW_rowSum`, `tau_baseW_adj_tauCol`, `adj_mul_pointIns_of_slice`: the two contractions;
* `bundleTauW_slice`, `bundleTauW_adj_tauCol`, `bundleTauW_adj_pointIns`: the contractions for a bundle;
* `bundleReal_free`, `bundleCross_free_middle`: the realisation of the second bundle and the passage of the bundles on
  the free module;
* `Corner.bundleCross_equalLabels`: **Lemma 15.58, `R̲_{X,Y} π_= = π'_= R̲_{X,Y} = c_{X,Y}`**.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]
  {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- **The passage of one lift through another at one place, read on the free module.** Let `R` be a passage of a
bimodule `X` (actions `l`, `r`) through `𝒩 ⊗ T`, read on the free module as `R̲`: `R (1 ⊗ 𝟙) = freeLA R̲`. Let `ρ` be
a map of bimodules from a second bimodule (actions `l₂`, `r₂`) into `𝒩 ⊗ T` with `ρ = ∑_b r_{𝒩⊗T}(d_b) (𝟙 ⊗ G_b)`, and
`c` a map with `R (1 ⊗ ρ) B = (ρ ⊗ 1) c`. If a map `C` satisfies
`∑_b (1 ⊗ r(d_b)) R̲ (1 ⊗ G_b) = ∑_b (G_b ⊗ l(d_b)) C`, then `(ρ ⊗ 1) c = (ρ ⊗ 1) B' C`, `B'` the balance of the second
bimodule with the first. -/
theorem cross_balance_of_free (P : F.Carrier Y)
    {l r : (F.Tup sort → ℂ) → Matrix U U ℂ} (hr : IsRightActionOf sort r) (hl : IsLeftActionOf sort l)
    (hcomm : ∀ η η', l η * r η' = r η' * l η)
    {l₂ r₂ : (F.Tup sort → ℂ) → Matrix V V ℂ}
    (Rm : Matrix ((F.Tup sort × Y) × U) (U × (F.Tup sort × Y)) ℂ)
    (hRR : Rmᴴ * Rm = balanceWith sort r (adjLeft (Y := Y) F sort))
    (hRr : ∀ η, Rm * ((1 : Matrix U U ℂ) ⊗ₖ adjRight F sort P η) =
      ((1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) ⊗ₖ r η) * Rm)
    (Rb : Matrix (Y × U) (U × Y) ℂ)
    (hkey : Rm * ((1 : Matrix U U ℂ) ⊗ₖ unitIns (F := F) sort Y) = freeLA sort Y P l * Rb)
    (ρ : Matrix (F.Tup sort × Y) V ℂ)
    (hρl : ∀ η, ρ * l₂ η = adjLeft (Y := Y) F sort η * ρ) (hρr : ∀ η, ρ * r₂ η = adjRight F sort P η * ρ)
    (c : Matrix (V × U) (U × V) ℂ)
    (hc : Rm * ((1 : Matrix U U ℂ) ⊗ₖ ρ) * balanceWith sort r l₂ = (ρ ⊗ₖ (1 : Matrix U U ℂ)) * c)
    {ι : Type} [Fintype ι] (dd : ι → F.Tup sort → ℂ) (G : ι → Matrix Y V ℂ)
    (hw : ρ = ∑ b, adjRight F sort P (dd b) * unitIns (F := F) sort Y * G b)
    (Cm : Matrix (V × U) (U × V) ℂ)
    (hmid : ∑ b, ((1 : Matrix Y Y ℂ) ⊗ₖ r (dd b)) * Rb * ((1 : Matrix U U ℂ) ⊗ₖ G b) =
      ∑ b, (G b ⊗ₖ l (dd b)) * Cm) :
    (ρ ⊗ₖ (1 : Matrix U U ℂ)) * c = (ρ ⊗ₖ (1 : Matrix U U ℂ)) * (balanceWith sort r₂ l * Cm) := by
  have hlA : IsLeftActionOf sort (adjLeft (Y := Y) F sort) := isLeftActionOf_adjLeft
  have hrA : IsRightActionOf sort (adjRight F sort P) := isRightActionOf_adjRight (sort := sort) P
  have hsrc : Rm * balanceWith sort r (adjLeft (Y := Y) F sort) = Rm := by
    refine mul_gram_eq_self Rm _ hRR (balanceWith_idem hr hlA) ?_
    rw [← hRR, conjTranspose_mul, conjTranspose_conjTranspose]
  have h2 : (ρ ⊗ₖ (1 : Matrix U U ℂ)) * c = Rm * ((1 : Matrix U U ℂ) ⊗ₖ ρ) := by
    rw [← hc, Matrix.mul_assoc Rm, balanceWith_mapR_free sort r ρ hρl, ← Matrix.mul_assoc, hsrc]
  have eF : ∀ b, ((1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) ⊗ₖ r (dd b)) * freeLA sort Y P l =
      freeLA sort Y P l * ((1 : Matrix Y Y ℂ) ⊗ₖ r (dd b)) := by
    intro b
    unfold freeLA
    rw [← Matrix.mul_assoc, balanceWith_commute_right (fun η => (hcomm η (dd b)).symm), Matrix.mul_assoc,
      Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  have h3 : Rm * ((1 : Matrix U U ℂ) ⊗ₖ ρ) = freeLA sort Y P l *
      ∑ b, ((1 : Matrix Y Y ℂ) ⊗ₖ r (dd b)) * Rb * ((1 : Matrix U U ℂ) ⊗ₖ G b) := by
    rw [hw, ← const_kron_sum, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : Rm * ((1 : Matrix U U ℂ) ⊗ₖ (adjRight F sort P (dd b) * unitIns (F := F) sort Y * G b)) =
        Rm * ((1 : Matrix U U ℂ) ⊗ₖ adjRight F sort P (dd b)) * ((1 : Matrix U U ℂ) ⊗ₖ unitIns (F := F) sort Y) *
          ((1 : Matrix U U ℂ) ⊗ₖ G b) := by
      have e0 : (1 : Matrix U U ℂ) ⊗ₖ (adjRight F sort P (dd b) * unitIns (F := F) sort Y * G b) =
          ((1 : Matrix U U ℂ) ⊗ₖ adjRight F sort P (dd b)) * ((1 : Matrix U U ℂ) ⊗ₖ unitIns (F := F) sort Y) *
            ((1 : Matrix U U ℂ) ⊗ₖ G b) := by
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
      rw [e0]; simp only [Matrix.mul_assoc]
    rw [e, hRr, Matrix.mul_assoc ((1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) ⊗ₖ r (dd b)) Rm, hkey,
      ← Matrix.mul_assoc ((1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) ⊗ₖ r (dd b)) (freeLA sort Y P l) Rb, eF]
    simp only [Matrix.mul_assoc]
  have h4' : (ρ ⊗ₖ (1 : Matrix U U ℂ)) * balanceWith sort r₂ l =
      freeLA sort Y P l * ∑ b, (G b ⊗ₖ l (dd b)) := by
    rw [balanceWith_mapL_free sort l ρ hρr, hw, ← sum_kron_const, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e : balanceWith sort (adjRight F sort P) l *
        ((adjRight F sort P (dd b) * unitIns (F := F) sort Y * G b) ⊗ₖ (1 : Matrix U U ℂ)) =
        balanceWith sort (adjRight F sort P) l * (adjRight F sort P (dd b) ⊗ₖ (1 : Matrix U U ℂ)) *
          (unitIns (F := F) sort Y ⊗ₖ (1 : Matrix U U ℂ)) * (G b ⊗ₖ (1 : Matrix U U ℂ)) := by
      have e0 : (adjRight F sort P (dd b) * unitIns (F := F) sort Y * G b) ⊗ₖ (1 : Matrix U U ℂ) =
          (adjRight F sort P (dd b) ⊗ₖ (1 : Matrix U U ℂ)) * (unitIns (F := F) sort Y ⊗ₖ (1 : Matrix U U ℂ)) *
            (G b ⊗ₖ (1 : Matrix U U ℂ)) := by
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
      rw [e0]; simp only [Matrix.mul_assoc]
    have e2 : ((1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) ⊗ₖ l (dd b)) *
        (unitIns (F := F) sort Y ⊗ₖ (1 : Matrix U U ℂ)) =
        (unitIns (F := F) sort Y ⊗ₖ (1 : Matrix U U ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ l (dd b)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    rw [e, balanceWith_balance hrA hl (dd b),
      Matrix.mul_assoc (balanceWith sort (adjRight F sort P) l) ((1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) ⊗ₖ l (dd b)),
      e2]
    unfold freeLA
    simp only [Matrix.mul_assoc]
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [h2, h3, hmid, ← Matrix.mul_assoc (ρ ⊗ₖ (1 : Matrix U U ℂ)), h4',
    Matrix.mul_assoc (freeLA sort Y P l), Matrix.sum_mul]

end Generic

section Cancel

variable {A B Z W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [DecidableEq W]

/-- **A realisation with a scalar Gram matrix cancels on the left factor.** -/
theorem kron_left_cancel (ρ : Matrix A B ℂ) {ν : ℂ} (hν : ν ≠ 0) (hg : ρᴴ * ρ = ν • 1)
    {X₁ X₂ : Matrix (B × W) Z ℂ} (h : (ρ ⊗ₖ (1 : Matrix W W ℂ)) * X₁ = (ρ ⊗ₖ (1 : Matrix W W ℂ)) * X₂) : X₁ = X₂ := by
  have hl : ν⁻¹ • (ρᴴ ⊗ₖ (1 : Matrix W W ℂ)) * (ρ ⊗ₖ (1 : Matrix W W ℂ)) = 1 := by
    rw [Matrix.smul_mul, ← mul_kronecker_mul, hg, Matrix.mul_one, smul_kronecker, one_kronecker_one, smul_smul,
      inv_mul_cancel₀ hν, one_smul]
  calc X₁ = (ν⁻¹ • (ρᴴ ⊗ₖ (1 : Matrix W W ℂ)) * (ρ ⊗ₖ (1 : Matrix W W ℂ))) * X₁ := by rw [hl, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hl, Matrix.one_mul]

/-- **A unitary that agrees with a partial isometry after the target projection restricts to it**: if
`c = E' C`, `c^* c = E`, `E'` a self-adjoint idempotent and `C C^* = 1`, then `C E = E' C = c`. -/
theorem cross_restrict_of_eq {C c : Matrix A B ℂ} {E : Matrix B B ℂ} {E' : Matrix A A ℂ} (h : c = E' * C)
    (hE : cᴴ * c = E) (hE'h : E'ᴴ = E') (hE'2 : E' * E' = E') (hC : C * Cᴴ = 1) : C * E = c ∧ E' * C = c := by
  refine ⟨?_, h.symm⟩
  rw [← hE, h, conjTranspose_mul, hE'h,
    show Cᴴ * E' * (E' * C) = Cᴴ * (E' * E') * C by simp only [Matrix.mul_assoc], hE'2, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hC, Matrix.one_mul]

end Cancel

section Contractions

variable {F : CodeFamily Bool} {L : Type} [Fintype L] [DecidableEq L]

/-- **A unitary passage carrying the unit across carries it back on its rows**:
`∑_g τ(w ⊗ g, r ⊗ w') = δ_{w w'}`. -/
theorem unitAcross_rowSum {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
    (τ : Matrix (W × R) (R × W) ℂ) (hu : UnitAcross τ) (hτ : τᴴ * τ = 1) (w : W) (r : R) (w' : W) :
    ∑ g, τ (w, g) (r, w') = if w' = w then 1 else 0 := by
  have h1 : ∑ a, (τᴴ * τ) (r, w') (a, w) = if w' = w then 1 else 0 := by
    rw [hτ]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases h : w' = w
    · simp [h, Finset.sum_ite_eq']
    · simp [h]
  have h2 : ∑ a, (τᴴ * τ) (r, w') (a, w) = star (∑ g, τ (w, g) (r, w')) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have hu' : ∀ p : W × R, ∑ a, τ p (a, w) = if p.1 = w then 1 else 0 := fun p => hu p.1 p.2 w
    simp only [hu', mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_prod_type, star_sum]
    rw [Finset.sum_eq_single w (fun x _ hx => by simp [hx]) (by simp)]
    simp
  have h3 := h2.symm.trans h1
  have h4 := congrArg star h3
  rw [star_star] at h4
  rw [h4]
  split_ifs <;> simp

/-- The rows of `τ w` sum to the identity, `w = baseW l`. -/
theorem tau_baseW_rowSum {l : (F.Tup bundleSort → ℂ) → Matrix L L ℂ} (hl : IsLeftActionOf bundleSort l)
    (τ : Matrix (L × F.Tup bundleSort) (F.Tup bundleSort × L) ℂ)
    (hrow : ∀ (w : L) (r : F.Tup bundleSort) (w' : L), ∑ g, τ (w, g) (r, w') = if w' = w then 1 else 0)
    (x z : L) : ∑ g, (τ * baseW l) (x, g) z = if x = z then 1 else 0 := by
  have hs : ∑ q, l (Pi.single q 1) = 1 := by
    rw [← hl.unit, hl.expand (F.frameUnit bundleSort)]; simp [CodeFamily.frameUnit]
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  simp only [hrow, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, baseW_apply]
  have e := congrFun (congrFun hs x) z
  rw [Matrix.sum_apply] at e
  refine e.trans ?_
  simp [Matrix.one_apply]

/-- **The first contraction**: `(τ w)^* τ(e_a ⊗ ·) = l(e_a)`. -/
theorem tau_baseW_adj_tauCol (l : (F.Tup bundleSort → ℂ) → Matrix L L ℂ)
    (τ : Matrix (L × F.Tup bundleSort) (F.Tup bundleSort × L) ℂ) (hτ : τᴴ * τ = 1) (a : F.Tup bundleSort)
    (hh : (l (Pi.single a 1))ᴴ = l (Pi.single a 1)) :
    (τ * baseW l)ᴴ * tauCol bundleSort τ a = l (Pi.single a 1) := by
  have e : tauCol bundleSort τ a = τ * Matrix.of (fun (p : F.Tup bundleSort × L) (y : L) =>
      if p = (a, y) then (1 : ℂ) else 0) := by
    ext p y
    simp [tauCol, Matrix.mul_apply]
  rw [e, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc τᴴ, hτ, Matrix.one_mul]
  ext y x
  have h := congrFun (congrFun hh y) x
  rw [Matrix.conjTranspose_apply] at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, baseW_apply]
  exact h

/-- **The second contraction**: if the slices of `V` at the points `g ≠ b` are cut by `R`, and the rows of `V` sum
to the identity, then `V^* (· ⊗ e_b) = R` for a self-adjoint `R`. -/
theorem adj_mul_pointIns_of_slice {G' : Type} [Fintype G'] [DecidableEq G'] (Vm : Matrix (L × G') L ℂ)
    (Rr : Matrix L L ℂ) (b : G') (hrow : ∀ x z, ∑ g, Vm (x, g) z = if x = z then 1 else 0)
    (hslice : ∀ x g y, (Vm * Rr) (x, g) y = if g = b then Vm (x, g) y else 0) (hh : Rrᴴ = Rr) :
    Vmᴴ * Matrix.of (fun (p : L × G') (x : L) => if p.1 = x ∧ p.2 = b then (1 : ℂ) else 0) = Rr := by
  have hs : ∀ x y, Vm (x, b) y = Rr x y := by
    intro x y
    have h1 : ∑ g, (Vm * Rr) (x, g) y = Vm (x, b) y := by
      simp only [hslice, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h2 : ∑ g, (Vm * Rr) (x, g) y = Rr x y := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← h1, h2]
  ext y x
  have h := congrFun (congrFun hh y) x
  rw [Matrix.conjTranspose_apply] at h
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single x (fun x' _ hx => by simp [hx]) (by simp)]
  simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hs, h]

end Contractions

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

/-- The left action of `𝒪` on a bundle, in the space of the bundle. -/
abbrev bundleActL (η : (shoreFamily M).Tup bundleSort → ℂ) : Matrix B.L B.L ℂ := B.base.Λ.bim.l η

/-- The right action of `𝒪` on a bundle, in the space of the bundle. -/
abbrev bundleActR (η : (shoreFamily M).Tup bundleSort → ℂ) : Matrix B.L B.L ℂ := B.base.Λ.bim.r η

/-- **`π_=`**: the product `X^♮ ⊗_𝒪 Y^♮` over the one place of `𝒪`, as a projection on `X̲ ⊗ Y̲`. -/
abbrev bundleEqualBal : Matrix (B.L × B'.L) (B.L × B'.L) ℂ :=
  balanceWith bundleSort B.base.Λ.bim.r B'.base.Λ.bim.l

/-- **`τ_X w_X : X̲ → X̲ ⊗ 𝒪`**, `w_X(x) = ∑_q e_q ⊗ l_X(e_q) x` followed by the passage of `𝒪` through the bundle. -/
abbrev bundleTauW : Matrix (B.L × (shoreFamily M).Tup bundleSort) B.L ℂ :=
  bundleTauPair M xfer roots conj keep positive d B * baseW (F := shoreFamily M) (L := B.L) (bundleActL M xfer roots conj keep positive d B)

/-- The passage at the one place of `𝒪` of two bundles, in the spaces of the bundles. -/
abbrev bundleOneCross : Matrix (B'.L × B.L) (B.L × B'.L) ℂ :=
  liftCross B.base B'.base (wordLen B'.X.word) (bundleReal M xfer roots conj keep positive d hpc B'.X B'.i B'.hi B'.hii)
    (placeScale pair B'.X.word)

theorem bundleTauPair_unitAcross : UnitAcross (bundleTauPair M xfer roots conj keep positive d B) := by
  have e : bundleTauPair M xfer roots conj keep positive d B =
      (shoreFamily M).framePassage (bundleCodeCarrier M xfer roots conj keep positive d B) bundleSort :=
    bundleTau_eq_framePassage M xfer roots conj keep positive d B (Pt := 1) bundleSort
  rw [e]
  exact framePassage_unitAcross _ _ _

/-- **`τ_X w_X` cuts its slices by the right action of the points**: `τ_X w_X r_X(e_b) = (1 ⊗ e_b e_b^*) τ_X w_X`. -/
theorem bundleTauW_slice (b : (shoreFamily M).Tup bundleSort) (x : B.L) (g : (shoreFamily M).Tup bundleSort)
    (y : B.L) :
    (bundleTauW M xfer roots conj keep positive d B * bundleActR M xfer roots conj keep positive d B (Pi.single b 1)) (x, g) y =
      if g = b then bundleTauW M xfer roots conj keep positive d B (x, g) y else 0 := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hm : ∀ z x y : (shoreFamily M).Tup bundleSort, (shoreFamily M).frameMul bundleSort z (x, y) =
      if x = z ∧ y = z then 1 else 0 := fun z x y => frameMul_bundleSort hM z x y
  have hX := (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B.X B.i B.hi B.hii).1
  have hτ : bundleTauPair M xfer roots conj keep positive d B =
      (shoreFamily M).framePassage (bundleCodeCarrier M xfer roots conj keep positive d B) bundleSort :=
    bundleTau_eq_framePassage M xfer roots conj keep positive d B (Pt := 1) bundleSort
  have hW : baseW (F := shoreFamily M) (L := B.L) (bundleActL M xfer roots conj keep positive d B) *
      bundleActR M xfer roots conj keep positive d B (Pi.single b 1) =
      adjRight (shoreFamily M) bundleSort (bundleCodeCarrier M xfer roots conj keep positive d B) (Pi.single b 1) *
        baseW (F := shoreFamily M) (L := B.L) (bundleActL M xfer roots conj keep positive d B) :=
    baseW_right_of_real hM (fun e => (hX.2.2.1 e).1) (fun e => (hX.2.2.1 e).2)
      (liftReal_hom M xfer roots conj keep positive d bundleSort hpc B.X B.i B.hi B.hii)
      (Complex.ofReal_ne_zero.mpr hX.1.ne') hX.2.1 (Pi.single b 1)
  have hV : bundleTauW M xfer roots conj keep positive d B * bundleActR M xfer roots conj keep positive d B (Pi.single b 1) =
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ Matrix.diagonal (Pi.single b 1)) * bundleTauW M xfer roots conj keep positive d B := by
    unfold bundleTauW
    rw [Matrix.mul_assoc, hW, adjRight_eq_conj, ← listRight_single_of_copying bundleSort hm b, hτ]
    simp only [← Matrix.mul_assoc]
    rw [framePassage_mul_adj, Matrix.one_mul]
  rw [hV, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun x' _ hx => Finset.sum_eq_zero fun g' _ => by
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single g (fun g' _ hg => by
    simp [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Ne.symm hg]) (by simp)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, ite_true, one_mul, Pi.single_apply]
  split_ifs <;> simp

/-- **The first contraction for a bundle**: `(τ_X w_X)^* τ_X(e_a ⊗ ·) = l_X(e_a)`. -/
theorem bundleTauW_adj_tauCol (a : (shoreFamily M).Tup bundleSort) :
    (bundleTauW M xfer roots conj keep positive d B)ᴴ *
        tauCol bundleSort (bundleTauPair M xfer roots conj keep positive d B) a =
      bundleActL M xfer roots conj keep positive d B (Pi.single a 1) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hτ := longer_tau_unitary M xfer roots conj keep positive d bundleSort bundleSort
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc B.X B.hk B.i B.hi B.hii
  exact tau_baseW_adj_tauCol _ _ hτ.2 a (bimod_l_point_herm hM B.base.Λ.bim a)

/-- **The second contraction for a bundle**: `(τ_X w_X)^* (· ⊗ e_b) = r_X(e_b)`. -/
theorem bundleTauW_adj_pointIns (b : (shoreFamily M).Tup bundleSort) :
    (bundleTauW M xfer roots conj keep positive d B)ᴴ *
        Matrix.of (fun (p : B.L × (shoreFamily M).Tup bundleSort) (x : B.L) => if p.1 = x ∧ p.2 = b then (1 : ℂ) else 0) =
      bundleActR M xfer roots conj keep positive d B (Pi.single b 1) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hτ := longer_tau_unitary M xfer roots conj keep positive d bundleSort bundleSort
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc B.X B.hk B.i B.hi B.hii
  exact adj_mul_pointIns_of_slice _ _ b
    (tau_baseW_rowSum B.base.Λ.bim.isLeftActionOf _
      (unitAcross_rowSum _ (bundleTauPair_unitAcross M xfer roots conj keep positive d B) hτ.2))
    (bundleTauW_slice M xfer roots conj keep positive d B b) (bimod_r_point_herm hM B.base.Λ.bim b)

/-- **The realisation of a bundle on the free module**: `ρ_Y = ∑_a r(e_a) (𝟙 ⊗ G_a)`, `G_a = z(· ⊗ e_a)`,
`z = c ρ_Y`. -/
theorem bundleReal_free :
    bundleReal M xfer roots conj keep positive d hpc B'.X B'.i B'.hi B'.hii =
      ∑ a, adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen B'.X.word)))
          (Pi.single a 1) * unitIns (F := shoreFamily M) bundleSort (strType q (realPow (wordLen B'.X.word))) *
        ((pointInsR (F := shoreFamily M) bundleSort (strType q (realPow (wordLen B'.X.word))) a)ᴴ *
          bundleRealPass M xfer roots conj keep positive d B') := by
  simp only [adjRight_single_unitIns, bundleRealPass]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_sum]
  simp only [← Matrix.mul_assoc]
  rw [← Matrix.sum_mul, ← Matrix.sum_mul, sum_pointInsR_mul_adj, Matrix.one_mul, ← Matrix.mul_assoc,
    framePassage_adj_mul, Matrix.one_mul]

/-- **The passage of the bundles on the free module**:
`∑_a (1 ⊗ r_X(e_a)) R̲_{X,T_Y} (1 ⊗ G_a) = ∑_a (G_a ⊗ l_X(e_a)) R̲_{X,Y}`, from `bundleCross_compress_tau` contracted by
`(τ_X w_X)^*`. -/
theorem bundleCross_free_middle (lxfer : LocalToFine D period M.X hl hr) :
    ∑ a, ((1 : Matrix (strType q (realPow (wordLen B'.X.word))) (strType q (realPow (wordLen B'.X.word))) ℂ) ⊗ₖ
          bundleActR M xfer roots conj keep positive d B (Pi.single a 1)) *
        bundlePassB M xfer roots conj keep positive d B (realPow (wordLen B'.X.word)) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ ((pointInsR (F := shoreFamily M) bundleSort (strType q (realPow (wordLen B'.X.word))) a)ᴴ *
          bundleRealPass M xfer roots conj keep positive d B')) =
      ∑ a, (((pointInsR (F := shoreFamily M) bundleSort (strType q (realPow (wordLen B'.X.word))) a)ᴴ *
          bundleRealPass M xfer roots conj keep positive d B') ⊗ₖ bundleActL M xfer roots conj keep positive d B (Pi.single a 1)) *
        bundleCross M xfer roots conj keep positive d B B' := by
  set T := realPow (wordLen B'.X.word) with hT
  set K := (bundleTauW M xfer roots conj keep positive d B)ᴴ with hK
  have S := bundleCross_compress_tau M xfer roots conj keep positive d B B' lxfer
  rw [← sum_pointIns_kron_tauCol (F := shoreFamily M) bundleSort, ← sum_rcol_pass (F := shoreFamily M) bundleSort] at S
  have e1 : ∀ a, ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ K) *
      ((((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ * bundleRealPass M xfer roots conj keep positive d B') ⊗ₖ
        tauCol bundleSort (bundleTauPair M xfer roots conj keep positive d B) a) *
        bundleCross M xfer roots conj keep positive d B B') =
      (((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ * bundleRealPass M xfer roots conj keep positive d B') ⊗ₖ
        bundleActL M xfer roots conj keep positive d B (Pi.single a 1)) * bundleCross M xfer roots conj keep positive d B B' := by
    intro a
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hK,
      bundleTauW_adj_tauCol M xfer roots conj keep positive d B a]
  have e2 : ∀ a, ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ K) *
      (((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ
        (Matrix.of fun (p : B.L × (shoreFamily M).Tup bundleSort) (x : B.L) => if p.1 = x ∧ p.2 = a then (1 : ℂ) else 0)) *
        bundlePassB M xfer roots conj keep positive d B T *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ ((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ *
          bundleRealPass M xfer roots conj keep positive d B'))) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ bundleActR M xfer roots conj keep positive d B (Pi.single a 1)) *
        bundlePassB M xfer roots conj keep positive d B T *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ ((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ *
          bundleRealPass M xfer roots conj keep positive d B')) := by
    intro a
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hK,
      bundleTauW_adj_pointIns M xfer roots conj keep positive d B a]
  calc _ = ∑ a, ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ K) *
        (((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ
          (Matrix.of fun (p : B.L × (shoreFamily M).Tup bundleSort) (x : B.L) => if p.1 = x ∧ p.2 = a then (1 : ℂ) else 0)) *
          bundlePassB M xfer roots conj keep positive d B T *
          ((1 : Matrix B.L B.L ℂ) ⊗ₖ ((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ *
            bundleRealPass M xfer roots conj keep positive d B'))) := Finset.sum_congr rfl fun a _ => (e2 a).symm
    _ = ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ K) *
        ∑ a, (((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ
          (Matrix.of fun (p : B.L × (shoreFamily M).Tup bundleSort) (x : B.L) => if p.1 = x ∧ p.2 = a then (1 : ℂ) else 0)) *
          bundlePassB M xfer roots conj keep positive d B T *
          ((1 : Matrix B.L B.L ℂ) ⊗ₖ ((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ *
            bundleRealPass M xfer roots conj keep positive d B'))) := (Matrix.mul_sum ..).symm
    _ = ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ K) *
        ((∑ a, (((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ *
            bundleRealPass M xfer roots conj keep positive d B') ⊗ₖ
          tauCol bundleSort (bundleTauPair M xfer roots conj keep positive d B) a)) *
          bundleCross M xfer roots conj keep positive d B B') := congrArg _ S.symm
    _ = ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ K) *
        ∑ a, ((((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ *
            bundleRealPass M xfer roots conj keep positive d B') ⊗ₖ
          tauCol bundleSort (bundleTauPair M xfer roots conj keep positive d B) a) *
          bundleCross M xfer roots conj keep positive d B B') := congrArg _ (Matrix.sum_mul ..)
    _ = ∑ a, ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ K) *
        ((((pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ *
            bundleRealPass M xfer roots conj keep positive d B') ⊗ₖ
          tauCol bundleSort (bundleTauPair M xfer roots conj keep positive d B) a) *
          bundleCross M xfer roots conj keep positive d B B') := Matrix.mul_sum ..
    _ = _ := Finset.sum_congr rfl fun a _ => e1 a

namespace Corner

/-- **Lemma 15.58 ((11c) Equal labels), the passage at one place.** On the part `X^♮ ⊗_𝒪 Y^♮` of `X̲ ⊗ Y̲` where the
two pairs of labels are equal (the range of the balance `π_=` over `𝒪`), the passage `R̲_{X,Y}` of one bundle through
another is the passage `c_{X,Y}` (15.liftcross) of the two lifts at the one place of `𝒪`, read through the realisation
`ρ_Y` of the second: `R̲_{X,Y} π_= = π'_= R̲_{X,Y} = c_{X,Y}`, `π'_=` the balance of `Y^♮ ⊗_𝒪 X^♮`. -/
theorem bundleCross_equalLabels (lxfer : LocalToFine D period M.X hl hr) :
    bundleCross M xfer roots conj keep positive d B B' * bundleEqualBal M xfer roots conj keep positive d B B' =
        bundleOneCross M xfer roots conj keep positive d B B' ∧
      bundleEqualBal M xfer roots conj keep positive d B' B * bundleCross M xfer roots conj keep positive d B B' =
        bundleOneCross M xfer roots conj keep positive d B B' := by
  set T := realPow (wordLen B'.X.word) with hT
  have hM := shoreFamily_mixedLiteral (M := M)
  have hbY := (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B'.X B'.i B'.hi B'.hii).1
  have hbY' : IsRealisation B'.base (wordLen B'.X.word)
      (bundleReal M xfer roots conj keep positive d hpc B'.X B'.i B'.hi B'.hii) (placeScale pair B'.X.word) := hbY
  have hL4 := rule_L4_shore lxfer xfer roots conj keep positive hpc B.base
  obtain ⟨hcc, hcc', -, hc⟩ := liftCross_laws B.base B'.base hL4 _ _ _ hbY'
  have hsrcR : B.base.R T * balanceWith bundleSort B.base.Λ.bim.r
      (adjLeft (Y := strType q T) (shoreFamily M) bundleSort) = B.base.R T := by
    refine mul_gram_eq_self _ _ (B.base.isPass T).1
      (balanceWith_idem B.base.Λ.bim.isRightActionOf isLeftActionOf_adjLeft) ?_
    rw [← (B.base.isPass T).1, conjTranspose_mul, conjTranspose_conjTranspose]
  have hkey : B.base.R T * ((1 : Matrix B.base.Λ.L B.base.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q T)) =
      freeLA bundleSort (strType q T) ((shoreKindCharts M).strCarrier T) B.base.Λ.bim.l * bundlePass B.base T := by
    have h := liftR_freeR hM B.base T
    rw [freeR_eq_freeRA hM, freeL_eq_freeLA hM, freeRA, ← Matrix.mul_assoc, hsrcR] at h
    exact h
  have key := cross_balance_of_free bundleSort ((shoreKindCharts M).strCarrier T) B.base.Λ.bim.isRightActionOf
    B.base.Λ.bim.isLeftActionOf B.base.Λ.bim.comm (B.base.R T) (B.base.isPass T).1 (B.base.isPass T).2.2.2.1
    (bundlePass B.base T) hkey _ (fun η => (hbY'.2.2.1 η).1) (fun η => (hbY'.2.2.1 η).2) _ hc
    (fun a => Pi.single a 1)
    (fun a => (pointInsR (F := shoreFamily M) bundleSort (strType q T) a)ᴴ *
      bundleRealPass M xfer roots conj keep positive d B')
    (bundleReal_free M xfer roots conj keep positive d B') (bundleCross M xfer roots conj keep positive d B B')
    (bundleCross_free_middle M xfer roots conj keep positive d B B' lxfer)
  have heq := kron_left_cancel _ (Complex.ofReal_ne_zero.mpr hbY'.1.ne') hbY'.2.1 key
  have hE'h : (balanceWith bundleSort B'.base.Λ.bim.r B.base.Λ.bim.l)ᴴ =
      balanceWith bundleSort B'.base.Λ.bim.r B.base.Λ.bim.l := by
    rw [← hcc', conjTranspose_mul, conjTranspose_conjTranspose]
  exact cross_restrict_of_eq heq hcc hE'h
    (balanceWith_idem B'.base.Λ.bim.isRightActionOf B.base.Λ.bim.isLeftActionOf)
    (bundleCross_unitary M xfer roots conj keep positive d B B' lxfer).2

end Corner

end SymPlGH.Paper.Section15Steps
