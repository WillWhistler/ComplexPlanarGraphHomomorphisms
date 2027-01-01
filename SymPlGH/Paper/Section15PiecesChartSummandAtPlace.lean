module

public import SymPlGH.Paper.Section15PiecesChartSummandPlace
public import SymPlGH.Paper.Section15PiecesChartSignedFibre

/-!
# Under `e` each numbered summand lies in the lift at one place (Lemma 15.72, Step 8)

With the numbering adjoined, the bundle of the grade-zero algebra is the sum over the places of the lifts, and the
lifts are ideals for the bundled product. Read at the cut `e` in a fibre algebra `F` (an isometry `W` onto the range
of `L_e`), the parts `Θ′_c` are the multiplications by even central idempotents of `F`, orthogonal with the sum `1`;
the numbered summand cut by `e` is the multiplication by an even central idempotent of trace `d`, the dimension of
every graded-simple summand of `F`, hence the unit of one of them. So it lies under exactly one `Θ′_c`.

* `evenCentral_of_bimodule`: an even map of `F` commuting with both multiplications is the left multiplication by an
  even central element;
* `exists_part_of_compressions`: **a nonzero operator whose compression is a minimal even central idempotent lies
  under one of a family of orthogonal projections summing to `1`** whose compressions are even central;
* `exists_part_of_bimodule_tau`: the same, the parts given as even bimodule maps of `F`, the summand by its trace;
* `exists_cutSummandAtPlace`: **(c)**: every numbered summand with `(L_e ⊗ 1) 𝔭_i ≠ 0` lies at one place.

Paper: Lemma 15.72 (Step 8: under `e` each of the two numbered summands lies in the lift at one place; the lifts are
ideals for the bundled product, and a graded-simple summand lies in one of them); Lemma 15.67; (15.bundlesum).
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

open Matrix
open scoped Kronecker

/-! ### The abstract form -/

section Abstract

open SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

variable {A : FinSuperStarAlgebra}

theorem leftMat_injective_apply {x y : Fin A.N → ℂ} (h : A.leftMat x = A.leftMat y) : x = y := by
  have hx := A.mul_one' x
  have hy := A.mul_one' y
  rw [← leftMat_mulVec, h, leftMat_mulVec, A.mul_one'] at hx
  rw [← hx]

/-- **An even map of `F` commuting with both multiplications is the left multiplication by an even central element**:
the ideal property of a part `Θ′_c` for the product of `F` makes `θ = L_(θ 1)` with `θ 1` even and central. -/
theorem evenCentral_of_bimodule (θ : Matrix (Fin A.N) (Fin A.N) ℂ)
    (hl : ∀ x y, θ *ᵥ A.mul x y = A.mul (θ *ᵥ x) y) (hr : ∀ x y, θ *ᵥ A.mul x y = A.mul x (θ *ᵥ y))
    (hγ : A.γ * θ = θ * A.γ) :
    A.EvenCentral (θ *ᵥ A.u) ∧ θ = A.leftMat (θ *ᵥ A.u) := by
  have hL : ∀ z, θ *ᵥ z = A.mul (θ *ᵥ A.u) z := fun z => by
    conv_lhs => rw [← A.one_mul' z]
    rw [hl]
  have hR : ∀ z, θ *ᵥ z = A.mul z (θ *ᵥ A.u) := fun z => by
    conv_lhs => rw [← A.mul_one' z]
    rw [hr]
  refine ⟨⟨?_, fun y => by rw [← hR, ← hL]⟩, ?_⟩
  · rw [Matrix.mulVec_mulVec, hγ, ← Matrix.mulVec_mulVec, γ_u]
  · refine Matrix.toLin'.injective (LinearMap.ext fun z => ?_)
    change θ *ᵥ z = A.leftMat (θ *ᵥ A.u) *ᵥ z
    rw [leftMat_mulVec, hL]

variable {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]

/-- **A nonzero operator whose compression is a minimal even central idempotent lies under one part** (Lemma 15.72,
Step 8: a graded-simple summand lies in one of the ideals): let `W` be an isometry onto the fibre `P = W Wᴴ`, `Θ_c`
(`c ∈ s`) orthogonal idempotents with the sum `1` commuting with `P`, whose compressions `Wᴴ Θ_c W` are the left
multiplications by even central `q_c`. If a self-adjoint idempotent `G = P G` compresses to the left multiplication by
an even central `p`, minimal among the even central idempotents, and `G ≠ 0`, then `Θ_c G = G` for some `c ∈ s`. -/
theorem exists_part_of_compressions (W : Matrix V (Fin A.N) ℂ) (hW : Wᴴ * W = 1) (s : Finset ι)
    (Θ : ι → Matrix V V ℂ) (hΘh : ∀ c ∈ s, (Θ c)ᴴ = Θ c) (hΘi : ∀ c ∈ s, Θ c * Θ c = Θ c)
    (hΘo : ∀ c ∈ s, ∀ c' ∈ s, c ≠ c' → Θ c * Θ c' = 0) (hΘs : ∑ c ∈ s, Θ c = 1)
    (hΘP : ∀ c ∈ s, Θ c * (W * Wᴴ) = W * Wᴴ * Θ c) (q : ι → Fin A.N → ℂ) (hq : ∀ c ∈ s, A.EvenCentral (q c))
    (hqW : ∀ c ∈ s, Wᴴ * Θ c * W = A.leftMat (q c)) {G : Matrix V V ℂ} (hGP : W * Wᴴ * G = G)
    (hGh : Gᴴ = G) (hGG : G * G = G) {p : Fin A.N → ℂ} (hGW : Wᴴ * G * W = A.leftMat p) (hp : A.EvenCentral p)
    (hmin : A.mul p p = p → ∀ e, A.EvenCentral e → A.mul e e = e → A.mul e p = e → e = 0 ∨ e = p)
    (hG0 : G ≠ 0) :
    ∃ c ∈ s, Θ c * G = G := by
  set P := W * Wᴴ with hPdef
  have hPh : Pᴴ = P := by rw [hPdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hGP' : G * P = G := by
    have := congrArg Matrix.conjTranspose hGP
    rwa [Matrix.conjTranspose_mul, hPh, hGh] at this
  have hWP : Wᴴ * P = Wᴴ := by rw [hPdef, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hPW : P * W = W := by rw [hPdef, Matrix.mul_assoc, hW, Matrix.mul_one]
  -- the compressions multiply as the operators
  have hcomp : ∀ X Y : Matrix V V ℂ, X * P = P * X → (Wᴴ * X * W) * (Wᴴ * Y * W) = Wᴴ * (X * Y) * W := by
    intro X Y hX
    rw [show (Wᴴ * X * W) * (Wᴴ * Y * W) = Wᴴ * (X * P) * Y * W by
      simp only [hPdef, Matrix.mul_assoc], hX, ← Matrix.mul_assoc, hWP, Matrix.mul_assoc Wᴴ X Y]
  have hcompG : (Wᴴ * G * W) * (Wᴴ * G * W) = Wᴴ * (G * G) * W := by
    rw [show (Wᴴ * G * W) * (Wᴴ * G * W) = Wᴴ * (G * P) * G * W by
      simp only [hPdef, Matrix.mul_assoc], hGP', Matrix.mul_assoc Wᴴ G G]
  have hpp : A.mul p p = p := by
    apply leftMat_injective_apply
    rw [leftMat_mul, ← hGW, hcompG, hGG]
  have hp0 : p ≠ 0 := by
    intro h0
    apply hG0
    have h : W * (Wᴴ * G * W) * Wᴴ = 0 := by rw [hGW, h0, map_zero, Matrix.mul_zero, Matrix.zero_mul]
    rw [show W * (Wᴴ * G * W) * Wᴴ = P * G * P by simp only [hPdef, Matrix.mul_assoc], hGP, hGP'] at h
    exact h
  have hqq : ∀ c c' : s, A.mul (q c) (q c') = if c = c' then q c else 0 := by
    intro c c'
    apply leftMat_injective_apply
    rw [leftMat_mul, ← hqW c c.2, ← hqW c' c'.2, hcomp _ _ (hΘP c c.2)]
    split_ifs with h
    · rw [h, hΘi c' c'.2, hqW c' c'.2]
    · rw [hΘo c c.2 c' c'.2 (fun e => h (Subtype.ext e)), Matrix.mul_zero, Matrix.zero_mul, map_zero]
  have hsum : ∑ c : s, q c = A.u := by
    apply leftMat_injective_apply
    rw [map_sum, leftMat_u]
    rw [Finset.sum_coe_sort s (fun c => A.leftMat (q c))]
    rw [← Finset.sum_congr rfl hqW, ← Matrix.sum_mul, ← Matrix.mul_sum, hΘs, Matrix.mul_one, hW]
  obtain ⟨c, hc, -⟩ := exists_unique_ideal_of_minimal (A := A) (fun c : s => q c) (fun c => hq c c.2) hqq hsum hp
    hpp hp0 (hmin hpp)
  refine ⟨c, c.2, ?_⟩
  have hm : Wᴴ * (G * Θ c) * W = Wᴴ * G * W := by
    rw [← hcomp _ _ (by rw [hGP', hGP] : G * P = P * G), hGW, hqW c c.2, ← leftMat_mul, hc]
  have hGT : G * Θ c = G := by
    have h : W * (Wᴴ * (G * Θ c) * W) * Wᴴ = W * (Wᴴ * G * W) * Wᴴ := by rw [hm]
    rw [show W * (Wᴴ * (G * Θ c) * W) * Wᴴ = P * G * Θ c * P by simp only [hPdef, Matrix.mul_assoc],
      show W * (Wᴴ * G * W) * Wᴴ = P * G * P by simp only [hPdef, Matrix.mul_assoc], hGP, hGP',
      Matrix.mul_assoc, hΘP c c.2, ← Matrix.mul_assoc, hGP'] at h
    exact h
  have := congrArg Matrix.conjTranspose hGT
  rw [Matrix.conjTranspose_mul, hGh] at this
  rwa [hΘh c c.2] at this

/-- **The same, with the parts given as even bimodule maps of `F` and the summand by its trace** (Lemma 15.72, Step 8):
when `F` is special and all its graded-simple summands have the dimension `d > 0`, an even central idempotent of trace
`d` is the unit of one summand, hence minimal; the compressions of the parts, commuting with both multiplications and
with the parity, are the multiplications by even central elements. -/
theorem exists_part_of_bimodule_tau (hsp : A.m * A.mᴴ = 1) {dim : ℕ} (hd0 : 0 < dim)
    (hd : ∀ (Z : A.EvenBlocks) l, Z.k l = dim) (W : Matrix V (Fin A.N) ℂ) (hW : Wᴴ * W = 1) (s : Finset ι)
    (Θ : ι → Matrix V V ℂ) (hΘh : ∀ c ∈ s, (Θ c)ᴴ = Θ c) (hΘi : ∀ c ∈ s, Θ c * Θ c = Θ c)
    (hΘo : ∀ c ∈ s, ∀ c' ∈ s, c ≠ c' → Θ c * Θ c' = 0) (hΘs : ∑ c ∈ s, Θ c = 1)
    (hΘP : ∀ c ∈ s, Θ c * (W * Wᴴ) = W * Wᴴ * Θ c)
    (hθ : ∀ c ∈ s, (∀ x y, (Wᴴ * Θ c * W) *ᵥ A.mul x y = A.mul ((Wᴴ * Θ c * W) *ᵥ x) y) ∧
      (∀ x y, (Wᴴ * Θ c * W) *ᵥ A.mul x y = A.mul x ((Wᴴ * Θ c * W) *ᵥ y)) ∧
      A.γ * (Wᴴ * Θ c * W) = (Wᴴ * Θ c * W) * A.γ)
    {G : Matrix V V ℂ} (hGP : W * Wᴴ * G = G) (hGh : Gᴴ = G) (hGG : G * G = G) {p : Fin A.N → ℂ}
    (hGW : Wᴴ * G * W = A.leftMat p) (hp : A.EvenCentral p) (hτ : A.τ p = dim) (hG0 : G ≠ 0) :
    ∃ c ∈ s, Θ c * G = G :=
  exists_part_of_compressions W hW s Θ hΘh hΘi hΘo hΘs hΘP (fun c => (Wᴴ * Θ c * W) *ᵥ A.u)
    (fun c hc => (evenCentral_of_bimodule _ (hθ c hc).1 (hθ c hc).2.1 (hθ c hc).2.2).1)
    (fun c hc => (evenCentral_of_bimodule _ (hθ c hc).1 (hθ c hc).2.1 (hθ c hc).2.2).2)
    hGP hGh hGG hGW hp (fun hpp e he hee hep => by
      obtain ⟨Z⟩ := nonempty_evenBlocks A
      obtain ⟨l, rfl⟩ := eq_block_of_τ hsp Z hd0 (hd Z) hp hpp hτ
      exact Z.z_minimal l he hee hep) hG0

end Abstract

/-! ### At the printed family -/

section Bundle

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "HA" => (zeroAlgCode M xfer roots conj keep positive d hpc).H

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The parts `Θ′_c` of `𝒩 ⊗ 𝔄̲` are orthogonal projections commuting with `𝒩`, orthogonal for different places,
with the sum `1`** (Lemma 15.67). -/
theorem zeroAlgTheta_facts (O : OuterOpening (shoreFamily M)) :
    (∀ l r, zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r *
        zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r =
          zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r ∧
      (zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r)ᴴ =
        zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r ∧
      ∀ z : Fin k → ℂ, zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r *
          zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R z =
        zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R z *
          zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r) ∧
    (∀ l r l' r', (l, r) ≠ (l', r') → zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r *
      zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l' r' = 0) ∧
    ∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
      zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r = 1 := by
  have full := (shoreFamily M).card_pt_of_full O.sort O.full
  obtain ⟨h1, h2, h3⟩ := realizedTheta_facts O.res
    (partBim M xfer roots conj keep positive d (gradeZeroAlgBundle M xfer roots conj keep positive d hpc))
    (Codes.FrameChain.frameChainOf (shoreFamily M) (bundleFamily lxfer (partCFamily M xfer roots conj keep positive d hpc))
      (bundleMixed lxfer (partCFamily M xfer roots conj keep positive d hpc)) Cs O R)
    (shoreFamily_mixedLiteral M) full
  refine ⟨fun l r => ⟨(h1 l r).1, (h1 l r).2.1, fun z => ?_⟩, h2, h3⟩
  let a : Matrix (Fin k) Unit ℂ := Matrix.of fun i _ => z i
  have h : leftMulR (frobRegAlg R) z = frobeniusLeftAction (Cs.compMul R.ι) a := by
    ext i j
    rw [Structure.frobeniusLeftAction_apply]
    rfl
  unfold zeroAlgLeft
  rw [h]
  exact (h1 l r).2.2.1 a

/-- **(c): under `e` every nonzero numbered summand lies in the lift at one place** (Lemma 15.72, Step 8): read at `e`
in a special fibre algebra `F` whose graded-simple summands all have the dimension `d` (an isometry `W` onto the range
of `L_e ⊗ 1`), let the parts `Θ′_c` compress to even maps commuting with both multiplications of `F` (the lifts are
ideals for the bundled product), and let `(L_e ⊗ 1) 𝔭_i` compress to the multiplication by an even central `p` of
trace `d`. If `(L_e ⊗ 1) 𝔭_i ≠ 0`, it lies in the lift at some place `c = (l, r)`. -/
theorem exists_cutSummandAtPlace (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    {A : SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra} (hsp : A.m * A.mᴴ = 1) {dim : ℕ} (hd0 : 0 < dim)
    (hd : ∀ (Z : A.EvenBlocks) l, Z.k l = dim) (W : Matrix (Fin k × HA) (Fin A.N) ℂ) (hW : Wᴴ * W = 1)
    (hWe : W * Wᴴ = zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e)
    (hθ : ∀ l r, O.sort l = false → O.sort r = true →
      (∀ x y, (Wᴴ * zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r * W) *ᵥ A.mul x y =
        A.mul ((Wᴴ * zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r * W) *ᵥ x) y) ∧
      (∀ x y, (Wᴴ * zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r * W) *ᵥ A.mul x y =
        A.mul x ((Wᴴ * zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r * W) *ᵥ y)) ∧
      A.γ * (Wᴴ * zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r * W) =
        (Wᴴ * zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O l r * W) * A.γ)
    (i : Cs.X centreSortJ) {p : Fin A.N → ℂ}
    (hpW : Wᴴ * zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i * W = A.leftMat p)
    (hp : A.EvenCentral p) (hτ : A.τ p = dim)
    (h0 : zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i ≠ 0) :
    ∃ l r, O.sort l = false ∧ O.sort r = true ∧ CutSummandAtPlace M xfer roots conj keep positive d lxfer hpc R O e i l r := by
  obtain ⟨h1, h2, h3⟩ := zeroAlgTheta_facts M xfer roots conj keep positive d lxfer hpc R O
  set s := Finset.univ.filter (fun l => O.sort l = false) ×ˢ Finset.univ.filter (fun r => O.sort r = true) with hs
  have mem : ∀ c ∈ s, O.sort c.1 = false ∧ O.sort c.2 = true := fun c hc => by
    rw [hs, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hc
    exact ⟨hc.1.2, hc.2.2⟩
  have hGP : zeroAlgLeft M xfer roots conj keep positive d lxfer hpc R e *
      zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i =
        zeroAlgFirstCut M xfer roots conj keep positive d lxfer hpc R e i := by
    unfold zeroAlgFirstCut
    rw [← Matrix.mul_assoc, ← zeroAlgLeft_mul, hc.2.1]
  obtain ⟨c, hcs, hcG⟩ := exists_part_of_bimodule_tau hsp hd0 hd W hW s
    (fun c => zeroAlgTheta M xfer roots conj keep positive d lxfer hpc R O c.1 c.2)
    (fun c _ => (h1 c.1 c.2).2.1) (fun c _ => (h1 c.1 c.2).1)
    (fun c _ c' _ hne => h2 c.1 c.2 c'.1 c'.2 (by simpa using hne))
    (by rw [hs, Finset.sum_product]; exact h3)
    (fun c _ => by rw [hWe]; exact (h1 c.1 c.2).2.2 e)
    (fun c hc' => hθ c.1 c.2 (mem c hc').1 (mem c hc').2)
    (by rw [hWe]; exact hGP) (zeroAlgFirstCut_herm M xfer roots conj keep positive d lxfer hpc R hc i)
    (zeroAlgFirstCut_idem M xfer roots conj keep positive d lxfer hpc R hc i) hpW hp hτ h0
  exact ⟨c.1, c.2, (mem c hcs).1, (mem c hcs).2, hcG⟩

end Bundle

end SymPlGH.Paper.Section15Steps
