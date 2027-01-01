module

public import SymPlGH.Paper.Separation.GramClassIndex
public import SymPlGH.Paper.GridRankBound

@[expose] public section

attribute [local simp] Function.swap

/-!
# Theorem 22.8: the phases are the Gram phases at the sample

Theorem 22.8 of the paper, last sentence: in the factorisation
`B(x,y) = λ θ_x θ'_y H(a(x), a'(y)) ∏_j κ_j^{[s_j(x) ≠ s'_j(y)]}`, with the indices the Gram
classes at the sample `z₀`, the phases are the Gram phases at `z₀`: on their supports the matrix
`B(z₀) B(z₀)*` has the phase `[a(x) = a(x')] θ_x conj θ_x'`, and the matrix `B(z₀)ᵀ conj B(z₀)`
has the phase `[a'(y) = a'(y')] θ'_y conj θ'_y'`. Off the supports both sides are zero, the
supports being the Gram classes.

* `exists_crossGrid_gramPhases_at_sample`: the grid built at the sample, with the phases;
* `separation_gramPhases`: Theorem 22.8 with its last sentence.
-/

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Structure.Characters
open SymPlGH.Structure.Cross (complexTable unitPhase cubeWord card_shoreFibre isTorsion_of_unit gridFactor_cubeWord
  dressedCrossTable_read card_leftDomain card_rightDomain)
open scoped Matrix BigOperators ComplexConjugate


section Helpers

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem unitPhase_mul_pos {s : ℝ} (hs : 0 < s) (a : ℂ) :
    unitPhase ((s : ℂ) * a) = unitPhase a := by
  unfold unitPhase
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  by_cases ha : a = 0
  · simp [ha]
  · have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr ha)
    push_cast
    field_simp

private theorem unitPhase_real_pos {t : ℝ} (ht : 0 < t) : unitPhase (t : ℂ) = 1 := by
  unfold unitPhase
  rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  exact div_self (by exact_mod_cast ht.ne')

private theorem transpose_conj_mul_apply (M : Matrix X Y ℂ) (y y' : Y) :
    (Mᵀ * M.map (starRingEnd ℂ)) y y' = (Mᴴ * M) y' y := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.conjTranspose_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem gram_self_real (M : Matrix X Y ℂ) (x : X) :
    (M * Mᴴ) x x = ((∑ y, Complex.normSq (M x y) : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj]
  push_cast; rfl

private theorem gram_self_real' (M : Matrix X Y ℂ) (y : Y) :
    (Mᴴ * M) y y = ((∑ x, Complex.normSq (M x y) : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, mul_comm _ (M _ y),
    Complex.mul_conj]
  push_cast; rfl

private theorem gram_self_pos (M : Matrix X Y ℂ) (x : X) {y : Y} (h : M x y ≠ 0) :
    0 < ∑ y, Complex.normSq (M x y) :=
  lt_of_lt_of_le (Complex.normSq_pos.mpr h)
    (Finset.single_le_sum (fun y _ => Complex.normSq_nonneg (M x y)) (Finset.mem_univ y))

private theorem gram_self_pos' (M : Matrix X Y ℂ) (y : Y) {x : X} (h : M x y ≠ 0) :
    0 < ∑ x, Complex.normSq (M x y) :=
  lt_of_lt_of_le (Complex.normSq_pos.mpr h)
    (Finset.single_le_sum (fun x _ => Complex.normSq_nonneg (M x y)) (Finset.mem_univ x))

end Helpers

section Scaling

private theorem gram_smul_ {m n : Type*} [Fintype n] (k : ℂ) (M : Matrix m n ℂ) :
    (k • M) * (k • M)ᴴ = ((‖k‖ ^ 2 : ℝ) : ℂ) • (M * Mᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.mul_conj']
  push_cast
  rfl

private theorem gram_smul_' {m n : Type*} [Fintype m] (k : ℂ) (M : Matrix m n ℂ) :
    (k • M)ᴴ * (k • M) = ((‖k‖ ^ 2 : ℝ) : ℂ) • (Mᴴ * M) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    mul_comm, Complex.mul_conj']
  push_cast
  rfl


end Scaling

variable {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K}
local notation "Dom" => crossDomains l r

open Classical in
/-- The cross grid of a nonhard lifted block with more than one colour on some
side, built at the sample `z₀`: two colours have the same index exactly when their entry in the
Gram matrix of the deformed block at `z₀` is not zero, and on the support the phases of the two
Gram matrices are those of the grid. -/
theorem exists_crossGrid_gramPhases_at_sample {q : ℕ} (D : TwinPhaseCompletionData F l r q q)
    {c : F.K} (hc : c ≠ 0) (hBlock : ∀ x y, D.originalPresentation.block x y = c⁻¹ * B x y)
    (reduced : D.HasReducedCore) (coreNe : ∀ i j, D.core i j ≠ 0)
    (inv : IsUnit (Matrix.of fun i j => F.complexEmbedding (D.core i j)))
    (phaseOrder : ∀ x y, IsOfFinOrder (unitPhase (F.complexEmbedding (c⁻¹ * B x y))))
    (notHardD : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (lpos : 0 < l) (rpos : 0 < r) (small : ¬ (l ≤ 1 ∧ r ≤ 1))
    {g m n d : ℕ} (left : Fin l ≃ Fin m × Cube d) (right : Fin r ≃ Fin n × Cube d)
    (base : Fin g → Multiplicative ℤ) (parameter : Fin d → Fin g → Multiplicative ℤ)
    (complete : ∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N ↔
      ∃ z : Fin g → Qbarˣ, N = laurentDresser (pureGridLaurentExponent left right base parameter) z)
    {avoid : MvPolynomial (Fin g) ℂ}
    (X : FixedTopProjections (D.dressedLaurentFamily (pureGridLaurentExponent left right base parameter))
      avoid) :
    let A := D.dressedLaurentFamily (pureGridLaurentExponent left right base parameter) X.z₀
    ∃ grid : CrossGrid (complexTable F B),
      (∀ x x', grid.leftLabel x = grid.leftLabel x' ↔ (A * Aᴴ) x x' ≠ 0) ∧
      (∀ y y', grid.rightLabel y = grid.rightLabel y' ↔ (Aᴴ * A) y y' ≠ 0) ∧
      (∀ x x', unitPhase ((A * Aᴴ) x x') =
        if grid.leftLabel x = grid.leftLabel x' then
          grid.leftPhase x * starRingEnd ℂ (grid.leftPhase x') else 0) ∧
      (∀ y y', unitPhase ((Aᴴ * A) y' y) =
        if grid.rightLabel y = grid.rightLabel y' then
          grid.rightPhase y * starRingEnd ℂ (grid.rightPhase y') else 0) := by
  intro A
  let _ : Nonempty (Fin l) := ⟨⟨0, lpos⟩⟩
  let _ : Nonempty (Fin r) := ⟨⟨0, rpos⟩⟩
  let Lx : Fin l ≃ crossDomains l r 0 := leftDomainEquiv l r
  let Ry : Fin r ≃ crossDomains l r 1 := rightDomainEquiv l r
  have : Nonempty (crossDomains l r 0) := ⟨Lx ⟨0, lpos⟩⟩
  have : Nonempty (crossDomains l r 1) := ⟨Ry ⟨0, rpos⟩⟩
  have sourceOrder : ∀ x y, IsOfFinOrder (SymPlGH.Statement.qbarComplexPhase
      (D.dressedCrossTable 1 x y)) := by
    intro x y
    obtain ⟨i, rfl⟩ := Lx.surjective x
    obtain ⟨j, rfl⟩ := Ry.surjective y
    rw [dressedCrossTable_read, hBlock]
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (phaseOrder i j)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, qbarComplexEmbedding.injective ?_⟩
    rw [map_pow, SymPlGH.Statement.qbarComplexPhase_embed, map_one, ← hpow]
    rfl
  obtain ⟨shore, large⟩ : ∃ shore : Fin 2, 1 < Fintype.card (crossDomains l r shore) := by
    rcases not_and_or.mp small with hl | hr
    · exact ⟨0, by rw [card_leftDomain]; omega⟩
    · exact ⟨1, by rw [card_rightDomain]; omega⟩
  obtain ⟨G, w, hseed, hw⟩ := exists_sampleCoreGridFrame D large left right base parameter complete
    reduced coreNe inv notHardD X
  obtain ⟨Tn⟩ := G.nonempty_physicalGridTensor reduced coreNe notHardD sourceOrder
  obtain ⟨wL, coordL, wLpos, pairL, -⟩ :=
    Tn.exists_uniformShoreGridMoments reduced coreNe notHardD false
  obtain ⟨wR, coordR, wRpos, pairR, -⟩ :=
    Tn.exists_uniformShoreGridMoments reduced coreNe notHardD true
  let e := qbarComplexEmbedding
  let leftLabel : Fin l → Fin G.count := fun x => (G.leftCoordinate (Lx x)).1
  let rightLabel : Fin r → Fin G.count := fun y => (G.rightCoordinate (Ry y)).1
  let leftWord : Fin l → Word G.dimension := fun x => cubeWord (G.leftCoordinate (Lx x)).2
  let rightWord : Fin r → Word G.dimension := fun y => cubeWord (G.rightCoordinate (Ry y)).2
  have readL : ∀ x, (coordL (Lx x)).1 = leftLabel x ∧
      (coordL (Lx x)).2.2 = wordToCube (leftWord x) := by
    intro x
    have h := pairL (Lx x)
    refine ⟨congrArg Prod.fst h, (congrArg Prod.snd h).trans ?_⟩
    exact ((SymPlGH.Structure.Cross.cubeWord_eq_iff _ _).mp rfl)
  have readR : ∀ y, (coordR (Ry y)).1 = rightLabel y ∧
      (coordR (Ry y)).2.2 = wordToCube (rightWord y) := by
    intro y
    have h := pairR (Ry y)
    refine ⟨congrArg Prod.fst h, (congrArg Prod.snd h).trans ?_⟩
    exact ((SymPlGH.Structure.Cross.cubeWord_eq_iff _ _).mp rfl)
  have strict : ∀ ν, e (G.parameter ν : Qbar) ^ 2 ≠ 1 := by
    intro ν h
    apply G.strict ν
    apply e.injective
    rw [map_pow, h, map_one]
  let grid : CrossGrid (complexTable F B) :=
    { classes := G.count
      bits := G.dimension
      leftLabel := leftLabel
      rightLabel := rightLabel
      leftWord := leftWord
      rightWord := rightWord
      leftSize := wL
      rightSize := wR
      leftSize_pos := wLpos
      rightSize_pos := wRpos
      left_card := card_shoreFibre Lx coordL leftLabel leftWord readL
      right_card := card_shoreFibre Ry coordR rightLabel rightWord readR
      scale := F.complexEmbedding c * e (Tn.scale : Qbar)
      scale_ne_zero := mul_ne_zero ((map_ne_zero _).mpr hc) ((map_ne_zero _).mpr Tn.scale.ne_zero)
      leftPhase := fun x => e (Tn.left (Lx x) : Qbar)
      rightPhase := fun y => e (Tn.right (Ry y) : Qbar)
      leftPhase_torsion := fun x => isTorsion_of_unit (Tn.leftOrder _)
      rightPhase_torsion := fun y => isTorsion_of_unit (Tn.rightOrder _)
      core := fun a b => e (Tn.hadamard a b : Qbar)
      core_torsion := fun a b => isTorsion_of_unit (Tn.hadamardOrder a b)
      hadamard := by
        have := Tn.isHadamard.mul_conjTranspose
        rwa [Fintype.card_fin] at this
      coupling := fun ν => e (G.parameter ν : Qbar)
      coupling_ne_zero := fun ν => (map_ne_zero _).mpr (G.parameter ν).ne_zero
      coupling_ne_one := fun ν h => strict ν (by rw [h, one_pow])
      coupling_ne_neg_one := fun ν h => strict ν (by rw [h]; norm_num)
      entry := fun x y => by
        have read := congrArg e (Tn.read (Lx x) (Ry y))
        rw [dressedCrossTable_read, hBlock] at read
        change F.complexEmbedding (B x y) = _
        have split : F.complexEmbedding (B x y) =
            F.complexEmbedding c * F.complexEmbedding (c⁻¹ * B x y) := by
          rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
        rw [split]
        change F.complexEmbedding c * e (F.intoQbar (c⁻¹ * B x y)) = _
        rw [read]
        simp only [map_mul]
        rw [gridFactor_cubeWord]
        ring }
  -- the deformed block at the sample is the numbered dressed table at the seed
  have atSeed : A = D.numberedDressedMatrix G.seed := by
    rw [hseed, ← D.dressedLaurentFamily_exact, hw]
  have leftGram : ∀ x x', (A * Aᴴ) x x' =
      ((D.dressedCrossTable G.seed * exactCrossAdjoint (D.dressedCrossTable G.seed)).map e)
        (Lx x) (Lx x') := by
    intro x x'
    rw [atSeed, ← D.numberedDressedLeftGram_eq]
    rfl
  have rightGram : ∀ y y', (Aᴴ * A) y y' =
      ((exactCrossAdjoint (D.dressedCrossTable G.seed) * D.dressedCrossTable G.seed).map e)
        (Ry y) (Ry y') := by
    have numbered :
        ((exactCrossAdjoint (D.dressedCrossTable G.seed) * D.dressedCrossTable G.seed).map e).submatrix
          Ry Ry = (D.numberedDressedMatrix G.seed)ᴴ * D.numberedDressedMatrix G.seed := by
      rw [Matrix.map_mul, exactCrossAdjoint_complex]
      rw [← Matrix.submatrix_mul_equiv _ _ Ry Lx Ry, ← Matrix.conjTranspose_submatrix]
      rfl
    intro y y'
    rw [atSeed, ← numbered]
    rfl
  have conjInv (u : Qbarˣ) (hu : IsOfFinOrder u) :
      e ((u : Qbarˣ)⁻¹ : Qbar) = starRingEnd ℂ (e (u : Qbar)) := by
    have hu' : IsOfFinOrder (e (u : Qbar)) := by
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
      rw [← map_pow, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, map_one]
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hu'
    have norm1 : ‖e (u : Qbar)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow hn.ne'
    rw [map_inv₀, Complex.inv_def, Complex.normSq_eq_norm_sq, norm1]
    simp
  have phaseOf (w : Qbar) : unitPhase (e w) = e (SymPlGH.Statement.qbarComplexPhase w) := by
    rw [SymPlGH.Statement.qbarComplexPhase_embed]; rfl
  refine ⟨grid, fun x x' => ?_, fun y y' => ?_, fun x x' => ?_, fun y y' => ?_⟩
  rotate_left 2
  · rw [leftGram x x', Matrix.map_apply, phaseOf]
    have h := Tn.leftGram (Lx x) (Lx x')
    change SymPlGH.Statement.qbarComplexPhase
      ((D.dressedCrossTable G.seed * exactCrossAdjoint (D.dressedCrossTable G.seed))
        (Lx x) (Lx x')) = _ at h
    rw [h]
    by_cases hc : (G.leftCoordinate (Lx x)).1 = (G.leftCoordinate (Lx x')).1
    · rw [if_pos hc, if_pos (show grid.leftLabel x = grid.leftLabel x' from hc)]
      change e (((Tn.left (Lx x) / Tn.left (Lx x') : Qbarˣ)) : Qbar) =
        e (Tn.left (Lx x) : Qbar) * starRingEnd ℂ (e (Tn.left (Lx x') : Qbar))
      rw [div_eq_mul_inv, Units.val_mul, map_mul, Units.val_inv_eq_inv_val, conjInv _ (Tn.leftOrder _)]
    · rw [if_neg hc, if_neg (show ¬ grid.leftLabel x = grid.leftLabel x' from hc), map_zero]
  · rw [rightGram y' y, Matrix.map_apply, phaseOf]
    have h := Tn.rightGram (Ry y') (Ry y)
    change SymPlGH.Statement.qbarComplexPhase
      ((exactCrossAdjoint (D.dressedCrossTable G.seed) * D.dressedCrossTable G.seed)
        (Ry y') (Ry y)) = _ at h
    rw [h]
    by_cases hc : (G.rightCoordinate (Ry y)).1 = (G.rightCoordinate (Ry y')).1
    · rw [if_pos hc.symm, if_pos (show grid.rightLabel y = grid.rightLabel y' from hc)]
      change e (((Tn.right (Ry y) / Tn.right (Ry y') : Qbarˣ)) : Qbar) =
        e (Tn.right (Ry y) : Qbar) * starRingEnd ℂ (e (Tn.right (Ry y') : Qbar))
      rw [div_eq_mul_inv, Units.val_mul, map_mul, Units.val_inv_eq_inv_val, conjInv _ (Tn.rightOrder _)]
    · rw [if_neg (Ne.symm hc), if_neg (show ¬ grid.rightLabel y = grid.rightLabel y' from hc),
        map_zero]
  · change (G.leftClass (D.quotientClass (Lx x).val)).1 =
      (G.leftClass (D.quotientClass (Lx x').val)).1 ↔ _
    rw [G.leftComponent, G.leftComponent, leftGram]
    exact (G.leftChart.support _ _).symm
  · change (G.rightClass (D.quotientClass (Ry y).val)).1 =
      (G.rightClass (D.quotientClass (Ry y').val)).1 ↔ _
    rw [G.rightComponent, G.rightComponent, rightGram]
    exact (G.rightChart.support _ _).symm

open Classical in
/-- **Separation (Theorem 22.8)**, with the index the Gram class at `z₀` and the phases the Gram
phases at `z₀`.
Let `B` be a lifted block (no zero entry, twins differing by roots of unity,
twin classes of one size on each side, invertible quotient by twins, entry
phases roots of unity up to one scalar) whose bipartite problem is not
`#P`-hard; one colour on each side is allowed. Its phased presentation `D` of
`c⁻¹ B` has a monomial parametrisation `z ↦ Π(z)` of its Ising torus by Laurent
exponents `ε`, and `B(z)` is the block deformed along it. For every nonzero
polynomial `avoid` there are the data of Lemma 22.4 for `B(z)`, a connected open
set `U` and a sample `z₀ ∈ U`, and a factorisation
`B(x,y) = λ θ_x θ'_y H(a(x), a'(y)) ∏_j κ_j^{[s_j(x) ≠ s'_j(y)]}` (`CrossGrid`:
root-of-unity phases, a Hadamard matrix `H` of order `m` with root-of-unity
entries, couplings different from `0, ±1`, each pair of bit vector and index
carried by the same number of colours on each side), in which two left colours
have the same index exactly when they lie in one Gram class of `B(z₀)`, and two
right colours exactly when they lie in one Gram class of `B(z₀)*`; and on their supports
`B(z₀) B(z₀)*` has the phase `[a(x) = a(x')] θ_x conj θ_x'` and `B(z₀)ᵀ conj B(z₀)` has the
phase `[a'(y) = a'(y')] θ'_y conj θ'_y'`. -/
theorem separation_gramPhases (lifted : LiftedTable (complexTable F B))
    (notHard : ¬ IsTuringHard (unmarkedPresentation F B).symmetricBlockPresentation) :
    ∃ (q : ℕ) (D : TwinPhaseCompletionData F l r q q) (c : F.K) (g : ℕ)
      (exponent : Fin l → Fin r → Fin g → ℤ),
      c ≠ 0 ∧ (∀ x y, D.originalPresentation.block x y = c⁻¹ * B x y) ∧
      (∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N ↔
        ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) ∧
      ∀ avoid : MvPolynomial (Fin g) ℂ, avoid ≠ 0 →
        ∃ (X : FixedTopProjections (deformedBlock (complexTable F B) exponent) avoid)
          (grid : CrossGrid (complexTable F B)),
          (∀ x x', grid.leftLabel x = grid.leftLabel x' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀) x x') ∧
          (∀ y y', grid.rightLabel y = grid.rightLabel y' ↔
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀)ᴴ y y') ∧
          (∀ x x', unitPhase ((deformedBlock (complexTable F B) exponent X.z₀ *
              (deformedBlock (complexTable F B) exponent X.z₀)ᴴ) x x') =
            if grid.leftLabel x = grid.leftLabel x' then
              grid.leftPhase x * starRingEnd ℂ (grid.leftPhase x') else 0) ∧
          (∀ y y', unitPhase (((deformedBlock (complexTable F B) exponent X.z₀)ᵀ *
              (deformedBlock (complexTable F B) exponent X.z₀).map (starRingEnd ℂ)) y y') =
            if grid.rightLabel y = grid.rightLabel y' then
              grid.rightPhase y * starRingEnd ℂ (grid.rightPhase y') else 0) := by
  have lpos := lifted.1
  have rpos := lifted.2.1
  obtain ⟨q, D, c, hc, hOrig, hBlock, reduced, coreNe, inv, phaseOrder⟩ :=
    SymPlGH.Structure.Cross.exists_twinPhaseData lifted
  have notHardD : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation := by
    rw [hOrig]
    exact SymPlGH.Structure.Cross.not_hard_scaled c⁻¹ (inv_ne_zero hc) notHard
  obtain ⟨g, m, n, d, left, right, base, parameter, complete⟩ :=
    D.exists_actualCrossLaurentExponents lpos rpos reduced coreNe notHardD
  let exponent := pureGridLaurentExponent left right base parameter
  refine ⟨q, D, c, g, exponent, hc, hBlock, complete, fun avoid avoidLive => ?_⟩
  have legal (z : Fin g → Qbarˣ) : D.RespectsActualCrossRelations (laurentDresser exponent z) :=
    (complete _).mpr ⟨z, rfl⟩
  let _ : Nonempty (Fin l) := ⟨⟨0, lpos⟩⟩
  let _ : Nonempty (Fin r) := ⟨⟨0, rpos⟩⟩
  obtain ⟨X⟩ := nonempty_fixedTopProjections D exponent legal reduced coreNe inv notHardD
    avoid avoidLive
  let k := F.complexEmbedding c
  have hk : k ≠ 0 := (map_ne_zero _).mpr hc
  have family : (fun z => k • D.dressedLaurentFamily exponent z) =
      deformedBlock (complexTable F B) exponent := by
    funext z
    rw [dressedLaurentFamily_eq_smul D hBlock, smul_smul, mul_inv_cancel₀ hk, one_smul]
  let X' : FixedTopProjections (deformedBlock (complexTable F B) exponent) avoid :=
    family ▸ X.smul hk
  have sample : X'.z₀ = X.z₀ := (FixedTopProjections.transport_z₀ family _).trans rfl
  refine ⟨X', ?_⟩
  rw [sample]
  let M := deformedBlock (complexTable F B) exponent X.z₀
  have scaled : D.dressedLaurentFamily exponent X.z₀ = k⁻¹ • M :=
    dressedLaurentFamily_eq_smul D hBlock exponent X.z₀
  have sLive : ((‖k⁻¹‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (inv_ne_zero hk)))
  by_cases small : l ≤ 1 ∧ r ≤ 1
  · have sub : ∀ (a b : Fin l), a = b := fun a b => Fin.ext (by omega)
    have sub' : ∀ (a b : Fin r), a = b := fun a b => Fin.ext (by omega)
    obtain rfl : l = 1 := by omega
    obtain rfl : r = 1 := by omega
    obtain ⟨grid, -, -⟩ := SymPlGH.Structure.Cross.exists_crossGrid_single (lifted.2.2.1 0 0)
    have entryNe (x : Fin 1) (y : Fin 1) : M x y ≠ 0 := by
      simp only [M, deformedBlock, Matrix.of_apply]
      refine mul_ne_zero (lifted.2.2.1 x y) (Finset.prod_ne_zero_iff.mpr fun t _ => ?_)
      have := X'.live X'.z₀ X'.mem t
      rw [sample] at this
      exact zpow_ne_zero _ this
    have unitSelf (θ : ℂ) (hθ : IsTorsion θ) : θ * starRingEnd ℂ θ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, GridRankBound.norm_of_isTorsion hθ]
      simp
    refine ⟨grid, fun x x' => ?_, fun y y' => ?_, fun x x' => ?_, fun y y' => ?_⟩
    · rw [sub x x']
      exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => rfl⟩
    · rw [sub' y y']
      exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => rfl⟩
    · rw [sub x' x, if_pos rfl, unitSelf _ (grid.leftPhase_torsion x)]
      change unitPhase ((M * Mᴴ) x x) = 1
      rw [gram_self_real M x]
      exact unitPhase_real_pos (gram_self_pos M x (entryNe x 0))
    · rw [sub' y' y, if_pos rfl, unitSelf _ (grid.rightPhase_torsion y)]
      change unitPhase ((Mᵀ * M.map (starRingEnd ℂ)) y y) = 1
      rw [transpose_conj_mul_apply, gram_self_real' M y]
      exact unitPhase_real_pos (gram_self_pos' M y (entryNe 0 y))
  obtain ⟨grid, hL, hR, pL, pR⟩ := exists_crossGrid_gramPhases_at_sample D hc hBlock reduced coreNe
    inv phaseOrder notHardD lpos rpos small left right base parameter complete X
  have kpos : (0 : ℝ) < ‖k⁻¹‖ ^ 2 := pow_pos (norm_pos_iff.mpr (inv_ne_zero hk)) 2
  refine ⟨grid, fun x x' => ?_, fun y y' => ?_, fun x x' => ?_, fun y y' => ?_⟩
  rotate_left 2
  · have h := pL x x'
    rw [scaled, gram_smul_, Matrix.smul_apply, smul_eq_mul, unitPhase_mul_pos kpos] at h
    exact h
  · have h := pR y y'
    rw [scaled, gram_smul_', Matrix.smul_apply, smul_eq_mul, unitPhase_mul_pos kpos] at h
    change unitPhase ((Mᵀ * M.map (starRingEnd ℂ)) y y') = _
    rw [transpose_conj_mul_apply]
    exact h
  · refine (sameGramClass_iff_of_support M grid.leftLabel (fun a b => ?_) x x').symm
    have h := hL a b
    rw [scaled, gram_smul_, Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff] at h
    exact (and_iff_right sLive).symm.trans h.symm
  · refine (sameGramClass_iff_of_support Mᴴ grid.rightLabel (fun a b => ?_) y y').symm
    have h := hR a b
    rw [scaled, gram_smul_', Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff] at h
    rw [Matrix.conjTranspose_conjTranspose]
    exact (and_iff_right sLive).symm.trans h.symm


end SymPlGH.Paper
