module

public import SymPlGH.Paper.Separation.SampleGrid
public import SymPlGH.Structure.Cross.Sorted

@[expose] public section

attribute [local simp] Function.swap

/-!
# Separation with the index read as the Gram class at the sample

Theorem 22.8 (separation) in its printed form. A matrix `B` without magnitudes
whose bipartite problem is not `#P`-hard is the product of an Ising product in
its bit vectors and a matrix that depends on the colours through phases and an
index, a Hadamard matrix of order `m` with root-of-unity entries. Here the
index of a colour is its Gram class at the sample `z₀` of Lemma 22.4: two left
colours have the same index exactly when they lie in one Gram class of the
deformed block `B(z₀)`, a connected component of the support of
`B(z₀)B(z₀)*`, and likewise on the right with `B(z₀)*B(z₀)`. The block with one
colour on each side is included.

* `deformedBlock`: the block deformed along a monomial parametrisation of its
  torus, `B(z)(x,y) = B(x,y) ∏ₜ z_t^{ε_{xy,t}}`.
* `SameGramClass`: two left colours lie in one connected component of the
  support of `M M*`.
* `FixedTopProjections.smul`: the data of Lemma 22.4 for `B(z)` give the data
  for every nonzero multiple of `B(z)`.
* `separation_index_eq_gramClass`: Theorem 22.8 with the index the Gram class at
  `z₀`, for every block, `z₀` the sample of Lemma 22.4 for `B(z)` and any
  polynomial to be avoided on the open set.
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

section Gram

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Two colours of the left side lie in one Gram class of `M`: they are joined
by a chain of colours along which consecutive entries of `M M*` are not
zero. The Gram classes of the right side are those of `Mᴴ`. -/
def SameGramClass (M : Matrix X Y ℂ) (x x' : X) : Prop :=
  Relation.ReflTransGen (fun a b => (M * Mᴴ) a b ≠ 0) x x'

omit [Fintype X] in
/-- If the support of `M M*` is the relation "same label", the Gram classes
are the fibres of the label. -/
theorem sameGramClass_iff_of_support {I : Type*} (M : Matrix X Y ℂ) (label : X → I)
    (support : ∀ a b, (M * Mᴴ) a b ≠ 0 ↔ label a = label b) (x x' : X) :
    SameGramClass M x x' ↔ label x = label x' := by
  constructor
  · intro chain
    induction chain with
    | refl => rfl
    | tail _ step ih => exact ih.trans ((support _ _).mp step)
  · intro same
    exact Relation.ReflTransGen.single ((support x x').mpr same)

end Gram

section Scaling

variable {X : Type*} [Fintype X]

/-- A top eigenprojection of `G` is one of every positive multiple of `G`. -/
theorem IsTopEigenprojection.smul_pos {G P : Matrix X X ℂ} (hP : IsTopEigenprojection G P)
    {s : ℝ} (hs : 0 < s) : IsTopEigenprojection ((s : ℂ) • G) P := by
  obtain ⟨idem, adj, top, ⟨v, hv, eigen⟩, bound, fix⟩ := hP
  have sLive : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  refine ⟨idem, adj, s * top, ⟨v, hv, ?_⟩, ?_, ?_⟩
  · rw [Matrix.smul_mulVec, eigen, smul_smul, Complex.ofReal_mul]
  · intro μ u hu eig
    have eig' : G *ᵥ u = (μ / s) • u := by
      rw [Matrix.smul_mulVec] at eig
      calc G *ᵥ u = (s : ℂ)⁻¹ • ((s : ℂ) • (G *ᵥ u)) := by rw [smul_smul, inv_mul_cancel₀ sLive, one_smul]
        _ = (μ / s) • u := by rw [eig, smul_smul, div_eq_inv_mul]
    have h := bound _ u hu eig'
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_le_iff₀ hs] at h
    linarith
  · intro u
    rw [← fix u, Matrix.smul_mulVec, Complex.ofReal_mul, ← smul_smul]
    exact ⟨fun h => smul_right_injective _ sLive h, fun h => by rw [h]⟩

theorem GramClassIndex.gram_smul {m n : Type*} [Fintype n] (k : ℂ) (M : Matrix m n ℂ) :
    (k • M) * (k • M)ᴴ = ((‖k‖ ^ 2 : ℝ) : ℂ) • (M * Mᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.mul_conj']
  push_cast
  rfl
open GramClassIndex

theorem gram_smul' {m n : Type*} [Fintype m] (k : ℂ) (M : Matrix m n ℂ) :
    (k • M)ᴴ * (k • M) = ((‖k‖ ^ 2 : ℝ) : ℂ) • (Mᴴ * M) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    mul_comm, Complex.mul_conj']
  push_cast
  rfl

theorem phase_smul_pos {s : ℝ} (hs : 0 < s) (a : ℂ) :
    ((s : ℂ) * a) / (‖(s : ℂ) * a‖ : ℂ) = a / (‖a‖ : ℂ) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hs.ne')]

variable {T : Type} [Fintype T] {m n : ℕ}

/-- The data of the lemma on locally constant top projections for a family of
matrices give the same data for every nonzero multiple of the family. -/
def FixedTopProjections.smul {B : (T → ℂ) → Matrix (Fin m) (Fin n) ℂ}
    {avoid : MvPolynomial T ℂ} (X : FixedTopProjections B avoid) {k : ℂ} (hk : k ≠ 0) :
    FixedTopProjections (fun z => k • B z) avoid :=
  have hs : 0 < ‖k‖ ^ 2 := by positivity
  have sLive : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  { U := X.U
    z₀ := X.z₀
    left := X.left
    right := X.right
    isOpen := X.isOpen
    connected := X.connected
    mem := X.mem
    sample := X.sample
    live := X.live
    generic := X.generic
    leftSupport := fun z hz i j => by
      simp only [gram_smul, Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff]
      exact and_congr Iff.rfl (X.leftSupport z hz i j)
    rightSupport := fun z hz i j => by
      simp only [gram_smul', Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff]
      exact and_congr Iff.rfl (X.rightSupport z hz i j)
    leftPhase := fun z hz i j h => by
      simp only [gram_smul, Matrix.smul_apply, smul_eq_mul, phase_smul_pos hs] at h ⊢
      exact X.leftPhase z hz i j (right_ne_zero_of_mul h)
    rightPhase := fun z hz i j h => by
      simp only [gram_smul', Matrix.smul_apply, smul_eq_mul, phase_smul_pos hs] at h ⊢
      exact X.rightPhase z hz i j (right_ne_zero_of_mul h)
    leftTop := fun z hz s => by
      simp only [gram_smul]
      exact (X.leftTop z hz s).smul_pos hs
    rightTop := fun z hz s => by
      simp only [gram_smul']
      exact (X.rightTop z hz s).smul_pos hs }

omit [Fintype T] in
@[simp] theorem FixedTopProjections.smul_z₀ {B : (T → ℂ) → Matrix (Fin m) (Fin n) ℂ}
    {avoid : MvPolynomial T ℂ} (X : FixedTopProjections B avoid) {k : ℂ} (hk : k ≠ 0) :
    (X.smul hk).z₀ = X.z₀ := rfl

omit [Fintype T] in
theorem FixedTopProjections.transport_z₀ {B B' : (T → ℂ) → Matrix (Fin m) (Fin n) ℂ}
    {avoid : MvPolynomial T ℂ} (h : B = B') (X : FixedTopProjections B avoid) :
    (h ▸ X : FixedTopProjections B' avoid).z₀ = X.z₀ := by
  subst h
  rfl

end Scaling

/-- The block `B` deformed at `z` along the monomial exponents `ε`:
`B(z)(x,y) = B(x,y) ∏ₜ z_t^{ε_{xy,t}}`. -/
def deformedBlock {T : Type} [Fintype T] {l r : ℕ} (B : Fin l → Fin r → ℂ)
    (exponent : Fin l → Fin r → T → ℤ) (z : T → ℂ) : Matrix (Fin l) (Fin r) ℂ :=
  Matrix.of fun x y => B x y * ∏ t, z t ^ exponent x y t

variable {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K}
local notation "Dom" => crossDomains l r

/-- The deformed block of the phased presentation of `c⁻¹ B` is `c⁻¹` times the
deformed block of `B`. -/
theorem dressedLaurentFamily_eq_smul {T : Type} [Fintype T] {q : ℕ}
    (D : TwinPhaseCompletionData F l r q q) {c : F.K}
    (hBlock : ∀ x y, D.originalPresentation.block x y = c⁻¹ * B x y)
    (exponent : Fin l → Fin r → T → ℤ) (z : T → ℂ) :
    D.dressedLaurentFamily exponent z =
      (F.complexEmbedding c)⁻¹ • deformedBlock (complexTable F B) exponent z := by
  ext x y
  have read := dressedCrossTable_read D x y
  rw [hBlock] at read
  change qbarComplexEmbedding (D.dressedCrossTable 1 (leftDomainEquiv l r x)
      (rightDomainEquiv l r y)) * _ = _
  rw [read]
  change F.complexEmbedding (c⁻¹ * B x y) * _ = _
  simp only [deformedBlock, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, map_mul, map_inv₀,
    complexTable]
  ring

open Classical in
/-- The cross grid of a nonhard lifted block with more than one colour on some
side, built at the sample `z₀` of the locally constant top projections: two
colours have the same index exactly when their entry in the Gram matrix of the
deformed block at `z₀` is not zero. -/
theorem exists_crossGrid_gramSupport_at_sample {q : ℕ} (D : TwinPhaseCompletionData F l r q q)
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
      (∀ y y', grid.rightLabel y = grid.rightLabel y' ↔ (Aᴴ * A) y y' ≠ 0) := by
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
  refine ⟨grid, fun x x' => ?_, fun y y' => ?_⟩
  · change (G.leftClass (D.quotientClass (Lx x).val)).1 =
      (G.leftClass (D.quotientClass (Lx x').val)).1 ↔ _
    rw [G.leftComponent, G.leftComponent, leftGram]
    exact (G.leftChart.support _ _).symm
  · change (G.rightClass (D.quotientClass (Ry y).val)).1 =
      (G.rightClass (D.quotientClass (Ry y').val)).1 ↔ _
    rw [G.rightComponent, G.rightComponent, rightGram]
    exact (G.rightChart.support _ _).symm

open Classical in
/-- **Separation (Theorem 22.8)**, with the index the Gram class at `z₀`.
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
right colours exactly when they lie in one Gram class of `B(z₀)*`. -/
theorem separation_index_eq_gramClass (lifted : LiftedTable (complexTable F B))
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
            SameGramClass (deformedBlock (complexTable F B) exponent X.z₀)ᴴ y y') := by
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
    refine ⟨grid, fun x x' => ?_, fun y y' => ?_⟩
    · rw [sub x x']
      exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => rfl⟩
    · rw [sub' y y']
      exact ⟨fun _ => Relation.ReflTransGen.refl, fun _ => rfl⟩
  obtain ⟨grid, hL, hR⟩ := exists_crossGrid_gramSupport_at_sample D hc hBlock reduced coreNe inv
    phaseOrder notHardD lpos rpos small left right base parameter complete X
  refine ⟨grid, fun x x' => ?_, fun y y' => ?_⟩
  · refine (sameGramClass_iff_of_support M grid.leftLabel (fun a b => ?_) x x').symm
    have h := hL a b
    rw [scaled, GramClassIndex.gram_smul, Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff] at h
    exact (and_iff_right sLive).symm.trans h.symm
  · refine (sameGramClass_iff_of_support Mᴴ grid.rightLabel (fun a b => ?_) y y').symm
    have h := hR a b
    rw [scaled, gram_smul', Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff] at h
    rw [Matrix.conjTranspose_conjTranspose]
    exact (and_iff_right sLive).symm.trans h.symm

end SymPlGH.Paper
