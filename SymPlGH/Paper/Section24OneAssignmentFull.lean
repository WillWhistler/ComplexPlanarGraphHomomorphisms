module

public import SymPlGH.Paper.Section22GramPhases
public import SymPlGH.Paper.Section22FixedLineFull
public import SymPlGH.Paper.Section24GridRank
public import SymPlGH.Structure.Cross.OrdinaryTranslation

/-!
# Theorem 24.2 as printed

`SymPlGH.Paper.GridRank.symmetricGrid_and_rank_eq_full`: Theorem 24.2 (rows and columns share
indices and bit vectors). For a symmetric matrix without magnitudes whose problem is not
`#P`-hard, the data of Theorem 22.8 (indices the Gram classes at the sample `z₀` of Lemma 22.4,
phases the Gram phases at `z₀`, bit vectors those of the torus) can be chosen with one index, one
bit vector and one phase for rows and columns, a symmetric Hadamard factor and one character per
degree in the sign law; and `rank |A| = 2^{e'}`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Structure.Characters
open SymPlGH.Structure.Cross (complexTable unitPhase cubeWord card_shoreFibre isTorsion_of_unit gridFactor_cubeWord
  dressedCrossTable_read card_leftDomain card_rightDomain shoreProfile_eq_gridMoment
  character_wordToCube wordToCube_zero cubeWord_xor)
open scoped Matrix BigOperators ComplexConjugate

section Frame

variable {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K}
local notation "Dom" => crossDomains l r

open Classical in
/-- The cross grid of a nonhard lifted block read off a grid frame `G` whose seed is the point
`Θ(z₀)` of the torus: two colours have the same index exactly when their entry in the Gram matrix
of the deformed block at `z₀` is not zero; on the support the phases of the two Gram matrices are
those of the grid; the grid satisfies the moment conclusions of the probes; and its bit vectors
are the cube coordinates of the frame. -/
theorem exists_crossGrid_probes_at_frame {q : ℕ} (D : TwinPhaseCompletionData F l r q q)
    {c : F.K} (hc : c ≠ 0) (hBlock : ∀ x y, D.originalPresentation.block x y = c⁻¹ * B x y)
    (reduced : D.HasReducedCore) (coreNe : ∀ i j, D.core i j ≠ 0)
    (phaseOrder : ∀ x y, IsOfFinOrder (unitPhase (F.complexEmbedding (c⁻¹ * B x y))))
    (notHardD : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (lpos : 0 < l) (rpos : 0 < r) (G : D.DressedCoreGridFrame)
    {T : Type} [Fintype T] (exponent : Fin l → Fin r → T → ℤ) (w : T → Qbarˣ)
    (hseed : G.seed = laurentDresser exponent w) (z₀ : T → ℂ)
    (hw : (fun t => qbarComplexEmbedding (w t : Qbar)) = z₀) :
    let A := D.dressedLaurentFamily exponent z₀
    ∃ grid : CrossGrid (complexTable F B),
      (∀ x x', grid.leftLabel x = grid.leftLabel x' ↔ (A * Aᴴ) x x' ≠ 0) ∧
      (∀ y y', grid.rightLabel y = grid.rightLabel y' ↔ (Aᴴ * A) y y' ≠ 0) ∧
      (∀ x x', unitPhase ((A * Aᴴ) x x') =
        if grid.leftLabel x = grid.leftLabel x' then
          grid.leftPhase x * starRingEnd ℂ (grid.leftPhase x') else 0) ∧
      (∀ y y', unitPhase ((Aᴴ * A) y' y) =
        if grid.rightLabel y = grid.rightLabel y' then
          grid.rightPhase y * starRingEnd ℂ (grid.rightPhase y') else 0) ∧
      grid.Probes ∧
      (∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N →
        ∃ (s : ℂ) (κ : Fin grid.bits → ℂ), (∀ j, κ j ≠ 0) ∧ ∀ x y,
          qbarComplexEmbedding (N (leftDomainEquiv l r x, rightDomainEquiv l r y) : Qbar) =
            s * gridFactor κ (grid.leftWord x) (grid.rightWord y)) ∧
      ((∃ b : Cube G.dimension, ∀ (x : Fin l) (y : Fin r), x.val = y.val →
          (G.rightCoordinate (rightDomainEquiv l r y)).2 =
            fun j => xor ((G.leftCoordinate (leftDomainEquiv l r x)).2 j) (b j)) →
        ∃ b' : Word grid.bits, ∀ (x : Fin l) (y : Fin r), x.val = y.val →
          grid.rightWord y = grid.leftWord x + b') := by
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
  obtain ⟨Tn⟩ := G.nonempty_physicalGridTensor reduced coreNe notHardD sourceOrder
  obtain ⟨wL, coordL, wLpos, pairL, momL⟩ :=
    Tn.exists_uniformShoreGridMoments reduced coreNe notHardD false
  obtain ⟨wR, coordR, wRpos, pairR, momR⟩ :=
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
  refine ⟨grid, fun x x' => ?_, fun y y' => ?_, fun x x' => ?_, fun y y' => ?_,
    ⟨fun m => ?_, fun m => ?_⟩, fun N hN => ?_, ?_⟩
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
  · obtain ⟨h, law⟩ := momL m
    refine frameInputs_of_law _ h fun a s => ?_
    have eq := fun s => shoreProfile_eq_gridMoment Lx coordL leftLabel leftWord readL
      (Tn.shoreMomentGauge false) m a s
    change shoreProfile leftLabel leftWord (Tn.shoreMomentGauge false ∘ Lx) m a s =
      shoreProfile leftLabel leftWord (Tn.shoreMomentGauge false ∘ Lx) m a 0 * chi h s
    refine (eq s).trans ((law a _).trans ?_)
    rw [character_wordToCube, ← wordToCube_zero]
    congr 1
    exact (eq 0).symm
  · obtain ⟨h, law⟩ := momR m
    refine frameInputs_of_law _ h fun a s => ?_
    have eq := fun s => shoreProfile_eq_gridMoment Ry coordR rightLabel rightWord readR
      (Tn.shoreMomentGauge true) m a s
    have conjProfile : ∀ s, shoreProfile rightLabel rightWord grid.rightPhase m a s =
        conj (shoreProfile rightLabel rightWord (Tn.shoreMomentGauge true ∘ Ry) m a s) := by
      intro s
      unfold shoreProfile
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_pow]
      show e (Tn.right (Ry y) : Qbar) ^ m = (starRingEnd ℂ) (star (e (Tn.right (Ry y) : Qbar))) ^ m
      rw [Complex.star_def, Complex.conj_conj]
    rw [conjProfile, conjProfile]
    refine (congrArg conj ((eq s).trans (law a _))).trans ?_
    rw [map_mul, Complex.conj_ofReal, character_wordToCube, ← wordToCube_zero]
    congr 1
    exact congrArg conj (eq 0).symm
  · obtain ⟨sc, par, hread⟩ := G.dressedGrid N hN
    refine ⟨e (sc : Qbar), fun j => e (par j : Qbar), fun j => (map_ne_zero _).mpr (par j).ne_zero,
      fun x y => ?_⟩
    rw [hread, map_mul, gridFactor_cubeWord]
    rfl
  · rintro ⟨b, hb⟩
    refine ⟨cubeWord b, fun x y hxy => ?_⟩
    change cubeWord (G.rightCoordinate (Ry y)).2 = cubeWord (G.leftCoordinate (Lx x)).2 + cubeWord b
    rw [hb x y hxy, cubeWord_xor]
  · change (G.leftClass (D.quotientClass (Lx x).val)).1 =
      (G.leftClass (D.quotientClass (Lx x').val)).1 ↔ _
    rw [G.leftComponent, G.leftComponent, leftGram]
    exact (G.leftChart.support _ _).symm
  · change (G.rightClass (D.quotientClass (Ry y).val)).1 =
      (G.rightClass (D.quotientClass (Ry y').val)).1 ↔ _
    rw [G.rightComponent, G.rightComponent, rightGram]
    exact (G.rightChart.support _ _).symm

end Frame

section Aligned

open SymPlGH.Structure.Grid

private theorem hadamard_comm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : A * A.conjTranspose = (m : ℂ) • 1) (hm : (m : ℂ) ≠ 0) :
    A.conjTranspose * A = (m : ℂ) • 1 := by
  have h1 : A * ((m : ℂ)⁻¹ • A.conjTranspose) = 1 := by
    rw [Matrix.mul_smul, hA, smul_smul, inv_mul_cancel₀ hm, one_smul]
  have h2 := mul_eq_one_comm.mp h1
  rw [Matrix.smul_mul] at h2
  calc A.conjTranspose * A = (m : ℂ) • ((m : ℂ)⁻¹ • (A.conjTranspose * A)) := by
        rw [smul_smul, mul_inv_cancel₀ hm, one_smul]
    _ = (m : ℂ) • 1 := by rw [h2]

/-- Distinct rows of a Hadamard matrix are not proportional. -/
private theorem row_eq_of_proportional {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : A * A.conjTranspose = (m : ℂ) • 1) (hm : (m : ℂ) ≠ 0) {a a' : Fin m} {c : ℂ}
    (h : ∀ b, A a b = c * A a' b) : a = a' := by
  by_contra hne
  have orth := congrFun (congrFun hA a) a'
  have self := congrFun (congrFun hA a') a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, hne, ite_false, ite_true, smul_eq_mul, mul_zero, mul_one,
    RCLike.star_def] at orth self
  simp_rw [h, mul_assoc, ← Finset.mul_sum, self] at orth
  have hc : c = 0 := (mul_eq_zero.mp orth).resolve_right hm
  have selfa := congrFun (congrFun hA a) a
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, ite_true, smul_eq_mul, mul_one, RCLike.star_def] at selfa
  simp_rw [h, hc, zero_mul, Finset.sum_const_zero] at selfa
  exact hm selfa.symm

/-- Distinct columns of a Hadamard matrix are not proportional. -/
private theorem col_eq_of_proportional {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : A * A.conjTranspose = (m : ℂ) • 1) (hm : (m : ℂ) ≠ 0) {b b' : Fin m} {c : ℂ}
    (h : ∀ a, A a b = c * A a b') : b = b' := by
  have hT : A.transpose * A.transpose.conjTranspose = (m : ℂ) • 1 := by
    have := congrArg Matrix.transpose (hadamard_comm A hA hm)
    rw [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one] at this
    rw [← this, Matrix.conjTranspose_transpose]
    rfl
  exact row_eq_of_proportional A.transpose hT hm (c := c) fun a => h a

/-- The symmetric grid of an aligned cross grid of a symmetric matrix (as in
`symmetricGrid_of_aligned`), with its indices, phases and bit vectors those of the rows of the
cross grid; the columns have the same Gram classes and, within a class, the same phase ratios. -/
theorem symmetricGrid_of_aligned_tied {q : ℕ} {D : Fin q → Fin q → ℂ}
    (symm : ∀ x y, D x y = D y x) (G : CrossGrid D) (b₀ : Word G.bits)
    (align : ∀ x, G.rightWord x = G.leftWord x + b₀)
    {left right : ℕ → Fin G.bits → Bool} (law : G.MomentLaw left right) :
    ∃ (S : SymmetricGrid D) (hb : S.bits = G.bits),
      (∀ x x', S.label x = S.label x' ↔ G.leftLabel x = G.leftLabel x') ∧
      (∀ x x', G.leftLabel x = G.leftLabel x' ↔ G.rightLabel x = G.rightLabel x') ∧
      S.phase = G.leftPhase ∧
      (∀ y y', G.leftLabel y = G.leftLabel y' →
        G.rightPhase y * starRingEnd ℂ (G.rightPhase y') = G.leftPhase y * starRingEnd ℂ (G.leftPhase y')) ∧
      (∀ x, S.word x = fun j => G.leftWord x (Fin.cast hb j)) := by
  classical
  -- notation
  set m := G.classes
  set aL := G.leftLabel
  set aR := G.rightLabel
  set θ := G.leftPhase
  set θ' := G.rightPhase
  set A := G.core
  set κ := G.coupling
  have κne : ∀ ν, κ ν ≠ 0 := G.coupling_ne_zero
  have θne : ∀ x, θ x ≠ 0 := fun x => IsTorsion.ne_zero (G.leftPhase_torsion x)
  have θ'ne : ∀ x, θ' x ≠ 0 := fun x => IsTorsion.ne_zero (G.rightPhase_torsion x)
  have Ane : ∀ a b, A a b ≠ 0 := fun a b => IsTorsion.ne_zero (G.core_torsion a b)
  -- surjectivity of the labels
  have surjL : ∀ a, ∃ x, aL x = a := by
    intro a
    have hc := G.left_card a 0
    have : Nonempty {x // G.leftLabel x = a ∧ G.leftWord x = 0} :=
      Fintype.card_pos_iff.mp (hc ▸ G.leftSize_pos)
    obtain ⟨⟨x, hx, _⟩⟩ := this
    exact ⟨x, hx⟩
  have surjR : ∀ b, ∃ y, aR y = b := by
    intro b
    have hc := G.right_card b 0
    have : Nonempty {y // G.rightLabel y = b ∧ G.rightWord y = 0} :=
      Fintype.card_pos_iff.mp (hc ▸ G.rightSize_pos)
    obtain ⟨⟨y, hy, _⟩⟩ := this
    exact ⟨y, hy⟩
  have hmOf : Fin m → (m : ℂ) ≠ 0 := fun a => Nat.cast_ne_zero.mpr (Fin.pos a).ne'
  -- the translated grid
  set κ' := flipCoupling κ b₀ with hκ'
  set c := G.scale * flipScale κ b₀ with hc
  have hcne : c ≠ 0 := mul_ne_zero G.scale_ne_zero (flipScale_ne_zero κne b₀)
  have κ'ne : ∀ ν, κ' ν ≠ 0 := by
    intro ν
    simp only [hκ', flipCoupling]
    split_ifs
    · exact inv_ne_zero (κne ν)
    · exact κne ν
  have entry' : ∀ x y, D x y = c * θ x * θ' y * A (aL x) (aR y) *
      gridFactor κ' (G.leftWord x) (G.leftWord y) := by
    intro x y
    rw [G.entry, align y, gridFactor_add κ κne]
    ring
  -- the remaining factor is symmetric
  have Rsymm : ∀ x y, θ x * θ' y * A (aL x) (aR y) = θ y * θ' x * A (aL y) (aR x) := by
    intro x y
    have h := symm x y
    rw [entry' x y, entry' y x, gridFactor_symm κ' (G.leftWord y)] at h
    have hT := gridFactor_ne_zero κ'ne (G.leftWord x) (G.leftWord y)
    have h' : c * (θ x * θ' y * A (aL x) (aR y)) * gridFactor κ' (G.leftWord x) (G.leftWord y) =
        c * (θ y * θ' x * A (aL y) (aR x)) * gridFactor κ' (G.leftWord x) (G.leftWord y) := by
      linear_combination h
    exact mul_left_cancel₀ hcne (mul_right_cancel₀ hT h')
  -- equal row labels give equal column labels
  have P1 : ∀ x x', aL x = aL x' → aR x' = aR x := by
    intro x x' hxx'
    refine col_eq_of_proportional A G.hadamard (hmOf (aR x))
      (c := θ x' * θ' x / (θ x * θ' x')) fun a => ?_
    obtain ⟨y, hy⟩ := surjL a
    have e1 := Rsymm x y
    have e2 := Rsymm x' y
    rw [hxx'] at e1
    rw [hy] at e1 e2
    have key : θ y * (A a (aR x') * (θ x * θ' x')) = θ y * (θ x' * θ' x * A a (aR x)) := by
      linear_combination (θ x') * e1 - (θ x) * e2
    have key' := mul_left_cancel₀ (θne y) key
    field_simp [θne x, θ'ne x', θ'ne x, θne x']
    linear_combination key'
  -- equal column labels give equal row labels
  have P2 : ∀ x x', aR x = aR x' → aL x' = aL x := by
    intro x x' hxx'
    refine row_eq_of_proportional A G.hadamard (hmOf (aL x))
      (c := θ x * θ' x' / (θ' x * θ x')) fun b => ?_
    obtain ⟨y, hy⟩ := surjR b
    have e1 := Rsymm y x
    have e2 := Rsymm y x'
    rw [← hxx'] at e2
    rw [hy] at e1 e2
    have key : θ' y * (A (aL x') b * (θ' x * θ x')) = θ' y * (θ x * θ' x' * A (aL x) b) := by
      linear_combination (θ' x') * e1 - (θ' x) * e2
    have key' := mul_left_cancel₀ (θ'ne y) key
    field_simp [θne x, θ'ne x', θ'ne x, θne x']
    linear_combination key'
  -- the label permutation
  choose xOf hxOf using surjL
  let σ : Fin m → Fin m := fun a => aR (xOf a)
  have hσ : ∀ x, aR x = σ (aL x) := fun x => P1 (xOf (aL x)) x (hxOf (aL x))
  have σinj : Function.Injective σ := by
    intro a a' h
    have := P2 (xOf a) (xOf a') h
    rw [hxOf, hxOf] at this
    exact this.symm
  let σe : Fin m ≃ Fin m := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp σinj)
  -- the column gauge is the row gauge times a function of the core label
  let φ : Fin m → ℂ := fun b => θ' (xOf b) / θ (xOf b)
  have hφ : ∀ y, θ' y = θ y * φ (aL y) := by
    intro y
    have e := Rsymm y (xOf (aL y))
    rw [hxOf, hσ y, hσ (xOf (aL y)), hxOf] at e
    have e' := mul_right_cancel₀ (Ane _ _) e
    simp only [φ]
    field_simp [θne (xOf (aL y))]
    linear_combination -e'
  let H : Fin m → Fin m → ℂ := fun a b => A a (σ b) * φ b
  have Rdec : ∀ x y, θ x * θ' y * A (aL x) (aR y) = θ x * θ y * H (aL x) (aL y) := by
    intro x y
    simp only [H]
    rw [hφ y, hσ y]
    ring
  have Hsymm : ∀ a b, H a b = H b a := by
    intro a b
    have e := Rsymm (xOf a) (xOf b)
    rw [Rdec, Rdec, hxOf, hxOf] at e
    have hne : θ (xOf a) * θ (xOf b) ≠ 0 := mul_ne_zero (θne _) (θne _)
    exact mul_left_cancel₀ hne (by linear_combination e)
  have φtors : ∀ b, IsTorsion (φ b) := fun b =>
    (G.rightPhase_torsion (xOf b)).mul (G.leftPhase_torsion (xOf b)).inv
  have Htors : ∀ a b, IsTorsion (H a b) := fun a b => (G.core_torsion a (σ b)).mul (φtors b)
  have Hhad : Matrix.of H * (Matrix.of H).conjTranspose =
      (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [← G.hadamard]
    ext a a'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
      H, map_mul]
    have : ∀ b, A a (σ b) * φ b * ((starRingEnd ℂ) (A a' (σ b)) * (starRingEnd ℂ) (φ b)) =
        A a (σ b) * (starRingEnd ℂ) (A a' (σ b)) := by
      intro b
      have := (φtors b).mul_conj
      linear_combination (A a (σ b) * (starRingEnd ℂ) (A a' (σ b))) * this
    simp_rw [this]
    exact Fintype.sum_equiv σe _ _ fun b => rfl
  have κ'ne1 : ∀ ν, κ' ν ≠ 1 := by
    intro ν
    simp only [hκ', flipCoupling]
    split_ifs
    · rw [Ne, inv_eq_one]
      exact G.coupling_ne_one ν
    · exact G.coupling_ne_one ν
  have κ'neg : ∀ ν, κ' ν ≠ -1 := by
    intro ν
    simp only [hκ', flipCoupling]
    split_ifs
    · intro h
      have h2 : κ ν = -1 := by
        rw [inv_eq_iff_eq_inv] at h
        rw [h]
        norm_num
      exact G.coupling_ne_neg_one ν h2
    · exact G.coupling_ne_neg_one ν
  refine ⟨{
    classes := m
    bits := G.bits
    label := aL
    word := G.leftWord
    size := G.leftSize
    size_pos := G.leftSize_pos
    card := G.left_card
    scale := c
    scale_ne_zero := hcne
    phase := θ
    phase_torsion := G.leftPhase_torsion
    core := Matrix.of H
    core_torsion := Htors
    core_symmetric := by
      ext a b
      exact Hsymm b a
    hadamard := Hhad
    coupling := κ'
    coupling_ne_zero := κ'ne
    coupling_ne_one := κ'ne1
    coupling_ne_neg_one := κ'neg
    entry := fun x y => by
      rw [entry' x y]
      have := Rdec x y
      simp only [Matrix.of_apply]
      linear_combination (c * gridFactor κ' (G.leftWord x) (G.leftWord y)) * this
    character := left
    moment_law := fun l a s => law.1 l a s },
    rfl, fun _ _ => Iff.rfl,
    fun x x' => ⟨fun h => by rw [hσ x, hσ x', h], fun h => σinj (by rw [← hσ, ← hσ]; exact h)⟩,
    rfl, fun y y' h => ?_, fun x => rfl⟩
  rw [hφ y, hφ y', h, map_mul]
  have unit := (φtors (aL y')).mul_conj
  linear_combination (θ y * starRingEnd ℂ (θ y')) * unit

end Aligned

end SymPlGH.Paper

namespace SymPlGH.Paper.GridRank

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Structure.Characters SymPlGH.Assembly
open SymPlGH.Core SymPlGH.Bridge SymPlGH.Paper
open SymPlGH.Structure.Cross (complexTable unitPhase)
open scoped Matrix BigOperators ComplexConjugate

/-- A root of unity times its conjugate is `1`. -/
theorem mul_conj_eq_one_of_isTorsion {z : ℂ} (h : ∃ n, 0 < n ∧ z ^ n = 1) :
    z * starRingEnd ℂ z = 1 := by
  obtain ⟨n, hn, hpow⟩ := h
  have norm1 : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow hn.ne'
  rw [Complex.mul_conj', norm1]
  simp

/-- On one colour, the support of `M M^*` is everything when `M` has no zero entry. -/
theorem oneColour_label {n : ℕ} [Subsingleton (Fin n)] {c : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (entry : ∀ i j, M i j ≠ 0) (L : Fin n → Fin c) (x x' : Fin n) :
    L x = L x' ↔ (M * Mᴴ) x x' ≠ 0 := by
  rw [Subsingleton.elim x' x, gram_diagonal_eq_rowSquaredNorm M x]
  exact ⟨fun _ => Complex.ofReal_ne_zero.mpr (rowSquaredNorm_positive M x ⟨x, entry x x⟩).ne',
    fun _ => rfl⟩

theorem rowSquaredNorm_conjTranspose_pos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (entry : ∀ i j, M i j ≠ 0) (y : Fin n) : 0 < rowSquaredNorm Mᴴ y :=
  rowSquaredNorm_positive Mᴴ y ⟨y, by rw [Matrix.conjTranspose_apply]; exact star_ne_zero.mpr (entry y y)⟩

theorem gram_right_diagonal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (y : Fin n) :
    (Mᴴ * M) y y = (rowSquaredNorm Mᴴ y : ℂ) := by
  have h := gram_diagonal_eq_rowSquaredNorm Mᴴ y
  rwa [Matrix.conjTranspose_conjTranspose] at h

/-- On one colour, the support of `M^* M` is everything when `M` has no zero entry. -/
theorem oneColour_label_right {n : ℕ} [Subsingleton (Fin n)] {c : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (entry : ∀ i j, M i j ≠ 0) (L : Fin n → Fin c) (y y' : Fin n) :
    L y = L y' ↔ (Mᴴ * M) y y' ≠ 0 := by
  rw [Subsingleton.elim y' y, gram_right_diagonal M y]
  exact ⟨fun _ => Complex.ofReal_ne_zero.mpr (rowSquaredNorm_conjTranspose_pos M entry y).ne',
    fun _ => rfl⟩

private theorem unitPhase_ofReal_pos {t : ℝ} (ht : 0 < t) : unitPhase (t : ℂ) = 1 := by
  unfold unitPhase
  rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  exact div_self (by exact_mod_cast ht.ne')

/-- On one colour, `M M^*` has the phase `θ_x conj θ_x = 1`. -/
theorem oneColour_phase {n : ℕ} [Subsingleton (Fin n)] {c : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (entry : ∀ i j, M i j ≠ 0) (L : Fin n → Fin c) (θ : Fin n → ℂ)
    (unit : ∀ x, θ x * starRingEnd ℂ (θ x) = 1) (x x' : Fin n) :
    unitPhase ((M * Mᴴ) x x') = if L x = L x' then θ x * starRingEnd ℂ (θ x') else 0 := by
  rw [Subsingleton.elim x' x, gram_diagonal_eq_rowSquaredNorm M x, if_pos rfl, unit,
    unitPhase_ofReal_pos (rowSquaredNorm_positive M x ⟨x, entry x x⟩)]

/-- On one colour, `M^* M` has the phase `θ_y conj θ_y = 1`. -/
theorem oneColour_phase_right {n : ℕ} [Subsingleton (Fin n)] {c : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (entry : ∀ i j, M i j ≠ 0) (L : Fin n → Fin c) (θ : Fin n → ℂ)
    (unit : ∀ x, θ x * starRingEnd ℂ (θ x) = 1) (y y' : Fin n) :
    unitPhase ((Mᴴ * M) y' y) = if L y = L y' then θ y * starRingEnd ℂ (θ y') else 0 := by
  rw [Subsingleton.elim y' y, gram_right_diagonal M y, if_pos rfl, unit,
    unitPhase_ofReal_pos (rowSquaredNorm_conjTranspose_pos M entry y)]

/-- **Theorem 24.2 (rows and columns share indices and bit vectors)**, as printed. Let `A` be a
symmetric matrix without magnitudes (a lifted ordinary edge) such that `Pl-GH(A)` is not
`#P`-hard, and let `D` be its block data (the block `c⁻¹ A`). The Ising torus `𝒯` of `D` has a
parametrisation by monomials; and for every such parametrisation `z ↦ 𝒯(z)` and every choice of
the data of Lemma 22.4 (sample `z₀`), with `M = B(z₀)` the deformed block, the data of Theorem 22.8
can be chosen with `s' = s`, `a' = a`, `θ' = θ`, `H` symmetric and the sign law with `b' = b`: there
is a symmetric grid `S` of `A` (one index `S.label`, one bit vector `S.word` and one phase `S.phase`
for a colour as a row and as a column, a symmetric Hadamard factor with root-of-unity entries,
couplings `≠ 0, ±1`, and the sign law with one character per degree) whose indices are the Gram
classes of `M` and of `M^*` at `z₀`, whose phases are the Gram phases at `z₀` on both sides, and
whose bit vectors are those of the torus (every point of `𝒯` is an Ising product in them); and
`rank |A| = 2^{e'}`, `e'` the number of couplings whose absolute value is not `1`. -/
theorem symmetricGrid_and_rank_eq_full {q : ℕ} (P : Presentation q)
    (lifted : (EdgeProblem.ordinary P).Lifted)
    (notHard : ¬ IsTuringHard (EdgeProblem.ordinary P).member.2) :
    let A := EdgeProblem.entry (.ordinary P)
    ∃ (k : ℕ) (D : TwinPhaseCompletionData P.field q q k k) (c : P.field.K), c ≠ 0 ∧
      (∀ x y, D.originalPresentation.block x y = c⁻¹ * P.interaction.table x y) ∧
      (∃ (g : ℕ) (exponent : Fin q → Fin q → Fin g → ℤ),
        ∀ N : crossDomains q q 0 × crossDomains q q 1 → Qbarˣ,
          N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : Fin g → Qbarˣ, N = laurentDresser exponent z) ∧
      ∀ {T : Type} [Fintype T] (exponent : Fin q → Fin q → T → ℤ),
        (∀ N : crossDomains q q 0 × crossDomains q q 1 → Qbarˣ,
          N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : T → Qbarˣ, N = laurentDresser exponent z) →
        ∀ {avoid : MvPolynomial T ℂ} (X : FixedTopProjections (D.dressedLaurentFamily exponent) avoid),
          let M := D.dressedLaurentFamily exponent X.z₀
          ∃ S : SymmetricGrid A,
            (∀ x x', S.label x = S.label x' ↔ (M * Mᴴ) x x' ≠ 0) ∧
            (∀ y y', S.label y = S.label y' ↔ (Mᴴ * M) y y' ≠ 0) ∧
            (∀ x x', unitPhase ((M * Mᴴ) x x') =
              if S.label x = S.label x' then S.phase x * starRingEnd ℂ (S.phase x') else 0) ∧
            (∀ y y', unitPhase ((Mᴴ * M) y' y) =
              if S.label y = S.label y' then S.phase y * starRingEnd ℂ (S.phase y') else 0) ∧
            (∀ N : crossDomains q q 0 × crossDomains q q 1 → Qbarˣ, N ∈ isingTorus D 0 1 Qbar →
              ∃ (s : ℂ) (κ : Fin S.bits → ℂ), (∀ j, κ j ≠ 0) ∧ ∀ x y,
                qbarComplexEmbedding (N (leftDomainEquiv q q x, rightDomainEquiv q q y) : Qbar) =
                  s * gridFactor κ (S.word x) (S.word y)) ∧
            (Matrix.of fun x y => ‖A x y‖).rank =
              2 ^ (Finset.univ.filter fun j => ‖S.coupling j‖ ≠ 1).card := by
  intro A
  have lpos : 0 < q := lifted.1
  have notHardP : ¬ IsTuringHard P := notHard
  have sortedNotHard : ¬ IsTuringHard
      (unmarkedPresentation P.field P.interaction.table).symmetricBlockPresentation :=
    fun hard => notHardP (isTuringHard_of_sortedDouble P hard)
  have liftedT : LiftedTable (complexTable P.field P.interaction.table) := lifted
  obtain ⟨k, D, c, hc, hOrig, hBlock, reduced, coreNe, inv, phaseOrder⟩ :=
    SymPlGH.Structure.Cross.exists_twinPhaseData liftedT
  have notHardD : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation := by
    rw [hOrig]
    exact SymPlGH.Structure.Cross.not_hard_scaled c⁻¹ (inv_ne_zero hc) sortedNotHard
  refine ⟨k, D, c, hc, hBlock, exists_isingTorus_parametrisation D, ?_⟩
  intro T _ exponent param avoid X M
  have : Nonempty (Fin q) := ⟨⟨0, lpos⟩⟩
  by_cases large : ∃ shore : Fin 2, 1 < Fintype.card (crossDomains q q shore)
  · obtain ⟨shore, large⟩ := large
    have complete := complete_of_torusParametrisation D large param
    have legal (z : T → Qbarˣ) : D.RespectsActualCrossRelations (laurentDresser exponent z) :=
      (complete _).mpr ⟨z, rfl⟩
    have completeE (N : crossDomains q q 0 × crossDomains q q 1 → Qbarˣ)
        (h : D.RespectsActualCrossRelations N) : ∃ z : T → Qbarˣ, laurentDresser exponent z = N := by
      obtain ⟨z, hz⟩ := (complete N).mp h
      exact ⟨z, hz.symm⟩
    obtain ⟨g, m, n, d, left, right, base, parameter, gridComplete⟩ :=
      D.exists_actualCrossLaurentExponents lpos lpos reduced coreNe notHardD
    obtain ⟨G, w, hseed, hw⟩ := exists_sampleGridFrame_of_parametrisation D left right base
      parameter gridComplete exponent legal completeE reduced coreNe inv notHardD X
    obtain ⟨grid, hL, hR, pL, pR, ⟨rows, cols⟩, bitsTie, transl⟩ :=
      exists_crossGrid_probes_at_frame D hc hBlock reduced coreNe phaseOrder notHardD lpos lpos G
        exponent w hseed X.z₀ hw
    obtain ⟨b, hb⟩ := SymPlGH.Structure.Cross.ordinaryWordTranslation P D c hc hBlock reduced coreNe
      notHardP G
    obtain ⟨b', hb'⟩ := transl ⟨b, fun x y hxy => by rw [← Fin.ext hxy]; exact hb x⟩
    obtain ⟨leftChar, rightChar, law⟩ := momentLaw_of_frames grid rows cols
    have symm : ∀ x y, complexTable P.field P.interaction.table x y =
        complexTable P.field P.interaction.table y x := by
      intro x y
      exact congrArg P.field.complexEmbedding (P.interaction.symmetric x y)
    obtain ⟨S, hbS, labelIff, lr, phaseEq, rphase, wordEq⟩ :=
      symmetricGrid_of_aligned_tied symm grid b' (fun x => hb' x x rfl) law
    refine ⟨S, fun x x' => (labelIff x x').trans (hL x x'),
      fun y y' => (labelIff y y').trans ((lr y y').trans (hR y y')), fun x x' => ?_, fun y y' => ?_,
      fun N hN => ?_, symmetricGrid_rank_norm_eq S ⟨0, lpos⟩⟩
    · rw [pL x x']
      by_cases h : grid.leftLabel x = grid.leftLabel x'
      · rw [if_pos h, if_pos ((labelIff x x').mpr h), phaseEq]
      · rw [if_neg h, if_neg (fun h' => h ((labelIff x x').mp h'))]
    · rw [pR y y']
      by_cases h : grid.rightLabel y = grid.rightLabel y'
      · have hl := (lr y y').mpr h
        rw [if_pos h, if_pos ((labelIff y y').mpr hl), phaseEq, rphase y y' hl]
      · rw [if_neg h, if_neg (fun h' => h ((lr y y').mp ((labelIff y y').mp h')))]
    · obtain ⟨s, κ, κne, hread⟩ := bitsTie N ((respects_iff_mem_isingTorus D large N).mpr hN)
      have flipNe : ∀ j, flipCoupling κ b' j ≠ 0 := by
        intro j
        simp only [flipCoupling]
        split_ifs
        · exact inv_ne_zero (κne j)
        · exact κne j
      refine ⟨s * flipScale κ b', fun j => flipCoupling κ b' (Fin.cast hbS j),
        fun j => flipNe _, fun x y => ?_⟩
      have transport : gridFactor (fun j => flipCoupling κ b' (Fin.cast hbS j)) (S.word x) (S.word y) =
          gridFactor (flipCoupling κ b') (grid.leftWord x) (grid.leftWord y) := by
        rw [wordEq x, wordEq y]
        exact Fintype.prod_equiv (finCongr hbS) _ _ (fun j => rfl)
      rw [hread x y, hb' y y rfl, gridFactor_add κ κne, transport]
      ring
  · have : Subsingleton (Fin q) := subsingleton_left_of_small large
    obtain ⟨S⟩ := SymPlGH.Assembly.gridStructure (.ordinary P) lifted notHard
    have live := X.live _ X.mem
    have entry := dressedLaurentFamily_ne_zero_of_subsingleton D coreNe exponent live
    have : Subsingleton (Fin (EdgeProblem.ordinary P).rows) := ‹Subsingleton (Fin q)›
    refine ⟨S, oneColour_label M entry S.label, oneColour_label_right M entry S.label,
      oneColour_phase M entry S.label S.phase (fun x => mul_conj_eq_one_of_isTorsion (S.phase_torsion x)),
      oneColour_phase_right M entry S.label S.phase
        (fun x => mul_conj_eq_one_of_isTorsion (S.phase_torsion x)), fun N _ => ?_,
      symmetricGrid_rank_norm_eq S ⟨0, lpos⟩⟩
    · refine ⟨qbarComplexEmbedding (N (leftDomainEquiv q q ⟨0, lpos⟩,
        rightDomainEquiv q q ⟨0, lpos⟩) : Qbar), fun _ => 1, fun _ => one_ne_zero, fun x y => ?_⟩
      rw [Subsingleton.elim x ⟨0, lpos⟩, Subsingleton.elim y ⟨0, lpos⟩]
      simp [gridFactor]

/-- **Theorem 24.2 (rows and columns share indices and bit vectors).** The printed statement: `symmetricGrid_and_rank_eq_full`. -/
alias symmetricGrid_and_rank_eq := symmetricGrid_and_rank_eq_full

end SymPlGH.Paper.GridRank
