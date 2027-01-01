module

public import SymPlGH.Paper.Section17SlotExistenceAt
public import SymPlGH.Paper.EdgeCalculus

/-!
# Lemma 17.19: the inner product of the coordinates on the algebras of all matrices

Let `A` be a finite `*`-superalgebra with a special product whose graded blocks (the summands of Lemma 17.19) all
have one dimension `K`. Without its parity `A` is the sum of algebras of all matrices of order `n`: one in a block of
matrix type (`K = n²`, the block is minimal among all central projections), two in a block of Clifford type
(`K = 2 n²`, with an odd central `ε`, `ε² = 1` on the block, the two algebras having the units `(1 ± ε)/2`). On each
of them the involution `x ↦ x†` of Lemma 17.18 (`cupDagger`) is the adjoint of matrices, and the
inner product of the coordinates is `⟨x, y⟩ = n Tr(x* y)`, `⟨u, x⟩ = n Tr(x)`.

* `exists_block_summands_typed`: the summands of one block, with its type;
* `exists_matrixSummands_typed`: the summands of all blocks, of one order `n`;
* `matrixSummands_coordInner`: the statement of Lemma 17.19 on these algebras;
* `coordAlgebra_coordInner`, `superCoordAlgebra_coordInner`: the same for the two algebras of Lemma 17.19 (trivial
  parity, and with its parity), under the hypotheses of that lemma.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open scoped BigOperators

section Abstract

variable {A : FinSuperStarAlgebra}

/-- **The type of a block** as a property of the block and of its summands: a block of matrix type is minimal
among all central projections; a block of Clifford type has an odd central `ε` with `ε² = z`, `z ε = ε`, and its
summands have the units `(z ± ε)/2`. -/
def BlockType (z : Fin A.N → ℂ) {t s : ℕ} (S : Fin t → MatrixSummand A s) (k : ℕ) : Prop :=
  (t = 1 ∧ k = s ^ 2 ∧ A.MinimalCentral z) ∨
    (t = 2 ∧ k = 2 * s ^ 2 ∧ ∃ ε : Fin A.N → ℂ, A.γ *ᵥ ε = -ε ∧ A.Central ε ∧ A.mul ε ε = z ∧ A.mul z ε = ε ∧
      ∀ i, (S i).unit = (2 : ℂ)⁻¹ • (z + ε) ∨ (S i).unit = (2 : ℂ)⁻¹ • (z - ε))

/-- **A graded block is one matrix summand or two, with its type**: one summand when the block is minimal among all
central projections (matrix type), two when it has an odd central `ε` with `ε² = z` (Clifford type), whose units
are `(z ± ε)/2`; the units are orthogonal and sum to the unit of the block. -/
theorem exists_block_summands_typed (Z : A.EvenBlocks) (l : Fin Z.r) :
    ∃ (t s : ℕ) (S : Fin t → MatrixSummand A s), BlockType (Z.z l) S (Z.k l) ∧ ∑ i, (S i).unit = Z.z l ∧
      ∀ i i', A.mul (S i).unit (S i').unit = if i = i' then (S i).unit else 0 := by
  rcases block_type (Z.central l) (Z.idem l) (Z.ne l) (fun e he hee hez => Z.z_minimal l he hee hez) with
    hmin | ⟨p, hp, hpp, -, horth, hsum, hpmin, hγmin⟩
  · obtain ⟨s, hks, S, hS⟩ := exists_summand_of_minimalCentral (Z.central l).2 (Z.idem l) (Z.sa l) hmin (Z.ne l)
      (Z.iso l) (Z.range l)
    refine ⟨1, s, fun _ => S, Or.inl ⟨rfl, hks, hmin⟩, ?_, fun i i' => ?_⟩
    · rw [Fin.sum_univ_one]; exact hS
    · rw [ite_eq_left (Subsingleton.elim i i')]
      change A.mul S.unit S.unit = S.unit
      rw [show S.unit = Z.z l from hS, Z.idem l]
  · have hp0 : p ≠ 0 := by
      intro h
      rw [h, mulVec_zero, add_zero] at hsum
      exact Z.ne l hsum.symm
    have hq0 : A.γ *ᵥ p ≠ 0 := by
      intro h
      apply hp0
      rw [← γ_γ p, h, mulVec_zero]
    have hps : A.sstar p = p := sstar_eq_of_minimalCentral hp hpp hp0 hpmin
    have hqc : A.Central (A.γ *ᵥ p) := central_γ hp
    have hqq : A.mul (A.γ *ᵥ p) (A.γ *ᵥ p) = A.γ *ᵥ p := γ_idem hpp
    have hqs : A.sstar (A.γ *ᵥ p) = A.γ *ᵥ p := sstar_eq_of_minimalCentral hqc hqq hq0 hγmin
    have hLp : (A.leftMat p)ᴴ = A.leftMat p := by rw [← leftMat_star, hps]
    have hLLp : A.leftMat p * A.leftMat p = A.leftMat p := by rw [← leftMat_mul, hpp]
    have hLq : (A.leftMat (A.γ *ᵥ p))ᴴ = A.leftMat (A.γ *ᵥ p) := by rw [← leftMat_star, hqs]
    have hLLq : A.leftMat (A.γ *ᵥ p) * A.leftMat (A.γ *ᵥ p) = A.leftMat (A.γ *ᵥ p) := by rw [← leftMat_mul, hqq]
    obtain ⟨kp, Vp, hVp1, hVp2⟩ := exists_projection_isometry _ hLp hLLp
    obtain ⟨kq, Vq, hVq1, hVq2⟩ := exists_projection_isometry _ hLq hLLq
    have hdim := k_eq_two_mul_trace Z l hsum hVp1 hVp2
    have hkpq : kp = kq := by
      have h1 : ((kp : ℕ) : ℂ) = (A.leftMat p).trace := by rw [← hVp2, trace_isometry hVp1]
      have h2 : ((kq : ℕ) : ℂ) = (A.leftMat (A.γ *ᵥ p)).trace := by rw [← hVq2, trace_isometry hVq1]
      rw [trace_leftMat_γ] at h2
      exact_mod_cast h1.trans h2.symm
    obtain ⟨sp, hksp, Sp, hSp⟩ := exists_summand_of_minimalCentral hp hpp hps hpmin hp0 hVp1 hVp2
    obtain ⟨sq, hksq, Sq, hSq⟩ := exists_summand_of_minimalCentral hqc hqq hqs hγmin hq0 hVq1 hVq2
    have hs : sq = sp := Nat.pow_left_injective (n := 2) (by norm_num) (hksq.symm.trans (hkpq.symm.trans hksp))
    subst hs
    have hpq : A.mul (A.γ *ᵥ p) p = 0 := by rw [hp (A.γ *ᵥ p)]; exact horth
    set q := A.γ *ᵥ p with hqdef
    have e0 : (![Sp, Sq] 0).unit = p := hSp
    have e1 : (![Sp, Sq] 1).unit = q := hSq
    refine ⟨2, sq, ![Sp, Sq], Or.inr ⟨rfl, by rw [hdim, hksp], p - q, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun i i' => ?_⟩
    · rw [mulVec_sub, hqdef, γ_γ, neg_sub]
    · intro y
      rw [A.mul_sub, A.sub_mul, hp y, hqc y]
    · rw [A.mul_sub, A.sub_mul, A.sub_mul, hpp, horth, hpq, hqq, ← hsum]
      simp
    · rw [← hsum, A.mul_sub, A.add_mul, A.add_mul, hpp, horth, hpq, hqq]
      simp
    · intro i
      fin_cases i
      · left
        rw [show (![Sp, Sq] ⟨0, by norm_num⟩).unit = p from e0, ← hsum]
        funext j
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        ring
      · right
        rw [show (![Sp, Sq] ⟨1, by norm_num⟩).unit = q from e1, ← hsum]
        funext j
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        ring
    · rw [Fin.sum_univ_two, e0, e1, hsum]
    · fin_cases i <;> fin_cases i'
      · simp only [Fin.zero_eta, Fin.isValue, ite_true, e0, hpp]
      · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, e0, e1, horth, zero_ne_one, ite_false]
      · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, e0, e1, hpq, one_ne_zero, ite_false]
      · simp only [Fin.isValue, Fin.mk_one, ite_true, e1, hqq]

theorem blockType_dim {z : Fin A.N → ℂ} {t s : ℕ} {S : Fin t → MatrixSummand A s} {k : ℕ}
    (h : BlockType z S k) : (t = 1 ∧ k = s ^ 2) ∨ (t = 2 ∧ k = 2 * s ^ 2) := by
  rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

theorem blockType_congr {z : Fin A.N → ℂ} {t s : ℕ} {S : Fin t → MatrixSummand A s} {k k' : ℕ}
    (h : BlockType z S k) (e : k = k') : BlockType z S k' := e ▸ h

/-- **The summands of all graded blocks, of one order `n`, with their types**, for a special `A` whose graded
blocks all have one dimension `K`. -/
theorem exists_matrixSummands_typed (Z : A.EvenBlocks) {K : ℕ} (hK : ∀ l, Z.k l = K) :
    ∃ (n : ℕ) (t s : Fin Z.r → ℕ) (S : ∀ l, Fin (t l) → MatrixSummand A (s l)), (∀ l, s l = n) ∧
      (∀ l, BlockType (Z.z l) (S l) K) ∧ (∀ l, ∑ i, (S l i).unit = Z.z l) ∧
      ∀ l i i', A.mul (S l i).unit (S l i').unit = if i = i' then (S l i).unit else 0 := by
  choose t s S hts hsum horth using exists_block_summands_typed Z
  by_cases hr : Z.r = 0
  · exact ⟨0, t, s, S, fun l => absurd l.2 (by omega), fun l => absurd l.2 (by omega), hsum, horth⟩
  set l₀ : Fin Z.r := ⟨0, Nat.pos_of_ne_zero hr⟩
  have hpos : ∀ l, 0 < s l := by
    intro l
    rcases blockType_dim (hts l) with ⟨-, h⟩ | ⟨-, h⟩
    · exact Nat.pos_of_ne_zero fun h0 => Z.k_ne_zero' l (by rw [h, h0]; rfl)
    · exact Nat.pos_of_ne_zero fun h0 => Z.k_ne_zero' l (by rw [h, h0]; rfl)
  have hsame : ∀ l, s l = s l₀ := by
    intro l
    have hkl : Z.k l = Z.k l₀ := (hK l).trans (hK l₀).symm
    rcases blockType_dim (hts l) with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rcases blockType_dim (hts l₀) with ⟨_, h4⟩ | ⟨_, h4⟩
    · exact Nat.pow_left_injective (n := 2) (by norm_num) (h2.symm.trans (hkl.trans h4))
    · exact absurd (h2.symm.trans (hkl.trans h4)) (SymPlGH.Evaluation.Odd.Matching.sq_ne_two_mul_sq (hpos l₀))
    · exact absurd (h4.symm.trans (hkl.symm.trans h2)) (SymPlGH.Evaluation.Odd.Matching.sq_ne_two_mul_sq (hpos l))
    · refine Nat.pow_left_injective (n := 2) (by norm_num) ?_
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (h2.symm.trans (hkl.trans h4))
  exact ⟨s l₀, t, s, S, hsame, fun l => blockType_congr (hts l) (hK l), hsum, horth⟩

/-- **Lemma 17.19 on the algebras of all matrices.** For a special `A` whose graded blocks (the summands of the
lemma) all have one dimension `K`, there is an order `n` such that `A`, without its parity, is the sum of algebras
of all matrices of order `n` (`S l i`, with orthogonal units summing to the unit `u`): one in a block of matrix type
(`K = n²`), two in a block of Clifford type (`K = 2 n²`, units `(z ± ε)/2` for an odd central `ε`, `ε² = z`); on
each of them the involution `x ↦ x†` of Lemma 17.18 is the adjoint of matrices,
`⟨x, y⟩ = n Tr(x* y)` and `⟨u, x⟩ = n Tr(x)`. -/
theorem matrixSummands_coordInner (hsp : A.m * A.mᴴ = 1) (Z : A.EvenBlocks) {K : ℕ} (hK : ∀ l, Z.k l = K) :
    ∃ (n : ℕ) (t s : Fin Z.r → ℕ) (S : ∀ l, Fin (t l) → MatrixSummand A (s l)), (∀ l, s l = n) ∧
      (∀ l, BlockType (Z.z l) (S l) K) ∧ (∀ l, ∑ i, (S l i).unit = Z.z l) ∧ ∑ l, ∑ i, (S l i).unit = A.u ∧
      (∀ l i i', A.mul (S l i).unit (S l i').unit = if i = i' then (S l i).unit else 0) ∧
      (∀ l i (X : Matrix (Fin (s l)) (Fin (s l)) ℂ),
        SymPlGH.Paper.EdgeCalculus.cupDagger A ((S l i).c *ᵥ matCoords X) = (S l i).c *ᵥ matCoords Xᴴ) ∧
      (∀ l i (X Y : Matrix (Fin (s l)) (Fin (s l)) ℂ),
        inner ((S l i).c *ᵥ matCoords X) ((S l i).c *ᵥ matCoords Y) = (n : ℂ) * (Xᴴ * Y).trace) ∧
      ∀ l i (X : Matrix (Fin (s l)) (Fin (s l)) ℂ),
        inner A.u ((S l i).c *ᵥ matCoords X) = (n : ℂ) * X.trace := by
  obtain ⟨n, t, s, S, hs, h1, h2, h3⟩ := exists_matrixSummands_typed Z hK
  refine ⟨n, t, s, S, hs, h1, h2, ?_, h3, fun l i X => ?_, fun l i X Y => ?_, fun l i X => ?_⟩
  · rw [← Z.sum]
    exact Finset.sum_congr rfl fun l _ => h2 l
  · rw [SymPlGH.Paper.EdgeCalculus.cupDagger_eq_sstar]
    exact (S l i).star X
  · rw [(S l i).inner_eq hsp X Y, show ((s l : ℕ) : ℂ) = (n : ℂ) by exact_mod_cast hs l]
  · rw [(S l i).inner_unit_eq hsp X, show ((s l : ℕ) : ℂ) = (n : ℂ) by exact_mod_cast hs l]

end Abstract

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Evaluation.Ordinary.Palette
open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open SymPlGH.Algebra.Super (sgn)
open scoped Matrix Kronecker

universe u v

section Coord

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

variable {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {k : ℕ}
  {u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (horth : PointsOrth R u) {c : ℂ} (hpin : PinScales R u c) (hc : star c = c)
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} (hmul : MulCoords R u Mp) {ev : Fin k → ℂ} (hunit : UnitCoords R u ev)
  (hcross : CrossFlips R u) (hC : (cupCoord Mp ev)ᴴ * cupCoord Mp ev = 1)
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (hscale : pzScale P * c ^ 20 = sN * star sN)

include horth hpin hc hmul hunit hcross hC hscale in
/-- **Lemma 17.19 for the coordinate algebra of the strand**: under the hypotheses of the lemma, the algebra without
its parity is the sum of algebras of all matrices of one order `n`, one per block of matrix type and two per block of
Clifford type, on each of which `x ↦ x†` is the adjoint of matrices, `⟨x, y⟩ = n Tr(x* y)` and `⟨u, x⟩ = n Tr(x)`. -/
theorem coordAlgebra_coordInner (h1 : 𝟙 (𝟙_ Q) ≠ 0) (hsN : sN ≠ 0) :
    ∃ (Z : (coordAlgebra laws hn).EvenBlocks) (K' n : ℕ) (t s : Fin Z.r → ℕ)
      (S : ∀ l, Fin (t l) → MatrixSummand (coordAlgebra laws hn) (s l)), (∀ l, Z.k l = K') ∧ (∀ l, s l = n) ∧
      (∀ l, BlockType (Z.z l) (S l) K') ∧ (∀ l, ∑ i, (S l i).unit = Z.z l) ∧
      ∑ l, ∑ i, (S l i).unit = (coordAlgebra laws hn).u ∧
      (∀ l i i', (coordAlgebra laws hn).mul (S l i).unit (S l i').unit = if i = i' then (S l i).unit else 0) ∧
      (∀ l i (X : Matrix (Fin (s l)) (Fin (s l)) ℂ),
        SymPlGH.Paper.EdgeCalculus.cupDagger (coordAlgebra laws hn) ((S l i).c *ᵥ matCoords X) =
          (S l i).c *ᵥ matCoords Xᴴ) ∧
      (∀ l i (X Y : Matrix (Fin (s l)) (Fin (s l)) ℂ),
        inner ((S l i).c *ᵥ matCoords X) ((S l i).c *ᵥ matCoords Y) = (n : ℂ) * (Xᴴ * Y).trace) ∧
      ∀ l i (X : Matrix (Fin (s l)) (Fin (s l)) ℂ),
        inner (coordAlgebra laws hn).u ((S l i).c *ᵥ matCoords X) = (n : ℂ) * X.trace := by
  obtain ⟨Z⟩ := nonempty_evenBlocks (coordAlgebra laws hn)
  obtain ⟨Dk, -, hDk⟩ := exists_blockDim_pos horth hpin hc hmul hunit hcross hC laws hn hscale h1 hsN Z
  obtain ⟨n, t, s, S, h1', h2, h3, h4, h5, h6, h7, h8⟩ :=
    matrixSummands_coordInner (SymPlGH.Evaluation.Symmetric.coordAlgebra_special laws hn) Z hDk
  exact ⟨Z, Dk, n, t, s, S, hDk, h1', h2, h3, h4, h5, h6, h7, h8⟩

end Coord

section Super

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

variable {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Wo : Fin m' → (f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (horth : PointsOrth R U)
  (hsupS : (∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (Wo j) ≫ Wo j) ≫ R.G (statePZ P words) =
    R.G (statePZ P words))
  (hodd : ∀ j, Wo j ≫ R.G (statePZ P words) = 0)
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N)
  (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (Sum.elim (fun _ => 0) (fun _ => 1) k) * x (eqv k))
  (hPZ : ∀ i, U i ≫ R.G (statePZ P words) =
    coordPt U (fun n => 1 * (A.sep *ᵥ Pi.single (eqv (.inl i)) 1) (eqv (.inl n))))
  {Mp : Matrix (Fin m) (Fin m × Fin m) ℂ} (hmul : MulCoords R U Mp) {s : ℂ}
  (hAmp : ∀ n a b, s • Mp n (a, b) = A.m (eqv (.inl n)) (eqv (.inl a), eqv (.inl b)))

include horth hsupS hodd hγ hPZ hmul hAmp in
/-- **Lemma 17.19 for the super coordinate algebra**: under the hypotheses of the lemma, the algebra without its
parity is the sum of algebras of all matrices of one order `n`, one per graded block of matrix type and two per block
of Clifford type, on each of which `x ↦ x†` is the adjoint of matrices, `⟨x, y⟩ = n Tr(x* y)` and
`⟨u, x⟩ = n Tr(x)`. -/
theorem superCoordAlgebra_coordInner (h1 : 𝟙 (𝟙_ Q) ≠ 0) (hsp : A.m * A.mᴴ = 1) (hs : s ≠ 0) :
    ∃ (Z : A.EvenBlocks) (K' n : ℕ) (t sz : Fin Z.r → ℕ) (S : ∀ l, Fin (t l) → MatrixSummand A (sz l)),
      (∀ l, Z.k l = K') ∧ (∀ l, sz l = n) ∧
      (∀ l, BlockType (Z.z l) (S l) K') ∧ (∀ l, ∑ i, (S l i).unit = Z.z l) ∧ ∑ l, ∑ i, (S l i).unit = A.u ∧
      (∀ l i i', A.mul (S l i).unit (S l i').unit = if i = i' then (S l i).unit else 0) ∧
      (∀ l i (X : Matrix (Fin (sz l)) (Fin (sz l)) ℂ),
        SymPlGH.Paper.EdgeCalculus.cupDagger A ((S l i).c *ᵥ matCoords X) = (S l i).c *ᵥ matCoords Xᴴ) ∧
      (∀ l i (X Y : Matrix (Fin (sz l)) (Fin (sz l)) ℂ),
        inner ((S l i).c *ᵥ matCoords X) ((S l i).c *ᵥ matCoords Y) = (n : ℂ) * (Xᴴ * Y).trace) ∧
      ∀ l i (X : Matrix (Fin (sz l)) (Fin (sz l)) ℂ), inner A.u ((S l i).c *ᵥ matCoords X) = (n : ℂ) * X.trace := by
  obtain ⟨Z⟩ := nonempty_evenBlocks A
  obtain ⟨K', hK'⟩ := exists_superBlockDim_of_one_ne_zero horth hsupS hodd eqv hγ hPZ hmul hAmp h1 hsp hs Z
  obtain ⟨n, t, sz, S, h1', h2, h3, h4, h5, h6, h7, h8⟩ := matrixSummands_coordInner hsp Z hK'
  exact ⟨Z, K', n, t, sz, S, hK', h1', h2, h3, h4, h5, h6, h7, h8⟩

end Super


end SymPlGH.Paper.Section17
