module

public import SymPlGH.Evaluation.Odd.Codes.FrobFramePassage
public import SymPlGH.Evaluation.Odd.Codes.CutPassage
public import SymPlGH.Evaluation.Odd.Codes.FrobWordCarrierCable
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.Matrix.MatrixPassageNaturality

/-!
# Passages assembled from fibre passages along the blocks of a magic array (Lemmas 13.19 and 15.17)

See Lemmas 13.4, 13.19 and 15.17.

Let `c_A` be a magic array of projections, the passage of a reference with points `Fin r` through a physical letter `Y`,
and for all points `a`, `b` let `J a b : W a b → Y` be an isometry onto the passage block from `a` to `b`
(`J Jᴴ = Q_(ba)`, the blocks of the opened letter, `Codes.openingJ`). A family of passages `T a b` through the blocks
`W a b` assembles to a passage through `Y` of the bundle `Fin r × K` (`blockAssemble`): its block from `(a, u)` to
`(b, v)` is `J (T a b)_(v u) Jᴴ`. The blocks of the array are orthogonal along rows and columns (`J_adj_mul_in`,
`J_adj_mul_out`), so:

* the assembled passage is unitary when every `T a b` is (`blockAssemble_iso`, `blockAssemble_coiso`);
* it is a magic array when every `T a b` is (`blockAssemble_checker`);
* compression and assembly commute (`passCompress_blockAssemble`), and the naturality of every `T a b` for a matrix `M`
  is that of the assembly for `1 ⊗ M` (`blockAssemble_natural`).

For passages `X a b` through the blocks keeping the points `B` of a code, with magic restrictions to the points
(`FibrePass`; for the code `Z` of the centre, `B` the normalised block units of the matching cut), the assembled
passage of the bundle `Fin r × U` keeps the points `1 ⊗ B` of the bundle (`fibreAssemble_keep`), and its compression
to them is the assembly of the restrictions, a magic array (`fibreAssemble_checker`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

/-! ### Unitarity of a passage in terms of its blocks -/

section Blocks

variable {Y U : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U]

theorem passage_iso_of_blocks (P : Matrix (Y × U) (U × Y) ℂ)
    (h : ∀ u u', ∑ v, (passageBlock P v u)ᴴ * passageBlock P v u' = if u = u' then 1 else 0) : Pᴴ * P = 1 := by
  ext ⟨u, y⟩ ⟨u', y'⟩
  have e := congrFun (congrFun (h u u') y) y'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, passageBlock] at e
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [conjTranspose_apply]
  rw [e]
  by_cases hu : u = u' <;> by_cases hy : y = y' <;> simp [hu, hy, Matrix.one_apply]

theorem passage_coiso_of_blocks (P : Matrix (Y × U) (U × Y) ℂ)
    (h : ∀ v v', ∑ u, passageBlock P v u * (passageBlock P v' u)ᴴ = if v = v' then 1 else 0) : P * Pᴴ = 1 := by
  ext ⟨y, v⟩ ⟨y', v'⟩
  have e := congrFun (congrFun (h v v') y) y'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, passageBlock] at e
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply]
  rw [e]
  by_cases hv : v = v' <;> by_cases hy : y = y' <;> simp [hv, hy, Matrix.one_apply]

theorem blocks_of_passage_iso (P : Matrix (Y × U) (U × Y) ℂ) (hP : Pᴴ * P = 1) (u u' : U) :
    ∑ v, (passageBlock P v u)ᴴ * passageBlock P v u' = if u = u' then 1 else 0 := by
  ext y y'
  have e := congrFun (congrFun hP (u, y)) (u', y')
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm] at e
  simp only [conjTranspose_apply] at e
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, passageBlock]
  rw [e]
  by_cases hu : u = u' <;> by_cases hy : y = y' <;> simp [hu, hy, Matrix.one_apply]

theorem blocks_of_passage_coiso (P : Matrix (Y × U) (U × Y) ℂ) (hP : P * Pᴴ = 1) (v v' : U) :
    ∑ u, passageBlock P v u * (passageBlock P v' u)ᴴ = if v = v' then 1 else 0 := by
  ext y y'
  have e := congrFun (congrFun hP (y, v)) (y', v')
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  simp only [conjTranspose_apply] at e
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, passageBlock]
  rw [e]
  by_cases hv : v = v' <;> by_cases hy : y = y' <;> simp [hv, hy, Matrix.one_apply]

end Blocks

/-! ### The assembly along the blocks of a magic array -/

section Assemble

variable {r : ℕ} {Y K : Type} [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]
  {cA : Matrix (Y × Fin r) (Fin r × Y) ℂ} (hc : CheckerboardBlockProjections cA)
  {W : Fin r → Fin r → Type} [∀ a b, Fintype (W a b)] [∀ a b, DecidableEq (W a b)]
  {J : ∀ a b, Matrix Y (W a b) ℂ} (hJ : ∀ a b, (J a b)ᴴ * J a b = 1)
  (hJr : ∀ a b, J a b * (J a b)ᴴ = passageBlock cA b a)

include hc hJ hJr in
/-- Blocks of the array with one output and two inputs are orthogonal. -/
theorem J_adj_mul_in {a a' : Fin r} (b : Fin r) (h : a ≠ a') : (J a b)ᴴ * J a' b = 0 := by
  calc (J a b)ᴴ * J a' b = (J a b)ᴴ * (J a b * (J a b)ᴴ) * ((J a' b * (J a' b)ᴴ) * J a' b) := by
        rw [← Matrix.mul_assoc (J a b)ᴴ, hJ, Matrix.one_mul, Matrix.mul_assoc (J a' b), hJ, Matrix.mul_one]
    _ = (J a b)ᴴ * (passageBlock cA b a * passageBlock cA b a') * J a' b := by
        rw [hJr, hJr]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hc.rowProduct]; simp [h]

include hc hJ hJr in
/-- Blocks of the array with one input and two outputs are orthogonal. -/
theorem J_adj_mul_out (a : Fin r) {b b' : Fin r} (h : b ≠ b') : (J a b)ᴴ * J a b' = 0 := by
  calc (J a b)ᴴ * J a b' = (J a b)ᴴ * (J a b * (J a b)ᴴ) * ((J a b' * (J a b')ᴴ) * J a b') := by
        rw [← Matrix.mul_assoc (J a b)ᴴ, hJ, Matrix.one_mul, Matrix.mul_assoc (J a b'), hJ, Matrix.mul_one]
    _ = (J a b)ᴴ * (passageBlock cA b a * passageBlock cA b' a) * J a b' := by
        rw [hJr, hJr]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hc.columnProduct]; simp [h]

include hJ in
theorem blockSandwich_mul (a b : Fin r) (X Z : Matrix (W a b) (W a b) ℂ) :
    J a b * X * (J a b)ᴴ * (J a b * Z * (J a b)ᴴ) = J a b * (X * Z) * (J a b)ᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (J a b)ᴴ (J a b), hJ, Matrix.one_mul]

theorem blockSandwich_zero {a b a' b' : Fin r} (X : Matrix (W a b) (W a b) ℂ) (Z : Matrix (W a' b') (W a' b') ℂ)
    (h : (J a b)ᴴ * J a' b' = 0) : J a b * X * (J a b)ᴴ * (J a' b' * Z * (J a' b')ᴴ) = 0 := by
  calc J a b * X * (J a b)ᴴ * (J a' b' * Z * (J a' b')ᴴ) = J a b * X * ((J a b)ᴴ * J a' b') * Z * (J a' b')ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h]; simp

theorem blockSandwich_adj (a b : Fin r) (X : Matrix (W a b) (W a b) ℂ) :
    (J a b * X * (J a b)ᴴ)ᴴ = J a b * Xᴴ * (J a b)ᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem blockSandwich_sum (a b : Fin r) {κ : Type} (s : Finset κ) (X : κ → Matrix (W a b) (W a b) ℂ) :
    ∑ k ∈ s, J a b * X k * (J a b)ᴴ = J a b * (∑ k ∈ s, X k) * (J a b)ᴴ := by
  rw [Matrix.mul_sum, Matrix.sum_mul]

variable (J) in
/-- **The passage assembled from passages through the blocks**: from `(a, u)` to `(b, v)` the block
`J (T a b)_(v u) Jᴴ`. -/
def blockAssemble (T : ∀ a b, Matrix (W a b × K) (K × W a b) ℂ) : Matrix (Y × (Fin r × K)) ((Fin r × K) × Y) ℂ :=
  Matrix.of fun p q => (J q.1.1 p.2.1 * passageBlock (T q.1.1 p.2.1) p.2.2 q.1.2 * (J q.1.1 p.2.1)ᴴ) p.1 q.2

theorem passageBlock_blockAssemble (T : ∀ a b, Matrix (W a b × K) (K × W a b) ℂ) (a b : Fin r) (u v : K) :
    passageBlock (blockAssemble J T) (b, v) (a, u) = J a b * passageBlock (T a b) v u * (J a b)ᴴ := rfl

include hc hJ hJr in
theorem blockAssemble_iso (T : ∀ a b, Matrix (W a b × K) (K × W a b) ℂ) (hT : ∀ a b, (T a b)ᴴ * T a b = 1) :
    (blockAssemble J T)ᴴ * blockAssemble J T = 1 := by
  apply passage_iso_of_blocks
  rintro ⟨a, u⟩ ⟨a', u'⟩
  rw [Fintype.sum_prod_type]
  simp only [passageBlock_blockAssemble, blockSandwich_adj]
  by_cases ha : a = a'
  · subst ha
    simp only [blockSandwich_mul hJ, blockSandwich_sum, blocks_of_passage_iso _ (hT _ _)]
    by_cases hu : u = u'
    · simp only [hu, ite_true, Matrix.mul_one, hJr]
      simpa using hc.columnSum a
    · simp [hu]
  · simp only [Prod.mk.injEq, ha, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun v _ =>
      blockSandwich_zero _ _ (J_adj_mul_in hc hJ hJr b ha)

include hc hJ hJr in
theorem blockAssemble_coiso (T : ∀ a b, Matrix (W a b × K) (K × W a b) ℂ) (hT : ∀ a b, T a b * (T a b)ᴴ = 1) :
    blockAssemble J T * (blockAssemble J T)ᴴ = 1 := by
  apply passage_coiso_of_blocks
  rintro ⟨b, v⟩ ⟨b', v'⟩
  rw [Fintype.sum_prod_type]
  simp only [passageBlock_blockAssemble, blockSandwich_adj]
  by_cases hb : b = b'
  · subst hb
    simp only [blockSandwich_mul hJ, blockSandwich_sum, blocks_of_passage_coiso _ (hT _ _)]
    by_cases hv : v = v'
    · simp only [hv, ite_true, Matrix.mul_one, hJr]
      simpa using hc.rowSum b
    · simp [hv]
  · simp only [Prod.mk.injEq, hb, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun u _ =>
      blockSandwich_zero _ _ (J_adj_mul_out hc hJ hJr a hb)

include hc hJ hJr in
/-- **The assembly of magic arrays is a magic array.** -/
theorem blockAssemble_checker (T : ∀ a b, Matrix (W a b × K) (K × W a b) ℂ)
    (hT : ∀ a b, CheckerboardBlockProjections (T a b)) : CheckerboardBlockProjections (blockAssemble J T) where
  hermitian := by
    rintro ⟨b, v⟩ ⟨a, u⟩
    rw [passageBlock_blockAssemble]
    unfold Matrix.IsHermitian
    rw [blockSandwich_adj, (hT a b).hermitian v u]
  rowProduct := by
    rintro ⟨b, v⟩ ⟨a, u⟩ ⟨a', u'⟩
    simp only [passageBlock_blockAssemble]
    by_cases ha : a = a'
    · subst ha
      rw [blockSandwich_mul hJ, (hT a b).rowProduct v u u']
      by_cases hu : u = u'
      · simp [hu]
      · simp [hu]
    · simp only [Prod.mk.injEq, ha, false_and, ↓reduceIte]
      exact blockSandwich_zero _ _ (J_adj_mul_in hc hJ hJr b ha)
  columnProduct := by
    rintro ⟨a, u⟩ ⟨b, v⟩ ⟨b', v'⟩
    simp only [passageBlock_blockAssemble]
    by_cases hb : b = b'
    · subst hb
      rw [blockSandwich_mul hJ, (hT a b).columnProduct u v v']
      by_cases hv : v = v'
      · simp [hv]
      · simp [hv]
    · simp only [Prod.mk.injEq, hb, false_and, ↓reduceIte]
      exact blockSandwich_zero _ _ (J_adj_mul_out hc hJ hJr a hb)
  rowSum := by
    rintro ⟨b, v⟩
    rw [Fintype.sum_prod_type]
    simp only [passageBlock_blockAssemble, blockSandwich_sum, (hT _ _).rowSum, Matrix.mul_one, hJr]
    exact hc.rowSum b
  columnSum := by
    rintro ⟨a, u⟩
    rw [Fintype.sum_prod_type]
    simp only [passageBlock_blockAssemble, blockSandwich_sum, (hT _ _).columnSum, Matrix.mul_one, hJr]
    exact hc.columnSum a

omit [DecidableEq K] in
/-- The blocks of the compression of a passage of `Fin r × K` by `1 ⊗ ι`. -/
theorem passageBlock_passCompress_one_kron {K' : Type} [Fintype K'] (ι : Matrix K K' ℂ)
    (P : Matrix (Y × (Fin r × K)) ((Fin r × K) × Y) ℂ) (b a : Fin r) (v' u' : K') :
    passageBlock (passCompress ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ι) P) (b, v') (a, u') =
      ∑ v, ∑ u, (star (ι v v') * ι u u') • passageBlock P (b, v) (a, u) := by
  ext y' y
  simp only [passageBlock, passCompress_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, apply_ite star, star_zero, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp),
    Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

/-- **Compression and assembly commute.** -/
theorem passCompress_blockAssemble {K' : Type} [Fintype K'] [DecidableEq K'] (ι : Matrix K K' ℂ)
    (T : ∀ a b, Matrix (W a b × K) (K × W a b) ℂ) :
    passCompress ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ι) (blockAssemble J T) =
      blockAssemble J (fun a b => passCompress ι (T a b)) := by
  apply passage_ext_blocks
  rintro ⟨b, v'⟩ ⟨a, u'⟩
  rw [passageBlock_passCompress_one_kron, passageBlock_blockAssemble, passageBlock_passCompress,
    Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [passageBlock_blockAssemble, Matrix.mul_smul, Matrix.smul_mul]

/-- **The naturality of the fibre passages for `M` is that of the assembly for `1 ⊗ M`.** -/
theorem blockAssemble_natural (T : ∀ a b, Matrix (W a b × K) (K × W a b) ℂ) (M : Matrix K K ℂ)
    (hT : ∀ a b, MatrixPassNatural (T a b) (T a b) M) :
    MatrixPassNatural (blockAssemble J T) (blockAssemble J T) ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ M) := by
  rw [matrixPassNatural_iff_block]
  rintro ⟨b, v⟩ ⟨a, u⟩
  have h := (matrixPassNatural_iff_block _ _ _).mp (hT a b) v u
  have h' := congrArg (fun X => J a b * X * (J a b)ᴴ) h
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at h'
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, passageBlock_blockAssemble]
    exact h'
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [Ne.symm hb']
  · simp
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [ha']
  · simp

end Assemble

/-! ### The assembly of the passages of the matching cut -/

section Cut

variable {Y U V : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- **A unitary passage with a unitary restriction to the range of an isometry keeps that range.** -/
theorem keep_of_incl {ρ : Matrix (Y × U) (U × Y) ℂ} {z : Matrix (Y × V) (V × Y) ℂ} {B : Matrix U V ℂ}
    (hinc : MatrixPassNatural z ρ B) (hρ : ρᴴ * ρ = 1) (hz : z * zᴴ = 1) : MatrixPassNatural ρ ρ (B * Bᴴ) := by
  unfold MatrixPassNatural at hinc ⊢
  have e1 : ((1 : Matrix Y Y ℂ) ⊗ₖ Bᴴ) * ρ = z * (Bᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    have h2 : ρ * (B ⊗ₖ (1 : Matrix Y Y ℂ)) * zᴴ = (1 : Matrix Y Y ℂ) ⊗ₖ B := by
      rw [hinc, Matrix.mul_assoc, hz, Matrix.mul_one]
    have h3 := congrArg conjTranspose h2
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] at h3
    rw [← h3]
    simp only [Matrix.mul_assoc, hρ, Matrix.mul_one]
  calc ρ * ((B * Bᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ρ * (B ⊗ₖ (1 : Matrix Y Y ℂ)) * (Bᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ B) * (((1 : Matrix Y Y ℂ) ⊗ₖ Bᴴ) * ρ) := by
        rw [hinc, e1]; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ (B * Bᴴ)) * ρ := by
        rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]

/-- **A passage through a block keeping the points of a code** (Lemma 15.17): a unitary passage of the
line `U` through `W` keeping the range of the isometry `B` of the points, whose restriction to the points is a magic
array (the COPY product and unit of the code are natural for it, Lemma 13.4). -/
structure FibrePass (U V W : Type) [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (B : Matrix U V ℂ) where
  ρ : Matrix (W × U) (U × W) ℂ
  iso : ρᴴ * ρ = 1
  coiso : ρ * ρᴴ = 1
  keep : MatrixPassNatural ρ ρ (B * Bᴴ)
  checker : CheckerboardBlockProjections (passCompress B ρ)

end Cut

section CutAssemble

variable {r : ℕ} {Y U V : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {B : Matrix U V ℂ} {cA : Matrix (Y × Fin r) (Fin r × Y) ℂ} (hc : CheckerboardBlockProjections cA)
  {W : Fin r → Fin r → Type} [∀ a b, Fintype (W a b)] [∀ a b, DecidableEq (W a b)]
  {J : ∀ a b, Matrix Y (W a b) ℂ} (hJ : ∀ a b, (J a b)ᴴ * J a b = 1)
  (hJr : ∀ a b, J a b * (J a b)ᴴ = passageBlock cA b a) (X : ∀ a b, FibrePass U V (W a b) B)

variable (r B) in
/-- **The points of the bundle of a code**: at every point of the reference, the points of the code. -/
abbrev bundleEmb : Matrix (Fin r × U) (Fin r × V) ℂ := (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ B

theorem bundleEmb_iso (hB : Bᴴ * B = 1) : (bundleEmb r B)ᴴ * bundleEmb r B = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hB, one_kronecker_one]

theorem bundleEmb_proj : bundleEmb r B * (bundleEmb r B)ᴴ = (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (B * Bᴴ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]

variable (J) in
/-- **The passage of the bundle through the letter**, assembled from the passages through the blocks. -/
abbrev fibreAssemble : Matrix (Y × (Fin r × U)) ((Fin r × U) × Y) ℂ := blockAssemble J (fun a b => (X a b).ρ)

include hc hJ hJr in
theorem fibreAssemble_iso : (fibreAssemble J X)ᴴ * fibreAssemble J X = 1 :=
  blockAssemble_iso hc hJ hJr _ fun a b => (X a b).iso

include hc hJ hJr in
theorem fibreAssemble_coiso : fibreAssemble J X * (fibreAssemble J X)ᴴ = 1 :=
  blockAssemble_coiso hc hJ hJr _ fun a b => (X a b).coiso

/-- **The passage of the bundle keeps the points of the bundle of the code.** -/
theorem fibreAssemble_keep : MatrixPassNatural (fibreAssemble J X) (fibreAssemble J X)
    (bundleEmb r B * (bundleEmb r B)ᴴ) := by
  rw [bundleEmb_proj]
  exact blockAssemble_natural _ _ fun a b => (X a b).keep

/-- **The passage of the bundle of the code** is the assembly of the restrictions to the points. -/
theorem fibreAssemble_compress :
    passCompress (bundleEmb r B) (fibreAssemble J X) = blockAssemble J (fun a b => passCompress B (X a b).ρ) :=
  passCompress_blockAssemble _ _

include hc hJ hJr in
/-- **The passage of the bundle of the code is a magic array on its points** (Lemma 15.17). -/
theorem fibreAssemble_checker : CheckerboardBlockProjections (passCompress (bundleEmb r B) (fibreAssemble J X)) := by
  rw [fibreAssemble_compress]
  exact blockAssemble_checker hc hJ hJr _ fun a b => (X a b).checker

end CutAssemble

/-! ### The passages of the matching cut keep the block units -/

section CutPassage

open SymPlGH.Evaluation.Odd.Selection

variable {A : SuperCutAlgebra} {W : Type} [Fintype W] [DecidableEq W]

/-- **A passage of the matching cut through a block keeps the points of `Z`** (`CutPassage.zInvariant`), so it is a
passage through the block keeping the normalised block units, with the magic restriction `CutPassage.zPass`. -/
def _root_.SymPlGH.Evaluation.Odd.Codes.CutPassage.toFibrePass (X : CutPassage A W) :
    FibrePass (A.ι × A.ι) (Fin A.superBlocks.r) W (blockUnitCols A) where
  ρ := X.ρ
  iso := X.iso
  coiso := X.coiso
  keep := keep_of_incl X.zPass_incl X.iso X.zPass_coiso
  checker := X.zPass_checker

theorem _root_.SymPlGH.Evaluation.Odd.Codes.CutPassage.toFibrePass_ρ (X : CutPassage A W) : X.toFibrePass.ρ = X.ρ := rfl

end CutPassage

end SymPlGH.Evaluation.Odd.Fine
