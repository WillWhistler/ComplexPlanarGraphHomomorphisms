module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentVacuum
public import SymPlGH.Evaluation.Odd.Fine.Atoms
public import SymPlGH.Evaluation.Odd.Fine.LiftProjections
public import SymPlGH.Core.Checkerboard.CheckerboardSourceCubeProduct
public import SymPlGH.Core.ProbeCopyBlocks

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bent densities pass the total-zero pair of a fine strand (Lemma 15.16 at two letters)

Lemma 15.16 (the product naturality `R(mu (x) I) = (I (x) mu)(R (x) I)(I (x) R)` at `x_a (x) x_b (x) p_t`
gives `z_(a+b) (x) mu(x_a (x) x_b) = (I (x) mu)(R(x_a (x) z_b) (x) x_b)`), at the
word `D D` with its total-zero projection `P_DD = ∑ₓ P_xᵀ ⊗ P_x` (Lemma 15.16), and Lemma 15.17
(every nonzero entry of an atom has modulus `1/s`, on the classes of `P_0`).

At two letters the positions are those of the atoms: the transposed atom `P_bᵀ` carries the negated position of
`P_b`, and the COPY maps `P_bᵀ D ⊗ P_b D` into the vacuum range `P_0 D`, the Schur product of `P_bᵀ` and `P_b` being
a multiple of `P_0`. With the initial reader and the product naturality of the cable this gives the strong
cancellation `R(x ⊗ z_b) = p ⊗ x` on `P_bᵀ D`: the COPY is pointwise, and the column of `P_b` at a label `k` has the
nonzero entry `P_b(k, k)` at `k`.

* `mulVec_vtens_block`, `copy_mulVec_apply`: a passage read through its blocks, and its product naturality read
  pointwise;
* `reads_atom`, `root_mulVec_mul`: the initial reader on the range of an atom, and the product of `P_bᵀ D` and
  `P_b D` in `P_0 D`;
* `reads_transpose_of_copyReader`: **the strong cancellation** `R(x ⊗ z_b) = p ⊗ x` for `P_bᵀ x = x`;
* `kronecker_one_mulVec_slice`, `one_kronecker_mulVec_slice`, `successive_mulVec_vtens`: Kronecker products with the
  identity read on slices, and the cable of two letters read through the blocks;
* `pair_reads_of_copyReader`: **the cable of two letters passes the density literally on the range of
  `∑ₓ P_xᵀ ⊗ P_x`**;
* `bentCableMat_copy`: the bent passage of two passages with checkerboard block projections is natural for the COPY
  of the probe;
* `FineCodeData.atom_schur`: the Schur product of `P_aᵀ` and `P_a` is `P_0 / s` (Lemma 15.17);
* `FineCodeData.bentCable_pairReads_of_scaled`: **the bent densities pass the total-zero pair literally** at larger
  carriers, the form of `FineCodeData.bentCable_reads_of_scaled` on two letters.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open Matrix SymPlGH.CopyPartition
open scoped Kronecker ComplexOrder

section Copy

variable {D C ι : Type} [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C] [Fintype ι] [DecidableEq ι]

/-- A passage applied to `x ⊗ w`, read through its blocks. -/
theorem mulVec_vtens_block (R : Matrix (C × D) (D × C) ℂ) (x : D → ℂ) (w : C → ℂ) (c : C) (k : D) :
    (R *ᵥ vtens x w) (c, k) = ∑ b, x b * (passageBlock R k b *ᵥ w) c := by
  simp only [Matrix.mulVec, dotProduct, vtens, passageBlock, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c' _ => ?_
  ring

/-- **The product naturality of a passage, read pointwise**: passing the COPY product of `x` and `y` is passing `y`,
then `x`, and multiplying the two probe legs. -/
theorem copy_mulVec_apply (R : Matrix (C × D) (D × C) ℂ)
    (copy : MatrixPassNatural (successiveCablePassage R R) R (coordinateCopy (C := D))ᴴ)
    (x y : D → ℂ) (w : C → ℂ) (c : C) (k : D) :
    (R *ᵥ vtens (fun j => x j * y j) w) (c, k) =
      (R *ᵥ vtens x (fun c' => (R *ᵥ vtens y w) (c', k))) (c, k) := by
  have law := (matrixPassNatural_copyProduct_iff R).mp copy
  have hu : (fun c' => (R *ᵥ vtens y w) (c', k)) = ∑ b', y b' • (passageBlock R k b' *ᵥ w) := by
    funext c'
    rw [mulVec_vtens_block, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [mulVec_vtens_block, mulVec_vtens_block, hu]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_eq_single b]
  · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, law, ite_eq_left rfl, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · intro b' _ hb'
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, law, ite_eq_right (Ne.symm hb'), Matrix.zero_mulVec, smul_zero]
    rfl
  · intro h
    exact absurd (Finset.mem_univ b) h

/-- **The initial reader on the range of an atom**: `R(y ⊗ w) = z_g ⊗ y` when `P_g y = y`. -/
theorem reads_atom (P : ι → Matrix D D ℂ) (mul : ∀ a b, P a * P b = if a = b then P a else 0)
    (R : Matrix (C × D) (D × C) ℂ) (w : C → ℂ) (z : ι → C → ℂ)
    (reader : ∀ v, R *ᵥ vtens v w = ∑ a, vtens (z a) (P a *ᵥ v)) (g : ι) {y : D → ℂ} (hy : P g *ᵥ y = y) :
    R *ᵥ vtens y w = vtens (z g) y := by
  have h : ∀ a, P a *ᵥ y = if a = g then y else 0 := by
    intro a
    conv_lhs => rw [← hy]
    rw [Matrix.mulVec_mulVec, mul]
    split_ifs with ha
    · rw [ha, hy]
    · exact Matrix.zero_mulVec _
  rw [reader, Finset.sum_eq_single g]
  · rw [h g, ite_eq_left rfl]
  · intro a _ ha
    rw [h a, ite_eq_right ha]
    funext q
    simp [vtens]
  · intro hg
    exact absurd (Finset.mem_univ g) hg

/-- **Conjugate positions multiply into the vacuum** (Lemma 15.17): when the Schur product of `P_gᵀ` and `P_g` is a
multiple of `P_0`, the COPY product of a vector of `P_gᵀ D` and a vector of `P_g D` lies in `P_0 D`. -/
theorem root_mulVec_mul (P : ι → Matrix D D ℂ) (root : ι) (c : ℂ)
    (mul : ∀ a b, P a * P b = if a = b then P a else 0) (herm : ∀ a, (P a)ᴴ = P a)
    (schur : ∀ a j k, P a k j * P a j k = c * P root j k) (g : ι) {x y : D → ℂ}
    (hx : (P g)ᵀ *ᵥ x = x) (hy : P g *ᵥ y = y) :
    P root *ᵥ (fun j => x j * y j) = fun j => x j * y j := by
  set μ : Matrix D (D × D) ℂ := (coordinateCopy (C := D))ᴴ with hμdef
  set K : Matrix (D × D) (D × D) ℂ := (P g)ᵀ ⊗ₖ P g with hKdef
  have hμ : ∀ v : D × D → ℂ, μ *ᵥ v = fun j => v (j, j) := by
    intro v
    funext j
    simp only [hμdef, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, coordinateCopy]
    rw [Finset.sum_eq_single (j, j)]
    · simp
    · intro q _ hq
      simp [hq]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have e1 : (fun j => x j * y j) = (μ * K) *ᵥ vtens x y := by
    rw [← Matrix.mulVec_mulVec, hKdef, kronecker_mulVec_vtens, hx, hy, hμ]
    rfl
  have hT : ((P g)ᵀ)ᴴ = (P g)ᵀ := by
    ext j k
    have e := congrFun (congrFun (herm g) k) j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply] at e ⊢
    exact e
  have hKK : K * Kᴴ = K := by
    rw [hKdef, Matrix.conjTranspose_kronecker, hT, herm g, ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul,
      mul g g, ite_eq_left rfl]
  have hS : μ * K * μᴴ = c • P root := by
    ext j k
    rw [Matrix.smul_apply, smul_eq_mul, ← schur g j k, Matrix.mul_apply]
    simp only [hμdef, coordinateCopy, Matrix.mul_apply, Matrix.conjTranspose_apply, hKdef,
      Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single (k, k)]
    · rw [Finset.sum_eq_single (j, j)]
      · simp
      · intro q _ hq
        simp [hq]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro q _ hq
      simp [hq]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hroot : P root * P root = P root := by rw [mul, ite_eq_left rfl]
  have hY : ((1 - P root) * (μ * K)) * ((1 - P root) * (μ * K))ᴴ = 0 := by
    calc ((1 - P root) * (μ * K)) * ((1 - P root) * (μ * K))ᴴ
        = (1 - P root) * (μ * (K * Kᴴ) * μᴴ) * (1 - P root)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = c • ((1 - P root) * P root * (1 - P root)ᴴ) := by
          rw [hKK, hS, Matrix.mul_smul, Matrix.smul_mul]
      _ = 0 := by
          rw [sub_mul, one_mul, hroot, sub_self, zero_mul, smul_zero]
  have hzero := Matrix.self_mul_conjTranspose_eq_zero.mp hY
  have key : P root * (μ * K) = μ * K := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hzero
    exact hzero.symm
  rw [e1, Matrix.mulVec_mulVec, key]

/-- **The strong cancellation at two letters** (Lemma 15.16, Step 3): from the product naturality of `R` for the COPY
and the initial reader `R(v ⊗ p) = ∑ z_a ⊗ P_a v` with `z_0 = p`, the reading `z_g` passes `P_gᵀ D` to the
density: `R(x ⊗ z_g) = p ⊗ x` for `P_gᵀ x = x`. -/
theorem reads_transpose_of_copyReader (P : ι → Matrix D D ℂ) (root : ι) (c : ℂ)
    (mul : ∀ a b, P a * P b = if a = b then P a else 0) (herm : ∀ a, (P a)ᴴ = P a)
    (diag : ∀ a k, P a k k ≠ 0) (schur : ∀ a j k, P a k j * P a j k = c * P root j k)
    (R : Matrix (C × D) (D × C) ℂ)
    (copy : MatrixPassNatural (successiveCablePassage R R) R (coordinateCopy (C := D))ᴴ)
    (w : C → ℂ) (z : ι → C → ℂ) (reader : ∀ v, R *ᵥ vtens v w = ∑ a, vtens (z a) (P a *ᵥ v))
    (hz : z root = w) (g : ι) {x : D → ℂ} (hx : (P g)ᵀ *ᵥ x = x) :
    R *ᵥ vtens x (z g) = vtens w x := by
  funext ⟨c', k⟩
  set y : D → ℂ := P g *ᵥ Pi.single k 1 with hydef
  have hy : P g *ᵥ y = y := by rw [hydef, Matrix.mulVec_mulVec, mul, ite_eq_left rfl]
  have hyk : y k ≠ 0 := by
    have e : y k = P g k k := by
      rw [hydef]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [e]
    exact diag g k
  have h1 := copy_mulVec_apply R copy x y w c' k
  have hu : (fun c'' => (R *ᵥ vtens y w) (c'', k)) = y k • z g := by
    funext c''
    rw [reads_atom P mul R w z reader g hy]
    simp only [vtens, Pi.smul_apply, smul_eq_mul]
    ring
  have hv := root_mulVec_mul P root c mul herm schur g hx hy
  have h2 : R *ᵥ vtens (fun j => x j * y j) w = vtens w (fun j => x j * y j) := by
    have e := reads_atom P mul R w z reader root hv
    rwa [hz] at e
  have h3 : vtens x (y k • z g) = y k • vtens x (z g) := by
    funext q
    simp only [vtens, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h2, hu, h3, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h1
  simp only [vtens] at h1 ⊢
  apply mul_left_cancel₀ hyk
  rw [← h1]
  ring

/-- A Kronecker product with the identity on the right, read on a slice. -/
theorem kronecker_one_mulVec_slice (A : Matrix D D ℂ) (v : D × D → ℂ) (u s : D) :
    ((A ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ v) (u, s) = (A *ᵥ fun u' => v (u', s)) u := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- A Kronecker product with the identity on the left, read on a slice. -/
theorem one_kronecker_mulVec_slice (B : Matrix D D ℂ) (v : D × D → ℂ) (u s : D) :
    (((1 : Matrix D D ℂ) ⊗ₖ B) *ᵥ v) (u, s) = (B *ᵥ fun s' => v (u, s')) s := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- The successive passage of two letters applied to `y ⊗ w`, read through the blocks. -/
theorem successive_mulVec_vtens (L R : Matrix (C × D) (D × C) ℂ) (y : D × D → ℂ) (w : C → ℂ) (c : C)
    (u s : D) :
    (successiveCablePassage L R *ᵥ vtens y w) (c, (u, s)) =
      ∑ u', ∑ s', y (u', s') * (passageBlock L u u' *ᵥ (passageBlock R s s' *ᵥ w)) c := by
  simp only [Matrix.mulVec, dotProduct, vtens, successiveCablePassage, passageBlock, Fintype.sum_prod_type,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
  ring

/-- **The cable of two letters passes the density literally on the range of `∑ₓ P_xᵀ ⊗ P_x`** (Lemma 15.16:
cabling letter by letter, a word in `D` and `D^v` of total opened grade zero sends `x (x) p_t` to `p_t (x) x`): the
second letter reads `z_b` on `P_b`, and the first letter, carrying the negated position `P_bᵀ`, cancels it. -/
theorem pair_reads_of_copyReader (P : ι → Matrix D D ℂ) (root : ι) (c : ℂ)
    (mul : ∀ a b, P a * P b = if a = b then P a else 0) (herm : ∀ a, (P a)ᴴ = P a)
    (diag : ∀ a k, P a k k ≠ 0) (schur : ∀ a j k, P a k j * P a j k = c * P root j k)
    (R : Matrix (C × D) (D × C) ℂ)
    (copy : MatrixPassNatural (successiveCablePassage R R) R (coordinateCopy (C := D))ᴴ)
    (w : C → ℂ) (z : ι → C → ℂ) (reader : ∀ v, R *ᵥ vtens v w = ∑ a, vtens (z a) (P a *ᵥ v))
    (hz : z root = w) {y : D × D → ℂ} (hy : (∑ a, (P a)ᵀ ⊗ₖ P a) *ᵥ y = y) :
    successiveCablePassage R R *ᵥ vtens y w = vtens w y := by
  funext ⟨c', u, s⟩
  have hB : ∀ k k', passageBlock R k k' *ᵥ w = ∑ a, P a k k' • z a := by
    intro k k'
    funext c''
    have h := congrFun (reader (Pi.single k' 1)) (c'', k)
    rw [mulVec_vtens_block, Finset.sum_eq_single k'] at h
    · rw [Pi.single_eq_same, one_mul] at h
      rw [h, Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [vtens, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ k') h'
  have he : ∀ a, ((1 : Matrix D D ℂ) ⊗ₖ P a) *ᵥ y = ((P a)ᵀ ⊗ₖ P a) *ᵥ y := by
    intro a
    conv_lhs => rw [← hy]
    rw [Matrix.mulVec_mulVec, Matrix.mul_sum, Finset.sum_eq_single a]
    · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, mul, ite_eq_left rfl]
    · intro b _ hb
      rw [← Matrix.mul_kronecker_mul, mul, ite_eq_right (Ne.symm hb), Matrix.kronecker_zero]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hslice : ∀ a, (P a)ᵀ *ᵥ (fun u' => (((1 : Matrix D D ℂ) ⊗ₖ P a) *ᵥ y) (u', s)) =
      fun u' => (((1 : Matrix D D ℂ) ⊗ₖ P a) *ᵥ y) (u', s) := by
    intro a
    funext u''
    rw [he, ← kronecker_one_mulVec_slice ((P a)ᵀ) (((P a)ᵀ ⊗ₖ P a) *ᵥ y) u'' s, Matrix.mulVec_mulVec,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.transpose_mul, mul, ite_eq_left rfl]
  have e1 : (successiveCablePassage R R *ᵥ vtens y w) (c', (u, s)) =
      ∑ a, (R *ᵥ vtens (fun u' => (((1 : Matrix D D ℂ) ⊗ₖ P a) *ᵥ y) (u', s)) (z a)) (c', u) := by
    calc (successiveCablePassage R R *ᵥ vtens y w) (c', (u, s))
        = ∑ u', ∑ s', y (u', s') * (passageBlock R u u' *ᵥ (passageBlock R s s' *ᵥ w)) c' :=
          successive_mulVec_vtens R R y w c' u s
      _ = ∑ u', ∑ s', ∑ a, P a s s' * y (u', s') * (passageBlock R u u' *ᵥ z a) c' := by
          refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun s' _ => ?_
          rw [hB, Matrix.mulVec_sum, Finset.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          ring
      _ = ∑ a, ∑ u', (∑ s', P a s s' * y (u', s')) * (passageBlock R u u' *ᵥ z a) c' := by
          simp only [Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u' _ => ?_
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [mulVec_vtens_block]
          refine Finset.sum_congr rfl fun u' _ => ?_
          first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
          simp only [one_kronecker_mulVec_slice]
          rfl
  have e3 : ∀ a, (R *ᵥ vtens (fun u' => (((1 : Matrix D D ℂ) ⊗ₖ P a) *ᵥ y) (u', s)) (z a)) (c', u) =
      w c' * (((1 : Matrix D D ℂ) ⊗ₖ P a) *ᵥ y) (u, s) := by
    intro a
    rw [reads_transpose_of_copyReader P root c mul herm diag schur R copy w z reader hz a (hslice a)]
    rfl
  have e2 : ∑ a, (((1 : Matrix D D ℂ) ⊗ₖ P a) *ᵥ y) (u, s) = y (u, s) := by
    have e := congrFun hy (u, s)
    rw [Matrix.sum_mulVec, Finset.sum_apply] at e
    simp only [he]
    exact e
  rw [e1, Finset.sum_congr rfl fun a _ => e3 a, ← Finset.mul_sum, e2]
  rfl

end Copy

open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure in
/-- **The bent passage is natural for the COPY of the probe** when both passages have checkerboard block
projections: the blocks of the genuine mates and of the successive passages keep the product law. -/
theorem bentCableMat_copy {Xo Ki Kj : Coord} (Ai : Passage Coord.dagger Xo Ki) (Aj : Passage Coord.dagger Xo Kj)
    (hi : CheckerboardBlockProjections (Coord.mat Ai.map)) (hj : CheckerboardBlockProjections (Coord.mat Aj.map)) :
    MatrixPassNatural (successiveCablePassage (bentCableMat Ai Aj) (bentCableMat Ai Aj)) (bentCableMat Ai Aj)
      (coordinateCopy (C := Xo.ι))ᴴ := by
  have blocks : CheckerboardBlockProjections (Coord.mat (bentCableMap Ai Aj)) := by
    rw [bentCableMap, mat_passCableMap, mat_passCableMap, mat_passCableMap]
    exact ((blockProjections_mateMap hi).successiveCarrier hj).successiveCarrier
      ((blockProjections_mateMap hj).successiveCarrier hi)
  have hblock : ∀ k b, passageBlock (bentCableMat Ai Aj) k b =
      (passageBlock (Coord.mat (bentCableMap Ai Aj)) k b).submatrix (bentCarrierEquiv Ki Kj).symm
        (bentCarrierEquiv Ki Kj).symm := fun _ _ => rfl
  rw [matrixPassNatural_copyProduct_iff]
  intro k b b'
  rw [hblock, hblock, Matrix.submatrix_mul_equiv, blocks.rowProduct]
  split_ifs
  · rfl
  · ext
    rfl

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Detectors.Density (tens tens' idVec vecOf UnitFlip rightMul)
open scoped Kronecker ComplexOrder

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) (i : Bool)

/-- **The Schur product of a transposed atom and the atom is `P_0 / s`** (Lemma 15.17): on a class of `P_0` every
entry of an atom has modulus `1/s`, and off the classes it vanishes. -/
theorem atom_schur (a : Fin (d.s i)) (j k : FineProbeLabel S T i) :
    (d.D i).codeAtom a k j * (d.D i).codeAtom a j k = ((d.s i : ℂ))⁻¹ * (d.D i).codeAtom (d.root i) j k := by
  obtain ⟨classes, -, card, hroot, -, off, norm, -⟩ := d.flatAtoms i
  have hk : (d.D i).codeAtom a k j = star ((d.D i).codeAtom a j k) := (((d.D i).codeAtom_hermitian a).apply k j).symm
  rw [hroot, Matrix.map_apply]
  by_cases h : classes.r j k
  · rw [hk, Complex.star_def, Complex.conj_mul', norm a j k h]
    simp only [SymPlGH.Core.matrixClassAverage, h, ↓reduceIte, card j]
    push_cast
    ring
  · rw [off a j k h, mul_zero]
    simp [SymPlGH.Core.matrixClassAverage, h]

/-- **The bent densities pass the total-zero pair literally at larger carriers** (Lemma 15.16 at the word
`D D`): for passages `Aᵢ`, `Aⱼ` of the strand `i` through `Kᵢ`, `Kⱼ` with checkerboard block projections, whose
matrices are scaled members from the strand followed by the words of `Kᵢ`, `Kⱼ` (isometric charts with member
identities) to the words followed by the strand, and a scaled member `G : Kᵢ → Kⱼ`, the cable of two letters of the
bent passage of `Aᵢ`, `Aⱼ` passes the density of the bent state of `G` literally on every vector of the range of the
total-zero pair `P_DD`. -/
theorem bentCable_pairReads_of_scaled {Ki Kj : Coord}
    (Ai : Passage Coord.dagger (⟨FineProbeLabel S T i⟩ : Coord) Ki)
    (Aj : Passage Coord.dagger (⟨FineProbeLabel S T i⟩ : Coord) Kj)
    (hi : CheckerboardBlockProjections (Coord.mat Ai.map)) (hj : CheckerboardBlockProjections (Coord.mat Aj.map))
    {ni nj : ℕ} {xi : Fin ni → Bool} {xj : Fin nj → Bool} {ci : Fin ni → X.palette.PortCurrent}
    {cj : Fin nj → X.palette.PortCurrent} {Hi : Matrix (Fin ni → Fin q ⊕ Fin q) Ki.ι ℂ}
    {Hj : Matrix (Fin nj → Fin q ⊕ Fin q) Kj.ι ℂ} (isoI : Hiᴴ * Hi = 1) (isoJ : Hjᴴ * Hj = 1)
    (wireI : (1 : Matrix Ki.ι Ki.ι ℂ) ∈ X.palette.currentCodeMapBank xi xi ci ci Hi Hi)
    (wireJ : (1 : Matrix Kj.ι Kj.ι ℂ) ∈ X.palette.currentCodeMapBank xj xj cj cj Hj Hj)
    (hMi : Coord.mat Ai.map ∈ X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore i) xi)
      (Fin.append xi (fun _ : Fin 1 => d.F.shore i)) (Fin.append 0 ci) (Fin.append ci 0)
      (orderedProductChart (d.F.chart i) Hi) (orderedProductChart Hi (d.F.chart i)))
    (hMj : Coord.mat Aj.map ∈ X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore i) xj)
      (Fin.append xj (fun _ : Fin 1 => d.F.shore i)) (Fin.append 0 cj) (Fin.append cj 0)
      (orderedProductChart (d.F.chart i) Hj) (orderedProductChart Hj (d.F.chart i)))
    {G : Matrix Kj.ι Ki.ι ℂ} (hG : G ∈ X.palette.ScaledMem xi xj ci cj Hi Hj)
    {y : FineProbeLabel S T i × FineProbeLabel S T i → ℂ} (pair : d.totalZeroPair i *ᵥ y = y) :
    successiveCablePassage (bentCableMat Ai Aj) (bentCableMat Ai Aj) *ᵥ
        vtens y (vecOf (vecMulVec (bentState G) (star (bentState G)))) =
      vtens (vecOf (vecMulVec (bentState G) (star (bentState G)))) y := by
  by_cases ht : bentState G = 0
  · rw [ht]
    funext c
    simp [vtens, vecOf, Matrix.mulVec, dotProduct]
  obtain ⟨⟨a, b⟩, -⟩ := Function.ne_iff.mp ht
  have : Nonempty Ki.ι := ⟨a⟩
  have : Nonempty Kj.ι := ⟨b⟩
  have probeReal : (d.F.chart i).map star = d.F.chart i := by
    ext y k
    exact d.real i y k
  have cable := ResiduePalette.scaledMem_bentCable xi xj ci cj (d.F.isometry i) probeReal isoI isoJ wireI wireJ
    hMi hMj
  rw [← mat_bentCableMap Ai Aj hi hj] at cable
  have state0 := ResiduePalette.scaledMem_rightMul_bentDensity xi xj ci cj X.adjoint_closed isoJ wireI wireJ hG
  have hs : star (bentState G) ⬝ᵥ bentState G ≠ 0 := fun h0 => ht (dotProduct_star_self_eq_zero.mp h0)
  have state : rightMul (rankOne (bentState G)) ∈ X.palette.ScaledMem (ResiduePalette.bentWord xi xj)
      (ResiduePalette.bentWord xi xj) (ResiduePalette.bentCurrents ci cj) (ResiduePalette.bentCurrents ci cj)
      (ResiduePalette.bentChart Hi Hj) (ResiduePalette.bentChart Hi Hj) := by
    have e : rightMul (rankOne (bentState G)) =
        (star (bentState G) ⬝ᵥ bentState G)⁻¹ • rightMul (vecMulVec (bentState G) (star (bentState G))) := by
      rw [rankOne, rightMul, rightMul, Matrix.transpose_smul, Matrix.kronecker_smul]
    rw [e]
    exact ResiduePalette.scaledMem_smul state0 (inv_ne_zero hs)
  obtain ⟨W, -, reader, root⟩ := d.initialReader_of_scaled i (bentCableMat Ai Aj)
    (bentCableMat_unitary Ai Aj hi hj).1 (bentCableMat_unitary Ai Aj hi hj).2 (bentCableMat_cup Ai Aj hi hj)
    (bentCableMat_flip Ai Aj hi hj) (rankOne_isOrthProjection ht) (rankOne_trace ht)
    (ResiduePalette.bentChart_isometry isoI isoJ) (ResiduePalette.currentCodeMapBank_bentWire xi xj ci cj wireI wireJ)
    cable state
  obtain ⟨-, pos, -, -, diag, -⟩ := d.flatAtoms i
  have hdiag : ∀ (a : Fin (d.s i)) (k : FineProbeLabel S T i), (d.D i).codeAtom a k k ≠ 0 := by
    intro a k
    rw [diag a k]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr pos.ne')
  have pass := pair_reads_of_copyReader (d.D i).codeAtom (d.root i) ((d.s i : ℂ))⁻¹ (d.D i).codeAtom_mul
    (fun a => ((d.D i).codeAtom_hermitian a).eq) hdiag (d.atom_schur i) (bentCableMat Ai Aj)
    (bentCableMat_copy Ai Aj hi hj) (vecOf (rankOne (bentState G))) (fun a => W a *ᵥ idVec) reader root pair
  rw [vecMulVec_eq_smul_rankOne ht]
  have hv : vecOf ((star (bentState G) ⬝ᵥ bentState G) • rankOne (bentState G)) =
      (star (bentState G) ⬝ᵥ bentState G) • vecOf (rankOne (bentState G)) := by
    funext q
    simp [vecOf]
  have l1 : ∀ (r : ℂ) (v : (Ki.ι × Kj.ι) × (Ki.ι × Kj.ι) → ℂ), vtens y (r • v) = r • vtens y v := by
    intro r v
    funext q
    simp only [vtens, Pi.smul_apply, smul_eq_mul]
    ring
  have l2 : ∀ (r : ℂ) (v : (Ki.ι × Kj.ι) × (Ki.ι × Kj.ι) → ℂ), vtens (r • v) y = r • vtens v y := by
    intro r v
    funext q
    simp only [vtens, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hv, l1, l2, Matrix.mulVec_smul, pass]

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
