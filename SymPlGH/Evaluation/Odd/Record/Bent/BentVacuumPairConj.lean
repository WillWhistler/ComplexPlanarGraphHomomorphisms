module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentVacuumPair
public import SymPlGH.Evaluation.Odd.Structure.OuterConjCharts
public import SymPlGH.Evaluation.Odd.Structure.SHostBraid
public import SymPlGH.Problem.Marked.MarkedChargedMixedProbe

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bent densities pass the conjugate total-zero pair of a fine strand (Lemma 15.16 at two letters)

Lemma 15.16 of (o), Step 3 at the word `D D`, at the conjugate `P̄_DD = ∑ₓ P_x ⊗ P_xᵀ` of
the total-zero projection `P_DD = ∑ₓ P_xᵀ ⊗ P_x` (Section 44), the total-zero pair of the mirror shores. The conjugate
of a scaled member is a scaled member at the negated currents and the conjugate charts (`currentCodeMapBank_conjugate`),
so the initial reader of the conjugate cable on the atoms conjugates to an initial reader of the cable on the
transposed atoms (the atoms are Hermitian); the strong cancellation with `P_b` and `P_bᵀ` exchanged then passes the
density on the range of `P̄_DD`.

* `pair_reads_conj_of_copyReader`: **the cable of two letters passes the density literally on the range of
  `∑ₓ P_x ⊗ P_xᵀ`**, from an initial reader on the transposed atoms (`pair_reads_of_copyReader` at the atoms `P_xᵀ`);
* `map_star_mulVec`, `star_tens`, `star_tens'`: the entrywise conjugate of a matrix acts on the conjugate vectors;
* `FineCodeData.scaledMem_conj`: the conjugate of a scaled member is a scaled member at the negated currents and the
  conjugate charts;
* `FineCodeData.transposedReader_of_scaled`: **the initial reader on the transposed atoms**, with the vacuum reading
  `z_0 = p`;
* `FineCodeData.totalZeroPair_map_star_eq`: `P̄_DD = ∑ₓ P_x ⊗ P_xᵀ`;
* `FineCodeData.bentCable_pairReadsConj_of_scaled`: **the bent densities pass the conjugate total-zero pair
  literally** at larger carriers, the form of `FineCodeData.bentCable_pairReads_of_scaled` at `P̄_DD`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

section Copy

variable {D C ι : Type} [Fintype D] [DecidableEq D] [Fintype C] [DecidableEq C] [Fintype ι] [DecidableEq ι]

/-- **The cable of two letters passes the density literally on the range of `∑ₓ P_x ⊗ P_xᵀ`** (Lemma 15.16, at
the conjugate total-zero pair): from an initial reader on the transposed atoms, `R(v ⊗ w) = ∑ z_a ⊗ P_aᵀ v` with
`z_0 = w`, the second letter reads `z_b` on `P_bᵀ` and the first letter, carrying `P_b`, cancels it. -/
theorem pair_reads_conj_of_copyReader (P : ι → Matrix D D ℂ) (root : ι) (c : ℂ)
    (mul : ∀ a b, P a * P b = if a = b then P a else 0) (herm : ∀ a, (P a)ᴴ = P a)
    (diag : ∀ a k, P a k k ≠ 0) (schur : ∀ a j k, P a k j * P a j k = c * P root j k)
    (R : Matrix (C × D) (D × C) ℂ)
    (copy : MatrixPassNatural (successiveCablePassage R R) R (coordinateCopy (C := D))ᴴ)
    (w : C → ℂ) (z : ι → C → ℂ) (reader : ∀ v, R *ᵥ vtens v w = ∑ a, vtens (z a) ((P a)ᵀ *ᵥ v))
    (hz : z root = w) {y : D × D → ℂ} (hy : (∑ a, P a ⊗ₖ (P a)ᵀ) *ᵥ y = y) :
    successiveCablePassage R R *ᵥ vtens y w = vtens w y := by
  have hT : ∀ a, ((P a)ᵀ)ᴴ = (P a)ᵀ := by
    intro a
    ext j k
    have e := congrFun (congrFun (herm a) k) j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply] at e ⊢
    exact e
  have hmul : ∀ a b, (P a)ᵀ * (P b)ᵀ = if a = b then (P a)ᵀ else 0 := by
    intro a b
    rw [← Matrix.transpose_mul, mul b a]
    by_cases h : a = b
    · subst h
      simp
    · simp [h, Ne.symm h]
  exact pair_reads_of_copyReader (fun a => (P a)ᵀ) root c hmul hT (fun a k => diag a k) (fun a j k => schur a k j)
    R copy w z reader hz (by simpa only [Matrix.transpose_transpose] using hy)

end Copy

section Conj

variable {m n : Type} [Fintype n]

/-- The entrywise conjugate of a matrix sends the conjugate of a vector to the conjugate of the image. -/
theorem map_star_mulVec (A : Matrix m n ℂ) (x : n → ℂ) : A.map star *ᵥ star x = star (A *ᵥ x) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.star_apply, star_sum, star_mul']

variable {υ δ : Type}

/-- The conjugate of a tensor of densities is the tensor of the conjugates. -/
theorem star_tens (η : δ → ℂ) (z : υ × υ → ℂ) :
    star (Density.tens η z) = Density.tens (star η) (star z) := by
  funext q
  simp only [Density.tens, Pi.star_apply, star_mul']

/-- The conjugate of a reversed tensor of densities is the reversed tensor of the conjugates. -/
theorem star_tens' (z : υ × υ → ℂ) (η : δ → ℂ) :
    star (Density.tens' z η) = Density.tens' (star z) (star η) := by
  funext q
  simp only [Density.tens', Pi.star_apply, star_mul']

end Conj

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

include d in
/-- **The conjugate of a scaled member is a scaled member** at the negated currents and the conjugate charts
(`currentCodeMapBank_conjugate`). -/
theorem scaledMem_conj {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → X.palette.PortCurrent} {p' : Fin b → X.palette.PortCurrent}
    {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ} {M : Matrix J I ℂ}
    (h : M ∈ X.palette.ScaledMem u v p p' A B) :
    M.map star ∈ X.palette.ScaledMem u v (-p) (-p') (A.map star) (B.map star) := by
  obtain ⟨c, hc, hm⟩ := h
  refine ⟨star c, star_ne_zero.mpr hc, ?_⟩
  have e := X.palette.currentCodeMapBank_conjugate X.mirror X.conj X.keep X.edge X.left X.right hm
  have hs : (c • M).map (starRingEnd ℂ) = star c • M.map star := by
    ext j k
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, starRingEnd_apply, star_mul']
  rw [hs] at e
  exact e

variable {υ : Type} [Fintype υ] [DecidableEq υ]
  {R : Matrix ((υ × υ) × FineProbeLabel S T i) (FineProbeLabel S T i × (υ × υ)) ℂ} {p : Matrix υ υ ℂ}
  {n : ℕ} {word : Fin n → Bool} {current : Fin n → X.palette.PortCurrent}
  {chart : Matrix (Fin n → Fin q ⊕ Fin q) (υ × υ) ℂ}

/-- **The initial reader on the transposed atoms** (Lemma 15.16, conjugated): the conjugate cable is a scaled
member at the negated currents and the conjugate charts, its initial reader on the atoms conjugates to
`R(v ⊗ p) = ∑ₐ z_a ⊗ P_aᵀ v`, and `z_0 = p`. -/
theorem transposedReader_of_scaled [Nonempty υ]
    (unitary : Rᴴ * R = 1) (unitary' : R * Rᴴ = 1) (cup : ∀ v, R *ᵥ tens v idVec = tens' idVec v)
    (flip : UnitFlip R (fun _ => 1)) (hp : IsOrthProjection p) (tp : trace p = 1)
    (iso : chartᴴ * chart = 1)
    (wire : (1 : Matrix (υ × υ) (υ × υ) ℂ) ∈ X.palette.currentCodeMapBank word word current current chart chart)
    (cable : R ∈ X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore i) word)
      (Fin.append word (fun _ : Fin 1 => d.F.shore i)) (Fin.append 0 current) (Fin.append current 0)
      (orderedProductChart (d.F.chart i) chart) (orderedProductChart chart (d.F.chart i)))
    (state : rightMul p ∈ X.palette.ScaledMem word word current current chart chart) :
    ∃ z : Fin (d.s i) → υ × υ → ℂ,
      (∀ v, R *ᵥ tens v (vecOf p) = ∑ a, tens' (z a) (((d.D i).codeAtom a)ᵀ *ᵥ v)) ∧ z (d.root i) = vecOf p := by
  have probeReal : (d.F.chart i).map star = d.F.chart i := by
    ext y k
    exact d.real i y k
  have hstar1 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ], (1 : Matrix κ κ ℂ).map star = 1 := by
    intro κ _ _
    ext j k
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  have uR : (R.map star)ᴴ * R.map star = 1 := by
    rw [← starMap_conjTranspose, ← starMap_mul, unitary, hstar1]
  have uR' : R.map star * (R.map star)ᴴ = 1 := by
    rw [← starMap_conjTranspose, ← starMap_mul, unitary', hstar1]
  have hidVec : star (idVec : υ × υ → ℂ) = idVec := by
    funext c
    simp only [idVec, Pi.star_apply]
    split_ifs <;> simp
  have cupR : ∀ v, R.map star *ᵥ tens v idVec = tens' idVec v := by
    intro v
    have e := congrArg star (cup (star v))
    rw [← map_star_mulVec, star_tens, star_tens', star_star, hidVec] at e
    exact e
  have flipR : UnitFlip (R.map star) (fun _ => 1) := by
    intro w
    have e := congrArg star (flip (star w))
    rw [← map_star_mulVec, star_tens, star_tens', star_star] at e
    have h1 : star (fun _ : FineProbeLabel S T i => (1 : ℂ)) = fun _ => 1 := by
      funext k
      simp
    rw [h1] at e
    exact e
  have hp' : IsOrthProjection (p.map star) :=
    ⟨by rw [← starMap_mul, hp.idempotent], by rw [← starMap_conjTranspose, hp.hermitian]⟩
  have tp' : trace (p.map star) = 1 := by
    have e : trace (p.map star) = star (trace p) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, star_sum]
    rw [e, tp, star_one]
  have iso' : (chart.map star)ᴴ * chart.map star = 1 := by
    rw [← starMap_conjTranspose, ← starMap_mul, iso, hstar1]
  have wire' : (1 : Matrix (υ × υ) (υ × υ) ℂ) ∈ X.palette.currentCodeMapBank word word (-current) (-current)
      (chart.map star) (chart.map star) := by
    have e := X.palette.currentCodeMapBank_conjugate X.mirror X.conj X.keep X.edge X.left X.right wire
    have h1 : (1 : Matrix (υ × υ) (υ × υ) ℂ).map (starRingEnd ℂ) = 1 := hstar1
    rw [h1] at e
    exact e
  have cable' : R.map star ∈ X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore i) word)
      (Fin.append word (fun _ : Fin 1 => d.F.shore i)) (Fin.append 0 (-current)) (Fin.append (-current) 0)
      (orderedProductChart (d.F.chart i) (chart.map star)) (orderedProductChart (chart.map star) (d.F.chart i)) := by
    have e := d.scaledMem_conj cable
    rw [MarkedRectangularOperator.neg_append_currents, MarkedRectangularOperator.neg_append_currents, neg_zero]
      at e
    have h1 : (orderedProductChart (d.F.chart i) chart).map star =
        orderedProductChart (d.F.chart i) (chart.map star) := by
      have e1 := orderedProductChart_map_star (d.F.chart i) chart
      rw [show (d.F.chart i).map (starRingEnd ℂ) = d.F.chart i from probeReal] at e1
      exact e1
    have h2 : (orderedProductChart chart (d.F.chart i)).map star =
        orderedProductChart (chart.map star) (d.F.chart i) := by
      have e2 := orderedProductChart_map_star chart (d.F.chart i)
      rw [show (d.F.chart i).map (starRingEnd ℂ) = d.F.chart i from probeReal] at e2
      exact e2
    rw [h1, h2] at e
    exact e
  have state' : rightMul (p.map star) ∈ X.palette.ScaledMem word word (-current) (-current) (chart.map star)
      (chart.map star) := by
    have e := d.scaledMem_conj state
    have h1 : (rightMul p).map star = rightMul (p.map star) := by
      ext a b
      simp only [rightMul, Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply,
        star_mul']
      split_ifs <;> simp
    rw [h1] at e
    exact e
  obtain ⟨W, -, reader, root⟩ := d.initialReader_of_scaled i (R.map star) uR uR' cupR flipR hp' tp' iso' wire'
    cable' state'
  refine ⟨fun a => star (W a *ᵥ idVec), ?_, ?_⟩
  · intro v
    have e := congrArg star (reader (star v))
    have hv : star (vecOf (p.map star)) = vecOf p := by
      funext c
      simp [vecOf]
    rw [← map_star_mulVec, star_tens, star_star, hv, Matrix.map_map] at e
    have hR : R.map (star ∘ star) = R := by
      ext a b
      simp
    rw [hR] at e
    rw [e, star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have herm' : ((d.D i).codeAtom a).map star = ((d.D i).codeAtom a)ᵀ := by
      ext j k
      exact congrFun (congrFun ((d.D i).codeAtom_hermitian a).eq k) j
    rw [star_tens', ← map_star_mulVec ((d.D i).codeAtom a) (star v), star_star, herm']
  · change star (W (d.root i) *ᵥ idVec) = vecOf p
    rw [root]
    funext c
    simp [vecOf]

/-- **The conjugate total-zero pair**: `P̄_DD = ∑ₓ P_x ⊗ P_xᵀ`. -/
theorem totalZeroPair_map_star_eq :
    (d.totalZeroPair i).map star = ∑ x, (d.D i).codeAtom x ⊗ₖ ((d.D i).codeAtom x)ᵀ := by
  have herm : ∀ x, ((d.D i).codeAtom x).map star = ((d.D i).codeAtom x)ᵀ := by
    intro x
    ext j k
    exact congrFun (congrFun ((d.D i).codeAtom_hermitian x).eq k) j
  ext a b
  simp only [totalZeroPair, Matrix.map_apply, Matrix.sum_apply, star_sum, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, star_mul']
  refine Finset.sum_congr rfl fun x _ => ?_
  have e1 : star ((d.D i).codeAtom x b.1 a.1) = (d.D i).codeAtom x a.1 b.1 :=
    congrFun (congrFun (herm x) b.1) a.1
  have e2 : star ((d.D i).codeAtom x a.2 b.2) = (d.D i).codeAtom x b.2 a.2 :=
    congrFun (congrFun (herm x) a.2) b.2
  rw [e1, e2]

/-- **The bent densities pass the conjugate total-zero pair literally at larger carriers** (Lemma 15.16 at the
word `D D`, the total-zero pair of the mirror shores): the form of `bentCable_pairReads_of_scaled` on the range of
`P̄_DD = ∑ₓ P_x ⊗ P_xᵀ`, from the initial reader on the transposed atoms. -/
theorem bentCable_pairReadsConj_of_scaled {Ki Kj : Coord}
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
    {y : FineProbeLabel S T i × FineProbeLabel S T i → ℂ} (pair : (d.totalZeroPair i).map star *ᵥ y = y) :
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
  obtain ⟨z, reader, root⟩ := d.transposedReader_of_scaled i (bentCableMat_unitary Ai Aj hi hj).1
    (bentCableMat_unitary Ai Aj hi hj).2 (bentCableMat_cup Ai Aj hi hj) (bentCableMat_flip Ai Aj hi hj)
    (rankOne_isOrthProjection ht) (rankOne_trace ht) (ResiduePalette.bentChart_isometry isoI isoJ)
    (ResiduePalette.currentCodeMapBank_bentWire xi xj ci cj wireI wireJ) cable state
  obtain ⟨-, pos, -, -, diag, -⟩ := d.flatAtoms i
  have hdiag : ∀ (a : Fin (d.s i)) (k : FineProbeLabel S T i), (d.D i).codeAtom a k k ≠ 0 := by
    intro a k
    rw [diag a k]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr pos.ne')
  have pair' : (∑ x, (d.D i).codeAtom x ⊗ₖ ((d.D i).codeAtom x)ᵀ) *ᵥ y = y := by
    rw [← d.totalZeroPair_map_star_eq i]
    exact pair
  have pass := pair_reads_conj_of_copyReader (d.D i).codeAtom (d.root i) ((d.s i : ℂ))⁻¹ (d.D i).codeAtom_mul
    (fun a => ((d.D i).codeAtom_hermitian a).eq) hdiag (d.atom_schur i) (bentCableMat Ai Aj)
    (bentCableMat_copy Ai Aj hi hj) (vecOf (rankOne (bentState G))) z reader root pair'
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
