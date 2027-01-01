module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartPassPlace
public import SymPlGH.Paper.Section15StepsBundlesPlacePartCrossFree
public import SymPlGH.Paper.Section15StepsLiftsProjectionRuleShore
public import SymPlGH.Paper.Section15StepsBundlesFreeCross
public import SymPlGH.Paper.Section15StepsBundlesPairTriple
public import SymPlGH.Paper.Section15StepsBothSidesListPass

/-!
# Lemma 15.72(iii): the projection rule at a place of a larger list algebra, read on a bundle

Paragraph *The projection rule with the larger numbering* of Lemma 15.67. For a place `c` of a list algebra `𝒩`
with further numbers and the renumbering `β` of the place, the lift `X^♮_c` of the object of a bundle `B̲` at `c`
(`placeLift`) passes a string `T` by `R^c`. Compressed by the generators `i = W_c^* (𝟙 ⊗ ·)` of the part at `c`,
`K_c = (1 ⊗ i^*) R^c (i ⊗ 1)` is a passage of `𝒩 ⊗ T` through `B̲`, and by (L4) at `c` it commutes with every
realisable idempotent of `𝒩 ⊗ T` commuting with the two actions of `𝒩`.

* `placeLiftK`: `K_c`;
* `placeLiftK_natural`: **(L4) at the place `c`, read on the bundle**.

Paper: Lemma 15.67 (the projection rule with the larger numbering); Lemmas 15.43 (L4), 15.59; Lemma 15.72(iii).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc) {k : ℕ} (sort : Fin (k + 1 + 2) → Bool) (rest : Fin (k + 1) → Bool)
  {β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ}
  (hβ : ListIso β) (hn : ListPassNatural β)
  (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
    ((shoreKindCharts M).listChart sort) β)
  (hrealH : ((shoreKindCharts M).listChart sort).Realisable
    ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
  (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc))

/-- **`K_c = (1 ⊗ i^*) R^c (i ⊗ 1)`**: the passage of the lift at `c` through `T`, compressed by the generators
`i = W_c^* (𝟙 ⊗ ·)` of the part of the bundle at `c`; a passage of `𝒩 ⊗ T` through `B̲`. -/
noncomputable abbrev placeLiftK (T : List Bool) :
    Matrix (((shoreFamily M).Tup sort × strType q T) × B.L) (B.L × ((shoreFamily M).Tup sort × strType q T)) ℂ :=
  ((1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) ⊗ₖ
      (partIns (F := shoreFamily M) sort (placeW M xfer roots conj keep positive d B sort rest (β := β)))ᴴ) *
    placePass M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T *
    (partIns (F := shoreFamily M) sort (placeW M xfer roots conj keep positive d B sort rest (β := β)) ⊗ₖ
      (1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ))

/-- **(L4) at the place `c`, read on the bundle** (Lemma 15.67): for every realisable idempotent `E` of `𝒩 ⊗ T`
that commutes with the two actions of `𝒩`, `K_c (1 ⊗ E) = (E ⊗ 1) K_c`. -/
theorem placeLiftK_natural (lxfer : LocalToFine D period M.X hl hr) (T : List Bool)
    (E : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ)
    (hEreal : (shoreKindCharts M).Realisable sort T T E) (hEE : E * E = E) (hEc : ActsCommute M sort T T E) :
    placeLiftK M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ E) =
      (E ⊗ₖ (1 : Matrix B.L B.L ℂ)) * placeLiftK M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T := by
  have h : relRule (placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB) T E :=
    rule_L4_shore lxfer xfer roots conj keep positive hpB
      (X := Corner.GradeZeroRange.renumber M xfer roots conj keep positive d
        (hpA := isPlace_appended M bundleSort rest hpc) (hpB := hpB)
        (GradeZeroRange.longer M d rest B.X (fun T => Corner.bothSidesFP (N := (k + 1) + (0 + 1)) M xfer roots conj
          keep positive d (CodeFamily.appendSort rest bundleSort) (isPlace_appended M bundleSort rest hpc) (padded T))))
      (placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB) T E hEreal hEE hEc
  unfold relRule at h
  set i := partIns (F := shoreFamily M) sort (placeW M xfer roots conj keep positive d B sort rest (β := β))
  set Rc := placePass M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T
  have h' : Rc * ((1 : Matrix (B.L × (shoreFamily M).Tup rest) (B.L × (shoreFamily M).Tup rest) ℂ) ⊗ₖ E) =
      (E ⊗ₖ (1 : Matrix (B.L × (shoreFamily M).Tup rest) (B.L × (shoreFamily M).Tup rest) ℂ)) * Rc := h
  have e1 : (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ)) *
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ E) =
      ((1 : Matrix (B.L × (shoreFamily M).Tup rest) (B.L × (shoreFamily M).Tup rest) ℂ) ⊗ₖ E) *
        (i ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have e2 : ((1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) ⊗ₖ iᴴ) *
      (E ⊗ₖ (1 : Matrix (B.L × (shoreFamily M).Tup rest) (B.L × (shoreFamily M).Tup rest) ℂ)) =
      (E ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        ((1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) ⊗ₖ iᴴ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  show _ * Rc * _ * _ = _ * (_ * Rc * _)
  rw [Matrix.mul_assoc _ _ ((1 : Matrix B.L B.L ℂ) ⊗ₖ E), e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ Rc, h',
    ← Matrix.mul_assoc, e2]
  simp only [Matrix.mul_assoc]
  rfl

section Copy

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)
  (hm : ∀ z x y : F.Tup sort, F.frameMul sort z (x, y) = if x = z ∧ y = z then 1 else 0)

include hm in
/-- `m^*(1) = ∑_g e_g ⊗ e_g` for a list algebra of functions on the tuples. -/
theorem coUnit_copy (p : F.Tup sort × F.Tup sort) :
    coUnit (F.frameMul sort) (F.frameUnit sort) p = if p.1 = p.2 then 1 else 0 := by
  rw [coUnit_apply]
  simp only [hm]
  by_cases h : p.1 = p.2
  · rw [if_pos h, Finset.sum_eq_single p.1 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [h]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : p.1 = z
    · have h2 : ¬ p.2 = z := fun h2 => h (h1.trans h2.symm)
      simp [h2]
    · simp [h1]

include hm in
theorem listRight_single_copy (a : F.Tup sort) :
    listRight F sort (Pi.single a 1) = diagonal (fun z => if z = a then 1 else 0) := by
  ext z y
  simp only [listRight, Structure.rightMulM, Matrix.of_apply, hm, diagonal_apply, Pi.single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
  by_cases hzy : z = y
  · subst hzy; by_cases hza : z = a <;> simp [hza]
  · simp [hzy, Ne.symm hzy]

include hm in
theorem listLeft_single_copy (a : F.Tup sort) :
    listLeft F sort (Pi.single a 1) = diagonal (fun z => if z = a then 1 else 0) := by
  ext z y
  simp only [listLeft, Structure.leftMulM, Matrix.of_apply, hm, diagonal_apply, Pi.single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single z (fun b _ hb => by simp [hb]) (by simp)]
  by_cases hzy : z = y
  · subst hzy; by_cases hza : z = a <;> simp [hza]
  · simp [hzy, Ne.symm hzy]

theorem diagonal_indicator_herm {A : Type} [Fintype A] [DecidableEq A] (a : A) :
    (diagonal (fun z : A => if z = a then (1 : ℂ) else 0))ᴴ = diagonal (fun z => if z = a then 1 else 0) := by
  rw [diagonal_conjTranspose]; congr 1; funext z; simp only [Pi.star_apply]; split_ifs <;> simp

include hm in
/-- **The right action of a point of a list algebra of functions is self-adjoint.** -/
theorem adjRight_single_herm_copy {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (a : F.Tup sort) :
    (adjRight F sort P (Pi.single a 1))ᴴ = adjRight F sort P (Pi.single a 1) := by
  rw [adjRight_eq_conj, listRight_single_copy sort hm a]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, diagonal_indicator_herm, Matrix.mul_assoc]

include hm in
/-- **The left action of a point of a list algebra of functions is self-adjoint.** -/
theorem adjLeft_single_herm_copy {Y : Type} [Fintype Y] [DecidableEq Y] (a : F.Tup sort) :
    (adjLeft (Y := Y) F sort (Pi.single a 1))ᴴ = adjLeft (Y := Y) F sort (Pi.single a 1) := by
  rw [adjLeft, listLeft_single_copy sort hm a, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    diagonal_indicator_herm]

/-- `∑_a X (· ⊗ e_a) ⊗ (e_a ⊗ ·)^* = X ⊗ 1`, reassociated. -/
theorem sum_pointInsR_kron {U L Y : Type} [Fintype U] [DecidableEq U] [Fintype L] [DecidableEq L] [Fintype Y]
    [DecidableEq Y] (X : Matrix U (L × F.Tup sort) ℂ) :
    ∑ a, (X * pointInsR (F := F) sort L a) ⊗ₖ (pointIns (F := F) sort Y a)ᴴ =
      (X ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix id (Equiv.prodAssoc L (F.Tup sort) Y).symm := by
  ext ⟨u, y'⟩ ⟨l, a', y⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    pointInsR, pointIns, Matrix.of_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [and_true, true_and]
  rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single a' (fun b _ hb => by simp [hb]) (by simp)]
  by_cases hy : y' = y
  · simp [hy]
  · simp [hy, Ne.symm hy]

include hm in
/-- **`freeRA^* (i ⊗ 1) = (W^* τ^*) ⊗ 1`**: for an isometric identification `W` of a right module with a
part of `𝒩 ⊗ B̲` carrying its right action to that of `𝒩 ⊗ B̲` through the passage `τ` of the list wire through `B̲`,
the generators `i = W^* (𝟙 ⊗ ·)` beside `𝒩 ⊗ Y` read through the free module are `W^* τ^*` beside `Y`. -/
theorem freeRA_adj_partIns {L' B Y : Type} [Fintype L'] [DecidableEq L'] [Fintype B] [DecidableEq B] [Fintype Y]
    [DecidableEq Y] (r : (F.Tup sort → ℂ) → Matrix L' L' ℂ) (P : F.Carrier B) (W : Matrix (F.Tup sort × B) L' ℂ)
    (hW : ∀ η, W * r η = adjRight F sort P η * W) :
    (freeRA sort Y r)ᴴ * (partIns (F := F) sort W ⊗ₖ (1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ)) =
      ((Wᴴ * (F.framePassage P sort)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix id
        (Equiv.prodAssoc B (F.Tup sort) Y).symm := by
  have hr : ∀ a, (r (Pi.single a 1))ᴴ * partIns (F := F) sort W =
      (Wᴴ * (F.framePassage P sort)ᴴ) * pointInsR (F := F) sort B a := by
    intro a
    have h := congrArg Matrix.conjTranspose (hW (Pi.single a 1))
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, adjRight_single_herm_copy sort hm] at h
    rw [partIns, ← Matrix.mul_assoc, h, Matrix.mul_assoc, adjRight_single_unitIns, Matrix.mul_assoc]
  rw [freeRA_eq, Matrix.conjTranspose_sum, Matrix.sum_mul, Fintype.sum_prod_type, ← sum_pointInsR_kron sort]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by
      rw [coUnit_copy sort hm, if_neg (Ne.symm hb), zero_smul, Matrix.conjTranspose_zero, Matrix.zero_mul])
    (by simp), coUnit_copy sort hm, if_pos rfl, one_smul, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, hr]

include hm in
/-- **`(1 ⊗ i^*) freeLA = (P_T^* ⊗ 1)(1 ⊗ W)`**: for `W` carrying the left action of a left module to that
of `𝒩 ⊗ B̲`, the generators beside the free module `𝒩 ⊗ Y` are read through the passage `P_T` of the list wire
through `Y`. -/
theorem partIns_adj_freeLA {L' B Y : Type} [Fintype L'] [DecidableEq L'] [Fintype B] [DecidableEq B] [Fintype Y]
    [DecidableEq Y] (Q : F.Carrier Y) (l : (F.Tup sort → ℂ) → Matrix L' L' ℂ) (W : Matrix (F.Tup sort × B) L' ℂ)
    (hW : ∀ η, W * l η = adjLeft (Y := B) F sort η * W) :
    ((1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) ⊗ₖ (partIns (F := F) sort W)ᴴ) * freeLA sort Y Q l =
      (((F.framePassage Q sort)ᴴ ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc Y (F.Tup sort) B).symm) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ W) := by
  have hl : ∀ a, (partIns (F := F) sort W)ᴴ * l (Pi.single a 1) = (pointIns (F := F) sort B a)ᴴ * W := by
    intro a
    rw [partIns, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hW,
      ← Matrix.mul_assoc, ← adjLeft_single_herm_copy sort hm a, ← Matrix.conjTranspose_mul, adjLeft_single_unitIns]
  rw [freeLA_eq, Matrix.mul_sum, Fintype.sum_prod_type, ← sum_pointInsR_kron sort (F.framePassage Q sort)ᴴ,
    Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by
      rw [coUnit_copy sort hm, if_neg (Ne.symm hb), zero_smul, Matrix.mul_zero])
    (by simp), coUnit_copy sort hm, if_pos rfl, one_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, hl]

end Copy

section General

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool)

/-- **The snake identity of the copairing**: `∑_b c(a, b) \overline{c(b, a')} = [a = a']`. -/
theorem coUnit_snake (p₁ a : F.Tup sort) :
    ∑ p₂, coUnit (F.frameMul sort) (F.frameUnit sort) (p₁, p₂) *
        star (coUnit (F.frameMul sort) (F.frameUnit sort) (p₂, a)) = if p₁ = a then 1 else 0 := by
  simp only [coUnit_apply, star_sum, star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ z, ∑ p₂, coUnit (F.frameMul sort) (F.frameUnit sort) (p₁, p₂) * F.frameMul sort z (p₂, a) =
      star (F.frameMul sort a (p₁, z)) := fun z => coUnit_central_right (F := F) (sort := sort) p₁ z a
  simp only [coUnit_apply] at h
  rw [Finset.sum_congr rfl fun z _ => h z, ← star_sum, F.frame_mul_unit sort a p₁]
  by_cases hp : p₁ = a
  · subst hp; simp
  · simp [hp, Ne.symm hp]

/-- `(𝟙 ⊗ ·)^* (L_{e_b} ⊗ 1) = ∑_a \overline{c(b, a)} (e_a ⊗ ·)^*`. -/
theorem unitIns_adj_adjLeft_single {Y : Type} [Fintype Y] [DecidableEq Y] (b : F.Tup sort) :
    (unitIns (F := F) sort Y)ᴴ * adjLeft (Y := Y) F sort (Pi.single b 1) =
      ∑ a, star (coUnit (F.frameMul sort) (F.frameUnit sort) (b, a)) • (pointIns (F := F) sort Y a)ᴴ := by
  ext t ⟨a, t'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, unitIns, pointIns, Matrix.of_apply, Fintype.sum_prod_type,
    adjLeft, listLeft, Structure.leftMulM, Matrix.kroneckerMap_apply, Matrix.one_apply, Pi.single_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coUnit_apply, star_sum, star_star]
  by_cases ht : t' = t
  · subst ht
    simp only [star_ite, star_one, star_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, and_true,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp [ht]

/-- **The core of the readings through the free modules**: for any `X` and `Z`,
`∑_p c_p (X (· ⊗ e_{p₁}) ⊗ (𝟙 ⊗ ·)^* (L_{e_{p₂}} ⊗ 1) Z) = (X ⊗ 1)(1 ⊗ Z)`, reassociated. -/
theorem sum_coUnit_free {U L V V' : Type} [Fintype U] [DecidableEq U] [Fintype L] [DecidableEq L] [Fintype V]
    [DecidableEq V] [Fintype V'] [DecidableEq V'] (X : Matrix U (L × F.Tup sort) ℂ)
    (Z : Matrix (F.Tup sort × V) V' ℂ) :
    ∑ p : F.Tup sort × F.Tup sort, coUnit (F.frameMul sort) (F.frameUnit sort) p •
        ((X * pointInsR (F := F) sort L p.1) ⊗ₖ
          ((unitIns (F := F) sort V)ᴴ * adjLeft (Y := V) F sort (Pi.single p.2 1) * Z)) =
      (X ⊗ₖ (1 : Matrix V V ℂ)).submatrix id (Equiv.prodAssoc L (F.Tup sort) V).symm *
        ((1 : Matrix L L ℂ) ⊗ₖ Z) := by
  rw [← sum_pointInsR_kron sort X, Matrix.sum_mul, Fintype.sum_prod_type]
  have hterm : ∀ p₁ p₂ : F.Tup sort, coUnit (F.frameMul sort) (F.frameUnit sort) (p₁, p₂) •
      ((X * pointInsR (F := F) sort L p₁) ⊗ₖ
        ((unitIns (F := F) sort V)ᴴ * adjLeft (Y := V) F sort (Pi.single p₂ 1) * Z)) =
      ∑ a, (coUnit (F.frameMul sort) (F.frameUnit sort) (p₁, p₂) *
          star (coUnit (F.frameMul sort) (F.frameUnit sort) (p₂, a))) •
        ((X * pointInsR (F := F) sort L p₁) ⊗ₖ ((pointIns (F := F) sort V a)ᴴ * Z)) := by
    intro p₁ p₂
    rw [unitIns_adj_adjLeft_single, Matrix.sum_mul, kron_finsum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_mul, Matrix.kronecker_smul, smul_smul]
  simp only [hterm]
  calc ∑ p₁, ∑ p₂, ∑ a, (coUnit (F.frameMul sort) (F.frameUnit sort) (p₁, p₂) *
          star (coUnit (F.frameMul sort) (F.frameUnit sort) (p₂, a))) •
        ((X * pointInsR (F := F) sort L p₁) ⊗ₖ ((pointIns (F := F) sort V a)ᴴ * Z))
      = ∑ p₁, ∑ a, (∑ p₂, coUnit (F.frameMul sort) (F.frameUnit sort) (p₁, p₂) *
          star (coUnit (F.frameMul sort) (F.frameUnit sort) (p₂, a))) •
        ((X * pointInsR (F := F) sort L p₁) ⊗ₖ ((pointIns (F := F) sort V a)ᴴ * Z)) := by
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_smul]
    _ = ∑ a, (X * pointInsR (F := F) sort L a) ⊗ₖ ((pointIns (F := F) sort V a)ᴴ * Z) := by
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        simp only [coUnit_snake, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **`W^*` carries the right action back** (the part `Θ = W W^*` is a sub-bimodule): if `W` is an isometry with
`W r(η) = r_τ(η) W`, then `W^* r_τ(η) = r(η) W^*`. -/
theorem adj_mul_adjRight_of_intertwine {L' B : Type} [Fintype L'] [DecidableEq L'] [Fintype B] [DecidableEq B]
    (r : (F.Tup sort → ℂ) → Matrix L' L' ℂ) (P : F.Carrier B) (W : Matrix (F.Tup sort × B) L' ℂ)
    (hW : ∀ η, W * r η = adjRight F sort P η * W) (hWW : Wᴴ * W = 1) (η : F.Tup sort → ℂ) :
    Wᴴ * adjRight F sort P η = r η * Wᴴ := by
  obtain ⟨η', hη'⟩ := adjRight_star sort P η
  have hzero : (1 - W * Wᴴ) * W = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hWW, Matrix.mul_one,
    sub_self]
  have h2 : Wᴴ * adjRight F sort P η * (1 - W * Wᴴ) = 0 := by
    have h3 : (Wᴴ * adjRight F sort P η * (1 - W * Wᴴ))ᴴ = 0 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hη',
        Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, ← hW, ← Matrix.mul_assoc, hzero, Matrix.zero_mul]
    rw [← Matrix.conjTranspose_conjTranspose (Wᴴ * adjRight F sort P η * (1 - W * Wᴴ)), h3,
      Matrix.conjTranspose_zero]
  calc Wᴴ * adjRight F sort P η = Wᴴ * adjRight F sort P η * (W * Wᴴ) + Wᴴ * adjRight F sort P η * (1 - W * Wᴴ) := by
        rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    _ = r η * Wᴴ := by
        rw [h2, add_zero, ← Matrix.mul_assoc, Matrix.mul_assoc Wᴴ, ← hW, ← Matrix.mul_assoc, hWW, Matrix.one_mul]

/-- **`freeRA^* (i ⊗ 1) = (W^* τ^*) ⊗ 1`**, at any list algebra. -/
theorem freeRA_adj_partIns_gen {L' B Y : Type} [Fintype L'] [DecidableEq L'] [Fintype B] [DecidableEq B] [Fintype Y]
    [DecidableEq Y] (r : (F.Tup sort → ℂ) → Matrix L' L' ℂ) (P : F.Carrier B) (W : Matrix (F.Tup sort × B) L' ℂ)
    (hW : ∀ η, W * r η = adjRight F sort P η * W) (hWW : Wᴴ * W = 1)
    (hBh : (balanceWith sort r (adjLeft (Y := Y) F sort))ᴴ = balanceWith sort r (adjLeft (Y := Y) F sort)) :
    (freeRA sort Y r)ᴴ * (partIns (F := F) sort W ⊗ₖ (1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ)) =
      ((Wᴴ * (F.framePassage P sort)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix id
        (Equiv.prodAssoc B (F.Tup sort) Y).symm := by
  have hfin := sum_coUnit_free sort (V := Y) (Wᴴ * (F.framePassage P sort)ᴴ)
    (1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ)
  rw [Matrix.one_kronecker_one, Matrix.mul_one] at hfin
  rw [← hfin, freeRA, Matrix.conjTranspose_mul, hBh, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.mul_assoc, balanceWith, Matrix.sum_mul, Matrix.mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, partIns, ← Matrix.mul_assoc, ← adj_mul_adjRight_of_intertwine sort r P W hW hWW,
    Matrix.mul_assoc, adjRight_single_unitIns, Matrix.mul_one, ← Matrix.mul_assoc]

/-- **`(1 ⊗ i^*) freeLA = (P_T^* ⊗ 1)(1 ⊗ W)`**, at any list algebra. -/
theorem partIns_adj_freeLA_gen {L' B Y : Type} [Fintype L'] [DecidableEq L'] [Fintype B] [DecidableEq B] [Fintype Y]
    [DecidableEq Y] (Q : F.Carrier Y) (l : (F.Tup sort → ℂ) → Matrix L' L' ℂ) (W : Matrix (F.Tup sort × B) L' ℂ)
    (hW : ∀ η, W * l η = adjLeft (Y := B) F sort η * W) :
    ((1 : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ) ⊗ₖ (partIns (F := F) sort W)ᴴ) * freeLA sort Y Q l =
      (((F.framePassage Q sort)ᴴ ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc Y (F.Tup sort) B).symm) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ W) := by
  rw [← sum_coUnit_free sort (F.framePassage Q sort)ᴴ W, freeLA_eq, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, partIns, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hW, Matrix.mul_assoc]

end General

section Assembly

variable {A T L' B : Type} [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T] [Fintype L'] [DecidableEq L']
  [Fintype B] [DecidableEq B]

/-- **The compressed passage at a place, assembled**: from the balance projections around `R`, the two
readings `R1`, `R2` of the generators through the free modules, and the passage clause at the place
(`(1 ⊗ W) F = Ξ (W ⊗ 1)`, `Ξ = (P_T ⊗ 1)(1 ⊗ S)`), `(1 ⊗ i^*) R (i ⊗ 1) = (1_𝒩 ⊗ S)(W W^* τ^* ⊗ 1_T)`. -/
theorem placeK_assemble (R : Matrix ((A × T) × L') (L' × (A × T)) ℂ) (FR : Matrix (L' × (A × T)) (L' × T) ℂ)
    (FL : Matrix ((A × T) × L') (T × L') ℂ) (i : Matrix L' B ℂ) (W : Matrix (A × B) L' ℂ)
    (fp : Matrix (T × A) (A × T) ℂ) (S : Matrix (T × B) (B × T) ℂ) (τ : Matrix (B × A) (A × B) ℂ)
    (hR : R * (FR * FRᴴ) = R) (hL : (FL * FLᴴ) * R = R)
    (h1 : FRᴴ * (i ⊗ₖ (1 : Matrix (A × T) (A × T) ℂ)) =
      ((Wᴴ * τᴴ) ⊗ₖ (1 : Matrix T T ℂ)).submatrix id (Equiv.prodAssoc B A T).symm)
    (h2 : ((1 : Matrix (A × T) (A × T) ℂ) ⊗ₖ iᴴ) * FL =
      ((fpᴴ ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc T A B).symm) * ((1 : Matrix T T ℂ) ⊗ₖ W))
    (hpp : ((1 : Matrix T T ℂ) ⊗ₖ W) * (FLᴴ * R * FR) =
      ((fp ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc T A B).symm (Equiv.prodAssoc A T B).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ S).submatrix id (Equiv.prodAssoc A B T)) * (W ⊗ₖ (1 : Matrix T T ℂ)))
    (hfp : fpᴴ * fp = 1) :
    ((1 : Matrix (A × T) (A × T) ℂ) ⊗ₖ iᴴ) * R * (i ⊗ₖ (1 : Matrix (A × T) (A × T) ℂ)) =
      ((1 : Matrix A A ℂ) ⊗ₖ S).submatrix (Equiv.prodAssoc A T B) (Equiv.prodAssoc A B T) *
        ((W * Wᴴ * τᴴ) ⊗ₖ (1 : Matrix T T ℂ)).submatrix id (Equiv.prodAssoc B A T).symm := by
  have e0 : ((1 : Matrix (A × T) (A × T) ℂ) ⊗ₖ iᴴ) * R * (i ⊗ₖ (1 : Matrix (A × T) (A × T) ℂ)) =
      (((1 : Matrix (A × T) (A × T) ℂ) ⊗ₖ iᴴ) * FL) * (FLᴴ * R * FR) *
        (FRᴴ * (i ⊗ₖ (1 : Matrix (A × T) (A × T) ℂ))) := by
    conv_lhs => rw [← hL, ← hR]
    simp only [Matrix.mul_assoc]
  have e0' : ((1 : Matrix (A × T) (A × T) ℂ) ⊗ₖ iᴴ) * R * (i ⊗ₖ (1 : Matrix (A × T) (A × T) ℂ)) =
      ((fpᴴ ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc T A B).symm) *
        ((((1 : Matrix T T ℂ) ⊗ₖ W) * (FLᴴ * R * FR)) *
          ((Wᴴ * τᴴ) ⊗ₖ (1 : Matrix T T ℂ)).submatrix id (Equiv.prodAssoc B A T).symm) := by
    rw [e0, h1, h2]; simp only [Matrix.mul_assoc]
  rw [e0', hpp]
  have e1 : (fpᴴ ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc T A B).symm *
      (fp ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc T A B).symm (Equiv.prodAssoc A T B).symm =
      (1 : Matrix ((A × T) × B) ((A × T) × B) ℂ).submatrix id (Equiv.prodAssoc A T B).symm := by
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hfp, Matrix.mul_one, Matrix.one_kronecker_one]
  have e2 : (W ⊗ₖ (1 : Matrix T T ℂ)) *
      ((Wᴴ * τᴴ) ⊗ₖ (1 : Matrix T T ℂ)).submatrix id (Equiv.prodAssoc B A T).symm =
      ((W * Wᴴ * τᴴ) ⊗ₖ (1 : Matrix T T ℂ)).submatrix id (Equiv.prodAssoc B A T).symm := by
    have hs : ∀ (Nm : Matrix (L' × T) ((B × A) × T) ℂ), (W ⊗ₖ (1 : Matrix T T ℂ)) *
        Nm.submatrix id (Equiv.prodAssoc B A T).symm =
        ((W ⊗ₖ (1 : Matrix T T ℂ)) * Nm).submatrix id (Equiv.prodAssoc B A T).symm := fun Nm => by
      ext x y; simp [Matrix.mul_apply]
    rw [hs, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc]
  calc _ = ((fpᴴ ⊗ₖ (1 : Matrix B B ℂ)).submatrix id (Equiv.prodAssoc T A B).symm *
        (fp ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc T A B).symm (Equiv.prodAssoc A T B).symm) *
        ((1 : Matrix A A ℂ) ⊗ₖ S).submatrix id (Equiv.prodAssoc A B T) *
        ((W ⊗ₖ (1 : Matrix T T ℂ)) *
          ((Wᴴ * τᴴ) ⊗ₖ (1 : Matrix T T ℂ)).submatrix id (Equiv.prodAssoc B A T).symm) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [e1, e2]
        congr 1
        ext x y
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id]
        rw [Finset.sum_eq_single ((Equiv.prodAssoc A T B).symm.symm x) (fun b _ hb => by
          rw [if_neg]; · simp
          intro h; apply hb; rw [h]; simp) (by simp)]
        simp

end Assembly

section PlaceEq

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
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc) {k : ℕ} (sort : Fin (k + 1 + 2) → Bool) (rest : Fin (k + 1) → Bool)
  {β : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup (CodeFamily.appendSort rest bundleSort)) ℂ}
  (hβ : ListIso β) (hn : ListPassNatural β)
  (hreal : ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)).Realisable
    ((shoreKindCharts M).listChart sort) β)
  (hrealH : ((shoreKindCharts M).listChart sort).Realisable
    ((shoreKindCharts M).listChart (CodeFamily.appendSort rest bundleSort)) βᴴ)
  (hpB : IsPlace M sort (β *ᵥ (shoreFamily M).appendedConst rest bundleSort pc))

/-- **The compressed passage at the place `c`** (Lemma 15.67): `K_c = (1 ⊗ i^*) R^c (i ⊗ 1)` is the
passage of the bundle through `T` after the part `Θ_c = W_c W_c^*` of the passage `τ^*` of the list wire through the
bundle: `K_c = (1_𝒩 ⊗ R̲_{X,T})(Θ_c τ^* ⊗ 1_T)`. -/
theorem placeLiftK_eq (T : List Bool) :
    placeLiftK M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T =
      ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ
          (show Matrix (strType q T × B.L) (B.L × strType q T) ℂ from bundlePass B.base T)).submatrix
          (Equiv.prodAssoc ((shoreFamily M).Tup sort) (strType q T) B.L)
          (Equiv.prodAssoc ((shoreFamily M).Tup sort) B.L (strType q T)) *
        ((placeW M xfer roots conj keep positive d B sort rest (β := β) *
            (placeW M xfer roots conj keep positive d B sort rest (β := β))ᴴ *
            ((shoreFamily M).framePassage (partCarrier M xfer roots conj keep positive d B) sort)ᴴ) ⊗ₖ
          (1 : Matrix (strType q T) (strType q T) ℂ)).submatrix id
          (Equiv.prodAssoc B.L ((shoreFamily M).Tup sort) (strType q T)).symm := by
  obtain ⟨h1, -, h3, h4⟩ := frontPart_bimodule M xfer roots conj keep positive d B rest
  have hWW : (placeW M xfer roots conj keep positive d B sort rest (β := β))ᴴ *
      placeW M xfer roots conj keep positive d B sort rest (β := β) = 1 := renumPart_iso hβ _ h1
  have hWl : ∀ η, placeW M xfer roots conj keep positive d B sort rest (β := β) *
      (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).l η =
      adjLeft (Y := B.L) (shoreFamily M) sort η * placeW M xfer roots conj keep positive d B sort rest (β := β) :=
    fun η => renumPart_left hβ _ _ h3 η
  have hWr : ∀ η, placeW M xfer roots conj keep positive d B sort rest (β := β) *
      (placeBim M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB).r η =
      adjRight (shoreFamily M) sort (partCarrier M xfer roots conj keep positive d B) η *
        placeW M xfer roots conj keep positive d B sort rest (β := β) :=
    fun η => renumPart_right hβ _ _ (renumPasses_of_natural hn _) _ h4 η
  set Y := placeLift M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB
  obtain ⟨hs, ht, -⟩ := Y.isPass T
  have hr := BimoduleWire.isRightActionOf Y.Λ.bim
  have hl' := BimoduleWire.isLeftActionOf Y.Λ.bim
  have hBR : (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort))ᴴ =
      balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) (shoreFamily M) sort) := by
    rw [← hs, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hBL : (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l)ᴴ =
      balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l := by
    rw [← ht, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hRB : Y.R T * ((Y.R T)ᴴ * Y.R T) = Y.R T :=
    mul_source_of_idem _ (by rw [hs]; exact balanceWith_idem hr isLeftActionOf_adjLeft)
  refine placeK_assemble (Y.R T) (freeRA sort (strType q T) Y.Λ.bim.r)
    (freeLA sort (strType q T) ((shoreKindCharts M).strCarrier T) Y.Λ.bim.l)
    (partIns (F := shoreFamily M) sort (placeW M xfer roots conj keep positive d B sort rest (β := β)))
    (placeW M xfer roots conj keep positive d B sort rest (β := β))
    ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) sort) (bundlePass B.base T)
    ((shoreFamily M).framePassage (partCarrier M xfer roots conj keep positive d B) sort) ?_ ?_
    (freeRA_adj_partIns_gen sort _ _ _ hWr hWW hBR) (partIns_adj_freeLA_gen sort _ _ _ hWl)
    (placePart_pass M xfer roots conj keep positive d B sort rest hβ hn hreal hrealH hpB T)
    (framePassage_unitary (shoreFamily M) sort ((shoreKindCharts M).strCarrier T)).2
  · rw [freeRA_range sort (strType q T) hr hBR, ← hs, hRB]
  · rw [freeLA_range sort (strType q T) _ hl' hBL, ← ht, Matrix.mul_assoc, hRB]

end PlaceEq

end SymPlGH.Paper.Section15Steps
