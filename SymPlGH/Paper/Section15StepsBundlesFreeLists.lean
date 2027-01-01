module

public import SymPlGH.Paper.Section15StepsLiftsBalance
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedMergeNatural

/-!
# Section 15.11, group D10: a module over a list algebra times the free module `𝒩 ⊗ T` (proof of Lemma 15.57)

For a right module `X` of a list algebra `𝒩` and the free left module `𝒩 ⊗ T`, the product `X ⊗_𝒩 (𝒩 ⊗ T)` is `X ⊗ T`:
the map `x ⊗ t ↦ B (x ⊗ 𝟙 ⊗ t)`, `B` the balancing projection and `𝟙` the unit of `𝒩`, is an isometry onto the range of
`B` (when `B` is self-adjoint).

* `unitIns`: `t ↦ 𝟙 ⊗ t`;
* `freeRA`: `x ⊗ t ↦ B (x ⊗ 𝟙 ⊗ t)`;
* `adjLeft_single_unitIns`: `l(e_a)(𝟙 ⊗ t) = e_a ⊗ t`;
* `freeRA_iso`, `freeRA_range`: `freeRA^* freeRA = 1`, `freeRA freeRA^* = B`;
* `mul_freeRA_of_balance`, `freeLA_adj_mul_of_balance`: through the free identifications, a map supported on the
  balanced products reads the insertion of the unit;
* `freeLA`, `freeLA_iso`, `freeLA_range`: the same for `(𝒩 ⊗ T) ⊗_𝒩 X = T ⊗ X`, `t ⊗ x ↦ B (𝟙 ⊗ t ⊗ x)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) (Y : Type) [Fintype Y] [DecidableEq Y]
  {L : Type} [Fintype L] [DecidableEq L]

/-- **`t ↦ 𝟙 ⊗ t`**, the unit of the list algebra beside a wire. -/
def unitIns : Matrix (F.Tup sort × Y) Y ℂ := Matrix.of fun p y => if p.2 = y then 1 else 0

/-- **`t ↦ e_a ⊗ t`.** -/
def pointIns (a : F.Tup sort) : Matrix (F.Tup sort × Y) Y ℂ := Matrix.of fun p y => if p.1 = a ∧ p.2 = y then 1 else 0

theorem adjLeft_single_unitIns (a : F.Tup sort) :
    adjLeft (Y := Y) F sort (Pi.single a 1) * unitIns (F := F) sort Y = pointIns (F := F) sort Y a := by
  have hL : ∀ z z', listLeft F sort (Pi.single a 1) z z' = F.frameMul sort z (a, z') := by
    intro z z'; simp [listLeft, leftMulM, Pi.single_apply]
  ext ⟨z, y⟩ y'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [adjLeft, kroneckerMap_apply, unitIns, pointIns, Matrix.of_apply, Matrix.one_apply, hL, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hy : y = y'
  · subst hy
    simp only [if_true, and_true]
    exact F.frame_mul_unit sort z a
  · simp [hy]

theorem pointIns_gram (a : F.Tup sort) :
    (unitIns (F := F) sort Y)ᴴ * pointIns (F := F) sort Y a = (1 : Matrix Y Y ℂ) := by
  ext y y'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, unitIns, pointIns, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = y'
  · subst h; simp [ite_and]
  · simp only [ite_and]
    simp [h, Ne.symm h]

theorem sum_pointIns_mul_adj : ∑ a, pointIns (F := F) sort Y a * (pointIns (F := F) sort Y a)ᴴ = (1 : Matrix (F.Tup sort × Y) _ ℂ) := by
  ext ⟨z, y⟩ ⟨z', y'⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, pointIns, Matrix.of_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hz : z = z' <;> by_cases hy : y = y' <;> simp [hz, hy, eq_comm, ite_and]

/-- **`X ⊗ T → X ⊗_𝒩 (𝒩 ⊗ T)`**, `x ⊗ t ↦ B (x ⊗ 𝟙 ⊗ t)`. -/
def freeRA (r : (F.Tup sort → ℂ) → Matrix L L ℂ) : Matrix (L × (F.Tup sort × Y)) (L × Y) ℂ :=
  balanceWith sort r (adjLeft (Y := Y) F sort) * ((1 : Matrix L L ℂ) ⊗ₖ unitIns (F := F) sort Y)

theorem freeRA_iso {r : (F.Tup sort → ℂ) → Matrix L L ℂ} (hr : IsRightActionOf sort r)
    (hBh : (balanceWith sort r (adjLeft (Y := Y) F sort))ᴴ = balanceWith sort r (adjLeft (Y := Y) F sort)) :
    (freeRA sort Y r)ᴴ * freeRA sort Y r = 1 := by
  have hl : IsLeftActionOf sort (adjLeft (Y := Y) F sort) := isLeftActionOf_adjLeft
  unfold freeRA
  simp only [conjTranspose_mul]
  rw [hBh, Matrix.mul_assoc, ← Matrix.mul_assoc (balanceWith _ _ _), balanceWith_idem hr hl]
  simp only [balanceWith, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, adjLeft_single_unitIns,
    pointIns_gram]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.sum_smul, coUnit_sum_snd, one_smul]
  have hs : ∑ a, r (Pi.single a 1) = 1 := by
    rw [← hr.unit, hr.expand (F.frameUnit sort)]; simp [CodeFamily.frameUnit]
  rw [show ∑ a, r (Pi.single a 1) ⊗ₖ (1 : Matrix Y Y ℂ) = (∑ a, r (Pi.single a 1)) ⊗ₖ (1 : Matrix Y Y ℂ) by
    ext p q; simp [Matrix.sum_apply, Finset.sum_mul], hs, one_kronecker_one]

theorem freeRA_range {r : (F.Tup sort → ℂ) → Matrix L L ℂ} (hr : IsRightActionOf sort r)
    (hBh : (balanceWith sort r (adjLeft (Y := Y) F sort))ᴴ = balanceWith sort r (adjLeft (Y := Y) F sort)) :
    freeRA sort Y r * (freeRA sort Y r)ᴴ = balanceWith sort r (adjLeft (Y := Y) F sort) := by
  have hl : IsLeftActionOf sort (adjLeft (Y := Y) F sort) := isLeftActionOf_adjLeft
  set B := balanceWith sort r (adjLeft (Y := Y) F sort) with hBdef
  have hi := freeRA_iso sort Y hr hBh
  have h1 : ∀ a, B * ((1 : Matrix L L ℂ) ⊗ₖ pointIns (F := F) sort Y a) =
      freeRA sort Y r * (r (Pi.single a 1) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    intro a
    rw [← adjLeft_single_unitIns, show ((1 : Matrix L L ℂ) ⊗ₖ (adjLeft (Y := Y) F sort (Pi.single a 1) *
        unitIns (F := F) sort Y)) = ((1 : Matrix L L ℂ) ⊗ₖ adjLeft (Y := Y) F sort (Pi.single a 1)) *
        ((1 : Matrix L L ℂ) ⊗ₖ unitIns (F := F) sort Y) by rw [← mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, hBdef, ← balanceWith_balance hr hl, freeRA, Matrix.mul_assoc, Matrix.mul_assoc,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have h2 : B = freeRA sort Y r * ∑ a, (r (Pi.single a 1) ⊗ₖ (pointIns (F := F) sort Y a)ᴴ) := by
    have e : B = ∑ a, B * ((1 : Matrix L L ℂ) ⊗ₖ pointIns (F := F) sort Y a) *
        ((1 : Matrix L L ℂ) ⊗ₖ (pointIns (F := F) sort Y a)ᴴ) := by
      simp only [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_sum]
      rw [show ∑ a, (1 : Matrix L L ℂ) ⊗ₖ (pointIns (F := F) sort Y a * (pointIns (F := F) sort Y a)ᴴ) =
          (1 : Matrix L L ℂ) ⊗ₖ ∑ a, pointIns (F := F) sort Y a * (pointIns (F := F) sort Y a)ᴴ by
        ext p q; simp [Matrix.sum_apply, Finset.mul_sum], sum_pointIns_mul_adj, one_kronecker_one, Matrix.mul_one]
    conv_lhs => rw [e]
    simp only [h1, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_sum]
  have hPB : freeRA sort Y r * (freeRA sort Y r)ᴴ * B = B := by
    conv_lhs => rw [h2]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (freeRA sort Y r), hi, Matrix.one_mul, ← h2]
  have hBP : B * (freeRA sort Y r * (freeRA sort Y r)ᴴ) = freeRA sort Y r * (freeRA sort Y r)ᴴ := by
    rw [freeRA, ← hBdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, balanceWith_idem hr hl]
  have hBP' : B * (freeRA sort Y r * (freeRA sort Y r)ᴴ) = B := by
    have := congrArg conjTranspose hPB
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hBh, Matrix.mul_assoc] using this
  rw [← hBP, hBP']

/-! ### The free right module `𝒩 ⊗ T` times a left module -/

/-- **`t ↦ t ⊗ 𝟙`.** -/
def unitInsR : Matrix (Y × F.Tup sort) Y ℂ := Matrix.of fun p y => if p.1 = y then 1 else 0

/-- **`t ↦ t ⊗ e_a`.** -/
def pointInsR (a : F.Tup sort) : Matrix (Y × F.Tup sort) Y ℂ :=
  Matrix.of fun p y => if p.1 = y ∧ p.2 = a then 1 else 0

/-- **The unit of the list algebra passes every carrier literally**: `P (𝟙 ⊗ t) = t ⊗ 𝟙`. -/
theorem framePassage_unitIns (P : F.Carrier Y) :
    F.framePassage P sort * unitIns (F := F) sort Y = unitInsR (F := F) sort Y := by
  ext ⟨y, u⟩ y'
  have e := congrFun (SymPlGH.Evaluation.Odd.Codes.FrameChain.framePassage_elem_unit F P sort y y') u
  simp only [Matrix.mulVec, dotProduct, SymPlGH.Evaluation.Odd.Codes.strandBlock, CodeFamily.frameUnit,
    mul_one] at e
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, unitIns, unitInsR, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [e]
  split_ifs <;> simp [CodeFamily.frameUnit]

theorem listRight_single_unitInsR (a : F.Tup sort) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sort (Pi.single a 1)) * unitInsR (F := F) sort Y = pointInsR (F := F) sort Y a := by
  have hR : ∀ z z', listRight F sort (Pi.single a 1) z z' = F.frameMul sort z (z', a) := by
    intro z z'; simp [listRight, rightMulM, Pi.single_apply]
  ext ⟨y, z⟩ y'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, unitInsR, pointInsR, Matrix.of_apply,
    Matrix.one_apply, hR, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  by_cases hy : y = y'
  · subst hy
    simpa using F.frame_unit_mul sort z a
  · simp [hy]

theorem adjRight_single_unitIns (P : F.Carrier Y) (a : F.Tup sort) :
    adjRight F sort P (Pi.single a 1) * unitIns (F := F) sort Y =
      (F.framePassage P sort)ᴴ * pointInsR (F := F) sort Y a := by
  rw [adjRight_eq_conj, Matrix.mul_assoc, framePassage_unitIns, Matrix.mul_assoc, listRight_single_unitInsR]

theorem unitInsR_gram (a : F.Tup sort) :
    (unitInsR (F := F) sort Y)ᴴ * pointInsR (F := F) sort Y a = (1 : Matrix Y Y ℂ) := by
  ext y y'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, unitInsR, pointInsR, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = y'
  · subst h; simp [ite_and]
  · simp only [ite_and]
    simp [h, Ne.symm h]

theorem sum_pointInsR_mul_adj :
    ∑ a, pointInsR (F := F) sort Y a * (pointInsR (F := F) sort Y a)ᴴ = (1 : Matrix (Y × F.Tup sort) _ ℂ) := by
  ext ⟨y, z⟩ ⟨y', z'⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, pointInsR, Matrix.of_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hz : z = z' <;> by_cases hy : y = y' <;> simp [hz, hy, eq_comm, ite_and]

/-- **`T ⊗ X → (𝒩 ⊗ T) ⊗_𝒩 X`**, `t ⊗ x ↦ B (𝟙 ⊗ t ⊗ x)`, `𝒩` acting on `𝒩 ⊗ T` from the right through the passage
of the list wire through `T`. -/
def freeLA (P : F.Carrier Y) (l : (F.Tup sort → ℂ) → Matrix L L ℂ) : Matrix ((F.Tup sort × Y) × L) (Y × L) ℂ :=
  balanceWith sort (adjRight F sort P) l * (unitIns (F := F) sort Y ⊗ₖ (1 : Matrix L L ℂ))

theorem freeLA_iso (P : F.Carrier Y) {l : (F.Tup sort → ℂ) → Matrix L L ℂ} (hl : IsLeftActionOf sort l)
    (hBh : (balanceWith sort (adjRight F sort P) l)ᴴ = balanceWith sort (adjRight F sort P) l) :
    (freeLA sort Y P l)ᴴ * freeLA sort Y P l = 1 := by
  have hr : IsRightActionOf sort (adjRight F sort P) := isRightActionOf_adjRight (sort := sort) P
  have hu := CodeFamily.cablePass_unitary (fun i => P.pass (sort i)) (fun i => P.magic (sort i))
  have hg : ∀ a, (unitIns (F := F) sort Y)ᴴ * (adjRight F sort P (Pi.single a 1) * unitIns (F := F) sort Y) = 1 := by
    intro a
    rw [adjRight_single_unitIns, ← Matrix.mul_assoc, ← conjTranspose_mul, framePassage_unitIns, unitInsR_gram]
  unfold freeLA
  simp only [conjTranspose_mul]
  rw [hBh, Matrix.mul_assoc, ← Matrix.mul_assoc (balanceWith _ _ _), balanceWith_idem hr hl]
  simp only [balanceWith, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hg]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.sum_smul, coUnit_sum_fst, one_smul]
  have hs : ∑ a, l (Pi.single a 1) = 1 := by
    rw [← hl.unit, hl.expand (F.frameUnit sort)]; simp [CodeFamily.frameUnit]
  rw [show ∑ a, (1 : Matrix Y Y ℂ) ⊗ₖ l (Pi.single a 1) = (1 : Matrix Y Y ℂ) ⊗ₖ ∑ a, l (Pi.single a 1) by
    ext p q; simp [Matrix.sum_apply, Finset.mul_sum], hs, one_kronecker_one]

theorem freeLA_range (P : F.Carrier Y) {l : (F.Tup sort → ℂ) → Matrix L L ℂ} (hl : IsLeftActionOf sort l)
    (hBh : (balanceWith sort (adjRight F sort P) l)ᴴ = balanceWith sort (adjRight F sort P) l) :
    freeLA sort Y P l * (freeLA sort Y P l)ᴴ = balanceWith sort (adjRight F sort P) l := by
  have hr : IsRightActionOf sort (adjRight F sort P) := isRightActionOf_adjRight (sort := sort) P
  have hu := CodeFamily.cablePass_unitary (fun i => P.pass (sort i)) (fun i => P.magic (sort i))
  set B := balanceWith sort (adjRight F sort P) l with hBdef
  have hi := freeLA_iso sort Y P hl hBh
  have h1 : ∀ a, B * (((F.framePassage P sort)ᴴ * pointInsR (F := F) sort Y a) ⊗ₖ (1 : Matrix L L ℂ)) =
      freeLA sort Y P l * ((1 : Matrix Y Y ℂ) ⊗ₖ l (Pi.single a 1)) := by
    intro a
    rw [← adjRight_single_unitIns, show ((adjRight F sort P (Pi.single a 1) * unitIns (F := F) sort Y) ⊗ₖ
        (1 : Matrix L L ℂ)) = (adjRight F sort P (Pi.single a 1) ⊗ₖ (1 : Matrix L L ℂ)) *
        (unitIns (F := F) sort Y ⊗ₖ (1 : Matrix L L ℂ)) by rw [← mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, hBdef, balanceWith_balance hr hl, freeLA, Matrix.mul_assoc, Matrix.mul_assoc,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have hsum : ∑ a, ((F.framePassage P sort)ᴴ * pointInsR (F := F) sort Y a) *
      ((F.framePassage P sort)ᴴ * pointInsR (F := F) sort Y a)ᴴ = 1 := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (pointInsR (F := F) sort Y _)]
    rw [← Matrix.mul_sum, ← Matrix.sum_mul, sum_pointInsR_mul_adj, Matrix.one_mul, hu.2]
  have h2 : B = freeLA sort Y P l * ∑ a, (((F.framePassage P sort)ᴴ * pointInsR (F := F) sort Y a)ᴴ ⊗ₖ
      l (Pi.single a 1)) := by
    have e : B = ∑ a, B * (((F.framePassage P sort)ᴴ * pointInsR (F := F) sort Y a) ⊗ₖ (1 : Matrix L L ℂ)) *
        ((((F.framePassage P sort)ᴴ * pointInsR (F := F) sort Y a)ᴴ) ⊗ₖ (1 : Matrix L L ℂ)) := by
      simp only [Matrix.mul_assoc B, ← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_sum]
      rw [show ∑ a, (((F.framePassage P sort)ᴴ * pointInsR (F := F) sort Y a) *
          ((F.framePassage P sort)ᴴ * pointInsR (F := F) sort Y a)ᴴ) ⊗ₖ (1 : Matrix L L ℂ) =
          (∑ a, ((F.framePassage P sort)ᴴ * pointInsR (F := F) sort Y a) *
          ((F.framePassage P sort)ᴴ * pointInsR (F := F) sort Y a)ᴴ) ⊗ₖ (1 : Matrix L L ℂ) by
        ext p q; simp [Matrix.sum_apply, Finset.sum_mul], hsum, one_kronecker_one, Matrix.mul_one]
    conv_lhs => rw [e]
    simp only [h1, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_sum]
  have hPB : freeLA sort Y P l * (freeLA sort Y P l)ᴴ * B = B := by
    conv_lhs => rw [h2]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (freeLA sort Y P l), hi, Matrix.one_mul, ← h2]
  have hBP : B * (freeLA sort Y P l * (freeLA sort Y P l)ᴴ) = freeLA sort Y P l * (freeLA sort Y P l)ᴴ := by
    rw [freeLA, ← hBdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, balanceWith_idem hr hl]
  have hBP' : B * (freeLA sort Y P l * (freeLA sort Y P l)ᴴ) = B := by
    have := congrArg conjTranspose hPB
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hBh, Matrix.mul_assoc] using this
  rw [← hBP, hBP']

/-! ### Passages read through the free identifications -/

/-- **A map supported on `X ⊗_𝒩 (𝒩 ⊗ T)` reads `freeRA` as the insertion of the unit.** -/
theorem mul_freeRA_of_balance {Z : Type} {r : (F.Tup sort → ℂ) → Matrix L L ℂ}
    (Rm : Matrix Z (L × (F.Tup sort × Y)) ℂ)
    (hR : Rm * balanceWith sort r (adjLeft (Y := Y) F sort) = Rm) :
    Rm * freeRA sort Y r = Rm * ((1 : Matrix L L ℂ) ⊗ₖ unitIns (F := F) sort Y) := by
  rw [freeRA, ← Matrix.mul_assoc, hR]

/-- **A map into `(𝒩 ⊗ T) ⊗_𝒩 X` reads `freeLA^*` as the projection onto the unit.** -/
theorem freeLA_adj_mul_of_balance {Z : Type} (P : F.Carrier Y) {l : (F.Tup sort → ℂ) → Matrix L L ℂ}
    (hBh : (balanceWith sort (adjRight F sort P) l)ᴴ = balanceWith sort (adjRight F sort P) l)
    (Rm : Matrix ((F.Tup sort × Y) × L) Z ℂ) (hR : balanceWith sort (adjRight F sort P) l * Rm = Rm) :
    (freeLA sort Y P l)ᴴ * Rm = (unitIns (F := F) sort Y ⊗ₖ (1 : Matrix L L ℂ))ᴴ * Rm := by
  rw [freeLA, conjTranspose_mul, hBh, Matrix.mul_assoc, hR]

end SymPlGH.Paper.Section15Steps
