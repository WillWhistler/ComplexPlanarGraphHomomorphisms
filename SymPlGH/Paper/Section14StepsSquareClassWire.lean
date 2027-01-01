module

public import SymPlGH.Paper.Section14StepsSquareClasses
public import SymPlGH.Paper.Section14StepsFiveWireSourceCrossing
public import SymPlGH.Problem.Native.NativeMarkedFourCycle
public import SymPlGH.Problem.Native.NativeSelectedMarkedHost
public import SymPlGH.Problem.Marked.MarkedShoreSwap
public import SymPlGH.Even.Direct.EntranceRechart
public import SymPlGH.Problem.Marked.MarkedChannelObjects
public import SymPlGH.Paper.Section14StepsRealisable

@[expose] public section

attribute [local simp] Function.swap

/-!
# The wire of the square classes is a label wire (Lemma 14.25(i))

At a datum with Hadamard block `C` and square classes `Q` of the right side, the wire `𝔻` of the square classes
is the span of the orthonormal vectors `e_J = t^{-1/2} ∑_{y ∈ J} e_y` on the right colour wire.

* `rightReturnBank`: the matrix of a neutral return of the right side is realisable on the right colour wire.
* `classCycle`, `classCycle_entry`: the four-cycle `x - j - y - j' - x` with the bundles `-2, 2, 2, -2` at the
  right terminals `x, y`; its matrix is `n² [x, y in one square class]`.
* `projD_bank`: the projection `e e^*` onto `𝔻` is realisable (`t` times the entrywise product of the projection
  onto `𝕎` with its conjugate).
* `classWire`: `𝔻` as a framed wire, with the chart `H_R e`.
* `classWire_copy`: the copying tensor `e_J ↦ e_J ⊗ e_J` of `𝔻` is realisable.
* `classWire_unit`: the vector `∑_J e_J` is realisable.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsSquareClassWire

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsSquareRange
  SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "site[" s "]" => (fun _ : Fin 1 => s)
local notation "Hr" => physicalPinChart (singleHostNumbering (rightCarryColour q q))

/-- **Recharting a realisable map** through isometries of the charts. -/
theorem bank_rechart {a b : ℕ} {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    {u : Fin a → Bool} {v : Fin b → Bool} {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ}
    {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ} {T : Matrix J I ℂ} (h : T ∈ D.neutralCodeMapBank u v A B)
    (E : Matrix I I' ℂ) (F : Matrix J J' ℂ) {M : Matrix J' I' ℂ} (eq : F * M * Eᴴ = T) :
    M ∈ D.neutralCodeMapBank u v (A * E) (B * F) := by
  obtain ⟨G, s, hs, tab⟩ := h
  refine ⟨G, s, hs, ?_⟩
  rw [tab, ← eq, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem pins_swap_cases (pins : Fin 1 → Fin q ⊕ Fin q) :
    ∃ s : Fin q ⊕ Fin q, pins = Sum.swap ∘ NativeNeutralReturn.markedReturnShoreOrder (l := q) (r := q) true s := by
  obtain ⟨s, hs⟩ := (NativeNeutralReturn.markedReturnShoreOrder (l := q) (r := q) true).surjective (Sum.swap ∘ pins)
  refine ⟨s, ?_⟩
  rw [hs]
  funext i
  simp

/-- **The matrix of a neutral return of the right side is realisable** on the right colour wire. -/
theorem rightReturnBank (g : NativeNeutralReturn D.presentation.transpose D.residuePalette.transpose true) :
    (Matrix.of fun (y x : Fin q) => emb (g.table x y)) ∈ D.neutralCodeMapBank site[true] site[true] Hr Hr := by
  refine ⟨g.asMarkedReturn.asRectangular.swapShores, 1, one_ne_zero, ?_⟩
  rw [one_smul]
  have blocks := g.asMarkedReturn_blocks
  ext py px
  obtain ⟨sy, rfl⟩ := pins_swap_cases py
  obtain ⟨sx, rfl⟩ := pins_swap_cases px
  rw [Matrix.map_apply]
  erw [table_swapShores]
  have hb := congrFun (congrFun blocks sy) sx
  simp only [Matrix.submatrix_apply, Matrix.map_apply] at hb
  refine hb.trans ?_
  rcases sy with y | y <;> rcases sx with x | x <;>
    simp [Matrix.mul_apply, physicalPinChart, singleHostNumbering, NativeNeutralReturn.markedReturnShoreOrder,
      funext_iff, Equiv.funUnique, rightCarryColour] <;> rfl

section Cycle

variable {period : ℕ} (wide : 2 ≤ period) (leftDivides : D.residuePalette.leftOrder ∣ period)
  (rightDivides : D.residuePalette.rightOrder ∣ period)

/-- **The four-cycle of the square classes**: right terminals `x, y`, inner left vertices `j, j'`, with the bundles
`period - 2` from `x` and `2` from `y` at `j`, and `2` from `x` and `period - 2` from `y` at `j'`. -/
def classCycle : NativeNeutralReturn D.presentation.transpose D.residuePalette.transpose true :=
  nativeMarkedFourCycle D.residuePalette.transpose (period - 2) 2 2 (period - 2) [] []
    (by
      change 0 ≡ period - 2 + 2 [MOD D.residuePalette.leftOrder]
      rw [Nat.sub_add_cancel wide]
      exact (Nat.modEq_zero_iff_dvd.mpr leftDivides).symm)
    (by
      change 0 ≡ 2 + (period - 2) [MOD D.residuePalette.leftOrder]
      rw [Nat.add_sub_cancel' wide]
      exact (Nat.modEq_zero_iff_dvd.mpr leftDivides).symm)
    (by
      change D.residuePalette.rightOrder ∣ period - 2 + 2
      rw [Nat.sub_add_cancel wide]; exact rightDivides)
    (by
      change D.residuePalette.rightOrder ∣ 2 + (period - 2)
      rw [Nat.add_sub_cancel' wide]; exact rightDivides)

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

include wide in
theorem pow_sub_two (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
    (j x : Fin q) : blockMatrix D j x ^ (period - 2) = star (blockMatrix D j x ^ 2) := by
  have unit : star (blockMatrix D j x) * blockMatrix D j x = 1 := unit_entries D had j x
  have hp : blockMatrix D j x ^ period = 1 := by
    simp only [blockMatrix, Matrix.of_apply]; rw [← map_pow, torsion, map_one]
  have e : blockMatrix D j x ^ (period - 2) * blockMatrix D j x ^ 2 = 1 := by
    rw [← pow_add, Nat.sub_add_cancel wide, hp]
  have e2 : star (blockMatrix D j x ^ 2) * blockMatrix D j x ^ 2 = 1 := by
    rw [star_pow, ← mul_pow, unit, one_pow]
  calc blockMatrix D j x ^ (period - 2)
      = blockMatrix D j x ^ (period - 2) * (blockMatrix D j x ^ 2 * star (blockMatrix D j x ^ 2)) := by
        rw [mul_comm (blockMatrix D j x ^ 2), e2, mul_one]
    _ = star (blockMatrix D j x ^ 2) := by rw [← mul_assoc, e, one_mul]

theorem tblock (x j : Fin q) :
    D.presentation.transpose.field.complexEmbedding (D.presentation.transpose.block x j) = blockMatrix D j x := rfl

/-- **The matrix of the four-cycle of the square classes**: `n² [x, y in one square class]`. -/
theorem classCycle_entry (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
    (Q : SquareClasses (blockMatrix D) Cl) (x y : Fin q) :
    emb ((classCycle D wide leftDivides rightDivides).table x y) =
      if Q.clR x = Q.clR y then ((Fintype.card (Fin q) : ℂ)) ^ 2 else 0 := by
  show D.presentation.transpose.field.complexEmbedding ((classCycle D wide leftDivides rightDivides).table x y) = _
  rw [classCycle, nativeMarkedFourCycle_table]
  simp only [gradedProductTable, List.map_nil, List.prod_nil, Pi.one_apply, mul_one, map_mul, map_sum, map_pow,
    tblock, pow_sub_two D wide torsion had]
  have g := congrFun (congrFun Q.gram_right x) y
  simp only [Matrix.mul_apply, conjTranspose_apply, pw_apply, Matrix.smul_apply, smul_eq_mul] at g
  have g' : ∑ j, star (blockMatrix D j x ^ 2) * blockMatrix D j y ^ 2 =
      (Fintype.card (Fin q) * Q.t : ℂ) * ∑ J, Q.eW x J * star (Q.eW y J) := by
    rw [← g]
    exact Finset.sum_congr rfl fun j _ => by rw [zpow_two, sq]; rfl
  have g2 : ∑ j, blockMatrix D j x ^ 2 * star (blockMatrix D j y ^ 2) =
      star ((Fintype.card (Fin q) * Q.t : ℂ) * ∑ J, Q.eW x J * star (Q.eW y J)) := by
    rw [← g', star_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [star_mul', star_star, mul_comm]
  change (∑ j, star (blockMatrix D j x ^ 2) * blockMatrix D j y ^ 2) *
    (∑ j, blockMatrix D j x ^ 2 * star (blockMatrix D j y ^ 2)) = _
  rw [g', g2]
  have hW : ∑ J, Q.eW x J * star (Q.eW y J) =
      if Q.clR x = Q.clR y then Q.st⁻¹ * star (Q.β x) * star (Q.st⁻¹ * star (Q.β y)) else 0 := by
    simp only [SquareClasses.eW, Matrix.of_apply]
    rw [Finset.sum_eq_single (Q.clR x)]
    · by_cases h : Q.clR x = Q.clR y
      · simp [h]
      · simp [h, Ne.symm h]
    · intro J _ hJ; simp [Ne.symm hJ]
    · simp
  rw [hW]
  have st_real : star Q.st = Q.st := by simp [SquareClasses.st, Complex.conj_ofReal]
  have st2 : Q.st * Q.st = Q.t := by rw [← sq, Q.st_sq]
  have tne : (Q.t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Q.t_pos.ne'
  have stne := Q.st_ne_zero
  split_ifs with h
  · have bx := Q.β_unit x
    have by' := Q.β_unit y
    simp only [star_mul', star_inv₀, star_star, st_real, mul_add, star_natCast]
    field_simp
    rw [show Q.st ^ 4 = (Q.st * Q.st) ^ 2 by ring, st2]
    linear_combination (↑(Fintype.card (Fin q)) ^ 2 * Q.t ^ 2 * star (Q.β x) * Q.β x) * by' +
      (↑(Fintype.card (Fin q)) ^ 2 * Q.t ^ 2) * bx
  · simp

include wide leftDivides rightDivides in
/-- **The projection onto the wire of the square classes is realisable** on the right colour wire. -/
theorem projD_bank (positive : 0 < q) (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
    (Q : SquareClasses (blockMatrix D) Cl) :
    Q.eD * Q.eDᴴ ∈ D.neutralCodeMapBank site[true] site[true] Hr Hr := by
  have h := rightReturnBank D (classCycle D wide leftDivides rightDivides)
  have nq : (Fintype.card (Fin q) : ℂ) ≠ 0 := by
    rw [Fintype.card_fin]; exact Nat.cast_ne_zero.mpr positive.ne'
  have e : (Matrix.of fun (y x : Fin q) => emb ((classCycle D wide leftDivides rightDivides).table x y)) =
      ((Fintype.card (Fin q) : ℂ) ^ 2 * Q.t) • (Q.eD * Q.eDᴴ) := by
    ext y x
    rw [Matrix.of_apply, classCycle_entry D wide leftDivides rightDivides torsion had Q x y]
    simp only [Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply, SquareClasses.eD, Matrix.of_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single (Q.clR y)]
    · have st_real : star Q.st = Q.st := by simp [SquareClasses.st, Complex.conj_ofReal]
      have st2 : Q.st * Q.st = Q.t := by rw [← sq, Q.st_sq]
      by_cases h : Q.clR x = Q.clR y
      · simp only [h, if_true, star_inv₀, st_real]
        field_simp
        simp [Q.st_sq, Q.t_pos.ne']
      · simp [h, Ne.symm h]
    · intro J _ hJ; simp [Ne.symm hJ]
    · simp
  rw [e] at h
  have k := D.neutralCodeMapBank_smul h (((Fintype.card (Fin q) : ℂ) ^ 2 * Q.t)⁻¹)
    (inv_ne_zero (mul_ne_zero (pow_ne_zero _ nq) (Nat.cast_ne_zero.mpr Q.t_pos.ne')))
  rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ nq) (Nat.cast_ne_zero.mpr Q.t_pos.ne')),
    one_smul] at k

end Cycle


section Wire

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl] {period : ℕ}

/-- **The wire of the square classes** (Lemma 14.25(i)): the range of the realisable projection onto `𝔻` on the
right colour wire, in the basis `e_J`. -/
def classWire (wide : 2 ≤ period) (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period) (positive : 0 < q)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
    (Q : SquareClasses (blockMatrix D) Cl) : FramedWire D Cl where
  len := 1
  word := site[true]
  chart := Hr * Q.eD
  iso := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hrᴴ, physicalPinChart_isometry, Matrix.one_mul,
      Q.eD_iso]
  unit := bank_rechart D (projD_bank D wide leftDivides rightDivides positive torsion had Q) Q.eD Q.eD
    (by rw [Matrix.mul_one])

variable (wide : 2 ≤ period) (leftDivides : D.residuePalette.leftOrder ∣ period)
  (rightDivides : D.residuePalette.rightOrder ∣ period) (positive : 0 < q)
  (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (had : (blockMatrix D).IsHadamard)
  (Q : SquareClasses (blockMatrix D) Cl)

@[simp] theorem classWire_chart :
    (classWire D wide leftDivides rightDivides positive torsion had Q).chart = Hr * Q.eD := rfl
@[simp] theorem classWire_word :
    (classWire D wide leftDivides rightDivides positive torsion had Q).word = site[true] := rfl

theorem st_real (Q : SquareClasses (blockMatrix D) Cl) : star Q.st = Q.st := by
  simp [SquareClasses.st, Complex.conj_ofReal]

theorem cIso {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {H : Matrix (Fin n → Fin q ⊕ Fin q) X ℂ}
    (h : Hᴴ * H = 1) (inst : DecidableEq X) :
    Hᴴ * H = @OfNat.ofNat (Matrix X X ℂ) 1 (@One.toOfNat1 _ (@Matrix.one X ℂ inst _ _)) := by
  rw [h]; congr; exact Subsingleton.elim _ _

/-- The copy of the right colours compressed to `𝔻` is `t^{-1/2}` times the copy of the square classes. -/
theorem compress_copy : (Q.eDᴴ ⊗ₖ Q.eDᴴ) * coordinateCopy (C := Fin q) * Q.eD =
    Q.st⁻¹ • coordinateCopy (C := Cl) := by
  ext ⟨J₁, J₂⟩ J
  have h1 : ∀ y, ((Q.eDᴴ ⊗ₖ Q.eDᴴ) * coordinateCopy (C := Fin q)) (J₁, J₂) y =
      star (Q.eD y J₁) * star (Q.eD y J₂) := by
    intro y
    simp only [Matrix.mul_apply, Matrix.kronecker_apply, conjTranspose_apply, coordinateCopy, Fintype.sum_prod_type,
      Prod.mk.injEq, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [Matrix.mul_apply]
  simp only [h1]
  have key : ∀ y, star (Q.eD y J₁) * star (Q.eD y J₂) * Q.eD y J =
      (if Q.clR y = J₁ then (1 : ℂ) else 0) * (if Q.clR y = J₂ then (1 : ℂ) else 0) *
        (if Q.clR y = J then (1 : ℂ) else 0) * Q.st⁻¹ ^ 3 := by
    intro y
    simp only [SquareClasses.eD, Matrix.of_apply]
    split_ifs <;> simp [st_real D Q] <;> ring
  simp only [key, Matrix.smul_apply, smul_eq_mul, coordinateCopy, Prod.mk.injEq]
  have st3 : Q.st⁻¹ ^ 3 * Q.t = Q.st⁻¹ := by
    rw [← Q.st_sq]; field_simp [Q.st_ne_zero]
  by_cases h1 : J₁ = J <;> by_cases h2 : J₂ = J
  · subst h1; subst h2
    simp only [and_self, if_true, mul_one]
    have : ∀ y : Fin q, (if Q.clR y = J₂ then (1 : ℂ) else 0) * (if Q.clR y = J₂ then (1 : ℂ) else 0) *
        (if Q.clR y = J₂ then (1 : ℂ) else 0) * Q.st⁻¹ ^ 3 = Q.st⁻¹ ^ 3 * (if Q.clR y = J₂ then (1 : ℂ) else 0) :=
      fun y => by split_ifs <;> ring
    simp only [this, ← Finset.mul_sum, Finset.sum_boole]
    rw [show ((Finset.univ.filter fun y => Q.clR y = J₂).card : ℂ) = Q.t by rw [Q.fibR]]
    exact st3
  all_goals
    rw [if_neg (by tauto), mul_zero]
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs <;> simp_all


include wide leftDivides rightDivides in
/-- **The copying tensor `e_J ↦ e_J ⊗ e_J` of the wire of the square classes is realisable** (Lemma 14.25(i)). -/
theorem classWire_copy (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb) :
    Realisable (classWire D wide leftDivides rightDivides positive torsion had Q)
      ((classWire D wide leftDivides rightDivides positive torsion had Q).prodWire
        (classWire D wide leftDivides rightDivides positive torsion had Q)) (coordinateCopy (C := Cl)) := by
  have hP := projD_bank D wide leftDivides rightDivides positive torsion had Q
  have hc := controlWire_copy D rc
  have s1 := D.neutralCodeMapBank_series (cIso (physicalPinChart_isometry _) _) hP hc
  have pp := D.neutralCodeMapBank_parallel hP hP
  have s2 := D.neutralCodeMapBank_series
    (cIso (orderedProductChart_isometry _ _ (physicalPinChart_isometry _) (physicalPinChart_isometry _)) _) s1 pp
  have s3 := D.neutralCodeMapBank_smul s2 Q.st Q.st_ne_zero
  have r := bank_rechart D s3 Q.eD (Q.eD ⊗ₖ Q.eD) (M := coordinateCopy (C := Cl)) (by
    have e := compress_copy D Q
    have e' : coordinateCopy (C := Cl) = Q.st • ((Q.eDᴴ ⊗ₖ Q.eDᴴ) * coordinateCopy (C := Fin q) * Q.eD) := by
      rw [e, smul_smul, mul_inv_cancel₀ Q.st_ne_zero, one_smul]
    rw [e', Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul])
  rw [orderedProductChart_mul_kronecker] at r
  exact r

include wide leftDivides rightDivides in
/-- **The vector `∑_J e_J` is realisable** on the wire of the square classes (Lemma 14.25(i)). -/
theorem classWire_unit (rc : CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q) emb) :
    (Matrix.of fun (_ : Cl) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) site[true]
      emptyPacketChart (classWire D wide leftDivides rightDivides positive torsion had Q).chart := by
  have hP := projD_bank D wide leftDivides rightDivides positive torsion had Q
  have cup := (controlWire D rc).cupS_holds
  unfold FramedWire.cupS at cup
  rw [controlWire_dualWord, controlWire_dualChart] at cup
  have ca := controlWire_copyAdj D rc
  have s1 := D.neutralCodeMapBank_series
    (cIso (orderedProductChart_isometry _ _ (controlWire D rc).iso (controlWire D rc).iso) _) cup ca
  have ones : (coordinateCopy (C := Fin q))ᴴ * (coordCup : Matrix (Fin q × Fin q) Unit ℂ) =
      Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ) := by
    ext y u
    simp [Matrix.mul_apply, coordinateCopy, coordCup, Fintype.sum_prod_type, Prod.ext_iff, ite_and]
  rw [ones] at s1
  have s2 := D.neutralCodeMapBank_series (cIso (physicalPinChart_isometry _) _) s1 hP
  have s3 := D.neutralCodeMapBank_smul s2 Q.st⁻¹ (inv_ne_zero Q.st_ne_zero)
  have eDones : Q.eD * (Matrix.of fun (_ : Cl) (_ : Unit) => (1 : ℂ)) =
      Q.st⁻¹ • Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ) := by
    ext y u
    simp only [Matrix.mul_apply, SquareClasses.eD, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_ite_eq]; simp
  have eDadj : Q.eDᴴ * (Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ)) =
      Q.st • Matrix.of fun (_ : Cl) (_ : Unit) => (1 : ℂ) := by
    ext J u
    simp only [Matrix.mul_apply, conjTranspose_apply, SquareClasses.eD, Matrix.of_apply, mul_one, Matrix.smul_apply,
      smul_eq_mul, apply_ite star, star_zero, star_inv₀, st_real D Q]
    rw [← Finset.sum_filter, Finset.sum_const, Q.fibR, nsmul_eq_mul]
    rw [← Q.st_sq]; field_simp [Q.st_ne_zero]
  have Pones : (Q.eD * Q.eDᴴ) * (Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ)) =
      Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ) := by
    rw [Matrix.mul_assoc, eDadj, Matrix.mul_smul, eDones, smul_smul, mul_inv_cancel₀ Q.st_ne_zero, one_smul]
  have r := bank_rechart D s3 (1 : Matrix Unit Unit ℂ) Q.eD (M := Matrix.of fun (_ : Cl) (_ : Unit) => (1 : ℂ)) (by
    rw [conjTranspose_one, Matrix.mul_one, eDones, Pones])
  rw [Matrix.mul_one] at r
  exact r

end Wire

end SymPlGH.Paper.StepsSquareClassWire
