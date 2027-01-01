module

public import SymPlGH.Even.Direct.RowStrings
public import SymPlGH.Problem.NativeRight.NativeRightCarryReadingSlide
public import SymPlGH.Core.RightRatioReadingMerge
public import SymPlGH.Even.Direct.FieldDecoderColumn

/-!
# The reading of the letters `W` of power one at a colour of `A_L`

Lemmas 14.13 and 14.21. A letter `W` of power one
is read at the colour `x` of `A_L` by the row `x` of `Λ := H^(∘2) J` (the square comparison `B` of Lemma 14.13 up to
scale). The row is the matched row of the left read of the letter (its own square for `A_L`), and it slides through the
passage of `A_R` along the mirror rectangle of the path of the letter (Lemma 14.13). Product readings multiply both.

* `productReading_mul_orderedProductChart`, `productReading_own`: product readings against ordered product charts and
  their own squares.
* `rowCarryChart`, `rowReading`, `rowLetter_own`, `rowLetter_slide`: the reading of a letter and its two squares.
* `EvenTableLetters.rowLetterPlaced`, `rowLetterPlaced_read`: the placed reading of a letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Envelope MarkedRectangularOperator
open scoped BigOperators Matrix Kronecker

section Generic

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [Fintype I] [DecidableEq I] [DecidableEq X] [DecidableEq Y] in
/-- A product reading against an ordered product chart is the product of the two readings on the two pieces of the
physical colouring. -/
theorem productReading_mul_orderedProductChart {n m l r : ℕ} (Λ : Matrix I X ℂ) (M : Matrix I Y ℂ)
    (A : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ) (B : Matrix (Fin m → Fin l ⊕ Fin r) Y ℂ) (x : I)
    (y : Fin (n + m) → Fin l ⊕ Fin r) :
    (productReading Λ M * (orderedProductChart A B)ᴴ) x y =
      (Λ * Aᴴ) x (fun i => y (Fin.castAdd m i)) * (M * Bᴴ) x (fun i => y (Fin.natAdd n i)) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hc : orderedProductChart A B y (a, b) =
      A (fun i => y (Fin.castAdd m i)) a * B (fun i => y (Fin.natAdd n i)) b := rfl
  simp only [Matrix.conjTranspose_apply, productReading, Matrix.of_apply, hc, star_mul']
  ring

omit [DecidableEq X] [DecidableEq Y] in
/-- **The own squares multiply**: if both readings have the own square of their passages, so has the product reading
for the successive passage. -/
theorem productReading_own (Λ : Matrix I X ℂ) (M : Matrix I Y ℂ)
    (P : Matrix (X × I) (I × X) ℂ) (Q : Matrix (Y × I) (I × Y) ℂ)
    (pOwn : ∀ j i, Λ j ᵥ* passageBlock P j i = if i = j then Λ i else 0)
    (qOwn : ∀ j i, M j ᵥ* passageBlock Q j i = if i = j then M i else 0) (j i : I) :
    productReading Λ M j ᵥ* passageBlock (successiveCarrierPassage P Q) j i =
      if i = j then productReading Λ M i else 0 := by
  have key (a : X) (b : Y) : (productReading Λ M j ᵥ* passageBlock (successiveCarrierPassage P Q) j i) (a, b) =
      ∑ k, (Λ j ᵥ* passageBlock P k i) a * (M j ᵥ* passageBlock Q j k) b := by
    rw [passageBlock_successiveCarrierPassage]
    simp only [Matrix.vecMul, dotProduct, Matrix.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fintype.sum_prod_type, Matrix.kronecker_apply, productReading, Matrix.of_apply, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    ring
  have hq (a : X) (b : Y) (k : I) : (Λ j ᵥ* passageBlock P k i) a * (M j ᵥ* passageBlock Q j k) b =
      if k = j then (Λ j ᵥ* passageBlock P j i) a * M j b else 0 := by
    rw [qOwn]
    by_cases h : k = j
    · subst k
      simp
    · simp [h]
  funext ⟨a, b⟩
  rw [key]
  simp only [hq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hp : (Λ j ᵥ* passageBlock P j i) a = if i = j then Λ i a else 0 := by
    rw [pOwn]
    by_cases h : i = j
    · simp [h]
    · simp [h]
  rw [hp]
  by_cases same : i = j
  · subst i
    simp [productReading]
  · simp [same]

end Generic

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "embed" => D.presentation.field.complexEmbedding
local notation "conj" => DR.control.conjugate
local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)

variable (C) in
/-- The carry chart of the letters `W` of power one. -/
abbrev rowCarryChart : Matrix (Fin q) Fine ℂ :=
  (D.rightCarryChartForControl (half := 1 % period) DR.control C.positive C.hadamard C.fine
    (C.coarse ⟨1 % period, Nat.mod_lt 1 (Nat.zero_lt_of_lt C.large)⟩)).carryChart

variable (C) in
/-- **The reading of a letter `W` at a colour of `A_L`** (Lemma 14.13): `Λ = H^(∘2) J`. -/
abbrev rowReading : Matrix (Fin q) Fine ℂ :=
  leftPowerSourceMatrix embed (2 * (1 % period)) * rowCarryChart C

omit [Nonempty (Fin q)] in
/-- A power of an entry at a unit modulus: `H^a conj(H^b) = H^2` when `a ≡ 2 + b`. -/
theorem power_mul_star_power (x : D.presentation.field.K) (unit : star (embed x) * embed x = 1)
    (torsion : x ^ period = 1) (a b : ℕ) (path : a ≡ 2 + b [MOD period]) :
    embed (x ^ a) * star (embed (x ^ b)) = embed (x ^ 2) := by
  have reduce : x ^ a = x ^ (2 + b) := by
    rw [pow_eq_pow_mod a torsion, pow_eq_pow_mod (2 + b) torsion, path]
  rw [reduce, pow_add, map_mul, map_pow, map_pow, star_pow, mul_assoc, ← mul_pow,
    mul_comm (embed x) (star (embed x)), unit, one_pow, mul_one]

omit [Nonempty (Fin q)] in
variable (C) in
include C in
/-- The entrywise powers of the block at a unit are Hadamard. -/
theorem unitPower_hadamard (u : NativeSourceUnit period phasePeriod) :
    (leftPowerSourceMatrix embed u.val.val).IsHadamard := by
  have phaseRoots (i j : Fin q) : D.presentation.complexMatrix i j ^ phasePeriod = 1 := by
    change embed (D.presentation.block i j) ^ phasePeriod = 1
    rw [← map_pow, C.phaseTorsion, map_one]
  have h : leftPowerSourceMatrix embed u.val.val =
      Matrix.of fun i j => D.presentation.complexMatrix i j ^ u.val.val := by
    ext i j
    exact map_pow embed (D.presentation.block i j) u.val.val
  rw [h]
  exact hadamard_entrywisePower_of_coprime _ C.hadamard C.positive phasePeriod u.val.val C.phasePositive
    u.property phaseRoots

omit [Nonempty (Fin q)] in
/-- The mirror rectangle of a source pair as a right ratio block. -/
theorem rightChargedCycle_block_eq (a b : Fin period) (v y : Fin q) :
    passageBlock ((q : ℂ)⁻¹ • rightChargedCycleMatrix (P := D.presentation) embed a b) v y =
      rightRatioBlock (leftPowerSourceMatrix embed a.val) (leftPowerSourceMatrix embed b.val) v y := by
  ext i j
  simp only [rightRatioBlock, Fintype.card_fin]
  rfl

omit [Nonempty (Fin q)] in
variable (C) in
/-- **The slide of a letter `W`** (Lemma 14.13): the reading `Λ` of the letter `W` from the source `s`
slides through its passage of `A_R` along the mirror rectangle of its path. -/
theorem rowLetter_slide (s : NativeSourceUnit period phasePeriod) (v y : Fin q) :
    rightRatioBlock (leftPowerSourceMatrix embed s.val.val)
        (leftPowerSourceMatrix embed (carryFrom divides twoPower s 1).finish.val.val) v y * rowReading C =
      rowReading C * passageBlock (C.packetAt DL.control (carryFrom divides twoPower s 1)).val.right.operator v y := by
  rw [← rightChargedCycle_block_eq]
  exact C.packetAt_rightSlide DL.control (carryFrom divides twoPower s 1) v y

omit [Nonempty (Fin q)] in
variable (C) in
/-- **The own square of a letter `W` read by `Λ`** (Lemmas 14.13 and 14.21): the row `j` of `Λ` is the matched row of
the left read at `j`, fixed by its diagonal block and killed by the blocks of the same output. -/
theorem rowLetter_own (s : NativeSourceUnit period phasePeriod) (j i : Fin q) :
    rowReading C j ᵥ* passageBlock (C.packetAt DL.control (carryFrom divides twoPower s 1)).val.left.operator j i =
      if i = j then rowReading C i else 0 := by
  set tag := carryFrom divides twoPower s 1 with htag
  set J := rowCarryChart C
  have leftRead : (C.packetAt DL.control tag).val.left.operator =
      restrictProbePassage J ((q : ℂ)⁻¹ • leftChargedCycleMatrix embed tag.start.val tag.finish.val) :=
    C.packetAt_leftRead DL.control tag
  have blocks := (C.packetAt DL.control tag).val.left.blocks
  rw [leftRead] at blocks ⊢
  have one : 1 % period = 1 := Nat.mod_eq_of_lt C.large
  have unit (a b : Fin q) : star (embed (D.presentation.block a b)) * embed (D.presentation.block a b) = 1 :=
    Unitary.star_mul_self_of_mem (C.hadamard.apply_mem a b)
  have path : tag.start.val.val ≡ 2 + tag.finish.val.val [MOD period] := by
    have h := tag.property
    simpa only [htag, carryFrom_power, one, mul_one] using h
  -- the block at `(j, i)` and the matched row
  let w : Fin q → Fine → ℂ := fun k => Jᴴ *ᵥ leftChargedCycleVector embed tag.start.val tag.finish.val k k
  have blockRead (k : Fin q) : passageBlock (restrictProbePassage J
      ((q : ℂ)⁻¹ • leftChargedCycleMatrix embed tag.start.val tag.finish.val)) k k =
      (q : ℂ)⁻¹ • Matrix.vecMulVec (w k) (star (w k)) := by
    rw [restrictProbePassage_block]
    have hb : passageBlock ((q : ℂ)⁻¹ • leftChargedCycleMatrix embed tag.start.val tag.finish.val) k k =
        (q : ℂ)⁻¹ • Matrix.vecMulVec (leftChargedCycleVector embed tag.start.val tag.finish.val k k)
          (star (leftChargedCycleVector embed tag.start.val tag.finish.val k k)) := by
      ext a b
      rfl
    rw [hb, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec,
      Matrix.conjTranspose_conjTranspose]
  have rowRead (k : Fin q) : rowReading C k = star (w k) := by
    funext c
    simp only [w, rowReading, rowCarryChart, Matrix.mul_apply, Pi.star_apply, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, star_sum, star_mul', star_star, one, leftChargedCycleVector]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_comm (J y c)]
    congr 1
    have e := power_mul_star_power (D.presentation.block k y) (unit k y) (C.torsion k y) _ _ path
    simp only [leftPowerSourceMatrix, leftPowerRows, Matrix.of_apply]
    rw [← e]
  have fixed (k : Fin q) : star (w k) ᵥ* passageBlock (restrictProbePassage J
      ((q : ℂ)⁻¹ • leftChargedCycleMatrix embed tag.start.val tag.finish.val)) k k = star (w k) := by
    set c : ℂ := (q : ℂ)⁻¹ * (star (w k) ⬝ᵥ w k)
    have vecRead : star (w k) ᵥ* ((q : ℂ)⁻¹ • Matrix.vecMulVec (w k) (star (w k))) = c • star (w k) := by
      rw [Matrix.vecMul_smul, Matrix.vecMul_vecMulVec, smul_smul]
    have mulRead : ((q : ℂ)⁻¹ • Matrix.vecMulVec (w k) (star (w k))) *ᵥ w k = c • w k := by
      rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
    have idem := blocks.idempotent k k
    rw [blockRead] at idem
    have twice : c • (c • w k) = c • w k := by
      have h := congrArg (fun M => M *ᵥ w k) idem
      simp only [← Matrix.mulVec_mulVec] at h
      rw [mulRead, Matrix.mulVec_smul, mulRead] at h
      exact h
    rw [blockRead, vecRead]
    by_cases zero : w k = 0
    · rw [zero, star_zero, smul_zero]
    · have hc : c * c = c := by
        have h : (c * c - c) • w k = 0 := by rw [sub_smul, mul_smul, twice, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right zero)
      have cne : c ≠ 0 := by
        intro c0
        apply zero
        have nz : star (w k) ⬝ᵥ w k = 0 := by
          have qne : (q : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr C.positive.ne')
          exact (mul_eq_zero.mp c0).resolve_left qne
        open scoped ComplexOrder in exact dotProduct_star_self_eq_zero.mp nz
      have c1 : c = 1 := by
        have := mul_left_cancel₀ cne (hc.trans (mul_one c).symm)
        exact this
      rw [c1, one_smul]
  by_cases same : i = j
  · subst i
    rw [ite_eq_left rfl, rowRead, fixed]
  · rw [ite_eq_right same, rowRead, ← fixed j, Matrix.vecMul_vecMul, blocks.rowProduct j j i,
      ite_eq_right (Ne.symm same), Matrix.vecMul_zero]

namespace EvenTableLetters

omit [Nonempty (Fin q)] in
/-- **The placed reading of a letter `W`** (Lemma 14.13): at the colour `x` of `A_L`, the sum over the
colours `y` of `A_R` of `H_(xy)^2` times the range projector of the carry read at `y`, divided by its scale. -/
def rowLetterPlaced (tag : RightCarryLabel period phasePeriod) (x : Fin q) (y : Fin 1 → Fin q ⊕ Fin q) :
    D.presentation.field.K :=
  ∑ c : Fin q, D.presentation.block x c ^ (2 * (1 % period)) *
    (((((C.packetAt DL.control tag).val.cut.projectorScale)⁻¹ : D.presentation.field.Kˣ) : D.presentation.field.K) *
      (C.packetAt DL.control tag).val.cut.projector.table (controlEmbedding q q c) y)

omit [Nonempty (Fin q)] in
/-- The placed reading of a letter `W` of power one has its entries in the field of the datum: it reads
`Λ A^*` against the chart `A` of the carry. -/
theorem rowLetterPlaced_read (s : NativeSourceUnit period phasePeriod) (x : Fin q) (y : Fin 1 → Fin q ⊕ Fin q) :
    embed (rowLetterPlaced (DL := DL) (C := C) (carryFrom divides twoPower s 1) x y) =
      (rowReading C * (C.packetAt DL.control (carryFrom divides twoPower s 1)).val.cut.chartᴴ) x y := by
  rw [rowLetterPlaced, map_sum, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, carryProjector_read DL C (carryFrom divides twoPower s 1) c y]
  rfl

end EvenTableLetters

end SymPlGH.Record.Direct
