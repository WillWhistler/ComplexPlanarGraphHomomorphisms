module

public import SymPlGH.Even.Support.Mirror
public import SymPlGH.Even.Support.CarryClass
public import SymPlGH.Problem.Marked.MarkedBendTail
public import SymPlGH.Problem.Marked.MarkedTypedCutRead
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

@[expose] public section

attribute [local simp] Function.swap

/-!
# The square source bent between the two shores

Theorem 42.2 (`B_sq^*` is applied to the first leg of the cup of `W_{(L,1)}` of Section 14, inserted
between `D_R,D_L`, and followed by the graded products `D_R W→W`, `V D_L→V`), Section 14.

The square source `E` (two parallel edges, `markedSourceTurnBundle`) from a right site of current `-2` to a left site
of current `2` has the entries `H_xy²`. Its adjoint with the input bent to the end of the output is an actual state on
the right site followed by the reversed left site, with the entries `conj(H_xy²)` (`squareCupTable`). Read in the class
chart of the right carry `W` of power one and in the mirror class chart of the right carry of power one of the
transposed datum (`V^∨`, one left site of current `-2`), this state is the vector
`ξ_(J,I) = √(t_R t_L) conj(H_(r_I r_J)²)` at the class representatives (`squareCup_read`): the rows of the
squared entries are proportional within a class, with the class phases of the two charts. So `ξ` is a native state of
`W V^∨` whose coefficients all have the modulus `√(t_R t_L)` (`exists_squareCup`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.CopyPartition Matrix NativeObject
  MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope
open scoped Matrix Kronecker

section Pins

variable {q : ℕ} {I C : Type} [Fintype I] [DecidableEq I]

/-- The pin chart of a single host reads the row of the colour at the pinned colour. -/
theorem pinChart_mul_apply (colour : I ↪ Fin q ⊕ Fin q) (M : Matrix I C ℂ) (i : I) (c : C) :
    (physicalPinChart (singleHostNumbering colour) * M) (fun _ => colour i) c = M i c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · have same : (fun _ : Fin 1 => colour i) = singleHostNumbering colour i := rfl
    simp [physicalPinChart, same]
  · intro j _ hj
    have ne : (fun _ : Fin 1 => colour i) ≠ singleHostNumbering colour j := by
      intro h
      exact hj (colour.injective (congrFun h 0)).symm
    simp [physicalPinChart, ne]
  · simp

/-- The pin chart of a single host vanishes off the pinned colours. -/
theorem pinChart_mul_apply_off (colour : I ↪ Fin q ⊕ Fin q) (M : Matrix I C ℂ) (pins : Fin 1 → Fin q ⊕ Fin q)
    (off : ∀ i, pins ≠ fun _ => colour i) (c : C) :
    (physicalPinChart (singleHostNumbering colour) * M) pins c = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have ne : pins ≠ singleHostNumbering colour i := off i
  simp [physicalPinChart, ne]

end Pins

/-- An ordered product chart read at an ordered concatenation of pins. -/
theorem orderedProductChart_appendPins {q n m : ℕ} {X Y : Type}
    (A : Matrix (Fin n → Fin q ⊕ Fin q) X ℂ) (B : Matrix (Fin m → Fin q ⊕ Fin q) Y ℂ)
    (x : Fin n → Fin q ⊕ Fin q) (y : Fin m → Fin q ⊕ Fin q) (i : X) (j : Y) :
    orderedProductChart A B (Fin.append x y) (i, j) = A x i * B y j := by
  change (A ⊗ₖ B) ((Fin.appendEquiv n m).symm ((Fin.appendEquiv n m) (x, y))) (i, j) = _
  rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]

section CarryChart

variable {q : ℕ} {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DR : NativeBankShoreData T} (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- The class chart of a carry at a right colour: the class column with the powered class phase. -/
theorem cutChart_right (k : Fin period) (y : Fin q) (J : FieldReaderClass
    (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) :
    (C.cut k).chart (fun _ => Sum.inr y) J =
      if fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) y = J then
        (balancedCopyScale C.fine.width)⁻¹ * (D.presentation.field.complexEmbedding (fieldReaderPhase
          DR.control.conjugate (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) q y)) ^ k.val
      else 0 := by
  rw [C.cut_chart]
  exact pinChart_mul_apply (rightCarryColour q q) _ y J

/-- The class chart of a carry vanishes off the right colours. -/
theorem cutChart_off (k : Fin period) (pins : Fin 1 → Fin q ⊕ Fin q) (off : ∀ y : Fin q, pins ≠ fun _ => Sum.inr y)
    (J : FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) :
    (C.cut k).chart pins J = 0 := by
  rw [C.cut_chart]
  exact pinChart_mul_apply_off (rightCarryColour q q) _ pins off J

end CarryChart

section Cup

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}

/-- **The bent square source** (Section 14): the adjoint of the two-edge source from a right site to a left site,
with its input bent to the end of its output. -/
def squareCupOp (M : MarkedMirrorPlacement D.residuePalette) :=
  (((markedSourceTurnBundle D.residuePalette 2).adjoint M).castWordsAndCurrents
    (u' := Fin.append (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => false))
    (p' := Fin.append (0 : Fin 0 → D.residuePalette.PortCurrent)
      (fun _ : Fin 1 => ((2 : ℕ) : D.residuePalette.PortCurrent)))
    (by funext i; rw [Fin.elim0_append]; rfl) rfl
    (by funext i; rw [show (0 : Fin 0 → D.residuePalette.PortCurrent) = Fin.elim0 from funext fun j => j.elim0,
      Fin.elim0_append]; rfl) rfl).bendTail

variable (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ x y, D.presentation.field.complexEmbedding (D.presentation.block x y ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block x y)))
  (left : ∀ m x, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel m) x) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get m x)))
  (right : ∀ m y, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel m) y) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get m y)))

include edge left right in
/-- **The bent square source reads `conj(H_xy²)`** at a right colour `y` followed by a left colour `x`. -/
theorem squareCupOp_table (x y : Fin q) (inp : Fin 0 → Fin q ⊕ Fin q) :
    D.presentation.field.complexEmbedding ((squareCupOp M).table
      (Fin.append (fun _ : Fin 1 => Sum.inr y) (fun _ : Fin 1 => Sum.inl x)) inp) =
      star (D.presentation.field.complexEmbedding (D.presentation.block x y ^ 2)) := by
  have bent := table_bendTail (((markedSourceTurnBundle D.residuePalette 2).adjoint M).castWordsAndCurrents
    (u' := Fin.append (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => false))
    (p' := Fin.append (0 : Fin 0 → D.residuePalette.PortCurrent)
      (fun _ : Fin 1 => ((2 : ℕ) : D.residuePalette.PortCurrent)))
    (by funext i; rw [Fin.elim0_append]; rfl) rfl
    (by funext i; rw [show (0 : Fin 0 → D.residuePalette.PortCurrent) = Fin.elim0 from funext fun j => j.elim0,
      Fin.elim0_append]; rfl) rfl) inp (fun _ : Fin 1 => Sum.inr y) (fun _ : Fin 1 => Sum.inl x)
  have rev : ((fun _ : Fin 1 => (Sum.inl x : Fin q ⊕ Fin q)) ∘ Fin.rev) = fun _ => Sum.inl x := rfl
  rw [rev] at bent
  change D.presentation.field.complexEmbedding ((squareCupOp M).table _ inp) = _
  unfold squareCupOp
  rw [bent, table_castWordsAndCurrents]
  have adj := congrFun₂ ((markedSourceTurnBundle D.residuePalette 2).table_map_adjoint M
    D.presentation.field.complexEmbedding edge left right) (fun _ : Fin 1 => Sum.inr y)
    (Fin.append inp (fun _ : Fin 1 => Sum.inl x))
  rw [Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.map_apply] at adj
  rw [adj]
  have pins : Fin.append inp (fun _ : Fin 1 => (Sum.inl x : Fin q ⊕ Fin q)) = fun _ => Sum.inl x := by
    funext i
    rw [show inp = Fin.elim0 from funext fun j => j.elim0, Fin.elim0_append]
    rfl
  rw [pins, markedSourceTurnBundle_table]

/-- **The bent square source vanishes off the typed colours.** -/
theorem squareCupOp_table_off (out : Fin (1 + 1) → Fin q ⊕ Fin q) (inp : Fin 0 → Fin q ⊕ Fin q)
    (wrong : ¬ ∀ j, shoreSide (out j) = Fin.append (fun _ : Fin 1 => true) ((fun _ : Fin 1 => false) ∘ Fin.rev) j) :
    (squareCupOp M).table out inp = 0 :=
  (squareCupOp M).table_eq_zero_of_wrong_output inp out wrong

end Cup

section Bridge

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  {L' : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.transpose.presentation.field.complexEmbedding}
  {T' : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.transpose.presentation.field.complexEmbedding}
  {DL' : NativeBankShoreData L'} {DR' : NativeBankShoreData T'}
  (C' : D.transpose.RightEntranceCarriers DR'.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "rowsR" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2
local notation "rowsL" => rightPowerConjugateRows (P := D.transpose.presentation) DR'.control.conjugate 2
local notation "read" => D.presentation.field.complexEmbedding

/-- **The coupling vector of `W` and `V^∨`** in the two class charts: `√(t_R t_L) conj(H_(r_I r_J)²)` at the class
representatives. -/
def squareCupVector : Matrix (FieldReaderClass rowsR × FieldReaderClass rowsL) Unit ℂ := fun JI _ =>
  (balancedCopyScale C.fine.width * balancedCopyScale C'.fine.width) *
    star (read (D.presentation.block (fieldReaderRepresentative rowsL JI.2)
      (fieldReaderRepresentative rowsR JI.1) ^ 2))

omit [Nonempty (Fin q)] in
include C in
/-- The squared entries are proportional within a right class: `conj(H_xy²) = φ_R(y) conj(H_(x r_y)²)`. -/
theorem rightRow_read (x y : Fin q) :
    star (read (D.presentation.block x y ^ 2)) =
      read (fieldReaderPhase DR.control.conjugate rowsR q y) *
        star (read (D.presentation.block x (fieldReaderRepresentative rowsR (fieldReaderClass rowsR y)) ^ 2)) := by
  have h := congrArg read (C.fine.row y x)
  simp only [rightPowerConjugateRows, map_mul] at h
  rw [DR.control.compatible, DR.control.compatible] at h
  exact h

omit [Nonempty (Fin q)] in
include C' in
/-- The squared entries are proportional within a left class: `conj(H_xy²) = φ_L(x) conj(H_(r_x y)²)`. -/
theorem leftRow_read (x y : Fin q) :
    star (read (D.presentation.block x y ^ 2)) =
      read (fieldReaderPhase DR'.control.conjugate rowsL q x) *
        star (read (D.presentation.block (fieldReaderRepresentative rowsL (fieldReaderClass rowsL x)) y ^ 2)) := by
  have h := congrArg D.transpose.presentation.field.complexEmbedding (C'.fine.row x y)
  simp only [rightPowerConjugateRows, map_mul] at h
  rw [DR'.control.compatible, DR'.control.compatible, D.transpose_block, D.transpose_block] at h
  exact h

/-- The read of a matrix followed by a state into the unit chart. -/
theorem chart_mul_unit_apply {n : ℕ} {X : Type} [Fintype X] (A : Matrix (Fin n → Fin q ⊕ Fin q) X ℂ)
    (ξ : Matrix X Unit ℂ) (out : Fin n → Fin q ⊕ Fin q) (inp : Fin 0 → Fin q ⊕ Fin q) :
    (A * ξ * (emptyPacketChart (l := q) (r := q))ᴴ) out inp = ∑ a, A out a * ξ a () := by
  simp [Matrix.mul_apply, emptyPacketChart]

/-- **The bent square source reads the coupling vector** in the class charts of `W = W_(R,-1)` and of the mirror
carrier `V^∨`. -/
theorem squareCup_read :
    (squareCupOp DR.control.mirror).table.map read =
      (1 : ℂ) • (orderedProductChart (C.cut (degreePower C divides twoPower 1)).chart
          (swapPacketChart (C'.cut (degreePower C' divides twoPower 1)).chart) *
        squareCupVector C C' * (emptyPacketChart (l := q) (r := q))ᴴ) := by
  have one : (degreePower C divides twoPower 1).val = 1 := by
    rw [degreePower_val]; exact Nat.mod_eq_of_lt C.large
  have one' : (degreePower C' divides twoPower 1).val = 1 := by
    rw [degreePower_val]; exact Nat.mod_eq_of_lt C'.large
  ext out inp
  obtain ⟨⟨yp, xp⟩, rfl⟩ := (Fin.appendEquiv 1 1).surjective out
  have happ : (Fin.appendEquiv 1 1) (yp, xp) = Fin.append yp xp := rfl
  rw [happ, Matrix.smul_apply, one_smul, chart_mul_unit_apply, Matrix.map_apply]
  simp only [Fintype.sum_prod_type, orderedProductChart_appendPins]
  have ys : yp = fun _ => yp 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  have xs : xp = fun _ => xp 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  rcases hy : yp 0 with y | y
  · -- a left colour at the right site
    have off : ∀ y' : Fin q, yp ≠ fun _ => Sum.inr y' := by
      intro y' h
      have := congrFun h 0
      rw [hy] at this
      exact Sum.inl_ne_inr this
    rw [squareCupOp_table_off DR.control.mirror _ inp (by
      intro fits
      have := fits (Fin.castAdd 1 0)
      rw [Fin.append_left, Fin.append_left, hy] at this
      exact Bool.false_ne_true this), map_zero]
    simp [cutChart_off C _ yp off]
  · rcases hx : xp 0 with x | x
    · -- the typed colours
      rw [ys, xs, hy, hx, squareCupOp_table DR.control.mirror DR.control.edge DR.control.left DR.control.right]
      rw [Finset.sum_eq_single (fieldReaderClass rowsR y)]
      · rw [Finset.sum_eq_single (fieldReaderClass rowsL x)]
        · rw [cutChart_right C _ y, one]
          have sw : swapPacketChart (C'.cut (degreePower C' divides twoPower 1)).chart (fun _ => Sum.inl x)
              (fieldReaderClass rowsL x) =
              (C'.cut (degreePower C' divides twoPower 1)).chart (fun _ => Sum.inr x) (fieldReaderClass rowsL x) :=
            rfl
          rw [sw, cutChart_right C' _ x, one']
          simp only [squareCupVector, pow_one, ↓reduceIte]
          rw [rightRow_read C x y, leftRow_read C' x]
          have e : D.transpose.presentation.field.complexEmbedding
              (fieldReaderPhase DR'.control.conjugate rowsL q x) =
              read (fieldReaderPhase DR'.control.conjugate rowsL q x) := rfl
          rw [e]
          have hR : balancedCopyScale C.fine.width ≠ 0 := balancedCopyScale_ne_zero _ C.fine.width_pos
          have hL : balancedCopyScale C'.fine.width ≠ 0 := balancedCopyScale_ne_zero _ C'.fine.width_pos
          field_simp
        · intro I _ hI
          have sw : swapPacketChart (C'.cut (degreePower C' divides twoPower 1)).chart (fun _ => Sum.inl x) I =
              (C'.cut (degreePower C' divides twoPower 1)).chart (fun _ => Sum.inr x) I := rfl
          rw [sw, cutChart_right C' _ x]
          simp [Ne.symm hI]
        · simp
      · intro J _ hJ
        rw [cutChart_right C _ y]
        simp [Ne.symm hJ]
      · simp
    · -- a right colour at the left site
      rw [squareCupOp_table_off DR.control.mirror _ inp (by
        intro fits
        have := fits (Fin.natAdd 1 0)
        rw [Fin.append_right, Fin.append_right, hx] at this
        exact Bool.false_ne_true this.symm), map_zero]
      have off : ∀ x' : Fin q, (Sum.swap ∘ xp) ≠ fun _ => Sum.inr x' := by
        intro x' h
        have := congrFun h 0
        simp only [Function.comp_apply, hx, Sum.swap_inr] at this
        exact Sum.inl_ne_inr this
      have zero : ∀ I, swapPacketChart (C'.cut (degreePower C' divides twoPower 1)).chart xp I = 0 := fun I =>
        cutChart_off C' _ (Sum.swap ∘ xp) off I
      simp [zero]

/-- **The coupling vector is a native state of `W V^∨`** (Section 14): the bent square source read in the two class
charts. -/
theorem squareCup_mem :
    squareCupVector C C' ∈ (unitObj D.residuePalette).Hom
      ((carryObj C (degreePower C divides twoPower 1)).tensor
        (unmirrorObj D (carryObj C' (degreePower C' divides twoPower 1)))) := by
  have one : (degreePower C divides twoPower 1).val = 1 := by
    rw [degreePower_val]; exact Nat.mod_eq_of_lt C.large
  have one' : (degreePower C' divides twoPower 1).val = 1 := by
    rw [degreePower_val]; exact Nat.mod_eq_of_lt C'.large
  have h := read_mem_nativeSpan (mem_nativeMaps_of_read (squareCupOp DR.control.mirror) 1 one_ne_zero
    (squareCupVector C C') (squareCup_read C C' divides twoPower))
  have c1 : (fun _ : Fin 1 => -((2 : ℕ) : D.residuePalette.PortCurrent)) =
      fun _ => -((2 * (degreePower C divides twoPower 1).val : ℕ) : D.residuePalette.PortCurrent) := by
    rw [one]
  have c2 : (fun i : Fin 1 => -((fun _ : Fin 1 => ((2 : ℕ) : D.residuePalette.PortCurrent)) i.rev)) =
      Prod.swap ∘ (fun _ : Fin 1 =>
        -((2 * (degreePower C' divides twoPower 1).val : ℕ) : D.transpose.residuePalette.PortCurrent)) := by
    funext i
    rw [one']
    refine Prod.ext ?_ ?_ <;> simp <;> rfl
  exact mem_hom_iff.2 (mem_nativeSpan_transfer h rfl rfl rfl rfl (congrArg₂ Fin.append c1 c2))

/-- **The coefficients of the coupling vector have constant modulus** `√(t_R t_L)`, by `|H_xy| = 1`. -/
theorem squareCup_norm (J : FieldReaderClass rowsR) (I : FieldReaderClass rowsL) :
    ‖squareCupVector C C' (J, I) ()‖ = Real.sqrt C.fine.width * Real.sqrt C'.fine.width := by
  have unit (x y : Fin q) : ‖read (D.presentation.block x y)‖ = 1 :=
    CStarRing.norm_of_mem_unitary (C.hadamard.apply_mem x y)
  simp only [squareCupVector, norm_mul, norm_star, map_pow, norm_pow, unit, one_pow, mul_one,
    balancedCopyScale, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

end Bridge

end SymPlGH.Even.Support
