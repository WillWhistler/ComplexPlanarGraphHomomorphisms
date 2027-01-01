module

public import SymPlGH.Paper.ProcedureFormulas

@[expose] public section

attribute [local simp] Function.swap

/-!
# Soundness of the steps

If the classes of proportional rows are the classes (word, index), the
magnitudes are aligned, and Steps 8 and 9 pass, then the data computed by the
steps are a bipartite normal form of the block
(`Labelling.toBipartiteNormalForm`). The twin numbers are made from the
magnitudes: every class (word, index) has the same number of colours of each
magnitude, so the colours of a class can be numbered so that the magnitude
depends on the number only (`twinEquiv`).
-/

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Choices
open scoped BigOperators ComplexConjugate Matrix

/-! ### Twin numbers from the magnitudes -/

section Twins

variable {X P : Type} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
  (lab : X → P) (mag : X → ℂ) (p₀ : P)

/-- The values of the magnitudes. -/
abbrev MagValue := {v // v ∈ Finset.univ.image mag}

/-- The twin numbers: for each magnitude value `v`, as many numbers as colours of
magnitude `v` in the class `p₀`. -/
abbrev TwinSlot := Σ v : MagValue mag, Fin (Finset.univ.filter fun x => lab x = p₀ ∧
      mag x = v.1).card

/-- The magnitude value of a colour of a class. -/
def magOf (p : P) (x : {x // lab x = p}) : MagValue mag :=
  ⟨mag x.1, Finset.mem_image_of_mem mag (Finset.mem_univ _)⟩

variable (huni : ∀ p v, (Finset.univ.filter fun x => lab x = p ∧ mag x = v).card =
  (Finset.univ.filter fun x => lab x = p₀ ∧ mag x = v).card)

omit [DecidableEq X] [Fintype P] in
include huni in
theorem card_fibre_magOf (p : P) (v : MagValue mag) :
    Fintype.card {x : {x // lab x = p} // magOf lab mag p x = v} =
      (Finset.univ.filter fun x => lab x = p₀ ∧ mag x = v.1).card := by
  rw [← huni p v.1, ← Fintype.card_subtype]
  refine Fintype.card_congr ⟨fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩,
    fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩, fun x => rfl, fun x => rfl⟩

include huni in
/-- Each class is numbered by the twin slots, keeping the magnitude. -/
def classNumbering (p : P) : {x // lab x = p} ≃ TwinSlot lab mag p₀ :=
  (Equiv.sigmaFiberEquiv (magOf lab mag p)).symm.trans (Equiv.sigmaCongrRight fun v =>
    Fintype.equivFinOfCardEq (card_fibre_magOf lab mag p₀ huni p v))

include huni in
/-- **The colours as pairs (class, twin slot).** -/
def twinEquiv : X ≃ P × TwinSlot lab mag p₀ :=
  (Equiv.sigmaFiberEquiv lab).symm.trans
    ((Equiv.sigmaCongrRight fun p => classNumbering lab mag p₀ huni p).trans
      (Equiv.sigmaEquivProd P (TwinSlot lab mag p₀)))

omit [DecidableEq X] [Fintype P] in
include huni in
theorem twinEquiv_mag (x : X) : ((twinEquiv lab mag p₀ huni x).2.1 : ℂ) = mag x := rfl

end Twins

/-! ### The normal form returned by the steps -/

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

namespace Labelling

variable (L : Labelling A)

theorem boolBit_injective : Function.Injective boolBit := by
  intro a b h; cases a <;> cases b <;> simp_all [boolBit]

/-- The bit vector of a word. -/
def bitsOf (s : Fin L.bits → Bool) : Fin L.bits → Fin 2 := fun j => boolBit (s j)

/-- The label (bit vector, index) of a row and of a column. -/
def rowLabel (x : Fin l) : (Fin L.bits → Fin 2) × Fin L.order :=
    (L.bitsOf (L.rowWord x), L.rowIndex x)
def colLabel (y : Fin r) : (Fin L.bits → Fin 2) × Fin L.order :=
    (L.bitsOf (L.colWord y), L.colIndex y)

theorem bitsOf_injective : Function.Injective L.bitsOf := by
  intro s s' h
  funext j
  have := congrFun h j
  simp only [bitsOf] at this
  exact boolBit_injective this

theorem rowLabel_eq_iff (x x' : Fin l) :
    L.rowLabel x = L.rowLabel x' ↔ L.rowWord x = L.rowWord x' ∧ L.rowIndex x = L.rowIndex x' := by
  unfold rowLabel
  rw [Prod.mk.injEq, L.bitsOf_injective.eq_iff]

theorem colLabel_eq_iff (y y' : Fin r) :
    L.colLabel y = L.colLabel y' ↔ L.colWord y = L.colWord y' ∧ L.colIndex y = L.colIndex y' := by
  unfold colLabel
  rw [Prod.mk.injEq, L.bitsOf_injective.eq_iff]

/-- The fixed row of the class of a label. -/
def labelRow (p : (Fin L.bits → Fin 2) × Fin L.order) : Fin l :=
  L.rowRep p.2 fun j => decide (p.1 j = 1)

def labelCol (p : (Fin L.bits → Fin 2) × Fin L.order) : Fin r :=
  L.colRep p.2 fun j => decide (p.1 j = 1)

theorem rowLabel_labelRow (p) : L.rowLabel (L.labelRow p) = p := by
  obtain ⟨s, a⟩ := p
  simp only [rowLabel, labelRow, L.rowRep_word, L.rowRep_index]
  congr 1
  funext j
  exact boolBit_decide _

theorem colLabel_labelCol (p) : L.colLabel (L.labelCol p) = p := by
  obtain ⟨s, a⟩ := p
  simp only [colLabel, labelCol, L.colRep_word, L.colRep_index]
  congr 1
  funext j
  exact boolBit_decide _

variable {L}

open Classical in
theorem ClassPass.row_uniform (hC : L.ClassPass) (p : (Fin L.bits → Fin 2) × Fin L.order) (v : ℂ) :
    (Finset.univ.filter fun x => L.rowLabel x = p ∧ L.rowMag x = v).card =
      (Finset.univ.filter fun x => L.rowLabel x = (0, L.rowBase) ∧ L.rowMag x = v).card := by
  have e : ∀ q, (Finset.univ.filter fun x => L.rowLabel x = q ∧ L.rowMag x = v) =
      Finset.univ.filter fun x => RowsProportional A x (L.labelRow q) ∧ L.rowMag x = v := by
    intro q
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hC.rows, ← L.rowLabel_eq_iff,
      L.rowLabel_labelRow]
  rw [e, e, hC.rowAligned.uniform]

open Classical in
theorem ClassPass.col_uniform (hC : L.ClassPass) (p : (Fin L.bits → Fin 2) × Fin L.order) (v : ℂ) :
    (Finset.univ.filter fun y => L.colLabel y = p ∧ L.colMag y = v).card =
      (Finset.univ.filter fun y => L.colLabel y = (0, L.colBase) ∧ L.colMag y = v).card := by
  have e : ∀ q, (Finset.univ.filter fun y => L.colLabel y = q ∧ L.colMag y = v) =
      Finset.univ.filter fun y => RowsProportional (transposeTable A) y (L.labelCol q) ∧
        L.colMag y = v := by
    intro q
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hC.cols, ← L.colLabel_eq_iff,
      L.colLabel_labelCol]
  rw [e, e, hC.colAligned.uniform]

variable (L)

/-- The twin slots of the rows and of the columns. -/
abbrev RowSlot := TwinSlot L.rowLabel L.rowMag (0, L.rowBase)
abbrev ColSlot := TwinSlot L.colLabel L.colMag (0, L.colBase)

variable {L}

/-- The colours of the rows as triples. -/
def ClassPass.rowColour (hC : L.ClassPass) :
    Fin l ≃ (Fin L.bits → Fin 2) × Fin L.order × Fin (Fintype.card L.RowSlot) :=
  (twinEquiv L.rowLabel L.rowMag (0, L.rowBase) hC.row_uniform).trans
    ((Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _)).trans (Equiv.prodAssoc _ _ _))

def ClassPass.colColour (hC : L.ClassPass) :
    Fin r ≃ (Fin L.bits → Fin 2) × Fin L.order × Fin (Fintype.card L.ColSlot) :=
  (twinEquiv L.colLabel L.colMag (0, L.colBase) hC.col_uniform).trans
    ((Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin _)).trans (Equiv.prodAssoc _ _ _))

/-- The magnitude of a twin number. -/
def rowMagnitudeOf (k : Fin (Fintype.card L.RowSlot)) : ℂ := ((Fintype.equivFin _).symm k).1.1
def colMagnitudeOf (k : Fin (Fintype.card L.ColSlot)) : ℂ := ((Fintype.equivFin _).symm k).1.1

theorem ClassPass.rowColour_word (hC : L.ClassPass) (x : Fin l) :
    (hC.rowColour x).1 = L.bitsOf (L.rowWord x) := rfl
theorem ClassPass.rowColour_index (hC : L.ClassPass) (x : Fin l) :
    (hC.rowColour x).2.1 = L.rowIndex x := rfl
theorem ClassPass.rowColour_mag (hC : L.ClassPass) (x : Fin l) :
    rowMagnitudeOf (L := L) (hC.rowColour x).2.2 = L.rowMag x := by
  simp [ClassPass.rowColour, rowMagnitudeOf, twinEquiv_mag]
theorem ClassPass.colColour_word (hC : L.ClassPass) (y : Fin r) :
    (hC.colColour y).1 = L.bitsOf (L.colWord y) := rfl
theorem ClassPass.colColour_index (hC : L.ClassPass) (y : Fin r) :
    (hC.colColour y).2.1 = L.colIndex y := rfl
theorem ClassPass.colColour_mag (hC : L.ClassPass) (y : Fin r) :
    colMagnitudeOf (L := L) (hC.colColour y).2.2 = L.colMag y := by
  simp [ClassPass.colColour, colMagnitudeOf, twinEquiv_mag]

theorem colourWord_rowColour (hC : L.ClassPass) : colourWord hC.rowColour = L.rowWord := by
  funext x j
  show decide (boolBit (L.rowWord x j) = 1) = _
  exact (by decide : ∀ b : Bool, decide (boolBit b = 1) = b) (L.rowWord x j)
theorem colourWord_colColour (hC : L.ClassPass) : colourWord hC.colColour = L.colWord := by
  funext y j
  show decide (boolBit (L.colWord y j) = 1) = _
  exact (by decide : ∀ b : Bool, decide (boolBit b = 1) = b) (L.colWord y j)

theorem rowMagnitudeOf_value (k : Fin (Fintype.card L.RowSlot)) :
    ∃ x, L.rowMag x = rowMagnitudeOf (L := L) k := by
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp ((Fintype.equivFin L.RowSlot).symm k).1.2
  exact ⟨x, hx⟩

theorem colMagnitudeOf_value (k : Fin (Fintype.card L.ColSlot)) :
    ∃ y, L.colMag y = colMagnitudeOf (L := L) k := by
  obtain ⟨y, -, hy⟩ := Finset.mem_image.mp ((Fintype.equivFin L.ColSlot).symm k).1.2
  exact ⟨y, hy⟩

theorem card_rowSlot_pos : 0 < Fintype.card L.RowSlot := by
  classical
  apply Fintype.card_pos_iff.mpr
  set x := L.labelRow (0, L.rowBase)
  exact ⟨⟨⟨L.rowMag x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
    ⟨0, Finset.card_pos.mpr ⟨x, by simp [x, L.rowLabel_labelRow]⟩⟩⟩⟩

theorem card_colSlot_pos : 0 < Fintype.card L.ColSlot := by
  classical
  apply Fintype.card_pos_iff.mpr
  set y := L.labelCol (0, L.colBase)
  exact ⟨⟨⟨L.colMag y, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
    ⟨0, Finset.card_pos.mpr ⟨y, by simp [y, L.colLabel_labelCol]⟩⟩⟩⟩

theorem order_pos [NeZero l] : 0 < L.order := Fin.pos (L.rowIndex 0)

theorem reduced_of_aligned {X : Type} {ρ : X → ℂ} {t : ℕ} (μ : Fin t → ℂ)
    (hval : ∀ k, ∃ x, ρ x = μ k) (hne : ∀ x, ρ x ≠ 0)
    (hred : ∀ x x', IsOfFinOrder (ρ x / ρ x') → ρ x = ρ x') : MagnitudesReduced μ := by
  refine ⟨fun k => ?_, fun k k' h => ?_⟩
  · obtain ⟨x, hx⟩ := hval k; rw [← hx]; exact hne x
  · obtain ⟨x, hx⟩ := hval k; obtain ⟨x', hx'⟩ := hval k'
    rw [← hx, ← hx'] at h ⊢
    exact hred x x' h

theorem _root_.SymPlGH.Paper.Procedure.AlignedMagnitudes.entry_ne_zero {ρ : Fin l → ℂ}
    (h : AlignedMagnitudes A ρ) (x : Fin l) (y : Fin r) : A x y ≠ 0 := by
  intro h0
  have t := h.twin x x y (rowsProportional_refl A x)
  rw [h0, zero_div, zero_div] at t
  exact t.isUnit.ne_zero rfl

theorem quotient_ne_zero (hC : L.ClassPass) (x : Fin l) (y : Fin r) : L.K x y ≠ 0 :=
  div_ne_zero (hC.rowAligned.entry_ne_zero x y)
    (mul_ne_zero (hC.rowAligned.ne_zero x) (hC.colAligned.ne_zero y))

theorem entry_of_display (hC : L.ClassPass) (h8 : L.Step8Pass) (x : Fin l) (y : Fin r) :
    A x y = L.scalar * wordFactor L.coupling (L.rowWord x) (L.colWord y) *
      L.hadamardOf (L.rowIndex x) (L.colIndex y) * L.rowMag x * L.colMag y * L.rowPhaseOf x *
        L.colPhaseOf y := by
  have h1 := hC.rowAligned.ne_zero x
  have h2 := hC.colAligned.ne_zero y
  have e : A x y = L.rowMag x * L.colMag y * L.K x y := by
    simp only [quotientTable]; field_simp
  rw [e, h8.display x y]
  ring

theorem rowPhaseOf_torsion (h8 : L.Step8Pass) (x : Fin l) : IsOfFinOrder (L.rowPhaseOf x) :=
  (h8.rowTwin_torsion x).mul (h8.rowGauge_torsion _ _)

theorem colPhaseOf_torsion (h8 : L.Step8Pass) (y : Fin r) : IsOfFinOrder (L.colPhaseOf y) :=
  (h8.colTwin_torsion y).mul (h8.colGauge_torsion _ _)

theorem word_of_bitsOf {s : Fin L.bits → Bool} {s' : Fin L.bits → Fin 2} (h : L.bitsOf s = s') :
    s = fun j => decide (s' j = 1) := by
  funext j
  rw [← h]
  exact (by decide : ∀ b : Bool, b = decide (boolBit b = 1)) (s j)

theorem colourIndex_rowColour (hC : L.ClassPass) : colourIndex hC.rowColour = L.rowIndex := rfl
theorem colourIndex_colColour (hC : L.ClassPass) : colourIndex hC.colColour = L.colIndex := rfl
theorem colourMag_rowColour (hC : L.ClassPass) :
    colourMag hC.rowColour (rowMagnitudeOf (L := L)) = L.rowMag := funext hC.rowColour_mag
theorem colourMag_colColour (hC : L.ClassPass) :
    colourMag hC.colColour (colMagnitudeOf (L := L)) = L.colMag := funext hC.colColour_mag
theorem colourPhase_rowColour (hC : L.ClassPass) :
    colourPhase hC.rowColour (fun s a k => L.rowPhaseOf (hC.rowColour.symm (s, a, k))) =
      L.rowPhaseOf := by
  funext x; simp [colourPhase]
theorem colourPhase_colColour (hC : L.ClassPass) :
    colourPhase hC.colColour (fun s a k => L.colPhaseOf (hC.colColour.symm (s, a, k))) =
      L.colPhaseOf := by
  funext y; simp [colourPhase]

/-- **Soundness of the steps.** If the classes of proportional rows and
columns are the classes (word, index), the magnitudes are aligned, and Steps
8 and 9 pass, the computed scalar, couplings, Hadamard factor, magnitudes and
phases form a bipartite normal form of the block, with the computed words and
indices. -/
def toBipartiteNormalForm [NeZero l] (hC : L.ClassPass) (h8 : L.Step8Pass) (h9 : L.Step9Pass) :
    BipartiteNormalForm A where
  bits := L.bits
  order := L.order
  rowTwins := Fintype.card L.RowSlot
  colTwins := Fintype.card L.ColSlot
  order_pos := L.order_pos
  rowTwins_pos := L.card_rowSlot_pos
  colTwins_pos := L.card_colSlot_pos
  rowColour := hC.rowColour
  colColour := hC.colColour
  scale := L.scalar
  scale_ne_zero := L.quotient_ne_zero hC _ _
  coupling := L.coupling
  coupling_ne_zero := h8.coupling_ne_zero
  coupling_pow_four_ne_one := h8.coupling_pow_four
  hadamard := L.hadamardOf
  hadamard_isRootHadamard := h8.hadamard
  rowMagnitude := rowMagnitudeOf (L := L)
  colMagnitude := colMagnitudeOf (L := L)
  rowMagnitude_reduced := reduced_of_aligned _ rowMagnitudeOf_value hC.rowAligned.ne_zero
    hC.rowAligned.reduced
  colMagnitude_reduced := reduced_of_aligned _ colMagnitudeOf_value hC.colAligned.ne_zero
    hC.colAligned.reduced
  rowPhase s a k := L.rowPhaseOf (hC.rowColour.symm (s, a, k))
  colPhase s a k := L.colPhaseOf (hC.colColour.symm (s, a, k))
  rowPhase_root _ _ _ := L.rowPhaseOf_torsion h8 _
  colPhase_root _ _ _ := L.colPhaseOf_torsion h8 _
  entry s a k s' a' k' := by
    set x := hC.rowColour.symm (s, a, k)
    set y := hC.colColour.symm (s', a', k')
    have hx : hC.rowColour x = (s, a, k) := Equiv.apply_symm_apply _ _
    have hy : hC.colColour y = (s', a', k') := Equiv.apply_symm_apply _ _
    have wx := L.word_of_bitsOf ((hC.rowColour_word x).symm.trans (congrArg Prod.fst hx))
    have wy := L.word_of_bitsOf ((hC.colColour_word y).symm.trans (congrArg Prod.fst hy))
    have ix : L.rowIndex x = a := (hC.rowColour_index x).symm.trans (congrArg (·.2.1) hx)
    have iy : L.colIndex y = a' := (hC.colColour_index y).symm.trans (congrArg (·.2.1) hy)
    have mx : L.rowMag x = rowMagnitudeOf (L := L) k := by
      rw [← hC.rowColour_mag x, hx]
    have my : L.colMag y = colMagnitudeOf (L := L) k' := by
      rw [← hC.colColour_mag y, hy]
    rw [L.entry_of_display hC h8 x y, wx, wy, wordFactor_decide, ix, iy, mx, my]
  rowProfileLaw := by
    rw [profileLaw_iff hC.rowColour, colourWord_rowColour hC, colourIndex_rowColour hC,
      colourMag_rowColour hC,
      colourPhase_rowColour hC]
    exact h9.rowProfile
  rowSignLaw := by
    rw [signLaw_iff hC.rowColour, colourWord_rowColour hC, colourIndex_rowColour hC,
      colourMag_rowColour hC,
      colourPhase_rowColour hC]
    exact h9.rowSign
  colProfileLaw := by
    rw [profileLaw_iff hC.colColour, colourWord_colColour hC, colourIndex_colColour hC,
      colourMag_colColour hC,
      colourPhase_colColour hC]
    exact h9.colProfile
  colSignLaw := by
    rw [signLaw_iff hC.colColour, colourWord_colColour hC, colourIndex_colColour hC,
      colourMag_colColour hC,
      colourPhase_colColour hC]
    exact h9.colSign

end Labelling


end SymPlGH.Paper.Procedure
