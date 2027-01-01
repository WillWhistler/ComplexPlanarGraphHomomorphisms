module

public import SymPlGH.Paper.ProcedureTheorem

/-!
# The steps decide the normal form of a nonbipartite block, and return one

For a symmetric block the steps are those of the bipartite case with the data
of the columns equal to those of the rows (`Labelling.Symmetric`): one set of
words, indices, magnitudes and fixed colours. Step 6 (the matching of the
axes of the two sides) is omitted, and Steps 4, 5 and 7 are read on the rows
(`Labelling.RowSpec`). The normal form returned has a symmetric Hadamard
factor and one family of phases (`Labelling.toNormalForm`).

**Soundness** (`hasNormalForm_of_steps`) and **completeness**
(`steps_pass_of_normalForm`, `exists_symmetric_labelling`): a symmetric block
has a normal form exactly when the steps succeed (`hasNormalForm_iff_steps`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Choices BipartiteData
open scoped BigOperators ComplexConjugate Matrix

variable {q : ℕ} {A : Fin q → Fin q → ℂ}

/-- A normal form as a bipartite normal form with equal sides. -/
def _root_.SymPlGH.Paper.NormalForm.toBipartite (F : NormalForm A) : BipartiteNormalForm A where
  bits := F.bits
  order := F.order
  rowTwins := F.twins
  colTwins := F.twins
  order_pos := F.order_pos
  rowTwins_pos := F.twins_pos
  colTwins_pos := F.twins_pos
  rowColour := F.colour
  colColour := F.colour
  scale := F.scale
  scale_ne_zero := F.scale_ne_zero
  coupling := F.coupling
  coupling_ne_zero := F.coupling_ne_zero
  coupling_pow_four_ne_one := F.coupling_pow_four_ne_one
  hadamard := F.hadamard
  hadamard_isRootHadamard := F.hadamard_isRootHadamard
  rowMagnitude := F.magnitude
  colMagnitude := F.magnitude
  rowMagnitude_reduced := F.magnitude_reduced
  colMagnitude_reduced := F.magnitude_reduced
  rowPhase := F.phase
  colPhase := F.phase
  rowPhase_root := F.phase_root
  colPhase_root := F.phase_root
  entry := F.entry
  rowProfileLaw := F.profileLaw
  rowSignLaw := F.signLaw
  colProfileLaw := F.profileLaw
  colSignLaw := F.signLaw

namespace Labelling

variable (L : Labelling A)

/-- **A labelling of a nonbipartite block**: the data of the columns are those
of the rows. -/
structure Symmetric : Prop where
  word : L.colWord = L.rowWord
  index : L.colIndex = L.rowIndex
  mag : L.colMag = L.rowMag
  rep : L.colRep = L.rowRep
  base : L.colBase = L.rowBase

/-- **Steps 4, 5 and 7 on the rows**, for a nonbipartite block. -/
structure RowSpec : Prop where
  rowWord_iff : ∀ x x', L.rowWord x = L.rowWord x' ↔ SameWordRows L.K x x'
  rowAdj_iff : ∀ x x', hammingDist (L.rowWord x) (L.rowWord x') = 1 ↔ AdjacentRows L.K x x'
  rowIndex_iff : ∀ x x', L.rowIndex x = L.rowIndex x' ↔ SameCoreRows L.K L.o' x x'

variable {L}

theorem Symmetric.o_eq (hS : L.Symmetric) : L.o' = L.o := by
  unfold o o'; rw [hS.rep, hS.base]

theorem Symmetric.k_symm (hS : L.Symmetric) (hA : ∀ x y, A x y = A y x) (x y : Fin q) :
    L.K x y = L.K y x := by
  simp only [quotientTable, hS.mag, hA x y, mul_comm]

theorem Symmetric.colPhaseOf_eq (hS : L.Symmetric) (hA : ∀ x y, A x y = A y x) (y : Fin q) :
    L.colPhaseOf y = L.rowPhaseOf y := by
  unfold colPhaseOf rowPhaseOf colTwin rowTwin colGauge rowGauge
  rw [hS.o_eq, hS.index, hS.word, hS.rep, hS.k_symm hA L.o y,
    hS.k_symm hA L.o (L.rowRep (L.rowIndex y) (L.rowWord y)),
    hS.k_symm hA L.o (L.rowRep (L.rowIndex y) fun _ => false)]

theorem Symmetric.hadamardOf_symm (hS : L.Symmetric) (hA : ∀ x y, A x y = A y x)
    (a b : Fin L.order) :
    L.hadamardOf a b = L.hadamardOf b a := by
  unfold hadamardOf
  rw [hS.rep, hS.k_symm hA]

/-- **The normal form returned by the steps** on a nonbipartite block. -/
def toNormalForm [NeZero q] (hS : L.Symmetric) (hA : ∀ x y, A x y = A y x) (hC : L.ClassPass)
    (h8 : L.Step8Pass) (h9 : L.Step9Pass) : NormalForm A where
  bits := L.bits
  order := L.order
  twins := Fintype.card L.RowSlot
  order_pos := L.order_pos
  twins_pos := L.card_rowSlot_pos
  colour := hC.rowColour
  scale := L.scalar
  scale_ne_zero := L.quotient_ne_zero hC _ _
  coupling := L.coupling
  coupling_ne_zero := h8.coupling_ne_zero
  coupling_pow_four_ne_one := h8.coupling_pow_four
  hadamard := L.hadamardOf
  hadamard_isRootHadamard := h8.hadamard
  hadamard_symm := hS.hadamardOf_symm hA
  magnitude := rowMagnitudeOf (L := L)
  magnitude_reduced := reduced_of_aligned _ rowMagnitudeOf_value hC.rowAligned.ne_zero
    hC.rowAligned.reduced
  phase s a k := L.rowPhaseOf (hC.rowColour.symm (s, a, k))
  phase_root _ _ _ := L.rowPhaseOf_torsion h8 _
  entry s a k s' a' k' := by
    set x := hC.rowColour.symm (s, a, k)
    set y := hC.rowColour.symm (s', a', k')
    have hx : hC.rowColour x = (s, a, k) := Equiv.apply_symm_apply _ _
    have hy : hC.rowColour y = (s', a', k') := Equiv.apply_symm_apply _ _
    have wx := L.word_of_bitsOf ((hC.rowColour_word x).symm.trans (congrArg Prod.fst hx))
    have wy := L.word_of_bitsOf ((hC.rowColour_word y).symm.trans (congrArg Prod.fst hy))
    have ix : L.rowIndex x = a := (hC.rowColour_index x).symm.trans (congrArg (·.2.1) hx)
    have iy : L.rowIndex y = a' := (hC.rowColour_index y).symm.trans (congrArg (·.2.1) hy)
    have mx : L.rowMag x = rowMagnitudeOf (L := L) k := by rw [← hC.rowColour_mag x, hx]
    have my : L.rowMag y = rowMagnitudeOf (L := L) k' := by rw [← hC.rowColour_mag y, hy]
    rw [L.entry_of_display hC h8 x y, hS.word, hS.index, hS.mag, hS.colPhaseOf_eq hA, wx, wy,
      wordFactor_decide, ix, iy, mx, my]
  profileLaw := by
    rw [profileLaw_iff hC.rowColour, colourWord_rowColour hC, colourIndex_rowColour hC,
      colourMag_rowColour hC, colourPhase_rowColour hC]
    exact h9.rowProfile
  signLaw := by
    rw [signLaw_iff hC.rowColour, colourWord_rowColour hC, colourIndex_rowColour hC,
      colourMag_rowColour hC, colourPhase_rowColour hC]
    exact h9.rowSign

end Labelling

/-- **Soundness, nonbipartite.** -/
theorem hasNormalForm_of_steps [NeZero q] (hA : ∀ x y, A x y = A y x) (L : Labelling A)
    (hS : L.Symmetric) (hC : L.ClassPass) (h8 : L.Step8Pass) (h9 : L.Step9Pass) : HasNormalForm A :=
  ⟨L.toNormalForm hS hA hC h8 h9⟩

/-- **Completeness, nonbipartite.** If the block has a normal form, then for
every symmetric labelling found by Steps 1 to 7 and every choice of the
square roots, Steps 8 and 9 pass. -/
theorem steps_pass_of_normalForm (F : NormalForm A) (L : Labelling A) (hS : L.Symmetric)
    (hC : L.ClassPass) (hR : L.RowSpec) (hsq : ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) :
    L.Step8Pass ∧ L.Step9Pass := by
  set Fb := F.toBipartite
  set R := rowScale Fb L hC
  set R' := colScale Fb L hC
  obtain ⟨π, t, hL⟩ := exists_cube_relabel (rw Fb) L.rowWord (rw_surjective Fb) L.rowWord_surjective
    (fun x x' => (sameWordRows_quotient_iff Fb R R' x x').symm.trans (hR.rowWord_iff x x').symm)
    (fun x x' => (adjacentRows_quotient_iff Fb R R' x x').symm.trans (hR.rowAdj_iff x x').symm)
  obtain ⟨α, hα⟩ := exists_index_relabel (ri Fb) L.rowIndex (ri_surjective Fb) L.rowIndex_surjective
    (fun x x' => (sameCoreRows_quotient_iff Fb R R' L.o' x x').symm.trans
      (hR.rowIndex_iff x x').symm)
  have ρel : Relabel Fb L :=
    { perm := π, rowShift := t, colShift := t, rowIdx := α, colIdx := α
      rowWord := hL
      colWord := fun y => by rw [hS.word]; exact hL y
      rowIndex := hα
      colIndex := fun y => by rw [hS.index]; exact hα y }
  set P := presentedByOfRelabel Fb L hC ρel
  obtain ⟨⟨r1, r2⟩, ⟨c1, c2⟩⟩ := colourLaws_of_relabel Fb L hC ρel
  exact ⟨Labelling.step8Pass_of_presented P hsq, Labelling.step9Pass_of_presented P hsq r1 r2 c1 c2⟩

/-- The labelling of a normal form is symmetric and passes Steps 1 to 7. -/
theorem exists_symmetric_labelling (F : NormalForm A) :
    ∃ L : Labelling A, L.Symmetric ∧ L.ClassPass ∧ L.RowSpec ∧
      ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν := by
  set L := labellingOfForm F.toBipartite
  have hQ := quotientSpec_ofForm F.toBipartite
  exact ⟨L, ⟨rfl, rfl, rfl, rfl, rfl⟩, classPass_ofForm _,
    ⟨hQ.rowWord_iff, hQ.rowAdj_iff, hQ.rowIndex_iff⟩, coupling_sq_ofForm _⟩

/-- **The steps decide the normal form** of a nonbipartite block (Form (QR), on
the block itself): a symmetric block has a normal form exactly when the steps
succeed for some, equivalently for every, choice. -/
theorem hasNormalForm_iff_steps [NeZero q] (hA : ∀ x y, A x y = A y x) :
    HasNormalForm A ↔ ∃ L : Labelling A, L.Symmetric ∧ L.ClassPass ∧ L.RowSpec ∧
      (∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) ∧ L.Step8Pass ∧ L.Step9Pass := by
  constructor
  · rintro ⟨F⟩
    obtain ⟨L, hS, hC, hR, hsq⟩ := exists_symmetric_labelling F
    exact ⟨L, hS, hC, hR, hsq, steps_pass_of_normalForm F L hS hC hR hsq⟩
  · rintro ⟨L, hS, hC, -, -, h8, h9⟩
    exact hasNormalForm_of_steps hA L hS hC h8 h9

end SymPlGH.Paper.Procedure
