module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerRawPivot
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Costed cyclic-or-pair pivot tag on a homogeneous Gram word

The raw minimum-valuation selector supplies a unit entry `(i,j)` on
a nondegenerate homogeneous prime-power Gram. If either selected
diagonal is a unit, choose that cyclic pivot. Otherwise the selected
off-diagonal unit and two nonunit diagonals form an invertible pair
block, including at `p=2`. The tag is built by fixed residue lookup
and standard-TM2 Boolean selection.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Core

abbrev N_presentedQuadraticPrimePowerAutomaticPivot := natBitEncoding
abbrev PresentedQuadraticPrimePowerAutomaticPivot.NL := listBitEncoding N_presentedQuadraticPrimePowerAutomaticPivot
open PresentedQuadraticPrimePowerAutomaticPivot
abbrev PresentedQuadraticPrimePowerAutomaticPivot.NLL := listBitEncoding NL
abbrev PresentedQuadraticPrimePowerAutomaticPivot.Pair := prodBitEncoding N_presentedQuadraticPrimePowerAutomaticPivot N_presentedQuadraticPrimePowerAutomaticPivot
abbrev PresentedQuadraticPrimePowerAutomaticPivot.Triple := prodBitEncoding N_presentedQuadraticPrimePowerAutomaticPivot Pair
abbrev PresentedQuadraticPrimePowerAutomaticPivot.Selector := prodBitEncoding N_presentedQuadraticPrimePowerAutomaticPivot Triple
abbrev PresentedQuadraticPrimePowerAutomaticPivot.Tag :=
  prodBitEncoding boolBitEncoding Pair
abbrev BoolTriple :=
  prodBitEncoding boolBitEncoding
    (prodBitEncoding boolBitEncoding boolBitEncoding)

/-- Symmetry is a separate semantic invariant from canonical square
shape. The total optional reads make it usable at program boundaries
without dependent index proofs. -/
def PrimePowerSymmetricGramWord
    (rows : List (List ℕ)) : Prop :=
  ∀ (first second : ℕ),
    ((rows[first]?.getD [])[second]?.getD 0) =
      ((rows[second]?.getD [])[first]?.getD 0)

/-- A total fixed-modulus unit test on numeric residues. Only
canonical residues are used by the soundness theorem. -/
noncomputable def primePowerUnitResidue
    (p a : ℕ) (hp : p.Prime) (_ha : 0 < a)
    (value : ℕ) : Bool := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  classical
  exact decide (IsUnit ((value : ℕ) : ZMod (p ^ a)))

/-- The program deciding whether a residue is a unit modulo `p^a`. -/
noncomputable def primePowerUnitResidueProgram
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program ℕ Bool N_presentedQuadraticPrimePowerAutomaticPivot boolBitEncoding :=
  fixedFiniteValueTableProgram N_presentedQuadraticPrimePowerAutomaticPivot boolBitEncoding
    (List.range (p ^ a))
    (primePowerUnitResidue p a hp ha) false

/-- The unit residue program computes the unit residue test. -/
theorem primePowerUnitResidueProgram_canonical
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (value : ℕ) (hvalue : value < p ^ a) :
    (primePowerUnitResidueProgram p a hp ha).run value =
      primePowerUnitResidue p a hp ha value := by
  exact fixedFiniteValueTableProgram_mem N_presentedQuadraticPrimePowerAutomaticPivot boolBitEncoding
    (List.range (p ^ a))
    (primePowerUnitResidue p a hp ha) false
    value (List.mem_range.mpr hvalue)

/-- Boolean branch logic: a pair is required exactly when the
selected entry is off diagonal and both displayed diagonals are
nonunits. -/
noncomputable def primePowerNeedsPairProgram :
    Program (Bool × (Bool × Bool)) Bool
      BoolTriple boolBitEncoding :=
  ofFiniteDomain BoolTriple boolBitEncoding
    (fun flags =>
      !flags.1 && !flags.2.1 && !flags.2.2)

/-- The pair test requires that the candidates differ and that neither diagonal entry is a unit. -/
@[simp] theorem primePowerNeedsPairProgram_run
    (same firstUnit secondUnit : Bool) :
    primePowerNeedsPairProgram.run
        (same, (firstUnit, secondUnit)) =
      (!same && !firstUnit && !secondUnit) :=
  rfl

/-- Paid pivot tag. `true` means use the pair `(first,second)`;
`false` means use the cyclic pivot in the first position. The second
position is retained in the tag but ignored by the cyclic branch. -/
noncomputable def primePowerAutomaticPivotProgram
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program (List (List ℕ))
      (Bool × (ℕ × ℕ)) NLL Tag := by
  let source := NLL
  let selected : Program _ (ℕ × (ℕ × (ℕ × ℕ)))
      source Selector :=
    primePowerRawGramSelectProgram p a
  let position : Program _ (ℕ × (ℕ × ℕ))
      source Triple :=
    (projectSecond N_presentedQuadraticPrimePowerAutomaticPivot Triple).comp selected
  let first : Program _ ℕ source N_presentedQuadraticPrimePowerAutomaticPivot :=
    (projectFirst N_presentedQuadraticPrimePowerAutomaticPivot Pair).comp position
  let columnValue : Program _ (ℕ × ℕ)
      source Pair :=
    (projectSecond N_presentedQuadraticPrimePowerAutomaticPivot Pair).comp position
  let second : Program _ ℕ source N_presentedQuadraticPrimePowerAutomaticPivot :=
    (projectFirst N_presentedQuadraticPrimePowerAutomaticPivot N_presentedQuadraticPrimePowerAutomaticPivot).comp columnValue
  let rows : Program _ (List (List ℕ))
      source NLL := Program.identity NLL
  let firstRow : Program _ (List ℕ)
      source NL :=
    (selectFramedListGetD NL []).comp
      (first.fanout rows)
  let secondRow : Program _ (List ℕ)
      source NL :=
    (selectFramedListGetD NL []).comp
      (second.fanout rows)
  let firstDiagonal : Program _ ℕ source N_presentedQuadraticPrimePowerAutomaticPivot :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerAutomaticPivot 0).comp
      (first.fanout firstRow)
  let secondDiagonal : Program _ ℕ source N_presentedQuadraticPrimePowerAutomaticPivot :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerAutomaticPivot 0).comp
      (second.fanout secondRow)
  let firstUnit : Program _ Bool
      source boolBitEncoding :=
    (primePowerUnitResidueProgram p a hp ha).comp
      firstDiagonal
  let secondUnit : Program _ Bool
      source boolBitEncoding :=
    (primePowerUnitResidueProgram p a hp ha).comp
      secondDiagonal
  let same : Program _ Bool
      source boolBitEncoding :=
    equal.comp (first.fanout second)
  let pairFlag : Program _ Bool
      source boolBitEncoding :=
    primePowerNeedsPairProgram.comp
      (same.fanout (firstUnit.fanout secondUnit))
  let cyclicFirst : Program _ ℕ source N_presentedQuadraticPrimePowerAutomaticPivot :=
    (selectByBool N_presentedQuadraticPrimePowerAutomaticPivot).comp
      (firstUnit.fanout (first.fanout second))
  let chosenFirst : Program _ ℕ source N_presentedQuadraticPrimePowerAutomaticPivot :=
    (selectByBool N_presentedQuadraticPrimePowerAutomaticPivot).comp
      (pairFlag.fanout (first.fanout cyclicFirst))
  exact pairFlag.fanout
    (chosenFirst.fanout second)

/-- The automatic pivot program selects a unit diagonal pivot or a pair pivot. -/
@[simp] theorem primePowerAutomaticPivotProgram_run
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (rows : List (List ℕ)) :
    (primePowerAutomaticPivotProgram
      p a hp ha).run rows =
      let selected :=
        (primePowerRawGramSelectProgram p a).run rows
      let first := selected.2.1
      let second := selected.2.2.1
      let b := ((rows[first]?.getD [])[first]?.getD 0)
      let d := ((rows[second]?.getD [])[second]?.getD 0)
      let firstUnit :=
        (primePowerUnitResidueProgram
          p a hp ha).run b
      let secondUnit :=
        (primePowerUnitResidueProgram
          p a hp ha).run d
      let pairFlag :=
        !decide (first = second) &&
          !firstUnit && !secondUnit
      (pairFlag,
        (if pairFlag then first
          else if firstUnit then first else second,
         second)) := by
  simp [primePowerAutomaticPivotProgram]

/-- The automatic tag is a valid cyclic or two-generator pivot
whenever the paid entry selector has returned a physical unit. This
lemma uses only canonical homogeneous Gram shape; the determinant
premise is used separately to obtain that unit-entry witness. -/
theorem primePowerAutomaticPivotProgram_sound_of_unitEntry
    (p a width : ℕ) (hp : p.Prime) (ha : 0 < a)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      (p ^ a) width rows)
    (first : ℕ) (hfirst : first < rows.length)
    (second : ℕ)
    (hsecond : second < rows[first].length)
    (hposition :
      ((primePowerRawGramSelectProgram p a).run
        rows).2 =
          (first, (second, rows[first][second])))
    (hcross : IsUnit
      ((rows[first][second] : ℕ) : ZMod (p ^ a))) :
    (∃ pivot,
      pivot < width ∧
      (primePowerAutomaticPivotProgram
        p a hp ha).run rows =
          (false, (pivot, second)) ∧
      IsUnit
        (((rows[pivot]?.getD [])[pivot]?.getD 0 : ℕ) :
          ZMod (p ^ a))) ∨
    ((primePowerAutomaticPivotProgram
        p a hp ha).run rows =
          (true, (first, second)) ∧
      first < width ∧ second < width ∧
      first ≠ second ∧
      IsUnit
        ((((rows[first]?.getD [])[first]?.getD 0 :
            ℕ) : ZMod (p ^ a)) *
          (((rows[second]?.getD [])[second]?.getD 0 :
            ℕ) : ZMod (p ^ a)) -
          (((rows[first]?.getD [])[second]?.getD 0 :
            ℕ) : ZMod (p ^ a)) *
          (((rows[first]?.getD [])[second]?.getD 0 :
            ℕ) : ZMod (p ^ a)))) := by
  let b := ((rows[first]?.getD [])[first]?.getD 0)
  let c := ((rows[first]?.getD [])[second]?.getD 0)
  let d := ((rows[second]?.getD [])[second]?.getD 0)
  have hfirstWidth : first < width := by
    rw [← hrows.1]
    exact hfirst
  have hsecondWidth : second < width := by
    have hrowData := hrows.2 rows[first]
      (List.getElem_mem hfirst)
    rw [hrowData.1] at hsecond
    exact hsecond
  have hdiagBound (index : ℕ)
      (hindex : index < width) :
      ((rows[index]?.getD [])[index]?.getD 0) <
        p ^ a := by
    have hrow : index < rows.length := by
      rw [hrows.1]
      exact hindex
    have hdata := hrows.2 rows[index]
      (List.getElem_mem hrow)
    rw [List.getElem?_eq_getElem hrow]
    simp only [Option.getD_some]
    rw [List.getElem?_eq_getElem (by omega :
      index < rows[index].length)]
    exact hdata.2 rows[index][index]
      (List.getElem_mem (by omega :
        index < rows[index].length))
  have hb : b < p ^ a := hdiagBound first hfirstWidth
  have hd : d < p ^ a := hdiagBound second hsecondWidth
  have hc : c = rows[first][second] := by
    dsimp [c]
    rw [List.getElem?_eq_getElem hfirst]
    simp only [Option.getD_some]
    rw [List.getElem?_eq_getElem hsecond]
    rfl
  have hselectedFirst :
      ((primePowerRawGramSelectProgram p a).run rows).2.1 =
        first := congrArg Prod.fst hposition
  have hselectedSecond :
      ((primePowerRawGramSelectProgram p a).run rows).2.2.1 =
        second := congrArg (fun selected : ℕ × (ℕ × ℕ) =>
          selected.2.1) hposition
  let tagOf (firstUnit secondUnit : Bool) :
      Bool × (ℕ × ℕ) :=
    let pairFlag :=
      !decide (first = second) &&
        !firstUnit && !secondUnit
    (pairFlag,
      (if pairFlag then first
        else if firstUnit then first else second,
       second))
  have htag :
      (primePowerAutomaticPivotProgram
        p a hp ha).run rows =
        tagOf (primePowerUnitResidue p a hp ha b)
          (primePowerUnitResidue p a hp ha d) := by
    calc
      _ = tagOf
          ((primePowerUnitResidueProgram p a hp ha).run b)
          ((primePowerUnitResidueProgram p a hp ha).run d) := by
        simp only [tagOf,
          primePowerAutomaticPivotProgram_run,
          hselectedFirst, hselectedSecond, b, d]
      _ = _ := by
        rw [primePowerUnitResidueProgram_canonical
          p a hp ha b hb,
          primePowerUnitResidueProgram_canonical
            p a hp ha d hd]
  by_cases hsame : first = second
  · have hbUnit : IsUnit (b : ZMod (p ^ a)) := by
      have hcUnit : IsUnit (c : ZMod (p ^ a)) := by
        simpa only [hc] using hcross
      have hbc : b = c := by
        simp only [b, c, ← hsame]
      simpa only [hbc] using hcUnit
    left
    refine ⟨first, hfirstWidth, ?_, hbUnit⟩
    exact htag.trans (by
      simp [tagOf, hsame,
        primePowerUnitResidue, hbUnit])
  · by_cases hbUnit : IsUnit (b : ZMod (p ^ a))
    · left
      refine ⟨first, hfirstWidth, ?_, hbUnit⟩
      exact htag.trans (by
        simp [tagOf, hsame,
          primePowerUnitResidue, hbUnit])
    · by_cases hdUnit : IsUnit (d : ZMod (p ^ a))
      · left
        refine ⟨second, hsecondWidth, ?_, hdUnit⟩
        exact htag.trans (by
          simp [tagOf, hsame, primePowerUnitResidue,
            hbUnit, hdUnit])
      · right
        refine ⟨?_, hfirstWidth,
          hsecondWidth, hsame, ?_⟩
        · exact htag.trans (by
            simp [tagOf, hsame, primePowerUnitResidue,
              hbUnit, hdUnit])
        · have hcUnit : IsUnit (c : ZMod (p ^ a)) := by
            simpa only [hc] using hcross
          change IsUnit
            ((b : ZMod (p ^ a)) * d - c * c)
          exact primePower_pairGram_det_isUnit
            p a hp ha (b : ZMod (p ^ a))
            (c : ZMod (p ^ a))
            (d : ZMod (p ^ a))
            hbUnit hcUnit hdUnit

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
