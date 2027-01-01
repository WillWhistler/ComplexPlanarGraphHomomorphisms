module

public import SymPlGH.Bridge.BoundedRowBinaryCoefficientProgram
public import SymPlGH.Complexity.Structured.BoundedPositionalSplits

/-!
# Positional split rows and Finsupp antidiagonals

The costed split machine uses fixed-length binary-natural rows, while
the symbolic coefficient convolution uses `C →₀ ℕ`. The fixed finite
coordinate equivalence below identifies the two representations and
connects every accepted positional split to an antidiagonal term.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Read a positional binary-natural row as a finitely supported
exponent table in a fixed finite coordinate order. -/
noncomputable def positionalExponentFinsupp
    (row : List ℕ) : C →₀ ℕ :=
  { support := Finset.univ.filter
      (fun c => row[((Fintype.equivFin C) c).val]?.getD 0 ≠ 0)
    toFun := fun c => row[((Fintype.equivFin C) c).val]?.getD 0
    mem_support_toFun := by simp }

omit [DecidableEq C] in
/-- The positional exponent of `c` is the entry of the row at the index of `c`, or zero. -/
@[simp] theorem positionalExponentFinsupp_apply
    (row : List ℕ) (c : C) :
    positionalExponentFinsupp (C := C) row c =
      row[((Fintype.equivFin C) c).val]?.getD 0 := rfl

/-- Write any finitely supported exponent as a fixed-length positional
row. The fixed equivalence is part of the compiled palette data. -/
noncomputable def finsuppExponentRow
    (s : C →₀ ℕ) : List ℕ :=
  List.ofFn fun i : Fin (Fintype.card C) =>
    s ((Fintype.equivFin C).symm i)

omit [DecidableEq C] in
/-- The exponent row of a finitely supported function has one entry per colour. -/
@[simp] theorem finsuppExponentRow_length
    (s : C →₀ ℕ) :
    (finsuppExponentRow s).length = Fintype.card C := by
  simp [finsuppExponentRow]

omit [DecidableEq C] in
/-- Reading the exponent row back as a finitely supported function recovers it. -/
theorem positionalExponentFinsupp_finsuppExponentRow
    (s : C →₀ ℕ) :
    positionalExponentFinsupp (C := C)
      (finsuppExponentRow s) = s := by
  apply Finsupp.ext
  intro c
  simp [finsuppExponentRow,
    (Fintype.equivFin C).symm_apply_apply]

omit [DecidableEq C] in
/-- A positional row of the fixed coordinate length is recovered
exactly after conversion to a `Finsupp` exponent. -/
theorem finsuppExponentRow_positionalExponentFinsupp
    (row : List ℕ) (hlength : row.length = Fintype.card C) :
    finsuppExponentRow (positionalExponentFinsupp (C := C) row) =
      row := by
  apply List.ext_getElem
  · simpa [finsuppExponentRow] using hlength.symm
  · intro index hleft hright
    have hi : index < Fintype.card C := by
      simpa [finsuppExponentRow] using hleft
    simp [finsuppExponentRow, positionalExponentFinsupp,
      List.getElem?_eq_getElem (by omega)]

omit [DecidableEq C] in
/-- The canonical binary row of a bounded monomial is precisely the
positional row of its semantic `Finsupp` exponent. -/
theorem boundedExponentBinaryCoordinates_eq_finsuppRow
    (power : ℕ) (target : BoundedMonomialExponent C power) :
    boundedExponentBinaryCoordinates power target =
      finsuppExponentRow
        (boundedExponentFinsupp C power target) := by
  simp [boundedExponentBinaryCoordinates, finsuppExponentRow]

omit [DecidableEq C] in
/-- Every pair emitted for a canonical bounded target is an exact
`Finsupp` antidiagonal decomposition. -/
theorem boundedPositionalSplits_sound
    (power : ℕ) (target : BoundedMonomialExponent C power)
    (pair : List ℕ × List ℕ)
    (hpair : pair ∈
      (boundedPositionalSplitsProgram (Fintype.card C)).run
        (boundedExponentBinaryCoordinates power target, power)) :
    positionalExponentFinsupp (C := C) pair.1 +
        positionalExponentFinsupp (C := C) pair.2 =
      boundedExponentFinsupp C power target := by
  obtain ⟨candidate, _, hvalid, rfl⟩ :=
    (mem_boundedPositionalSplitsProgram_run_iff
      (Fintype.card C)
      (boundedExponentBinaryCoordinates power target)
      power pair).mp hpair
  obtain ⟨hlength, hcoordinate⟩ :=
    (positionalNaturalWithin_eq_true_iff
      (boundedExponentBinaryCoordinates power target)
      candidate).mp hvalid
  apply Finsupp.ext
  intro c
  let index : Fin (Fintype.card C) := (Fintype.equivFin C) c
  have hindex : index.val <
      (boundedExponentBinaryCoordinates power target).length := by
    simp [boundedExponentBinaryCoordinates]
  have hle := hcoordinate ⟨index.val, hindex⟩
  have htarget :
      (boundedExponentBinaryCoordinates power target)[index.val]? =
        some (target.1 c).val := by
    simp [boundedExponentBinaryCoordinates, index]
  have htargetValue :
      (boundedExponentBinaryCoordinates power target)[index.val]'hindex =
        (target.1 c).val := by
    have hget := List.getElem?_eq_getElem hindex
    rw [htarget] at hget
    exact Option.some.inj hget.symm
  have hrem := positionalNaturalRemainder_getElem
    (boundedExponentBinaryCoordinates power target)
    candidate index.val hindex
  have hremLookup :
      (positionalNaturalRemainder
        (boundedExponentBinaryCoordinates power target)
        candidate)[index.val]? =
          some ((target.1 c).val -
            candidate[index.val]?.getD 0) := by
    rw [List.getElem?_eq_getElem
      (by simpa [positionalNaturalRemainder_length] using hindex)]
    rw [hrem, htargetValue]
  simp only [Finsupp.add_apply,
    positionalExponentFinsupp_apply,
    boundedExponentFinsupp_apply]
  rw [hremLookup]
  have hcand : index.val < candidate.length := by omega
  rw [List.getElem?_eq_getElem hcand]
  simp only [Option.getD_some]
  have hle' : candidate[index.val] ≤ (target.1 c).val := by
    simpa [List.getElem?_eq_getElem hcand,
      htargetValue] using hle
  omega

omit [DecidableEq C] in
/-- Subtracting the canonical row of one summand from the canonical row
of its sum recovers the row of the other summand. -/
theorem positionalNaturalRemainder_finsuppRows
    (left right total : C →₀ ℕ)
    (hsum : left + right = total) :
    positionalNaturalRemainder
        (finsuppExponentRow total)
        (finsuppExponentRow left) =
      finsuppExponentRow right := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    have hcoord := congrArg
      (fun s : C →₀ ℕ =>
        s ((Fintype.equivFin C).symm ⟨index, by
          simpa [finsuppExponentRow] using hright⟩)) hsum
    simp only [Finsupp.add_apply] at hcoord
    rw [positionalNaturalRemainder_getElem
      (finsuppExponentRow total)
      (finsuppExponentRow left) index
      (by simpa [finsuppExponentRow] using hleft)]
    simp [finsuppExponentRow, List.getElem?_ofFn]
    have hi : index < Fintype.card C := by
      simpa [finsuppExponentRow] using hright
    simp [hi]
    omega

omit [DecidableEq C] in
/-- Every `Finsupp` antidiagonal term of a bounded target is printed
by the fixed-dimensional source-paid positional split machine. -/
theorem boundedPositionalSplits_complete
    (power : ℕ) (target : BoundedMonomialExponent C power)
    (left right : C →₀ ℕ)
    (hsum : left + right = boundedExponentFinsupp C power target) :
    (finsuppExponentRow left, finsuppExponentRow right) ∈
      (boundedPositionalSplitsProgram (Fintype.card C)).run
        (boundedExponentBinaryCoordinates power target, power) := by
  let total := boundedExponentFinsupp C power target
  have hleft (c : C) : left c ≤ total c := by
    have hc := congrArg (fun s : C →₀ ℕ => s c) hsum
    simp only [Finsupp.add_apply] at hc
    change left c + right c = total c at hc
    omega
  have htotal (c : C) : total c ≤ power := by
    change (target.1 c).val ≤ power
    exact Nat.le_of_lt_succ (target.1 c).isLt
  have hgrid : finsuppExponentRow left ∈
      (fixedCountVectorGrid (Fintype.card C)).run power := by
    apply fixedCountVectorGrid_mem_of_bounded
    · simp
    · intro value hmem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
      exact (hleft ((Fintype.equivFin C).symm i)).trans
        (htotal ((Fintype.equivFin C).symm i))
  have hvalid : positionalNaturalWithin
      (boundedExponentBinaryCoordinates power target)
      (finsuppExponentRow left) = true := by
    apply (positionalNaturalWithin_eq_true_iff _ _).mpr
    constructor
    · simp [boundedExponentBinaryCoordinates, finsuppExponentRow]
    · intro i
      have hi : i.val < Fintype.card C := by
        simpa [boundedExponentBinaryCoordinates] using i.isLt
      have hc := hleft ((Fintype.equivFin C).symm ⟨i.val, hi⟩)
      change left ((Fintype.equivFin C).symm ⟨i.val, hi⟩) ≤
        (target.1 ((Fintype.equivFin C).symm ⟨i.val, hi⟩)).val at hc
      simpa [boundedExponentBinaryCoordinates,
        finsuppExponentRow, List.getElem?_ofFn, hi] using hc
  have hrem : positionalNaturalRemainder
      (boundedExponentBinaryCoordinates power target)
      (finsuppExponentRow left) =
        finsuppExponentRow right := by
    rw [boundedExponentBinaryCoordinates_eq_finsuppRow]
    exact positionalNaturalRemainder_finsuppRows
      left right total hsum
  apply (mem_boundedPositionalSplitsProgram_run_iff
    (Fintype.card C)
    (boundedExponentBinaryCoordinates power target)
    power _).mpr
  exact ⟨finsuppExponentRow left, hgrid,
    hvalid, by rw [hrem]⟩

/-- Interpret both rows of a physical exponent split in the fixed
finite coordinate type. -/
noncomputable def positionalSplitToFinsupp
    (pair : List ℕ × List ℕ) :
    (C →₀ ℕ) × (C →₀ ℕ) :=
  (positionalExponentFinsupp (C := C) pair.1,
    positionalExponentFinsupp (C := C) pair.2)

/-- The distinct physical splits are exactly the symbolic Finsupp
antidiagonal of the bounded target, after coordinate conversion. -/
theorem boundedPositionalSplits_image_eq_antidiagonal
    (power : ℕ) (target : BoundedMonomialExponent C power) :
    (((boundedPositionalSplitsProgram (Fintype.card C)).run
        (boundedExponentBinaryCoordinates power target, power)).toFinset.image
      (positionalSplitToFinsupp (C := C))) =
    Finset.HasAntidiagonal.antidiagonal
      (boundedExponentFinsupp C power target) := by
  ext pair
  rw [Finset.mem_image,
    Finset.HasAntidiagonal.mem_antidiagonal]
  constructor
  · rintro ⟨rows, hrows, heq⟩
    have h := boundedPositionalSplits_sound power target rows
      (List.mem_toFinset.mp hrows)
    simpa only [positionalSplitToFinsupp] using
      (heq ▸ h)
  · intro hsum
    refine ⟨(finsuppExponentRow pair.1,
      finsuppExponentRow pair.2), ?_, ?_⟩
    · apply List.mem_toFinset.mpr
      exact boundedPositionalSplits_complete power target
        pair.1 pair.2 hsum
    · simp [positionalSplitToFinsupp,
        positionalExponentFinsupp_finsuppExponentRow]

end SymPlGH.Bridge
