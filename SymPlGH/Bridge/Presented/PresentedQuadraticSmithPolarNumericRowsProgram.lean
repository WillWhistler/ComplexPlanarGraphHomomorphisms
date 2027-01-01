module

public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithPolarRootIndexProgram
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Finite

/-!
# Guarded numeric Gram rows from root-power tags

Every field polarization is first matched to an optional canonical
root-power residue. This machine checks that every cell matched,
then erases the finite-type proof from each residue. Failure is
returned as `none`; no out-of-table value is silently treated as
zero. The fixed modulus makes each tag conversion a finite-domain
TM2 operation.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K]

abbrev PresentedQuadraticSmithPolarNumericRowsProgram.N := natBitEncoding
open PresentedQuadraticSmithPolarNumericRowsProgram
noncomputable abbrev PresentedQuadraticSmithPolarNumericRowsProgram.OE (m : ℕ) :=
  optionBitEncoding (finBitEncoding m)
noncomputable abbrev OL (m : ℕ) :=
  listBitEncoding (OE m)
noncomputable abbrev OLL (m : ℕ) :=
  listBitEncoding (OL m)
abbrev PresentedQuadraticSmithPolarNumericRowsProgram.NL := listBitEncoding N
abbrev PresentedQuadraticSmithPolarNumericRowsProgram.NLL := listBitEncoding NL
abbrev BL_presentedQuadraticSmithPolarNumericRowsProgram := listBitEncoding boolBitEncoding
abbrev PresentedQuadraticSmithPolarNumericRowsProgram.BLL := listBitEncoding BL_presentedQuadraticSmithPolarNumericRowsProgram

/-- Erase one optional bounded residue after a separate success
check. The absent case is total but never accepted as a cell. -/
noncomputable def quadraticOptionalResidueValueProgram
    (m : ℕ) :
    Program (Option (Fin m)) ℕ (OE m) N :=
  ofFiniteDomain (OE m) N
    (fun tag => tag.elim 0 Fin.val)

/-- The optional residue program returns the residue, or zero. -/
@[simp] theorem quadraticOptionalResidueValueProgram_run
    (m : ℕ) (tag : Option (Fin m)) :
    (quadraticOptionalResidueValueProgram m).run tag =
      tag.elim 0 Fin.val := rfl

/-- A physical square of optional residue tags is accepted only
when every cell is present. -/
noncomputable def quadraticAcceptPolarRootRowsProgram
    (m : ℕ) :
    Program (List (List (Option (Fin m))))
      (Option (List (List ℕ)))
      (OLL m) (optionBitEncoding NLL) := by
  let I := OLL m
  let flags : Program _ (List (List Bool)) I BLL :=
    mapFramedList (mapFramedList
      (optionIsSome (finBitEncoding m)))
  let perRow : Program _ (List Bool) I BL_presentedQuadraticSmithPolarNumericRowsProgram :=
    (mapFramedList allBoolFramedListProgram).comp flags
  let complete : Program _ Bool I boolBitEncoding :=
    allBoolFramedListProgram.comp perRow
  let numeric : Program _ (List (List ℕ)) I NLL :=
    mapFramedList (mapFramedList
      (quadraticOptionalResidueValueProgram m))
  let present : Program _ (Option (List (List ℕ)))
      I (optionBitEncoding NLL) :=
    (optionSome NLL).comp numeric
  let absent : Program _ (Option (List (List ℕ)))
      I (optionBitEncoding NLL) :=
    constant I (optionBitEncoding NLL) none
  exact (selectByBool (optionBitEncoding NLL)).comp
    (complete.fanout (present.fanout absent))

/-- The polar root rows program accepts rows with all entries present. -/
@[simp] theorem quadraticAcceptPolarRootRowsProgram_run
    (m : ℕ) (rows : List (List (Option (Fin m)))) :
    (quadraticAcceptPolarRootRowsProgram m).run rows =
      if allBoolFramedListProgram.run
          (rows.map fun row =>
            allBoolFramedListProgram.run
              (row.map Option.isSome)) then
        some (rows.map fun row =>
          row.map fun tag => tag.elim 0 Fin.val)
      else none := by
  have hoption :
      (optionIsSome (finBitEncoding m)).run =
        (Option.isSome : Option (Fin m) → Bool) := by
    funext tag
    cases tag <;> rfl
  have hvalue :
      (quadraticOptionalResidueValueProgram m).run =
        (fun tag : Option (Fin m) => tag.elim 0 Fin.val) := by
    funext tag
    rfl
  have hrowValue :
      (mapFramedList
        (quadraticOptionalResidueValueProgram m)).run =
        (fun row : List (Option (Fin m)) =>
          row.map fun tag => tag.elim 0 Fin.val) := by
    funext row
    simp [hvalue]
  simp [quadraticAcceptPolarRootRowsProgram,
    hoption, hrowValue, List.map_map, Function.comp_def]
  rfl

/-- Compose root-power lookup and the complete-table check. The
output is a canonical numeric Gram square or explicit failure. -/
noncomputable def Presentation.quadraticSmithNumericPolarRowsProgram
    (m : ℕ) (root : P.K) :
    Program (List (List ℕ) × List (P.K × (P.K × P.K)))
      (Option (List (List ℕ)))
      (prodBitEncoding
        (listBitEncoding (listBitEncoding N))
        (listBitEncoding
          (prodBitEncoding P.bitEncoding
            (prodBitEncoding P.bitEncoding P.bitEncoding))))
      (optionBitEncoding NLL) :=
  (quadraticAcceptPolarRootRowsProgram m).comp
    (P.quadraticSmithPolarRootRowsProgram m root)

/-- The numeric polar rows program converts the polar rows to root indices. -/
@[simp] theorem Presentation.quadraticSmithNumericPolarRowsProgram_run
    (m : ℕ) (root : P.K)
    (generators : List (List ℕ))
    (triples : List (P.K × (P.K × P.K))) :
    (P.quadraticSmithNumericPolarRowsProgram m root).run
        (generators, triples) =
      (quadraticAcceptPolarRootRowsProgram m).run
        ((P.quadraticSmithPolarRootRowsProgram m root).run
          (generators, triples)) := rfl

/-- A complete canonical tag square is accepted and converted to
its natural-number residue square, including empty rows. -/
theorem quadraticAcceptPolarRootRowsProgram_canonical
    (m : ℕ) (exponents : List (List (Fin m))) :
    (quadraticAcceptPolarRootRowsProgram m).run
        (exponents.map fun row => row.map some) =
      some (exponents.map fun row => row.map Fin.val) := by
  have hrow (row : List (Fin m)) :
      allBoolFramedListProgram.run
        ((row.map some).map Option.isSome) = true := by
    apply (allBoolFramedListProgram_eq_true_iff _).mpr
    intro value hvalue
    obtain ⟨tag, htag, rfl⟩ := List.mem_map.mp hvalue
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp htag
    rfl
  have hall :
      allBoolFramedListProgram.run
        ((exponents.map fun row => row.map some).map
          (fun row =>
            allBoolFramedListProgram.run
              (row.map Option.isSome))) = true := by
    apply (allBoolFramedListProgram_eq_true_iff _).mpr
    intro value hvalue
    obtain ⟨row, hrowMem, rfl⟩ := List.mem_map.mp hvalue
    obtain ⟨sourceRow, _, rfl⟩ := List.mem_map.mp hrowMem
    exact hrow sourceRow
  rw [quadraticAcceptPolarRootRowsProgram_run]
  rw [ite_eq_left hall]
  simp [List.map_map]

/-- Canonical root-power field rows pass the complete checked
conversion and yield exactly their natural residues. -/
theorem Presentation.quadraticPolarRootRows_accept_canonical
    (m : ℕ) (root : P.K)
    (hroot : IsPrimitiveRoot root m)
    (exponents : List (List (Fin m))) :
    (quadraticAcceptPolarRootRowsProgram m).run
      ((P.quadraticPolarRootRowsProgram m root).run
        (exponents.map fun row =>
          row.map fun index => root ^ index.val)) =
      some (exponents.map fun row => row.map Fin.val) := by
  rw [P.quadraticPolarRootRowsProgram_canonical
    m root hroot exponents]
  exact quadraticAcceptPolarRootRowsProgram_canonical
    m exponents

/-- Accepted numeric rows preserve the exact physical square shape.
For a positive modulus, every output entry is a canonical residue. -/
theorem quadraticAcceptPolarRootRowsProgram_some_square
    (m width : ℕ) (hmodulus : 0 < m)
    (tags : List (List (Option (Fin m))))
    (hrows : tags.length = width)
    (hwidth : ∀ row ∈ tags, row.length = width)
    (numeric : List (List ℕ))
    (haccept : (quadraticAcceptPolarRootRowsProgram m).run
      tags = some numeric) :
    numeric.length = width ∧
      (∀ row ∈ numeric, row.length = width ∧
        ∀ value ∈ row, value < m) := by
  rw [quadraticAcceptPolarRootRowsProgram_run] at haccept
  split_ifs at haccept with hgood
  · have hnumeric : numeric = tags.map (fun row =>
        row.map fun tag => tag.elim 0 Fin.val) := by
      exact (Option.some.inj haccept).symm
    subst numeric
    constructor
    · simpa using hrows
    · intro row hrow
      obtain ⟨sourceRow, hsource, rfl⟩ :=
        List.mem_map.mp hrow
      constructor
      · simpa using hwidth sourceRow hsource
      · intro value hvalue
        obtain ⟨tag, htag, rfl⟩ :=
          List.mem_map.mp hvalue
        cases tag with
        | none => exact hmodulus
        | some index => exact index.isLt

end SymPlGH.Statement
