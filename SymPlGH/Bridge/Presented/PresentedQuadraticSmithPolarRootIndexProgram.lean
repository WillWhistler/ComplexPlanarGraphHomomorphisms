module

public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithPhaseTableProgram
public import SymPlGH.Complexity.Structured.ExactFiniteTagLookup
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Exact fixed-root indexing of Smith polarizations

A fixed prime-power root determines a finite table of field values.
Every physically printed polarization is searched in that table.
The optional result preserves failure when a value is not a power
of the supplied root, and a successful tag denotes the exact field
value. The root and modulus are fixed when the TM2 is constructed.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K]

noncomputable abbrev PresentedQuadraticSmithPolarRootIndexProgram.E (P : Presentation d) := P.bitEncoding
open PresentedQuadraticSmithPolarRootIndexProgram
noncomputable abbrev PresentedQuadraticSmithPolarRootIndexProgram.OE (m : ℕ) :=
  optionBitEncoding (finBitEncoding m)
noncomputable abbrev PresentedQuadraticSmithPolarRootIndexProgram.Rows (P : Presentation d) :=
  listBitEncoding (listBitEncoding (E P))
noncomputable abbrev PresentedQuadraticSmithPolarRootIndexProgram.OptionalRows (m : ℕ) :=
  listBitEncoding (listBitEncoding (OE m))
noncomputable abbrev PresentedQuadraticSmithPolarRootIndexProgram.Triple (P : Presentation d) :=
  prodBitEncoding (E P) (prodBitEncoding (E P) (E P))
noncomputable abbrev PresentedQuadraticSmithPolarRootIndexProgram.Source (P : Presentation d) :=
  prodBitEncoding (listBitEncoding (listBitEncoding natBitEncoding))
    (listBitEncoding (Triple P))

def polarRootTags (m : ℕ) :
    List (Option (Fin m)) :=
  (List.finRange m).map some

def polarRootValue (m : ℕ) (root : P.K) :
    Option (Fin m) → P.K
  | none => 0
  | some index => root ^ index.val

/-- The first canonical residue whose fixed root power equals the
input field value. Failure is explicit. -/
noncomputable def Presentation.quadraticPolarRootIndexProgram
    (m : ℕ) (root : P.K) :
    Program P.K (Option (Fin m)) (E P) (OE m) :=
  exactFiniteTagLookupProgram (E P) (OE m)
    (polarRootTags m) (polarRootValue P m root) none

/-- The root index program finds the exponent of a value as a power of the root. -/
@[simp] theorem Presentation.quadraticPolarRootIndexProgram_run
    (m : ℕ) (root value : P.K) :
    (P.quadraticPolarRootIndexProgram m root).run value =
      (polarRootTags m)[
        ((List.finRange m).map
          fun index => root ^ index.val).idxOf value
      ]?.getD none := by
  simp [quadraticPolarRootIndexProgram,
    exactFiniteTagLookupProgram_run,
    polarRootTags, polarRootValue,
    List.map_map, Function.comp_def]

/-- A successful residue is an exact field root power; this holds
even if the supplied root is not primitive. -/
theorem Presentation.quadraticPolarRootIndexProgram_some_correct
    (m : ℕ) (root value : P.K) (index : Fin m)
    (hindex : (P.quadraticPolarRootIndexProgram
      m root).run value = some index) :
    root ^ index.val = value := by
  have hmem : value ∈
      (List.finRange m).map
        (fun index => root ^ index.val) := by
    by_contra hnot
    have houtside :
        ((List.finRange m).map
          (fun index => root ^ index.val)).idxOf value =
            (List.finRange m).length := by
      simpa using List.idxOf_eq_length_iff.mpr hnot
    simp [polarRootTags, houtside] at hindex
  have hcorrect := exactFiniteTagLookupProgram_value
    (E P) (OE m) (polarRootTags m)
    (polarRootValue P m root) none value
    (by simpa [polarRootTags, polarRootValue,
      List.map_map, Function.comp_def] using hmem)
  change polarRootValue P m root
    ((P.quadraticPolarRootIndexProgram m root).run value) =
      value at hcorrect
  rw [hindex] at hcorrect
  exact hcorrect

/-- A field value has no residue precisely when it is outside the
finite root-power table. -/
theorem Presentation.quadraticPolarRootIndexProgram_none_iff
    (m : ℕ) (root value : P.K) :
    (P.quadraticPolarRootIndexProgram m root).run value = none ↔
      ∀ index : Fin m, root ^ index.val ≠ value := by
  let powers : List P.K :=
    (List.finRange m).map
      (fun index => root ^ index.val)
  have hmembership : value ∈ powers ↔
      ∃ index : Fin m, root ^ index.val = value := by
    simp [powers]
  constructor
  · intro hnone index heq
    have hmem : value ∈ powers :=
      hmembership.mpr ⟨index, heq⟩
    have hbound : powers.idxOf value <
        (List.finRange m).length := by
      simpa [powers] using
        List.idxOf_lt_length_iff.mpr hmem
    rw [P.quadraticPolarRootIndexProgram_run] at hnone
    change (polarRootTags m)[powers.idxOf value]?.getD
      none = none at hnone
    simp [polarRootTags,
      List.getElem?_eq_getElem hbound] at hnone
  · intro hnone
    have hnotmem : value ∉ powers := by
      intro hmem
      obtain ⟨index, heq⟩ := hmembership.mp hmem
      exact (hnone index) heq
    have hindex : powers.idxOf value =
        (List.finRange m).length := by
      simpa [powers] using
        List.idxOf_eq_length_iff.mpr hnotmem
    rw [P.quadraticPolarRootIndexProgram_run]
    change (polarRootTags m)[powers.idxOf value]?.getD
      none = none
    simp [polarRootTags, hindex]

/-- With a primitive root, every canonical input power returns its
unique canonical residue. -/
theorem Presentation.quadraticPolarRootIndexProgram_power
    (m : ℕ) (root : P.K)
    (hroot : IsPrimitiveRoot root m)
    (index : Fin m) :
    (P.quadraticPolarRootIndexProgram m root).run
        (root ^ index.val) = some index := by
  cases h : (P.quadraticPolarRootIndexProgram
      m root).run (root ^ index.val) with
  | none =>
      have hnone :=
        (P.quadraticPolarRootIndexProgram_none_iff
          m root (root ^ index.val)).mp h
      exact False.elim (hnone index rfl)
  | some found =>
      have hpower :=
        P.quadraticPolarRootIndexProgram_some_correct
          m root (root ^ index.val) found h
      have hvalue : found.val = index.val :=
        IsPrimitiveRoot.pow_inj hroot
          found.isLt index.isLt hpower
      cases Fin.ext hvalue
      rfl

/-- Search every cell of a physically framed field polarization
matrix in the fixed root-power table. Row boundaries are preserved. -/
noncomputable def Presentation.quadraticPolarRootRowsProgram
    (m : ℕ) (root : P.K) :
    Program (List (List P.K))
      (List (List (Option (Fin m))))
      (Rows P) (OptionalRows m) :=
  mapFramedList (mapFramedList
    (P.quadraticPolarRootIndexProgram m root))

/-- The polar root rows program replaces each entry of the rows by its root index. -/
@[simp] theorem Presentation.quadraticPolarRootRowsProgram_run
    (m : ℕ) (root : P.K) (rows : List (List P.K)) :
    (P.quadraticPolarRootRowsProgram m root).run rows =
      rows.map fun row => row.map
        (P.quadraticPolarRootIndexProgram m root).run := by
  simp [quadraticPolarRootRowsProgram]

/-- The source-paid Smith field table is followed by fixed-table
polarization indexing, with no unproved root-power assumption
embedded in the program. -/
noncomputable def Presentation.quadraticSmithPolarRootRowsProgram
    (m : ℕ) (root : P.K) :
    Program (List (List ℕ) × List (P.K × (P.K × P.K)))
      (List (List (Option (Fin m))))
      (Source P) (OptionalRows m) :=
  (P.quadraticPolarRootRowsProgram m root).comp
    P.quadraticSmithPolarRowsProgram

/-- The polar root rows program finds the root indices of the polar rows. -/
@[simp] theorem Presentation.quadraticSmithPolarRootRowsProgram_run
    (m : ℕ) (root : P.K)
    (generators : List (List ℕ))
    (triples : List (P.K × (P.K × P.K))) :
    (P.quadraticSmithPolarRootRowsProgram m root).run
        (generators, triples) =
      ((List.replicate generators.length generators.length).splitLengths
        (triples.map fun triple =>
          triple.1 / (triple.2.1 * triple.2.2))).map
        fun row => row.map
          (P.quadraticPolarRootIndexProgram m root).run := by
  simp [quadraticSmithPolarRootRowsProgram]

/-- A square of canonical residue powers is read back entrywise,
with every present tag retained. This is the direct root-power
soundness contract needed by the physical Schur machine. -/
theorem Presentation.quadraticPolarRootRowsProgram_canonical
    (m : ℕ) (root : P.K)
    (hroot : IsPrimitiveRoot root m)
    (exponents : List (List (Fin m))) :
    (P.quadraticPolarRootRowsProgram m root).run
        (exponents.map fun row =>
          row.map fun index => root ^ index.val) =
      exponents.map fun row => row.map some := by
  rw [P.quadraticPolarRootRowsProgram_run]
  simp only [List.map_map]
  apply List.map_congr_left
  intro row hrow
  simp only [Function.comp_apply, List.map_map]
  apply List.map_congr_left
  intro index hindex
  exact P.quadraticPolarRootIndexProgram_power
    m root hroot index

end SymPlGH.Statement
