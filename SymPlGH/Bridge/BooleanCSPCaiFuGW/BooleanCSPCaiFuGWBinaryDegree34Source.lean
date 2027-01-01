module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFixedDegreeDirectCopy
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricSeedBoundedActual
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualCopyBoundTransport
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceAdaptiveHardness

/-!
# The degree-three/four binary hard-source boundary

Guo–Williams Theorem 2.10 permits equality vertices of arities in
any nonempty set `S`, with exceptions depending on `gcd S`. Taking
`S = {3,4}` gives gcd one and the same four equations as Theorem 2.11,
while the variable degree is bounded by four. The source hardness and
its compilation to the encoded incidence representation are still
unproved; this module states the exact encoded domain and checks its
compatibility with the fixed-copy compiler.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Classical

/-- One ordered binary symbol over the original exact coefficient
field, with no extra palette rows. -/
def caiFuGWBinarySinglePalette
    (P : Presentation 2) (matrix : Fin 2 → Fin 2 → P.K) :
    Palette P.K 2 :=
  ⟨[], [⟨2, fun bits => matrix (bits 0) (bits 1)⟩]⟩

/-- The presentation with the single binary palette of a matrix. -/
noncomputable def caiFuGWBinarySinglePresentation
    (P : Presentation 2) (matrix : Fin 2 → Fin 2 → P.K) :
    Presentation 2 :=
  P.withPalette (caiFuGWBinarySinglePalette P matrix)

/-- The singleton palette denotes literally the matrix language used
by the binary named-unary printer. -/
theorem caiFuGWBinarySingle_language
    (P : Presentation 2) (matrix : Fin 2 → Fin 2 → P.K) :
    languageOfList
      (caiFuGWBinarySinglePresentation P matrix).palette.right =
      matrixLanguage matrix := by
  simp [caiFuGWBinarySinglePresentation,
    caiFuGWBinarySinglePalette, languageOfList,
    matrixLanguage, Presentation.withPalette]
  apply Function.hfunext rfl
  intro label label' hlabel
  cases hlabel
  fin_cases label
  rfl

/-- The precise encoded planar incidence source corresponding to
equality-vertex degrees in `{3,4}`. The numeric source, cyclic order,
and physical plane certificate are retained unchanged. -/
abbrev CaiFuGWBinaryDegree34Source
    (P : Presentation 2) :=
  { input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right) //
    ∀ row ∈ (caiFuForwardIncidenceSource P input).val.left,
      row.ports.length = 3 ∨ row.ports.length = 4 }

/-- The bit encoding of `CaiFuGWBinaryDegree34Source P`. -/
noncomputable def caiFuGWBinaryDegree34SourceBitEncoding
    (P : Presentation 2) :
    SymPlGH.BitEncoding (CaiFuGWBinaryDegree34Source P) :=
  SymPlGH.BitEncoding.restrict
    (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
      (languageOfList P.palette.right))
    (fun input =>
      ∀ row ∈ (caiFuForwardIncidenceSource P input).val.left,
        row.ports.length = 3 ∨ row.ports.length = 4)

/-- The encoded `{3,4}` source enters the costed fixed-copy
compiler with bound `4`; no unbounded equality palette is needed at
this initial source stage. -/
def CaiFuGWBinaryDegree34Source.toFixedDegree
    (P : Presentation 2)
    (input : CaiFuGWBinaryDegree34Source P) :
    CaiFuFixedDegreeIncidenceSource P 4 := by
  refine ⟨input.val, ?_⟩
  intro row hrow
  rcases input.property row hrow with hthree | hfour
  · omega
  · omega

/-- The degree restriction is erased from the same complete-incidence
word and certified as the fixed-copy compiler's degree premise. -/
noncomputable def caiFuGWBinaryDegree34ToFixedDegreeProgram
    (P : Presentation 2) :
    Program (CaiFuGWBinaryDegree34Source P)
      (CaiFuFixedDegreeIncidenceSource P 4)
      (caiFuGWBinaryDegree34SourceBitEncoding P)
      (caiFuFixedDegreeIncidenceSourceBitEncoding P 4) := by
  let erased := Program.eraseSubtype
    (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
      (languageOfList P.palette.right))
    (fun input =>
      ∀ row ∈ (caiFuForwardIncidenceSource P input).val.left,
        row.ports.length = 3 ∨ row.ports.length = 4)
  exact erased.certifyOutput (by
    intro input
    exact (CaiFuGWBinaryDegree34Source.toFixedDegree P input).property)

/-- The program to the fixed-degree source keeps the underlying instance. -/
@[simp] theorem caiFuGWBinaryDegree34ToFixedDegreeProgram_run_val
    (P : Presentation 2)
    (input : CaiFuGWBinaryDegree34Source P) :
    ((caiFuGWBinaryDegree34ToFixedDegreeProgram P).run input).val =
      input.val := rfl

/-- The exact adaptive theorem-level statement still needed from
Guo–Williams/Cai–Kowalczyk for the complete-incidence encoding.
It specializes to one symmetric binary right symbol whose layers
violate all four easy equations. No such hardness proof is supplied
by the present repository. -/
def CaiFuGWBinaryDegree34EncodedHard
    (P : Presentation 2) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (StructuredAdaptiveFiniteQuery
      bitstringEncoding
      (caiFuGWBinaryDegree34SourceBitEncoding P)
      natBitEncoding (valueBitEncoding P)
      problem.count
      (fun input : CaiFuGWBinaryDegree34Source P =>
        fixedLanguageRawPlanarIncidenceCSPValue P
          (languageOfList P.palette.right) input.val))

/-- Every actual bounded-copy boundary survives interpretation in a
larger fixed copy palette, with the exact same ordered table. -/
theorem caiFuActualBoundaryValues_widenCopyBound
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    {small large n : ℕ} (colour : Fin n → Bool)
    (hle : small ≤ large)
    (table : (Fin n → Fin 2) → F)
    (hactual : table ∈ actualBoundaryValues
      (caiFuBoundedCopyPalette right small) n colour) :
    table ∈ actualBoundaryValues
      (caiFuBoundedCopyPalette right large) n colour := by
  obtain ⟨gadget, hplane, ⟨cert, hword⟩, htable⟩ :=
    (mem_actualBoundaryValues_iff
      (caiFuBoundedCopyPalette right small) n colour table).mp hactual
  let diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right small) colour :=
    ⟨gadget, hplane, cert, hword⟩
  let wide := diagram.widenCaiFuCopyBound hle
  have hwide := wide.sourceValue_mem
  have heq : wide.sourceValue = table := by
    rw [PaletteFormalBoundary.widenCaiFuCopyBound_sourceValue]
    exact htable
  rwa [heq] at hwide

end SymPlGH.Bridge
