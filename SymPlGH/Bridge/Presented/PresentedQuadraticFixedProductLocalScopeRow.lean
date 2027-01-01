module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductLocalNetwork
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithRowAddition

/-!
# Pull a local affine equation back along a physical scope

A fixed local coset certificate uses positions in one signature's
ordered port word. The fixed-product evaluator instead consumes
common-modulus equations on the whole network's coordinate word.
This standard-TM2 conversion replaces each local position by its
physical global coordinate and preserves the sparse term list. In
particular, repeated scope coordinates remain repeated terms, whose
coefficients add in the modular equation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith

abbrev N_presentedQuadraticFixedProductLocalScopeRow := natBitEncoding
abbrev LN_presentedQuadraticFixedProductLocalScopeRow := listBitEncoding N_presentedQuadraticFixedProductLocalScopeRow
abbrev Pair_presentedQuadraticFixedProductLocalScopeRow := prodBitEncoding N_presentedQuadraticFixedProductLocalScopeRow N_presentedQuadraticFixedProductLocalScopeRow
abbrev LP_presentedQuadraticFixedProductLocalScopeRow := listBitEncoding Pair_presentedQuadraticFixedProductLocalScopeRow
abbrev Row_presentedQuadraticFixedProductLocalScopeRow := prodBitEncoding LP_presentedQuadraticFixedProductLocalScopeRow N_presentedQuadraticFixedProductLocalScopeRow
abbrev Input_presentedQuadraticFixedProductLocalScopeRow := prodBitEncoding LN_presentedQuadraticFixedProductLocalScopeRow Row_presentedQuadraticFixedProductLocalScopeRow
abbrev Rows_presentedQuadraticFixedProductLocalScopeRow := listBitEncoding Row_presentedQuadraticFixedProductLocalScopeRow

/-- Replace each local sparse term's port position by the corresponding
global coordinate. Out-of-range ports default to zero so the function
is total; the semantic theorem assumes a valid local equation. -/
def fixedProductScopeRow
    (scope : List ℕ) (row : NumericRow) : NumericRow :=
  (row.1.map fun term =>
    (scope[term.1]?.getD 0, term.2), row.2)

/-- The physical labels read in local port order, including repeated
global coordinates. -/
def fixedProductScopeLabels
    (scope labels : List ℕ) : List ℕ :=
  scope.map fun coordinate => labels[coordinate]?.getD 0

/-- Costed substitution for one physical local coefficient term. -/
noncomputable def fixedProductScopeTermProgram :
    Program (List ℕ × (ℕ × ℕ)) (ℕ × ℕ)
      (prodBitEncoding LN_presentedQuadraticFixedProductLocalScopeRow Pair_presentedQuadraticFixedProductLocalScopeRow) Pair_presentedQuadraticFixedProductLocalScopeRow := by
  let scope : Program _ (List ℕ) _ LN_presentedQuadraticFixedProductLocalScopeRow :=
    projectFirst LN_presentedQuadraticFixedProductLocalScopeRow Pair_presentedQuadraticFixedProductLocalScopeRow
  let term : Program _ (ℕ × ℕ) _ Pair_presentedQuadraticFixedProductLocalScopeRow :=
    projectSecond LN_presentedQuadraticFixedProductLocalScopeRow Pair_presentedQuadraticFixedProductLocalScopeRow
  let localPosition : Program _ ℕ _ N_presentedQuadraticFixedProductLocalScopeRow :=
    (projectFirst N_presentedQuadraticFixedProductLocalScopeRow N_presentedQuadraticFixedProductLocalScopeRow).comp term
  let coefficient : Program _ ℕ _ N_presentedQuadraticFixedProductLocalScopeRow :=
    (projectSecond N_presentedQuadraticFixedProductLocalScopeRow N_presentedQuadraticFixedProductLocalScopeRow).comp term
  let global : Program _ ℕ _ N_presentedQuadraticFixedProductLocalScopeRow :=
    (selectFramedListGetD N_presentedQuadraticFixedProductLocalScopeRow 0).comp
      (localPosition.fanout scope)
  exact global.fanout coefficient

/-- The scope term program renames the index of a term through the scope. -/
@[simp] theorem fixedProductScopeTermProgram_run
    (scope : List ℕ) (term : ℕ × ℕ) :
    fixedProductScopeTermProgram.run (scope, term) =
      (scope[term.1]?.getD 0, term.2) := by
  rfl

/-- Source-paid conversion of one complete sparse local affine row.
The physical scope frame pays for its length; the local row frame pays
for all terms, including repeated port positions. -/
noncomputable def fixedProductScopeRowProgram :
    Program (List ℕ × NumericRow) NumericRow
      Input_presentedQuadraticFixedProductLocalScopeRow Row_presentedQuadraticFixedProductLocalScopeRow := by
  let scope : Program _ (List ℕ) Input_presentedQuadraticFixedProductLocalScopeRow LN_presentedQuadraticFixedProductLocalScopeRow :=
    projectFirst LN_presentedQuadraticFixedProductLocalScopeRow Row_presentedQuadraticFixedProductLocalScopeRow
  let row : Program _ NumericRow Input_presentedQuadraticFixedProductLocalScopeRow Row_presentedQuadraticFixedProductLocalScopeRow :=
    projectSecond LN_presentedQuadraticFixedProductLocalScopeRow Row_presentedQuadraticFixedProductLocalScopeRow
  let terms : Program _ (List (ℕ × ℕ)) Input_presentedQuadraticFixedProductLocalScopeRow LP_presentedQuadraticFixedProductLocalScopeRow :=
    (projectFirst LP_presentedQuadraticFixedProductLocalScopeRow N_presentedQuadraticFixedProductLocalScopeRow).comp row
  let target : Program _ ℕ Input_presentedQuadraticFixedProductLocalScopeRow N_presentedQuadraticFixedProductLocalScopeRow :=
    (projectSecond LP_presentedQuadraticFixedProductLocalScopeRow N_presentedQuadraticFixedProductLocalScopeRow).comp row
  let globalTerms : Program _ (List (ℕ × ℕ))
      Input_presentedQuadraticFixedProductLocalScopeRow LP_presentedQuadraticFixedProductLocalScopeRow :=
    (retainedWordRow fixedProductScopeTermProgram).comp
      (scope.fanout terms)
  exact globalTerms.fanout target

/-- `fixedProductScopeRowProgram` computes `fixedProductScopeRow`. -/
@[simp] theorem fixedProductScopeRowProgram_run
    (scope : List ℕ) (row : NumericRow) :
    fixedProductScopeRowProgram.run (scope, row) =
      fixedProductScopeRow scope row := by
  rfl

/-- Every valid local coefficient lands in the declared global width
provided every scope entry does. No injectivity of the scope is
required. -/
theorem fixedProductScopeRow_valid
    (modulus width : ℕ)
    (scope : List ℕ) (row : NumericRow)
    (hscope : ∀ coordinate ∈ scope, coordinate < width)
    (hrow : RowValid modulus scope.length row) :
    RowValid modulus width
      (fixedProductScopeRow scope row) := by
  constructor
  · exact hrow.1
  · intro term hterm
    obtain ⟨localTerm, hlocal, rfl⟩ :=
      List.mem_map.mp hterm
    have hposition := (hrow.2 localTerm hlocal).1
    have hmem : scope[localTerm.1] ∈ scope :=
      List.getElem_mem hposition
    simpa [fixedProductScopeRow,
      List.getElem?_eq_getElem hposition] using
      (show scope[localTerm.1] < width ∧
        localTerm.2 < modulus from
        ⟨hscope scope[localTerm.1] hmem,
          (hrow.2 localTerm hlocal).2⟩)

/-- Pulling the local equation back along a physical scope preserves
its exact `ZMod` left side, including loops and repeated variables. -/
theorem fixedProductScopeRow_linearValue
    (modulus : ℕ) (scope labels : List ℕ)
    (row : NumericRow)
    (hrow : ∀ term ∈ row.1,
      term.1 < scope.length) :
    linearRowValue modulus labels
        (fixedProductScopeRow scope row).1 =
      linearRowValue modulus
        (fixedProductScopeLabels scope labels) row.1 := by
  unfold linearRowValue fixedProductScopeRow
    fixedProductScopeLabels
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro term hterm
  have hposition := hrow term hterm
  simp [List.getElem?_eq_getElem hposition]

/-- The checked modular equation has the same truth value before and
after physical scope substitution. Its target residue is unchanged. -/
theorem fixedProductScopeRow_equation_iff
    (modulus : ℕ) (scope labels : List ℕ)
    (row : NumericRow)
    (hrow : RowValid modulus scope.length row) :
    linearRowValue modulus labels
        (fixedProductScopeRow scope row).1 =
          (row.2 : ZMod modulus) ↔
      linearRowValue modulus
        (fixedProductScopeLabels scope labels) row.1 =
          (row.2 : ZMod modulus) := by
  rw [fixedProductScopeRow_linearValue modulus scope labels row
    (fun term hterm => (hrow.2 term hterm).1)]

/-- Every local affine equation of one signature is pulled back in
its original order. Zero-arity scopes and empty row lists are retained
literally. -/
def fixedProductScopeRows
    (scope : List ℕ) (rows : List NumericRow) :
    List NumericRow :=
  rows.map (fixedProductScopeRow scope)

/-- Standard-TM2 conversion of all local affine support equations of
one signature occurrence. The scope is retained while the framed row
list is scanned. -/
noncomputable def fixedProductScopeRowsProgram :
    Program (List ℕ × List NumericRow)
      (List NumericRow)
      (prodBitEncoding LN_presentedQuadraticFixedProductLocalScopeRow Rows_presentedQuadraticFixedProductLocalScopeRow) Rows_presentedQuadraticFixedProductLocalScopeRow :=
  retainedWordRow fixedProductScopeRowProgram

/-- `fixedProductScopeRowsProgram` computes `fixedProductScopeRows`. -/
@[simp] theorem fixedProductScopeRowsProgram_run
    (scope : List ℕ) (rows : List NumericRow) :
    fixedProductScopeRowsProgram.run (scope, rows) =
      fixedProductScopeRows scope rows :=
  rfl

/-- All printed global rows satisfy the fixed-modulus Smith solver's
range condition, even if a global coordinate appears several times in
one local scope. -/
theorem fixedProductScopeRows_systemValid
    (modulus width : ℕ) (scope : List ℕ)
    (rows : List NumericRow)
    (hmodulus : 0 < modulus)
    (hscope : ∀ coordinate ∈ scope, coordinate < width)
    (hrows : ∀ row ∈ rows,
      RowValid modulus scope.length row) :
    SystemValid modulus
      (width, fixedProductScopeRows scope rows) := by
  constructor
  · exact hmodulus
  · intro row hrow
    obtain ⟨localRow, hlocalRow, rfl⟩ :=
      List.mem_map.mp hrow
    exact fixedProductScopeRow_valid
      modulus width scope localRow hscope
      (hrows localRow hlocalRow)

/-- Under the ordinary global-label validity check, the printed
Smith support equations hold exactly when the original local affine
equations hold on labels read in physical scope order. Repeated
scope IDs are kept and are summed by the sparse equation semantics. -/
theorem fixedProductScopeRows_solution_iff
    (modulus width : ℕ) (scope labels : List ℕ)
    (rows : List NumericRow)
    (hmodulus : 0 < modulus)
    (hscope : ∀ coordinate ∈ scope, coordinate < width)
    (hrows : ∀ row ∈ rows,
      RowValid modulus scope.length row)
    (hlength : labels.length = width)
    (hlabels : ∀ label ∈ labels, label < modulus) :
    SystemSolution modulus
        (width, fixedProductScopeRows scope rows) labels ↔
      SystemSolution modulus
        (scope.length, rows)
        (fixedProductScopeLabels scope labels) := by
  have hglobalValid : SystemValid modulus
      (width, fixedProductScopeRows scope rows) :=
    fixedProductScopeRows_systemValid modulus width scope
      rows hmodulus hscope hrows
  have hlocalValid : SystemValid modulus
      (scope.length, rows) := by
    exact ⟨hmodulus, fun row hrow => hrows row hrow⟩
  have hlocalLength :
      (fixedProductScopeLabels scope labels).length =
        scope.length := by
    simp [fixedProductScopeLabels]
  have hlocalLabels :
      ∀ label ∈ fixedProductScopeLabels scope labels,
        label < modulus := by
    intro label hlabel
    obtain ⟨coordinate, hcoordinate, rfl⟩ :=
      List.mem_map.mp hlabel
    have hindex : coordinate < labels.length := by
      rw [hlength]
      exact hscope coordinate hcoordinate
    simpa [fixedProductScopeLabels,
      List.getElem?_eq_getElem hindex] using
      hlabels labels[coordinate]
        (List.getElem_mem hindex)
  rw [systemSolution_iff_linearRows,
    systemSolution_iff_linearRows]
  simp only [hglobalValid, hlocalValid, hlength,
    hlocalLength, true_and]
  constructor
  · rintro ⟨_, hglobal⟩
    refine ⟨hlocalLabels, ?_⟩
    intro row hrow
    have hprinted : fixedProductScopeRow scope row ∈
        fixedProductScopeRows scope rows :=
      List.mem_map.mpr ⟨row, hrow, rfl⟩
    exact (fixedProductScopeRow_equation_iff
      modulus scope labels row (hrows row hrow)).mp
        (hglobal _ hprinted)
  · rintro ⟨_, hlocal⟩
    refine ⟨hlabels, ?_⟩
    intro row hrow
    obtain ⟨sourceRow, hsourceRow, rfl⟩ :=
      List.mem_map.mp hrow
    exact (fixedProductScopeRow_equation_iff
      modulus scope labels sourceRow
        (hrows sourceRow hsourceRow)).mpr
          (hlocal sourceRow hsourceRow)

end SymPlGH.Bridge
