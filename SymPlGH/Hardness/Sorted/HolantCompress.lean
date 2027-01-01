module

public import SymPlGH.Hardness.Sorted.AtomAccess
public import SymPlGH.Problem.HolographicRows
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Complexity.EncodingTransport

/-!
# Compressing the left signatures of a Holant palette along a map of colours

Theorem 28.6: the atoms of the pump on the bit labels are the
compressions of the physical atoms, summed over the coordinates of the
colours in each label. Let `κ : Fin n → Fin m`. A palette on `Fin n`
whose right signatures are pulled back along `κ` from signatures on
`Fin m` has, on every well-formed code, the Holant value of the palette on
`Fin m` whose left signatures are the compressions
`y ↦ Σ_{x : κ ∘ x = y} σ x` and whose right signatures are the original ones
(`holant_compress`): every edge lies in exactly one left row and one right
row, and the right rows only read the images under `κ`. No uniformity of
the fibres is needed. Access for the palette on `Fin n` gives access for
the compressed palette by the identity on codes
(`atomPaletteAccess_of_compress`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Compress

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Reduction.Exact SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.Holographic
open scoped BigOperators Classical

variable {K : Type} [Field K] {n m e : ℕ}

/-- A left signature transported by a kernel `A` on every port. -/
def kernelSignature (A : Matrix (Fin n) (Fin m) K) (σ : Statement.Signature K n) :
    Statement.Signature K m where
  arity := σ.arity
  table output := ∑ input : Fin σ.arity → Fin n, σ.table input * ∏ p, A (input p) (output p)

/-- A signature read through `κ` on every port. -/
def pullSignature {R : Type} (κ : Fin n → Fin m) (ρ : Statement.Signature R m) :
    Statement.Signature R n where
  arity := ρ.arity
  table x := ρ.table (κ ∘ x)

/-- The kernel of `κ`. -/
def compressKernel (κ : Fin n → Fin m) : Matrix (Fin n) (Fin m) K :=
  fun x y => if κ x = y then 1 else 0

/-- The compression of a signature along `κ`. -/
abbrev compressSignature (κ : Fin n → Fin m) (σ : Statement.Signature K n) :
    Statement.Signature K m :=
  kernelSignature (compressKernel κ) σ

/-- The palette on `Fin n`: left signatures as given, right signatures pulled back. -/
def finePalette (κ : Fin n → Fin m) (left : List (Statement.Signature K n))
    (right : List (Statement.Signature K m)) : Palette K n :=
  ⟨left, right.map (pullSignature κ)⟩

/-- The palette on `Fin m`: left signatures compressed. -/
def coarsePalette (κ : Fin n → Fin m) (left : List (Statement.Signature K n))
    (right : List (Statement.Signature K m)) : Palette K m :=
  ⟨left.map (compressSignature κ), right⟩

/-- The kernel signature at a cast output sums the signature against the kernel entries. -/
theorem kernelSignature_table_cast (A : Matrix (Fin n) (Fin m) K) (σ : Statement.Signature K n)
    {ports : ℕ} (harity : ports = σ.arity) (output : Fin ports → Fin m) :
    (kernelSignature A σ).table (fun port => output (Fin.cast harity.symm port)) =
      ∑ input : Fin ports → Fin n,
        σ.table (fun port => input (Fin.cast harity.symm port)) *
          ∏ port : Fin ports, A (input port) (output port) := by
  cases σ with
  | mk arity table =>
      cases harity
      simp [kernelSignature]

/-- Equal signatures have the same table under compatible casts of their ports. -/
theorem signatureTable_cast_congr' {d : ℕ} (first second : Statement.Signature K d)
    (heq : first = second) {ports : ℕ} (hfirst : ports = first.arity)
    (hsecond : ports = second.arity) (output : Fin ports → Fin d) :
    first.table (fun port => output (Fin.cast hfirst.symm port)) =
      second.table (fun port => output (Fin.cast hsecond.symm port)) := by
  cases heq
  rfl

/-- A transported left row is the sum over colours on its own ports. -/
theorem rowValue_kernelSignature (A : Matrix (Fin n) (Fin m) K)
    (side : List (Statement.Signature K n)) (assignment : Fin e → Fin m) (row : Row e)
    (hvalid : row.Valid side) :
    rowValue (side.map (kernelSignature A)) assignment row =
      ∑ colour : Fin row.ports.length → Fin n,
        rowLocalWeight side row colour *
          ∏ port : Fin row.ports.length, A (colour port) (assignment (row.ports.get port)) := by
  obtain ⟨hlabel, harity⟩ := hvalid
  let σ := side.get ⟨row.label, hlabel⟩
  have hlabel' : row.label < (side.map (kernelSignature A)).length := by simpa using hlabel
  have hget : (side.map (kernelSignature A)).get ⟨row.label, hlabel'⟩ = kernelSignature A σ := by
    simp [σ, List.get_eq_getElem]
  have harity' : row.ports.length =
      ((side.map (kernelSignature A)).get ⟨row.label, hlabel'⟩).arity := by
    simpa [hget, σ, kernelSignature] using harity
  let output : Fin row.ports.length → Fin m := fun port => assignment (row.ports.get port)
  have hrow : rowValue (side.map (kernelSignature A)) assignment row =
      (kernelSignature A σ).table (fun port => output (Fin.cast harity.symm port)) := by
    calc
      rowValue (side.map (kernelSignature A)) assignment row =
          ((side.map (kernelSignature A)).get ⟨row.label, hlabel'⟩).table
            (fun port => output (Fin.cast harity'.symm port)) := by
        unfold rowValue
        simp only [hlabel', harity', ↓reduceDIte]
        rfl
      _ = _ := signatureTable_cast_congr' _ _ hget harity'
        (harity : row.ports.length = (kernelSignature A σ).arity) output
  rw [hrow, kernelSignature_table_cast A σ harity output]
  apply Finset.sum_congr rfl
  intro colour _
  have hweight : rowLocalWeight side row colour =
      σ.table (fun port => colour (Fin.cast harity.symm port)) := by
    unfold rowLocalWeight
    simp [hlabel, harity, σ]
  rw [hweight]

/-- Row-local kernel sums with a rectangular kernel are one sum over edge
assignments. -/
theorem side_kernel_factorization' (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1)
    (kernel : Fin n → Fin m → K)
    (weight : ∀ row : Fin rows.length, (Fin (rows.get row).ports.length → Fin n) → K)
    (output : Fin e → Fin m) :
    (∏ row : Fin rows.length,
      ∑ colour : Fin (rows.get row).ports.length → Fin n,
        weight row colour *
          ∏ port : Fin (rows.get row).ports.length,
            kernel (colour port) (output (edgeAt rows ⟨row, port⟩))) =
      ∑ assignment : Fin e → Fin n,
        (∏ row : Fin rows.length, weight row (fun port => assignment (edgeAt rows ⟨row, port⟩))) *
          ∏ edge : Fin e, kernel (assignment edge) (output edge) := by
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (sideAssignmentsEquiv rows hcount)
  intro choices
  let assignment := (sideAssignmentsEquiv rows hcount) choices
  have hlocal (row : Fin rows.length) (port : Fin (rows.get row).ports.length) :
      choices row port = assignment (edgeAt rows ⟨row, port⟩) := by
    have h := congrArg (fun choices => choices row port)
      ((sideAssignmentsEquiv rows hcount).symm_apply_apply choices)
    rw [sideAssignmentsEquiv_symm_apply] at h
    exact h.symm
  change (∏ row : Fin rows.length,
      weight row (choices row) *
        ∏ port : Fin (rows.get row).ports.length,
          kernel (choices row port) (output (edgeAt rows ⟨row, port⟩))) =
      (∏ row : Fin rows.length, weight row (fun port => assignment (edgeAt rows ⟨row, port⟩))) *
        ∏ edge : Fin e, kernel (assignment edge) (output edge)
  rw [Finset.prod_mul_distrib]
  congr 1
  · apply Finset.prod_congr rfl
    intro row _
    congr 1
    funext port
    exact hlocal row port
  · calc
      (∏ row : Fin rows.length,
        ∏ port : Fin (rows.get row).ports.length,
          kernel (choices row port) (output (edgeAt rows ⟨row, port⟩))) =
          ∏ position : RowPort rows,
            kernel (choices position.1 position.2) (output (edgeAt rows position)) := by
        rw [Fintype.prod_sigma]
      _ = ∏ edge : Fin e, kernel (assignment edge) (output edge) := by
        apply Fintype.prod_equiv (sidePortEquiv rows hcount)
        intro position
        change kernel (choices position.1 position.2) (output (edgeAt rows position)) =
          kernel (assignment (edgeAt rows position)) (output (edgeAt rows position))
        rw [hlocal]

/-- A product over a mapped row list is the product over its indices. -/
theorem list_prod_map_get' (rows : List (Row e)) (value : Row e → K) :
    (rows.map value).prod = ∏ row : Fin rows.length, value (rows.get row) := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
      have h := congrArg (fun weight : K => value row * weight) ih
      simp [Fin.prod_univ_succ, List.get_eq_getElem] at h ⊢

/-- The transported left product is the original left product convolved
with the kernel on every edge. -/
theorem transported_left_side (A : Matrix (Fin n) (Fin m) K) (side : List (Statement.Signature K n))
    (rows : List (Row e)) (hvalid : ∀ row ∈ rows, row.Valid side)
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1) (output : Fin e → Fin m) :
    (rows.map (rowValue (side.map (kernelSignature A)) output)).prod =
      ∑ input : Fin e → Fin n,
        (rows.map (rowValue side input)).prod * ∏ edge : Fin e, A (input edge) (output edge) := by
  rw [list_prod_map_get']
  have hrow (row : Fin rows.length) :
      rowValue (side.map (kernelSignature A)) output (rows.get row) =
        ∑ colour : Fin (rows.get row).ports.length → Fin n,
          rowLocalWeight side (rows.get row) colour *
            ∏ port : Fin (rows.get row).ports.length,
              A (colour port) (output (edgeAt rows ⟨row, port⟩)) :=
    rowValue_kernelSignature A side output (rows.get row) (hvalid _ (List.get_mem rows row))
  simp_rw [hrow]
  rw [side_kernel_factorization' rows hcount A (fun row => rowLocalWeight side (rows.get row)) output]
  apply Finset.sum_congr rfl
  intro input _
  congr 1
  rw [list_prod_map_get']
  apply Finset.prod_congr rfl
  intro row _
  exact (rowValue_eq_rowLocalWeight side input (rows.get row)).symm

/-- A row of label `k + 1` over `σ :: side` has the value of the row of label `k` over `side`. -/
theorem rowValue_cons_succ' {R : Type} [CommSemiring R] {d : ℕ} (σ : Statement.Signature R d)
    (side : List (Statement.Signature R d)) (assignment : Fin e → Fin d) (label : ℕ)
    (ports : List (Fin e)) :
    rowValue (σ :: side) assignment ⟨label + 1, ports⟩ = rowValue side assignment ⟨label, ports⟩ := by
  simp [rowValue, List.get_eq_getElem, List.getElem_cons_succ]

/-- A row value over the pullback palette is the row value at the mapped colours. -/
theorem rowValue_pull {R : Type} [CommSemiring R] (κ : Fin n → Fin m)
    (side : List (Statement.Signature R m)) (assignment : Fin e → Fin n) (row : Row e) :
    rowValue (side.map (pullSignature κ)) assignment row = rowValue side (κ ∘ assignment) row := by
  induction side generalizing row with
  | nil => simp [rowValue]
  | cons σ side ih =>
      cases row with
      | mk label ports =>
          cases label with
          | zero =>
              cases σ with
              | mk arity table =>
                  by_cases h : ports.length = arity
                  · simp [rowValue, pullSignature, h, List.get_eq_getElem, List.getElem_cons_zero]
                    rfl
                  · simp [rowValue, pullSignature, h, List.get_eq_getElem, List.getElem_cons_zero]
          | succ label =>
              simpa only [List.map_cons, rowValue_cons_succ'] using ih ⟨label, ports⟩

/-- Row values over the pullback palette are row values at the mapped colours. -/
theorem rowValue_pull_fun {R : Type} [CommSemiring R] (κ : Fin n → Fin m)
    (side : List (Statement.Signature R m)) (assignment : Fin e → Fin n) :
    rowValue (side.map (pullSignature κ)) assignment = rowValue side (κ ∘ assignment) :=
  funext (rowValue_pull κ side assignment)

/-- A row is valid over a transformed side exactly when it is valid over the original side, when
    the transform keeps arities. -/
theorem rowValid_map_iff' {d d' : ℕ} (side : List (Statement.Signature K d))
    (transform : Statement.Signature K d → Statement.Signature K d')
    (harity : ∀ σ, (transform σ).arity = σ.arity) (row : Row e) :
    row.Valid (side.map transform) ↔ row.Valid side := by
  constructor
  · rintro ⟨hlabel, hports⟩
    exact ⟨by simpa using hlabel, by simpa [List.get_eq_getElem, harity] using hports⟩
  · rintro ⟨hlabel, hports⟩
    exact ⟨by simpa using hlabel, by simpa [List.get_eq_getElem, harity] using hports⟩

/-- A code is well formed over the fine palette exactly when it is well formed over the coarse
    palette. -/
theorem wellFormed_fine_iff (κ : Fin n → Fin m) (left : List (Statement.Signature K n))
    (right : List (Statement.Signature K m)) (code : RawCode) :
    code.WellFormed (finePalette κ left right) ↔ code.WellFormed (coarsePalette κ left right) := by
  constructor
  · rintro ⟨hl, hr, hlc, hrc⟩
    refine ⟨fun row hrow => ?_, fun row hrow => ?_, hlc, hrc⟩
    · exact (rowValid_map_iff' left (compressSignature κ) (fun _ => rfl) row).mpr (hl row hrow)
    · exact (rowValid_map_iff' right (pullSignature κ) (fun _ => rfl) row).mp (hr row hrow)
  · rintro ⟨hl, hr, hlc, hrc⟩
    refine ⟨fun row hrow => ?_, fun row hrow => ?_, hlc, hrc⟩
    · exact (rowValid_map_iff' left (compressSignature κ) (fun _ => rfl) row).mp (hl row hrow)
    · exact (rowValid_map_iff' right (pullSignature κ) (fun _ => rfl) row).mpr (hr row hrow)

/-- **Compression of the left signatures** (Theorem 28.6): the palette on
`Fin n` with the right signatures pulled back along `κ` and the palette on
`Fin m` with the left signatures compressed have the same Holant value on
every well-formed code. -/
theorem holant_compress (κ : Fin n → Fin m) (left : List (Statement.Signature K n))
    (right : List (Statement.Signature K m)) (code : RawCode)
    (hwell : code.WellFormed (finePalette κ left right)) :
    holant (coarsePalette κ left right) code = holant (finePalette κ left right) code := by
  obtain ⟨hl, -, hlc, -⟩ := hwell
  unfold holant
  simp only [coarsePalette, finePalette]
  simp_rw [transported_left_side (compressKernel κ) left code.left hl hlc]
  simp_rw [rowValue_pull_fun]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun input _ => ?_
  rw [Finset.sum_eq_single (κ ∘ input)]
  · have : (∏ edge : Fin code.edgeCount, compressKernel κ (input edge) ((κ ∘ input) edge) : K) = 1 :=
      Finset.prod_eq_one fun edge _ => by
        show (if κ (input edge) = κ (input edge) then (1 : K) else 0) = 1
        simp
    rw [this, mul_one]
  · intro output _ hne
    obtain ⟨edge, hedge⟩ : ∃ edge, κ (input edge) ≠ output edge := by
      by_contra hcon
      push Not at hcon
      exact hne (funext fun edge => (hcon edge).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ edge) (by
        show (if κ (input edge) = output edge then (1 : K) else 0) = 0
        simp [hedge]),
      mul_zero, zero_mul]
  · simp

/-- The presentation on `Fin n` with the fine palette. -/
def finePresentation (P : Presentation m) (κ : Fin n → Fin m)
    (left : List (Statement.Signature P.K n)) (hright : List (Statement.Signature P.K m))
    : Presentation n where
  K := P.K
  field := P.field
  algebra := P.algebra
  dimension := P.dimension
  coordinates := P.coordinates
  intoQbar := P.intoQbar
  palette := finePalette κ left hright

/-- **Access passes to the compressed palette** by the identity on codes. -/
theorem atomPaletteAccess_of_compress {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (P : Presentation m) (κ : Fin n → Fin m) (left : List (Statement.Signature P.K n))
    (hP : P.palette = coarsePalette κ left P.palette.right)
    (access : AtomPaletteAccess host (finePresentation P κ left P.palette.right)) :
    AtomPaletteAccess host P := by
  obtain ⟨query⟩ := access
  let P' := finePresentation P κ left P.palette.right
  let lift : PlaneInput P → PlaneInput P' := fun input =>
    ⟨input.val, ⟨(wellFormed_fine_iff κ left P.palette.right input.val).mpr (hP ▸ input.property.1),
      input.property.2⟩⟩
  let prog : Program (PlaneInput P) (PlaneInput P') (planeInputBitEncoding P)
      (planeInputBitEncoding P') :=
    { run := lift
      outputSize := PolynomialOutputSize.transport_encoding (rawInputEncoding := planeInputBitEncoding P)
        (rawOutputEncoding := planeInputBitEncoding P) (rawFunction := id) id lift
        (fun _ => rfl) (fun _ => rfl) (polynomialOutputSize_id (planeInputBitEncoding P))
      polytime := PolytimeComputable.transport_encoding (rawInputEncoding := planeInputBitEncoding P)
        (rawOutputEncoding := planeInputBitEncoding P) (rawFunction := id) id lift
        (fun _ => rfl) (fun _ => rfl) (identity_polytime (planeInputBitEncoding P)) }
  let pars : ProgramParsimonious (planeInputBitEncoding P) (planeInputBitEncoding P')
      (planarHolantTarget P) (planarHolantTarget P') :=
    { transformProgram := prog
      correct := fun input => by
        change holant (finePalette κ left P.palette.right) input.val = holant P.palette input.val
        exact (holant_compress κ left P.palette.right input.val (lift input).property.1).symm.trans
          (congrArg (fun pal => holant pal input.val) hP.symm) }
  exact ⟨query.comp ((ProgramRecovery.ofParsimonious (valueBitEncoding P) pars).toStructuredFiniteQuery 0)⟩

end SymPlGH.Hardness.Sorted.Compress
