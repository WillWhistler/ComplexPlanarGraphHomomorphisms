module

public import SymPlGH.Problem.HolographicRows

/-!
# Holographic invariance of a complete bipartite Holant network

Every edge has one port on each side. Reindexing independent port
colours by edge assignments turns the transformed left and right row
products into matrix kernels. Summing over the shared output colouring
then cancels the kernels. Planarity is not needed for this identity.
-/

@[expose] public section

namespace SymPlGH.Problem.Holographic

open SymPlGH.Statement
open SymPlGH.Bridge
open scoped Matrix

variable {K : Type} [Field K] {d e : ℕ}

private theorem listProdMapGet
    (rows : List (Row e)) (value : Row e → K) :
    (rows.map value).prod =
      ∏ row : Fin rows.length, value (rows.get row) := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
      have h := congrArg (fun weight : K => value row * weight) ih
      simp [Fin.prod_univ_succ, List.get_eq_getElem] at h ⊢

omit [Field K] in
private theorem rowValid_map_iff
    (side : List (Statement.Signature K d))
    (transform : Statement.Signature K d → Statement.Signature K d)
    (harity : ∀ signature, (transform signature).arity = signature.arity)
    (row : Row e) :
    row.Valid (side.map transform) ↔ row.Valid side := by
  constructor
  · rintro ⟨hlabel, hports⟩
    have hlabel' : row.label < side.length := by
      simpa using hlabel
    refine ⟨hlabel', ?_⟩
    simpa [List.get_eq_getElem, harity] using hports
  · rintro ⟨hlabel, hports⟩
    have hlabel' : row.label < (side.map transform).length := by
      simpa using hlabel
    refine ⟨hlabel', ?_⟩
    simpa [List.get_eq_getElem, harity] using hports

/-- A basis change preserves exactly which raw codes have valid signature
labels, arities, and unit incidence on both sides. -/
theorem wellFormed_palette_iff
    (A : Matrix (Fin d) (Fin d) K)
    (original : Palette K d)
    (code : RawCode) :
    code.WellFormed (palette A original) ↔
      code.WellFormed original := by
  constructor
  · rintro ⟨hleft, hright, hleftCount, hrightCount⟩
    exact ⟨(fun row hmem =>
      (rowValid_map_iff original.left (leftSignature A)
        (leftSignature_arity A) row).mp (hleft row hmem)),
      (fun row hmem =>
        (rowValid_map_iff original.right (rightSignature A)
          (rightSignature_arity A) row).mp (hright row hmem)),
      hleftCount, hrightCount⟩
  · rintro ⟨hleft, hright, hleftCount, hrightCount⟩
    exact ⟨(fun row hmem =>
      (rowValid_map_iff original.left (leftSignature A)
        (leftSignature_arity A) row).mpr (hleft row hmem)),
      (fun row hmem =>
        (rowValid_map_iff original.right (rightSignature A)
          (rightSignature_arity A) row).mpr (hright row hmem)),
      hleftCount, hrightCount⟩

/-- The transformed left-side product is the original left-side product
convolved with the matrix kernel on every edge. -/
theorem transformed_left_side
    (A : Matrix (Fin d) (Fin d) K)
    (side : List (Statement.Signature K d))
    (rows : List (Row e))
    (hvalid : ∀ row ∈ rows, row.Valid side)
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1)
    (output : Fin e → Fin d) :
    (rows.map (rowValue (side.map (leftSignature A)) output)).prod =
      ∑ input : Fin e → Fin d,
        (rows.map (rowValue side input)).prod *
          ∏ edge : Fin e, A (input edge) (output edge) := by
  classical
  rw [listProdMapGet]
  have hrow (row : Fin rows.length) :
      rowValue (side.map (leftSignature A)) output (rows.get row) =
        ∑ colour : Fin (rows.get row).ports.length → Fin d,
          rowLocalWeight side (rows.get row) colour *
            ∏ port : Fin (rows.get row).ports.length,
              A (colour port) (output (edgeAt rows ⟨row, port⟩)) := by
    exact rowValue_leftSignature A side output (rows.get row)
      (hvalid _ (List.get_mem rows row))
  simp_rw [hrow]
  rw [side_kernel_factorization rows hcount A
    (fun row => rowLocalWeight side (rows.get row)) output]
  apply Finset.sum_congr rfl
  intro input _
  congr 1
  rw [listProdMapGet]
  apply Finset.prod_congr rfl
  intro row _
  exact (rowValue_eq_rowLocalWeight side input (rows.get row)).symm

/-- The transformed right-side product uses the inverse kernel in the
opposite orientation. -/
theorem transformed_right_side
    (A : Matrix (Fin d) (Fin d) K)
    (side : List (Statement.Signature K d))
    (rows : List (Row e))
    (hvalid : ∀ row ∈ rows, row.Valid side)
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1)
    (output : Fin e → Fin d) :
    (rows.map (rowValue (side.map (rightSignature A)) output)).prod =
      ∑ input : Fin e → Fin d,
        (rows.map (rowValue side input)).prod *
          ∏ edge : Fin e, A⁻¹ (output edge) (input edge) := by
  classical
  rw [listProdMapGet]
  have hrow (row : Fin rows.length) :
      rowValue (side.map (rightSignature A)) output (rows.get row) =
        ∑ colour : Fin (rows.get row).ports.length → Fin d,
          rowLocalWeight side (rows.get row) colour *
            ∏ port : Fin (rows.get row).ports.length,
              A⁻¹ (output (edgeAt rows ⟨row, port⟩)) (colour port) := by
    exact rowValue_rightSignature A side output (rows.get row)
      (hvalid _ (List.get_mem rows row))
  simp_rw [hrow]
  rw [side_kernel_factorization rows hcount
    (fun colour out => A⁻¹ out colour)
    (fun row => rowLocalWeight side (rows.get row)) output]
  apply Finset.sum_congr rfl
  intro input _
  congr 1
  rw [listProdMapGet]
  apply Finset.prod_congr rfl
  intro row _
  exact (rowValue_eq_rowLocalWeight side input (rows.get row)).symm

/-- The two whole-edge kernels cancel after summing over the common
output assignment, independently of the vertex weights. -/
theorem network_kernel_contraction
    (A : Matrix (Fin d) (Fin d) K)
    (hunit : IsUnit A.det)
    (left right : (Fin e → Fin d) → K) :
    (∑ output : Fin e → Fin d,
      (∑ input : Fin e → Fin d,
        left input * ∏ edge : Fin e, A (input edge) (output edge)) *
      (∑ other : Fin e → Fin d,
        right other * ∏ edge : Fin e, A⁻¹ (output edge) (other edge))) =
      ∑ input : Fin e → Fin d, left input * right input := by
  classical
  calc
    _ = ∑ output : Fin e → Fin d,
          ∑ input : Fin e → Fin d,
            ∑ other : Fin e → Fin d,
              (left input * ∏ edge : Fin e,
                A (input edge) (output edge)) *
              (right other * ∏ edge : Fin e,
                A⁻¹ (output edge) (other edge)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ input : Fin e → Fin d,
          ∑ other : Fin e → Fin d,
            ∑ output : Fin e → Fin d,
              (left input * ∏ edge : Fin e,
                A (input edge) (output edge)) *
              (right other * ∏ edge : Fin e,
                A⁻¹ (output edge) (other edge)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro input _
      rw [Finset.sum_comm]
    _ = ∑ input : Fin e → Fin d,
          ∑ other : Fin e → Fin d,
            (left input * right other) *
              (∑ output : Fin e → Fin d,
                (∏ edge : Fin e, A (input edge) (output edge)) *
                (∏ edge : Fin e, A⁻¹ (output edge) (other edge))) := by
      apply Finset.sum_congr rfl
      intro input _
      apply Finset.sum_congr rfl
      intro other _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro output _
      ring
    _ = ∑ input : Fin e → Fin d,
          left input * right input := by
      simp_rw [parallel_kernel A hunit]
      simp

/-- An invertible bipartite basis change preserves the exact Holant
value of every well-formed code, including isolated and nullary rows. -/
theorem holant_palette
    (A : Matrix (Fin d) (Fin d) K)
    (hunit : IsUnit A.det)
    (original : Palette K d)
    (code : RawCode)
    (hwell : code.WellFormed original) :
    holant (palette A original) code = holant original code := by
  classical
  let leftWeight : (Fin code.edgeCount → Fin d) → K :=
    fun input => (code.left.map (rowValue original.left input)).prod
  let rightWeight : (Fin code.edgeCount → Fin d) → K :=
    fun input => (code.right.map (rowValue original.right input)).prod
  calc
    holant (palette A original) code =
        ∑ output : Fin code.edgeCount → Fin d,
          (∑ input : Fin code.edgeCount → Fin d,
            leftWeight input *
              ∏ edge : Fin code.edgeCount,
                A (input edge) (output edge)) *
          (∑ other : Fin code.edgeCount → Fin d,
            rightWeight other *
              ∏ edge : Fin code.edgeCount,
                A⁻¹ (output edge) (other edge)) := by
      unfold holant
      apply Finset.sum_congr rfl
      intro output _
      change
        (code.left.map
          (rowValue (original.left.map (leftSignature A)) output)).prod *
        (code.right.map
          (rowValue (original.right.map (rightSignature A)) output)).prod = _
      rw [transformed_left_side A original.left code.left
        hwell.1 hwell.2.2.1 output]
      rw [transformed_right_side A original.right code.right
        hwell.2.1 hwell.2.2.2 output]
    _ = ∑ input : Fin code.edgeCount → Fin d,
          leftWeight input * rightWeight input :=
      network_kernel_contraction A hunit leftWeight rightWeight
    _ = holant original code := rfl

/-- Change the fixed palette in a presentation while retaining its exact
number-field coordinates and embedding into algebraic numbers. -/
noncomputable def presentation
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K) : Presentation d :=
  { P with palette := palette A P.palette }

/-- The same planar code is a valid input for the transformed palette. -/
noncomputable def toTransformedPlaneInput
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K)
    (input : PlaneInput P) : PlaneInput (presentation P A) :=
  ⟨input.1,
    (wellFormed_palette_iff A P.palette input.1).mpr input.2.1,
    input.2.2⟩

/-- The basis change changes only the fixed signatures; encoded planar
codes and their well-formedness conditions correspond bijectively. -/
noncomputable def planeInputEquiv
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K) :
    PlaneInput P ≃ PlaneInput (presentation P A) where
  toFun := toTransformedPlaneInput P A
  invFun input :=
    ⟨input.1,
      (wellFormed_palette_iff A P.palette input.1).mp input.2.1,
      input.2.2⟩
  left_inv input := by
    apply Subtype.ext
    rfl
  right_inv input := by
    apply Subtype.ext
    rfl

/-- The transformed planar input has the same exact value. -/
theorem transformedPlaneInput_value
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K)
    (hunit : IsUnit A.det)
    (input : PlaneInput P) :
    holant (presentation P A).palette
        (toTransformedPlaneInput P A input).1 =
      holant P.palette input.1 :=
  holant_palette A hunit P.palette input.1 input.2.1

end SymPlGH.Problem.Holographic
