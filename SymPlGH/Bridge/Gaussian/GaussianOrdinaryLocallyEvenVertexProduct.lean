module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryChartScalarProduct
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryLocallyEvenVertexPfaffian

/-!
# Multiplying locally even ordinary vertex coefficients

The zero-inclusive chart-scalar-times-Pfaffian identities give the
whole left and right vertex products. The block products retain their
public source order, so the next step can join the two shores to the
ordered direct-sum family without a hidden permutation.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian

variable {P : Presentation 2}

private theorem ordinary_locally_even_prod_of_fn_mul
    {K : Type} [CommMonoid K] {n : ℕ}
    (f g : Fin n → K) :
    (List.ofFn fun index => f index * g index).prod =
      (List.ofFn f).prod * (List.ofFn g).prod := by
  simp only [List.ofFn_eq_map]
  exact List.prod_map_mul

/-- Pfaffians of the official family blocks at all left source
vertices, with empty words and zero Pfaffians retained. -/
noncomputable def ordinaryLocallyEvenLeftVertexPfaffians
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment) : List P.K :=
  let blocks := ordinaryLocallyEvenBlockFamily
    tables signing input assignment heven
  List.ofFn fun index : Fin input.val.left.length =>
    pfaffian (blocks[index.val]'(by
      rw [ordinaryLocallyEvenBlockFamily_length]
      omega)).matrix

/-- Pfaffians at the right source vertices, which follow every left
vertex in the compiler block order. -/
noncomputable def ordinaryLocallyEvenRightVertexPfaffians
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment) : List P.K :=
  let blocks := ordinaryLocallyEvenBlockFamily
    tables signing input assignment heven
  List.ofFn fun index : Fin input.val.right.length =>
    pfaffian (blocks[input.val.left.length + index.val]'(by
      rw [ordinaryLocallyEvenBlockFamily_length]
      omega)).matrix

/-- The locally even left vertex product factors into exactly the left
chart scalar product and the left block Pfaffian product. -/
theorem ordinaryLocallyEvenLeftRow_product
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment) :
    (input.val.left.map
      (rowValue P.palette.left assignment)).prod =
      (ordinaryLeftChartScalars tables input).prod *
        (ordinaryLocallyEvenLeftVertexPfaffians
          tables signing input assignment heven).prod := by
  let rowAt : Fin input.val.left.length → P.K :=
    fun index => rowValue P.palette.left assignment
      (input.val.left.get index)
  let scalarAt : Fin input.val.left.length → P.K :=
    fun index =>
      let row := input.val.left.get index
      let hvalid := input.property.1.1 row
        (List.get_mem input.val.left index)
      (tables.left ⟨row.label, hvalid.1⟩).scalar
  let blockAt : Fin input.val.left.length → P.K :=
    fun index => pfaffian
      ((ordinaryLocallyEvenBlockFamily tables signing input
        assignment heven)[index.val]'(by
          rw [ordinaryLocallyEvenBlockFamily_length]
          omega)).matrix
  have hpoint : rowAt = fun index =>
      scalarAt index * blockAt index := by
    funext index
    simpa [rowAt, scalarAt, blockAt,
      List.get_eq_getElem] using
      (ordinaryLocallyEvenLeftRow_value_eq_vertexPfaffian
        tables signing input assignment heven
          index.val index.isLt)
  have hrows :
      input.val.left.map
        (rowValue P.palette.left assignment) =
          List.ofFn rowAt := by
    calc
      _ = ((List.finRange input.val.left.length).map
          input.val.left.get).map
            (rowValue P.palette.left assignment) := by
              rw [List.map_get_finRange]
      _ = (List.finRange input.val.left.length).map rowAt := by
        rw [List.map_map]
        rfl
      _ = List.ofFn rowAt := (List.ofFn_eq_map).symm
  rw [hrows, hpoint, ordinary_locally_even_prod_of_fn_mul]
  rfl

/-- The right shore factors analogously in its own public row order. -/
theorem ordinaryLocallyEvenRightRow_product
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment) :
    (input.val.right.map
      (rowValue P.palette.right assignment)).prod =
      (ordinaryRightChartScalars tables input).prod *
        (ordinaryLocallyEvenRightVertexPfaffians
          tables signing input assignment heven).prod := by
  let rowAt : Fin input.val.right.length → P.K :=
    fun index => rowValue P.palette.right assignment
      (input.val.right.get index)
  let scalarAt : Fin input.val.right.length → P.K :=
    fun index =>
      let row := input.val.right.get index
      let hvalid := input.property.1.2.1 row
        (List.get_mem input.val.right index)
      (tables.right ⟨row.label, hvalid.1⟩).scalar
  let blockAt : Fin input.val.right.length → P.K :=
    fun index => pfaffian
      ((ordinaryLocallyEvenBlockFamily tables signing input
        assignment heven)[input.val.left.length + index.val]'(by
          rw [ordinaryLocallyEvenBlockFamily_length]
          omega)).matrix
  have hpoint : rowAt = fun index =>
      scalarAt index * blockAt index := by
    funext index
    simpa [rowAt, scalarAt, blockAt,
      List.get_eq_getElem] using
      (ordinaryLocallyEvenRightRow_value_eq_vertexPfaffian
        tables signing input assignment heven
          index.val index.isLt)
  have hrows :
      input.val.right.map
        (rowValue P.palette.right assignment) =
          List.ofFn rowAt := by
    calc
      _ = ((List.finRange input.val.right.length).map
          input.val.right.get).map
            (rowValue P.palette.right assignment) := by
              rw [List.map_get_finRange]
      _ = (List.finRange input.val.right.length).map rowAt := by
        rw [List.map_map]
        rfl
      _ = List.ofFn rowAt := (List.ofFn_eq_map).symm
  rw [hrows, hpoint, ordinary_locally_even_prod_of_fn_mul]
  rfl

/-- The two shore products concatenate to the actual ordered
even-block family product used by the principal Pfaffian theorem. -/
theorem ordinaryLocallyEvenVertexPfaffians_product_eq_family
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment) :
    (ordinaryLocallyEvenLeftVertexPfaffians
      tables signing input assignment heven).prod *
      (ordinaryLocallyEvenRightVertexPfaffians
        tables signing input assignment heven).prod =
      ((ordinaryLocallyEvenBlockFamily
        tables signing input assignment heven).map
          fun block => pfaffian block.matrix).prod := by
  let blocks := ordinaryLocallyEvenBlockFamily
    tables signing input assignment heven
  let values := blocks.map fun block => pfaffian block.matrix
  have hlength : values.length =
      input.val.left.length + input.val.right.length := by
    simp only [values, List.length_map]
    exact ordinaryLocallyEvenBlockFamily_length
      tables signing input assignment heven
  have hleft : values.take input.val.left.length =
      ordinaryLocallyEvenLeftVertexPfaffians
        tables signing input assignment heven := by
    apply List.ext_getElem
    · simp [values, ordinaryLocallyEvenLeftVertexPfaffians,
        List.length_take, hlength]
    intro index hfirst hsecond
    simp [values, ordinaryLocallyEvenLeftVertexPfaffians, blocks]
  have hright : values.drop input.val.left.length =
      ordinaryLocallyEvenRightVertexPfaffians
        tables signing input assignment heven := by
    apply List.ext_getElem
    · simp [values, ordinaryLocallyEvenRightVertexPfaffians,
        List.length_drop, hlength]
    intro index hfirst hsecond
    simp [values, ordinaryLocallyEvenRightVertexPfaffians, blocks]
  calc
    (ordinaryLocallyEvenLeftVertexPfaffians
        tables signing input assignment heven).prod *
      (ordinaryLocallyEvenRightVertexPfaffians
        tables signing input assignment heven).prod =
        (values.take input.val.left.length).prod *
          (values.drop input.val.left.length).prod := by
        rw [hleft, hright]
    _ = (values.take input.val.left.length ++
          values.drop input.val.left.length).prod :=
      (List.prod_append).symm
    _ = values.prod := by rw [List.take_append_drop]

/-- One locally even official Holant summand is the compiler's exact
whole-palette scalar times the ordered product of its actual vertex
Pfaffians. No principal permutation sign or wire factor is folded
into this equality. -/
theorem ordinaryLocallyEvenTerm_eq_scalar_mul_blockProduct
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    (assignment : Fin input.val.edgeCount → Fin 2)
    (heven : OrdinaryLocallyEven tables input assignment) :
    (input.val.left.map
        (rowValue P.palette.left assignment)).prod *
      (input.val.right.map
        (rowValue P.palette.right assignment)).prod =
      (planeInputOrdinaryScalarProductProgram tables).run input *
        ((ordinaryLocallyEvenBlockFamily tables signing
          input assignment heven).map
            fun block => pfaffian block.matrix).prod := by
  rw [ordinaryLocallyEvenLeftRow_product
      tables signing input assignment heven,
    ordinaryLocallyEvenRightRow_product
      tables signing input assignment heven,
    ordinaryScalarProduct_eq_chartScalars tables input,
    ← ordinaryLocallyEvenVertexPfaffians_product_eq_family
      tables signing input assignment heven]
  ring

end SymPlGH.Bridge.Gaussian
