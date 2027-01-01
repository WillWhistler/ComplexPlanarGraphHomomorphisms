module

public import SymPlGH.Source.Numeric.NumericFaceGaugeVariableIdsProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Source-paid physical face-gauge host scopes

The three carrier lists determine disjoint variable blocks. A face
representative, vertex representative, and physical front row determine
one local scope. Its ports are the initial face, one prefix variable
for each front-row slot, and the vertex charge, in that order.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericFaceGaugeHostScopeProgram.N := natBitEncoding
open NumericFaceGaugeHostScopeProgram
abbrev NumericFaceGaugeHostScopeProgram.LN := listBitEncoding N
abbrev NumericFaceGaugeHostScopeProgram.NN := prodBitEncoding N N
abbrev NumericFaceGaugeHostScopeProgram.LNN := listBitEncoding NN
abbrev Carriers := (List ℕ × List ℕ) × List (ℕ × ℕ)
abbrev NumericFaceGaugeHostScopeProgram.CarriersEncoding := prodBitEncoding (prodBitEncoding LN LN) LNN
abbrev NumericFaceGaugeHostScopeProgram.Port := (Carriers × ℕ) × (ℕ × ℕ)
abbrev PortEncoding :=
  prodBitEncoding (prodBitEncoding CarriersEncoding N) NN
abbrev ScopeInput := Carriers × ((ℕ × ℕ) × List ℕ)
abbrev ScopeInputEncoding :=
  prodBitEncoding CarriersEncoding (prodBitEncoding NN LN)

/-- One prefix port, using the zero-based slot index in the enumerated
physical front row. The dart payload supplies the source-paid marker. -/
noncomputable def numericFaceGaugePrefixPortProgram :
    Program Port ℕ PortEncoding N := by
  let retained : Program _ _ PortEncoding
      (prodBitEncoding CarriersEncoding N) :=
    projectFirst (prodBitEncoding CarriersEncoding N) NN
  let carriers : Program _ _ PortEncoding CarriersEncoding :=
    (projectFirst CarriersEncoding N).comp retained
  let vertex : Program _ _ PortEncoding N :=
    (projectSecond CarriersEncoding N).comp retained
  let lists : Program _ _ PortEncoding (prodBitEncoding LN LN) :=
    (projectFirst (prodBitEncoding LN LN) LNN).comp carriers
  let faces : Program _ _ PortEncoding LN :=
    (projectFirst LN LN).comp lists
  let vertices : Program _ _ PortEncoding LN :=
    (projectSecond LN LN).comp lists
  let sites : Program _ _ PortEncoding LNN :=
    (projectSecond (prodBitEncoding LN LN) LNN).comp carriers
  let indexed : Program _ _ PortEncoding NN :=
    projectSecond (prodBitEncoding CarriersEncoding N) NN
  let index : Program _ _ PortEncoding N :=
    (projectFirst N N).comp indexed
  let site : Program _ _ PortEncoding NN :=
    vertex.fanout (successor.comp index)
  exact numericFaceGaugePrefixIdProgram.comp
    (faces.fanout (vertices.fanout (site.fanout sites)))

/-- Running `numericFaceGaugePrefixPortProgram` on `(((((faces, vertices), sites), vertex), (index,
    dart)))` returns `faces.length + vertices.length + sites.idxOf (vertex, index + 1)`. -/
@[simp] theorem numericFaceGaugePrefixPortProgram_run
    (faces vertices : List ℕ) (sites : List (ℕ × ℕ))
    (vertex index dart : ℕ) :
    numericFaceGaugePrefixPortProgram.run
      (((((faces, vertices), sites), vertex), (index, dart))) =
        faces.length + vertices.length +
          sites.idxOf (vertex, index + 1) := by
  simp [numericFaceGaugePrefixPortProgram]

/-- Print the complete numeric scope from explicit source carrier lists,
the initial face representative, vertex representative and front row. -/
noncomputable def numericFaceGaugeHostScopeProgram :
    Program ScopeInput (List ℕ) ScopeInputEncoding LN := by
  let carriers : Program _ _ ScopeInputEncoding CarriersEncoding :=
    projectFirst CarriersEncoding (prodBitEncoding NN LN)
  let lists : Program _ _ ScopeInputEncoding
      (prodBitEncoding LN LN) :=
    (projectFirst (prodBitEncoding LN LN) LNN).comp carriers
  let faces : Program _ _ ScopeInputEncoding LN :=
    (projectFirst LN LN).comp lists
  let vertices : Program _ _ ScopeInputEncoding LN :=
    (projectSecond LN LN).comp lists
  let tail : Program _ _ ScopeInputEncoding
      (prodBitEncoding NN LN) :=
    projectSecond CarriersEncoding (prodBitEncoding NN LN)
  let faceVertex : Program _ _ ScopeInputEncoding NN :=
    (projectFirst NN LN).comp tail
  let face : Program _ _ ScopeInputEncoding N :=
    (projectFirst N N).comp faceVertex
  let vertex : Program _ _ ScopeInputEncoding N :=
    (projectSecond N N).comp faceVertex
  let front : Program _ _ ScopeInputEncoding LN :=
    (projectSecond NN LN).comp tail
  let initial : Program _ _ ScopeInputEncoding N :=
    numericFaceGaugeFaceIdProgram.comp (face.fanout faces)
  let charge : Program _ _ ScopeInputEncoding N :=
    numericFaceGaugeChargeIdProgram.comp
      (faces.fanout (vertex.fanout vertices))
  let indexed : Program _ _ ScopeInputEncoding
      (listBitEncoding NN) :=
    (enumerateFramedList N).comp front
  let prefixes : Program _ _ ScopeInputEncoding LN :=
    (retainedWordRow numericFaceGaugePrefixPortProgram).comp
      ((carriers.fanout vertex).fanout indexed)
  let first : Program _ _ ScopeInputEncoding LN :=
    (singletonFramedList N).comp initial
  let last : Program _ _ ScopeInputEncoding LN :=
    (singletonFramedList N).comp charge
  let head : Program _ _ ScopeInputEncoding LN :=
    (appendFramedList N).comp (first.fanout prefixes)
  exact (appendFramedList N).comp (head.fanout last)

/-- The host scope lists the face variable, the prefix variables of the front and the charge
    variable of the vertex. -/
@[simp] theorem numericFaceGaugeHostScopeProgram_run
    (faces vertices : List ℕ) (sites : List (ℕ × ℕ))
    (face vertex : ℕ) (front : List ℕ) :
    numericFaceGaugeHostScopeProgram.run
      (((faces, vertices), sites), ((face, vertex), front)) =
        [faces.idxOf face] ++
          front.mapIdx (fun index _ =>
            faces.length + vertices.length +
              sites.idxOf (vertex, index + 1)) ++
          [faces.length + vertices.idxOf vertex] := by
  simp [numericFaceGaugeHostScopeProgram,
    List.mapIdx_eq_ofFn, List.map_ofFn, Function.comp_def,
    numericFaceGaugePrefixPortProgram_run]

end SymPlGH.Source
