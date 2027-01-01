module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZPlanarSignedNandLeafProgram
public import PlanarHom.LocalListRecode
public import PlanarHom.SelectedStretchMachines
public import PlanarHom.BoundedUnaryMachines
public import SymPlGH.Complexity.EncodingTransport

/-!
# Paid sample row for all signed NAND mark multiplicities

The number of queries is one more than the actual number of unary rows in
the signed source word. Each binary row index is converted to unary under
that input-paid bound before the physical leaf printer runs. The output list
keeps the same order as the Lagrange nodes `2^0, ..., 2^m`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Complexity.Structured

noncomputable abbrev SourceBits_booleanCSPCaiFuXZZPlanarSignedNandLeafRowProgram :=
  MixedCode.encoding.restrict (MixedCode.PlanarValid 1 1)

/-- The actual signed-unary row list pays for all sample indices. -/
theorem xzzSignedNandSampleBound_fp :
    FP SourceBits_booleanCSPCaiFuXZZPlanarSignedNandLeafRowProgram BitEncoding.unaryNat
      (fun source : {g : MixedCode // g.PlanarValid 1 1} =>
        source.val.unaries.length + 1) := by
  have hlength : FP SourceBits_booleanCSPCaiFuXZZPlanarSignedNandLeafRowProgram BitEncoding.unaryNat
      (fun source : {g : MixedCode // g.PlanarValid 1 1} =>
        (source.val.unaries.map Prod.fst).length) :=
    xzzSignedNandRawMarks_fp.comp
      (PlanarHom.ListUnaryLengthMachine.fp_length BitEncoding.nat)
  exact (hlength.comp
    PlanarHom.UnaryArithmeticMachines.fp_succ).congr
      (by intro source; simp)

/-- A binary sample index is capped by the physical unary source row
count, so its unary query multiplicity is always polynomially printable. -/
theorem xzzSignedNandIndexedLeafCode_fp :
    FP (SourceBits_booleanCSPCaiFuXZZPlanarSignedNandLeafRowProgram.prod BitEncoding.nat) graphCodeBits
      (fun pair : {g : MixedCode // g.PlanarValid 1 1} × ℕ =>
        xzzSignedNandLeafRawPublicCode
          (min pair.2 (pair.1.val.unaries.length + 1), pair.1)) := by
  let E := SourceBits_booleanCSPCaiFuXZZPlanarSignedNandLeafRowProgram.prod BitEncoding.nat
  have hsource : FP E SourceBits_booleanCSPCaiFuXZZPlanarSignedNandLeafRowProgram Prod.fst := fp_fst _ _
  have hindex : FP E BitEncoding.nat Prod.snd := fp_snd _ _
  have hbound : FP E BitEncoding.unaryNat
      (fun pair : {g : MixedCode // g.PlanarValid 1 1} × ℕ =>
        pair.1.val.unaries.length + 1) :=
    hsource.comp xzzSignedNandSampleBound_fp
  have hunary : FP E BitEncoding.unaryNat
      (fun pair : {g : MixedCode // g.PlanarValid 1 1} × ℕ =>
        min pair.2 (pair.1.val.unaries.length + 1)) :=
    (hbound.pair hindex).comp
      (show FP PlanarHom.BoundedUnaryMachines.inputEncoding
        BitEncoding.unaryNat (fun p : ℕ × ℕ => min p.1 p.2) from
        ⟨PlanarHom.BoundedUnaryMachines.computer⟩) |>.congr
        (by intro pair; simp [min_comm])
  exact (hunary.pair hsource).comp
    xzzSignedNandLeafRawPublicCode_fp

/-- List indices `0, ..., m` are paid by the source's `m` literal unary
rows. -/
theorem xzzSignedNandSampleIndices_fp :
    FP SourceBits_booleanCSPCaiFuXZZPlanarSignedNandLeafRowProgram BitEncoding.nat.list
      (fun source : {g : MixedCode // g.PlanarValid 1 1} =>
        List.range (source.val.unaries.length + 1)) :=
  xzzSignedNandSampleBound_fp.comp
    PlanarHom.UnaryArithmeticMachines.fp_range

/-- Complete source-paid public graph-code row, before the output list
is recoded into the local framed-list format. -/
theorem xzzSignedNandLeafRawRow_fp :
    FP SourceBits_booleanCSPCaiFuXZZPlanarSignedNandLeafRowProgram graphCodeBits.list
      (fun source : {g : MixedCode // g.PlanarValid 1 1} =>
        (List.range (source.val.unaries.length + 1)).map
          (fun index => xzzSignedNandLeafRawPublicCode (index, source))) := by
  have hinput : FP SourceBits_booleanCSPCaiFuXZZPlanarSignedNandLeafRowProgram (SourceBits_booleanCSPCaiFuXZZPlanarSignedNandLeafRowProgram.prod BitEncoding.nat.list)
      (fun source : {g : MixedCode // g.PlanarValid 1 1} =>
        (source, List.range (source.val.unaries.length + 1))) :=
    (fp_id SourceBits_booleanCSPCaiFuXZZPlanarSignedNandLeafRowProgram).pair xzzSignedNandSampleIndices_fp
  have hrow : FP (SourceBits_booleanCSPCaiFuXZZPlanarSignedNandLeafRowProgram.prod BitEncoding.nat.list)
      graphCodeBits.list
      (fun pair : {g : MixedCode // g.PlanarValid 1 1} × List ℕ =>
        pair.2.map (fun index =>
          xzzSignedNandLeafRawPublicCode
            (min index (pair.1.val.unaries.length + 1), pair.1))) :=
    PlanarHom.ListContextMachines.fp_mapWithContext
      SourceBits_booleanCSPCaiFuXZZPlanarSignedNandLeafRowProgram BitEncoding.nat graphCodeBits _
      xzzSignedNandIndexedLeafCode_fp
  apply (hinput.comp hrow).congr
  intro source
  change (List.range (source.val.unaries.length + 1)).map
      (fun index => xzzSignedNandLeafRawPublicCode
        (min index (source.val.unaries.length + 1), source)) =
      (List.range (source.val.unaries.length + 1)).map
        (fun index => xzzSignedNandLeafRawPublicCode (index, source))
  apply List.map_congr_left
  intro index hindex
  rw [Nat.min_eq_left (Nat.le_of_lt (List.mem_range.mp hindex))]

/-- Structured standard-TM2 row program with an exact local framed-list
output. The source's original unary count fixes the query count. -/
noncomputable def xzzSignedNandLeafRawRowProgram :
    Program {g : MixedCode // g.PlanarValid 1 1}
      (List PlanarCounting.Statement.GraphCode)
      SourceBits_booleanCSPCaiFuXZZPlanarSignedNandLeafRowProgram.toFinEncoding
      (SymPlGH.listBitEncoding graphCodeBits.toFinEncoding) :=
  (PlanarHom.LocalListRecode.localProgram graphCodeBits).comp
    (xzzSignedNandLeafRawRow_fp.toLocalProgram
      graphCodeBits.list.toFinEncoding (by intro _; rfl))

/-- The leaf row program lists the leaf codes for each number of attached leaves. -/
@[simp] theorem xzzSignedNandLeafRawRowProgram_run
    (source : {g : MixedCode // g.PlanarValid 1 1}) :
    xzzSignedNandLeafRawRowProgram.run source =
      List.ofFn (fun index : Fin (source.val.unaries.length + 1) =>
        (xzzMarkedLeafPublicQuery
          (xzzSignedNandPlainInput source)
          (xzzSignedNandMarks source) index.val).val) := by
  change (List.range (source.val.unaries.length + 1)).map
      (fun index => xzzSignedNandLeafRawPublicCode (index, source)) = _
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro index _
  exact xzzSignedNandLeafRawPublicProgram_typed source index.val

/-- Every query in the paid row has an intrinsic plane certificate; no
planarity decision is inserted at runtime. -/
def xzzSignedNandLeafTypedRow
    (source : {g : MixedCode // g.PlanarValid 1 1}) :
    List PlaneGraphInput :=
  List.ofFn (fun index : Fin (source.val.unaries.length + 1) =>
    xzzMarkedLeafPublicQuery
      (xzzSignedNandPlainInput source)
      (xzzSignedNandMarks source) index.val)

/-- The typed leaf row has the raw leaf row as underlying list. -/
theorem xzzSignedNandLeafTypedRow_raw
    (source : {g : MixedCode // g.PlanarValid 1 1}) :
    (xzzSignedNandLeafTypedRow source).map Subtype.val =
      xzzSignedNandLeafRawRowProgram.run source := by
  rw [xzzSignedNandLeafRawRowProgram_run]
  simp only [xzzSignedNandLeafTypedRow, List.map_ofFn,
    Function.comp_def]

/-- The exact same standard TM2 prints the proof-carrying planar query
list, since adding each plane certificate changes no bit of its graph word. -/
noncomputable def xzzSignedNandLeafTypedRowProgram :
    Program {g : MixedCode // g.PlanarValid 1 1}
      (List PlaneGraphInput)
      SourceBits_booleanCSPCaiFuXZZPlanarSignedNandLeafRowProgram.toFinEncoding
      (SymPlGH.listBitEncoding publicInputBits.toFinEncoding) := by
  let raw := xzzSignedNandLeafRawRowProgram
  have hword (source : {g : MixedCode // g.PlanarValid 1 1}) :
      (SymPlGH.listBitEncoding publicInputBits.toFinEncoding).encode
          (xzzSignedNandLeafTypedRow source) =
        (SymPlGH.listBitEncoding graphCodeBits.toFinEncoding).encode
          (raw.run source) := by
    rw [← xzzSignedNandLeafTypedRow_raw]
    exact SymPlGH.listBitEncoding_encode_map_of_encode_eq
      publicInputBits.toFinEncoding graphCodeBits.toFinEncoding
      Subtype.val (fun query =>
        (graphCodeBits_encode_plane query).symm)
      (xzzSignedNandLeafTypedRow source) |>.symm
  exact Program.ofPolytime _ _ xzzSignedNandLeafTypedRow
    (SymPlGH.Complexity.PolytimeComputable.transport_encoding
      id xzzSignedNandLeafTypedRow (by intro _; rfl)
      (by intro source; exact (hword source).symm)
      raw.polytime)

/-- The typed leaf row program computes the typed leaf row. -/
@[simp] theorem xzzSignedNandLeafTypedRowProgram_run
    (source : {g : MixedCode // g.PlanarValid 1 1}) :
    xzzSignedNandLeafTypedRowProgram.run source =
      xzzSignedNandLeafTypedRow source :=
  rfl

end SymPlGH.Bridge
