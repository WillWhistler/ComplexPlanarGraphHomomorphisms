module

public import SymPlGH.Problem.Twin.TwinSplitNumericCode
public import PlanarHom.RadialPottsMachinePrimitives
public import PlanarHom.FisherExpansionMachines

/-!
# Source-paid arithmetic for numeric twin-splitting addresses

The address of an edge-end package position is computed from binary
edge and position indices and one Boolean endpoint bit. Fixed package
length is hardwired into the standard polynomial-time program.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open PlanarCounting.Statement
open PlanarHom.RadialPotts.Numeric
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.ArithmeticCircuitPrimitives

abbrev TwinSplitNumericCodeMachines.N := BitEncoding.nat
open TwinSplitNumericCodeMachines
abbrev TwinSplitNumericCodeMachines.AddressInput := (N.prod N).prod BitEncoding.bool

/-- Standard TM2 arithmetic for the exact vertex number used by the
numeric mixed-code writer. -/
theorem twinNumericPort_polytime (package : TwinMomentPackage) :
    FP AddressInput N
      (fun input => twinNumericPort package
        input.1.1 input.1.2 input.2) := by
  have hedge : FP AddressInput N (fun input => input.1.1) :=
    (fp_fst (N.prod N) BitEncoding.bool).comp (fp_fst N N)
  have hposition : FP AddressInput N (fun input => input.1.2) :=
    (fp_fst (N.prod N) BitEncoding.bool).comp (fp_snd N N)
  have hside : FP AddressInput N
      (fun input => if input.2 then 1 else 0) :=
    (fp_snd (N.prod N) BitEncoding.bool).comp
      (fp_bool_unary N (fun side => if side then 1 else 0))
  have hdouble : FP AddressInput N
      (fun input => 2 * input.1.1) := by
    have h := fp_mul (fp_const AddressInput N 2) hedge
    exact h
  have hblock : FP AddressInput N
      (fun input => (if input.2 then 1 else 0) + 2 * input.1.1) :=
    fp_add hside hdouble
  have hscaled : FP AddressInput N
      (fun input => (package.evenDegrees.length + 1) *
        ((if input.2 then 1 else 0) + 2 * input.1.1)) :=
    fp_mul (fp_const AddressInput N
      (package.evenDegrees.length + 1)) hblock
  exact (fp_add hposition hscaled).congr (by
    intro input
    rfl)

/-- The complete original-edge family is emitted from the source-paid
unary edge count. -/
theorem twinNumericOriginalEdges_polytime (package : TwinMomentPackage) :
    FP BitEncoding.unaryNat
      (N.prod (N.prod N)).list
      (fun m => twinNumericOriginalEdges m package) := by
  let I := BitEncoding.unaryNat.prod N
  let E := N.prod (N.prod N)
  have hedge : FP I N (fun p => p.2) :=
    fp_snd BitEncoding.unaryNat N
  have hleft : FP I N
      (fun p => twinNumericPort package p.2 0 false) := by
    have hinput : FP I AddressInput
        (fun p => ((p.2, 0), false)) :=
      (hedge.pair (fp_const I N 0)).pair
        (fp_const I BitEncoding.bool false)
    exact hinput.comp (twinNumericPort_polytime package)
  have hright : FP I N
      (fun p => twinNumericPort package p.2 0 true) := by
    have hinput : FP I AddressInput
        (fun p => ((p.2, 0), true)) :=
      (hedge.pair (fp_const I N 0)).pair
        (fp_const I BitEncoding.bool true)
    exact hinput.comp (twinNumericPort_polytime package)
  have hitem : FP I E
      (fun p => (twinNumericPort package p.2 0 false,
        (twinNumericPort package p.2 0 true, 0))) :=
    hleft.pair (hright.pair (fp_const I N 0))
  have hmap := PlanarHom.ListContextMachines.fp_mapWithContext
    BitEncoding.unaryNat N E _ hitem
  have hrange := PlanarHom.UnaryArithmeticMachines.fp_range
  exact ((fp_id BitEncoding.unaryNat).pair hrange).comp
    hmap |>.congr (by intro m; rfl)

private abbrev SidePositionInput :=
  (N.prod BitEncoding.bool).prod N

/-- Reorder the edge, side and position fields for the address program. -/
private theorem twinNumericPortAt_polytime
    (package : TwinMomentPackage) :
    FP SidePositionInput N
      (fun input => twinNumericPort package
        input.1.1 input.2 input.1.2) := by
  have hpair := fp_fst (N.prod BitEncoding.bool) N
  have hedge : FP SidePositionInput N (fun input => input.1.1) :=
    hpair.comp (fp_fst N BitEncoding.bool)
  have hside : FP SidePositionInput BitEncoding.bool
      (fun input => input.1.2) :=
    hpair.comp (fp_snd N BitEncoding.bool)
  have hposition : FP SidePositionInput N
      (fun input => input.2) :=
    fp_snd (N.prod BitEncoding.bool) N
  exact ((hedge.pair hposition).pair hside).comp
    (twinNumericPort_polytime package)

/-- One fixed package path at every edge end, printed with resource
label one. -/
theorem twinNumericPackagePaths_polytime (package : TwinMomentPackage) :
    FP BitEncoding.unaryNat
      (N.prod (N.prod N)).list
      (fun m => twinNumericPackagePaths m package) := by
  let S := N.prod BitEncoding.bool
  let E := N.prod (N.prod N)
  have hsource : FP SidePositionInput N
      (fun p => twinNumericPort package p.1.1 p.2 p.1.2) :=
    twinNumericPortAt_polytime package
  have hposition : FP SidePositionInput N (fun p => p.2) :=
    fp_snd S N
  have hnext : FP SidePositionInput N (fun p => p.2 + 1) :=
    hposition.comp PlanarHom.BinaryArithmetic.fp_successor
  have hside : FP SidePositionInput S (fun p => p.1) :=
    fp_fst S N
  have htarget : FP SidePositionInput N
      (fun p => twinNumericPort package p.1.1 (p.2 + 1) p.1.2) := by
    exact (hside.pair hnext).comp
      (twinNumericPortAt_polytime package)
  have hitem : FP SidePositionInput E
      (fun p => (twinNumericPort package p.1.1 p.2 p.1.2,
        (twinNumericPort package p.1.1 (p.2 + 1) p.1.2, 1))) :=
    hsource.pair (htarget.pair (fp_const SidePositionInput N 1))
  have hpositions : FP S N.list
      (fun _ => List.range package.evenDegrees.length) :=
    fp_const S N.list (List.range package.evenDegrees.length)
  have honeSide : FP S E.list
      (fun p => (List.range package.evenDegrees.length).map
        (fun position =>
          (twinNumericPort package p.1 position p.2,
            (twinNumericPort package p.1 (position + 1) p.2, 1)))) := by
    have hmap := PlanarHom.ListContextMachines.fp_mapWithContext
      S N E _ hitem
    exact ((fp_id S).pair hpositions).comp hmap
  have hsides : FP N BitEncoding.bool.list
      (fun _ => [false, true]) :=
    fp_const N BitEncoding.bool.list [false, true]
  have hedge : FP (N.prod BitEncoding.bool) N (fun p => p.1) :=
    fp_fst N BitEncoding.bool
  have hsideItems : FP N (E.list).list
      (fun edge => [false, true].map (fun side =>
        (List.range package.evenDegrees.length).map
          (fun position =>
            (twinNumericPort package edge position side,
              (twinNumericPort package edge (position + 1) side, 1))))) := by
    have hmap := PlanarHom.ListContextMachines.fp_mapWithContext
      N BitEncoding.bool E.list _ honeSide
    exact ((fp_id N).pair hsides).comp hmap
  have honeEdge : FP N E.list
      (fun edge => [false, true].flatMap (fun side =>
        (List.range package.evenDegrees.length).map
          (fun position =>
            (twinNumericPort package edge position side,
              (twinNumericPort package edge (position + 1) side, 1))))) :=
    hsideItems.comp (PlanarHom.ListFlattenMachines.fp_flatten E)
  have hrange := PlanarHom.UnaryArithmeticMachines.fp_range
  have houterMap := PlanarHom.ListContextMachines.fp_mapWithContext
    BitEncoding.unaryNat N E.list
      (fun p : ℕ × ℕ =>
        [false, true].flatMap (fun side =>
          (List.range package.evenDegrees.length).map
            (fun position =>
              (twinNumericPort package p.2 position side,
                (twinNumericPort package p.2 (position + 1) side, 1)))))
      ((fp_snd BitEncoding.unaryNat N).comp honeEdge)
  exact (((fp_id BitEncoding.unaryNat).pair hrange).comp
    houterMap).comp (PlanarHom.ListFlattenMachines.fp_flatten E) |>.congr
      (by intro m; rfl)

/-- Fixed loop multiplicities are printed as separate original-matrix
edge occurrences at every edge-end package position. -/
theorem twinNumericPackageLoops_polytime (package : TwinMomentPackage) :
    FP BitEncoding.unaryNat
      (N.prod (N.prod N)).list
      (fun m => twinNumericPackageLoops m package) := by
  let S := N.prod BitEncoding.bool
  let E := N.prod (N.prod N)
  have hport : FP SidePositionInput N
      (fun p => twinNumericPort package p.1.1 p.2 p.1.2) :=
    twinNumericPortAt_polytime package
  have hitem : FP SidePositionInput E
      (fun p => (twinNumericPort package p.1.1 p.2 p.1.2,
        (twinNumericPort package p.1.1 p.2 p.1.2, 0))) :=
    hport.pair (hport.pair (fp_const SidePositionInput N 0))
  have htemplate : FP S N.list
      (fun _ => twinNumericLoopTemplate package) :=
    fp_const S N.list (twinNumericLoopTemplate package)
  have honeSide : FP S E.list
      (fun p => (twinNumericLoopTemplate package).map
        (fun position =>
          (twinNumericPort package p.1 position p.2,
            (twinNumericPort package p.1 position p.2, 0)))) := by
    have hmap := PlanarHom.ListContextMachines.fp_mapWithContext
      S N E _ hitem
    exact ((fp_id S).pair htemplate).comp hmap
  have hsides : FP N BitEncoding.bool.list
      (fun _ => [false, true]) :=
    fp_const N BitEncoding.bool.list [false, true]
  have hsideItems : FP N (E.list).list
      (fun edge => [false, true].map (fun side =>
        (twinNumericLoopTemplate package).map (fun position =>
          (twinNumericPort package edge position side,
            (twinNumericPort package edge position side, 0))))) := by
    have hmap := PlanarHom.ListContextMachines.fp_mapWithContext
      N BitEncoding.bool E.list _ honeSide
    exact ((fp_id N).pair hsides).comp hmap
  have honeEdge : FP N E.list
      (fun edge => [false, true].flatMap (fun side =>
        (twinNumericLoopTemplate package).map (fun position =>
          (twinNumericPort package edge position side,
            (twinNumericPort package edge position side, 0))))) :=
    hsideItems.comp (PlanarHom.ListFlattenMachines.fp_flatten E)
  have hrange := PlanarHom.UnaryArithmeticMachines.fp_range
  have houterMap := PlanarHom.ListContextMachines.fp_mapWithContext
    BitEncoding.unaryNat N E.list
      (fun p : ℕ × ℕ =>
        [false, true].flatMap (fun side =>
          (twinNumericLoopTemplate package).map (fun position =>
            (twinNumericPort package p.2 position side,
              (twinNumericPort package p.2 position side, 0)))))
      ((fp_snd BitEncoding.unaryNat N).comp honeEdge)
  exact (((fp_id BitEncoding.unaryNat).pair hrange).comp
    houterMap).comp (PlanarHom.ListFlattenMachines.fp_flatten E) |>.congr
      (by intro m; rfl)

private abbrev DartCode := N.prod BitEncoding.bool

/-- Place an edge-end dart at the root position of its package. -/
private theorem twinNumericRootPort_polytime
    (package : TwinMomentPackage) :
    FP DartCode N
      (fun dart => twinNumericPort package dart.1 0 dart.2) := by
  have hedge : FP DartCode N (fun dart => dart.1) :=
    fp_fst N BitEncoding.bool
  have hside : FP DartCode BitEncoding.bool (fun dart => dart.2) :=
    fp_snd N BitEncoding.bool
  exact ((hedge.pair (fp_const DartCode N 0)).pair hside).comp
    (twinNumericPort_polytime package)

/-- The computed row list prints one indicator edge between each
consecutive pair of edge ends. -/
theorem twinNumericVertexPaths_polytime (package : TwinMomentPackage) :
    FP PlanarHom.FisherCodeMachines.rowsCode
      (N.prod (N.prod N)).list
      (twinNumericVertexPaths package) := by
  let R := DartCode.list
  let I := R.prod N
  let E := N.prod (N.prod N)
  have hrow : FP I R (fun p => p.1) := fp_fst R N
  have hindex : FP I N (fun p => p.2) := fp_snd R N
  have hleftDart : FP I DartCode
      (fun p => p.1.getD p.2 (0, false)) :=
    (hrow.pair hindex).comp
      (PlanarHom.FisherCodeMachines.fp_getD DartCode (0, false))
  have hnext : FP I N (fun p => p.2 + 1) :=
    hindex.comp PlanarHom.BinaryArithmetic.fp_successor
  have hrightDart : FP I DartCode
      (fun p => p.1.getD (p.2 + 1) (0, false)) :=
    (hrow.pair hnext).comp
      (PlanarHom.FisherCodeMachines.fp_getD DartCode (0, false))
  have hleft : FP I N
      (fun p =>
        twinNumericPort package
          (p.1.getD p.2 (0, false)).1 0
          (p.1.getD p.2 (0, false)).2) :=
    hleftDart.comp (twinNumericRootPort_polytime package)
  have hright : FP I N
      (fun p =>
        twinNumericPort package
          (p.1.getD (p.2 + 1) (0, false)).1 0
          (p.1.getD (p.2 + 1) (0, false)).2) :=
    hrightDart.comp (twinNumericRootPort_polytime package)
  have hitem : FP I E
      (fun p =>
        (twinNumericPort package
            (p.1.getD p.2 (0, false)).1 0
            (p.1.getD p.2 (0, false)).2,
          (twinNumericPort package
              (p.1.getD (p.2 + 1) (0, false)).1 0
              (p.1.getD (p.2 + 1) (0, false)).2, 2))) :=
    hleft.pair (hright.pair (fp_const I N 2))
  have hcount : FP R BitEncoding.unaryNat
      (fun row => row.length - 1) :=
    (PlanarHom.ListUnaryLengthMachine.fp_length DartCode).comp
      PlanarHom.UnaryArithmeticMachines.fp_pred
  have hrange : FP R N.list
      (fun row => List.range (row.length - 1)) :=
    hcount.comp PlanarHom.UnaryArithmeticMachines.fp_range
  have honeRow : FP R E.list
      (fun row => (List.range (row.length - 1)).map
        (fun i =>
          let a := row.getD i (0, false)
          let b := row.getD (i + 1) (0, false)
          (twinNumericPort package a.1 0 a.2,
            (twinNumericPort package b.1 0 b.2, 2)))) := by
    have hmap := PlanarHom.ListContextMachines.fp_mapWithContext
      R N E _ hitem
    exact ((fp_id R).pair hrange).comp hmap
  have hrows := PlanarHom.ListMapMachines.fp_map R E.list _ honeRow
  exact (hrows.comp (PlanarHom.ListFlattenMachines.fp_flatten E)).congr
    (by intro rows; rfl)

abbrev NumericInputCode :=
  BitEncoding.unaryNat.prod PlanarHom.FisherCodeMachines.rowsCode

/-- A single standard TM2 program prints all four numeric edge families
and the unary vertex count from a source-paid edge count and numeric rows. -/
theorem twinNumericMixedCode_polytime (package : TwinMomentPackage) :
    FP NumericInputCode MixedCode.encoding
      (fun input => twinNumericMixedCode input.1 package input.2) := by
  let E := N.prod (N.prod N)
  have hm : FP NumericInputCode BitEncoding.unaryNat
      (fun input => input.1) :=
    fp_fst BitEncoding.unaryNat PlanarHom.FisherCodeMachines.rowsCode
  have hrows : FP NumericInputCode PlanarHom.FisherCodeMachines.rowsCode
      (fun input => input.2) :=
    fp_snd BitEncoding.unaryNat PlanarHom.FisherCodeMachines.rowsCode
  have hvertices : FP NumericInputCode BitEncoding.unaryNat
      (fun input => (input.1 * 2) *
        (package.evenDegrees.length + 1)) := by
    have hfirst : FP NumericInputCode BitEncoding.unaryNat
        (fun input => input.1 * 2) :=
      (hm.pair (fp_const NumericInputCode BitEncoding.unaryNat 2)).comp
        PlanarHom.UnaryPolynomialMachines.fp_mul
    exact (hfirst.pair
      (fp_const NumericInputCode BitEncoding.unaryNat
        (package.evenDegrees.length + 1))).comp
        PlanarHom.UnaryPolynomialMachines.fp_mul
  have horiginal : FP NumericInputCode E.list
      (fun input => twinNumericOriginalEdges input.1 package) :=
    hm.comp (twinNumericOriginalEdges_polytime package)
  have hpackage : FP NumericInputCode E.list
      (fun input => twinNumericPackagePaths input.1 package) :=
    hm.comp (twinNumericPackagePaths_polytime package)
  have hloops : FP NumericInputCode E.list
      (fun input => twinNumericPackageLoops input.1 package) :=
    hm.comp (twinNumericPackageLoops_polytime package)
  have hpaths : FP NumericInputCode E.list
      (fun input => twinNumericVertexPaths package input.2) :=
    hrows.comp (twinNumericVertexPaths_polytime package)
  have hfirst : FP NumericInputCode E.list
      (fun input => twinNumericOriginalEdges input.1 package ++
        twinNumericPackagePaths input.1 package) :=
    (horiginal.pair hpackage).comp
      (PlanarHom.ListMutationMachines.fp_append E)
  have hsecond : FP NumericInputCode E.list
      (fun input => twinNumericOriginalEdges input.1 package ++
        twinNumericPackagePaths input.1 package ++
        twinNumericPackageLoops input.1 package) :=
    (hfirst.pair hloops).comp
      (PlanarHom.ListMutationMachines.fp_append E)
  have hedges : FP NumericInputCode E.list
      (fun input => twinNumericOriginalEdges input.1 package ++
        twinNumericPackagePaths input.1 package ++
        twinNumericPackageLoops input.1 package ++
        twinNumericVertexPaths package input.2) :=
    (hsecond.pair hpaths).comp
      (PlanarHom.ListMutationMachines.fp_append E)
  exact (hvertices.pair
    (hedges.pair (fp_const NumericInputCode MixedCode.unaryEncoding []))).transportOutput
      (by intro input; rfl)

/-- The public GH word is compiled through the copied one-label code and
computed incidence rows into the exact numeric three-resource word. -/
theorem publicTwinNumericMixedCode_polytime
    (package : TwinMomentPackage) :
    FP publicInputBits MixedCode.encoding
      (fun input : PlaneGraphInput =>
        twinNumericMixedCode input.val.edges.length package
          (PlanarHom.FisherContourOrder.computedRows
            input.val.toPlanarHomMixedCode)) := by
  let Source := publicInputBits
  have hsource : FP Source MixedCode.encoding
      (fun input : PlaneGraphInput =>
        input.val.toPlanarHomMixedCode) := by
    exact publicPlaneGraph_to_mixed_polytime
  have hmixedCount : FP MixedCode.encoding BitEncoding.unaryNat
      (fun g : MixedCode => g.edges.length) :=
    MixedCode.fp_edges.comp
      (PlanarHom.ListUnaryLengthMachine.fp_length
        (BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)))
  have hcount : FP Source BitEncoding.unaryNat
      (fun input : PlaneGraphInput => input.val.edges.length) := by
    exact (hsource.comp hmixedCount).congr (by
      intro input
      simp [GraphCode.toPlanarHomMixedCode])
  have hrows : FP Source PlanarHom.FisherCodeMachines.rowsCode
      (fun input : PlaneGraphInput =>
        PlanarHom.FisherContourOrder.computedRows
          input.val.toPlanarHomMixedCode) :=
    hsource.comp PlanarHom.FisherContourOrder.fp_computedRows
  exact (hcount.pair hrows).comp
    (twinNumericMixedCode_polytime package)

end SymPlGH.GHStatement
