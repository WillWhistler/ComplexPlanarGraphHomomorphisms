module

public import SymPlGH.Bridge.Numeric.NumericMapReachabilityFoldProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.Constant

/-!
# Complete costed numeric map reachability machine

The input contains both complete numeric successor tables and one start
index. The rotation table supplies one physical unit marker per dart, so
the certified threaded fold performs exactly that many closure rounds.
Every operation is a standard two-tape program with polynomial bit cost.
The separate semantics bridge identifies this output with mathematical
`MapCode.reachableFrom` on valid tables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericMapReachabilityProgram.N := natBitEncoding
open NumericMapReachabilityProgram
abbrev NumericMapReachabilityProgram.Row := listBitEncoding N
abbrev NumericMapReachabilityProgram.Tables := prodBitEncoding Row Row
abbrev NumericMapReachabilityProgram.State := prodBitEncoding Tables Row
abbrev NumericMapReachabilityProgram.Input := prodBitEncoding Tables N

/-- One marker per physical entry in a framed numeric row. -/
noncomputable def numericMapReachMarkersProgram :
    Program (List ℕ) (List Unit)
      Row (listBitEncoding unitBitEncoding) :=
  mapFramedList (constant N unitBitEncoding ())

/-- The reach markers program lists one marker per row entry. -/
@[simp] theorem numericMapReachMarkersProgram_run
    (row : List ℕ) :
    numericMapReachMarkersProgram.run row =
      List.replicate row.length () := by
  have hconstant :
      (constant N unitBitEncoding ()).run =
        (fun _ : ℕ => ()) := by
    funext value
    rfl
  simp [numericMapReachMarkersProgram, hconstant]

/-- The complete polynomial-time standard-TM2 closure machine. The
number of iterations is the length of the first source table. -/
noncomputable def numericMapReachabilityProgram :
    Program ((List ℕ × List ℕ) × ℕ) (List ℕ)
      Input Row := by
  let tables : Program _ _ Input Tables :=
    projectFirst Tables N
  let start : Program _ _ Input N :=
    projectSecond Tables N
  let initial : Program _ _ Input State :=
    tables.fanout ((singletonFramedList N).comp start)
  let rotation : Program _ _ Input Row :=
    (projectFirst Row Row).comp tables
  let markers : Program _ _ Input
      (listBitEncoding unitBitEncoding) :=
    numericMapReachMarkersProgram.comp rotation
  let folded : Program _ _ Input State :=
    numericMapReachFoldProgram.comp (initial.fanout markers)
  exact (projectSecond Tables Row).comp folded

/-- Exact value returned by the complete standard two-tape machine. -/
theorem numericMapReachabilityProgram_run
    (rotation pairing : List ℕ) (start : ℕ) :
    numericMapReachabilityProgram.run
        ((rotation, pairing), start) =
      (stateAfter numericMapReachMarkerStep
        ((rotation, pairing), [start])
        (List.replicate rotation.length ())).2 := by
  simp [numericMapReachabilityProgram]

end SymPlGH.Bridge
