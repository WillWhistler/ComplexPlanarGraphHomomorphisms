module

public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Encoding.Rational

/-!
# Source-paid outer precision for central ellipsoid cuts

The input contains the full rational center row and one physical unit
marker per completed cut. The output has one zero-valued frame for each
dimension coordinate and three for each completed or current cut.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH

abbrev RationalEllipsoidOuterPrecisionProgram.QL := listBitEncoding ratBitEncoding
open RationalEllipsoidOuterPrecisionProgram
abbrev RationalEllipsoidOuterPrecisionProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalEllipsoidOuterPrecisionProgram.NL := listBitEncoding natBitEncoding
abbrev RationalEllipsoidOuterPrecisionProgram.Input := prodBitEncoding QL UL

/-- Print the dyadic outer precision list directly from the center
frames and the completed-cut markers. -/
noncomputable def rationalEllipsoidOuterPrecisionProgram :
    Program (List ℚ × List Unit) (List ℕ)
      Input NL := by
  let center := projectFirst QL UL
  let completed := projectSecond QL UL
  let dimensionFrames : Program
      (List ℚ × List Unit) (List ℕ)
      Input NL :=
    (mapFramedList
      (constant ratBitEncoding natBitEncoding 0)).comp
        center
  let completedFrames : Program
      (List ℚ × List Unit) (List ℕ)
      Input NL :=
    (mapFramedList
      (constant unitBitEncoding natBitEncoding 0)).comp
        completed
  let one : Program
      (List ℚ × List Unit) (List ℕ)
      Input NL :=
    constant Input NL [0]
  let append := appendFramedList natBitEncoding
  let extended := append.comp
    (completedFrames.fanout one)
  let doubled := append.comp
    (extended.fanout extended)
  let tripled := append.comp
    (doubled.fanout extended)
  exact append.comp
    (dimensionFrames.fanout tripled)

/-- The printed list has exactly the source-paid unary precision
required by the geometric margin recurrence. -/
theorem rationalEllipsoidOuterPrecisionProgram_run
    (center : List ℚ) (completed : List Unit) :
    rationalEllipsoidOuterPrecisionProgram.run
        (center, completed) =
      List.replicate
        (center.length +
          3 * (completed.length + 1)) 0 := by
  have hcenter :
      center.map
          (constant ratBitEncoding
            natBitEncoding 0).run =
        List.replicate center.length 0 := by
    induction center with
    | nil => rfl
    | cons entry tail ih =>
        simpa only [List.map_cons, constant_run,
          List.length_cons, List.replicate_succ] using
          congrArg (List.cons 0) ih
  have hcompleted :
      completed.map
          (constant unitBitEncoding
            natBitEncoding 0).run =
        List.replicate completed.length 0 := by
    induction completed with
    | nil => rfl
    | cons entry tail ih =>
        simpa only [List.map_cons, constant_run,
          List.length_cons, List.replicate_succ] using
          congrArg (List.cons 0) ih
  simp [rationalEllipsoidOuterPrecisionProgram,
    mapFramedList_run, appendFramedList_run,
    hcenter, hcompleted]
  let assembled : List ℕ :=
    List.replicate center.length 0 ++
      (List.replicate completed.length 0 ++
        0 :: (List.replicate completed.length 0 ++
          0 :: (List.replicate completed.length 0 ++ [0])))
  have hlen : assembled.length =
      center.length +
        3 * (completed.length + 1) := by
    simp [assembled]
    omega
  change assembled = _
  rw [← hlen]
  apply List.eq_replicate_length.mpr
  intro value hvalue
  dsimp [assembled] at hvalue
  simp only [List.mem_append, List.mem_replicate,
    List.mem_cons] at hvalue
  tauto

end SymPlGH.Complexity.Structured
