module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassSeedGroupFrameSemantic
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.MalTsevFrameCoPrefixProgram

/-!
# Costed class-frame row assembly

The retained source is passed to one seed printer per physical
coordinate and one group printer per emitted seed row. Both printers
are standard-TM2 programs. The framed maps and flattening keep the
whole assembly polynomial in the encoded source.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenClassSeedGroupFrameProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenClassSeedGroupFrameProgram (d : ℕ) := listBitEncoding (F_caiChenClassSeedGroupFrameProgram d)
abbrev Rows_caiChenClassSeedGroupFrameProgram (d : ℕ) := listBitEncoding (Row_caiChenClassSeedGroupFrameProgram d)
abbrev Markers_caiChenClassSeedGroupFrameProgram := listBitEncoding unitBitEncoding
abbrev Key_caiChenClassSeedGroupFrameProgram (d : ℕ) :=
  prodBitEncoding natBitEncoding (Row_caiChenClassSeedGroupFrameProgram d)

/-- Assemble all class seeds and their co-prefix groups from two
costed retained-source clients. -/
noncomputable def seedGroupFrameProgram
    {Source : Type}
    (sourceEncoding : BitEncoding Source)
    (d : ℕ)
    (markers : Program Source (List Unit)
      sourceEncoding Markers_caiChenClassSeedGroupFrameProgram)
    (seed : Program (Source × ℕ)
      (List (List (Fin d)))
      (prodBitEncoding sourceEncoding natBitEncoding)
      (Rows_caiChenClassSeedGroupFrameProgram d))
    (group : Program (Source × (ℕ × List (Fin d)))
      (List (List (Fin d)))
      (prodBitEncoding sourceEncoding (Key_caiChenClassSeedGroupFrameProgram d))
      (Rows_caiChenClassSeedGroupFrameProgram d)) :
    Program Source (List (List (Fin d)))
      sourceEncoding (Rows_caiChenClassSeedGroupFrameProgram d) := by
  let In := sourceEncoding
  let N := natBitEncoding
  let R := Row_caiChenClassSeedGroupFrameProgram d
  let Rs := Rows_caiChenClassSeedGroupFrameProgram d
  let K := Key_caiChenClassSeedGroupFrameProgram d
  let indices : Program Source (List ℕ)
      In (listBitEncoding N) :=
    malTsevFrameCoordinateIndicesProgram.comp markers
  let source : Program Source Source In In :=
    Program.identity In
  let sourceIndices : Program Source (Source × List ℕ)
      In (prodBitEncoding In (listBitEncoding N)) :=
    source.fanout indices
  let seedLists : Program Source
      (List (List (List (Fin d))))
      In (listBitEncoding Rs) :=
    (retainedWordRow seed).comp sourceIndices
  let seeds : Program Source (List (List (Fin d)))
      In Rs :=
    (flattenFramedList R).comp seedLists
  let tagEntry : Program
      ((Source × ℕ) × List (Fin d))
      (ℕ × List (Fin d))
      (prodBitEncoding
        (prodBitEncoding In N) R) K := by
    let sourceIndex : Program _ _
        (prodBitEncoding (prodBitEncoding In N) R)
        (prodBitEncoding In N) :=
      projectFirst (prodBitEncoding In N) R
    let index : Program _ _
        (prodBitEncoding (prodBitEncoding In N) R) N :=
      (projectSecond In N).comp sourceIndex
    let row : Program _ _
        (prodBitEncoding (prodBitEncoding In N) R) R :=
      projectSecond (prodBitEncoding In N) R
    exact index.fanout row
  let tagRows : Program (Source × ℕ)
      (List (ℕ × List (Fin d)))
      (prodBitEncoding In N) (listBitEncoding K) :=
    (retainedWordRow tagEntry).comp
      ((Program.identity (prodBitEncoding In N)).fanout seed)
  let tagLists : Program Source
      (List (List (ℕ × List (Fin d))))
      In (listBitEncoding (listBitEncoding K)) :=
    (retainedWordRow tagRows).comp sourceIndices
  let tagged : Program Source
      (List (ℕ × List (Fin d)))
      In (listBitEncoding K) :=
    (flattenFramedList K).comp tagLists
  let groupLists : Program Source
      (List (List (List (Fin d))))
      In (listBitEncoding Rs) :=
    (retainedWordRow group).comp (source.fanout tagged)
  let groups : Program Source (List (List (Fin d)))
      In Rs :=
    (flattenFramedList R).comp groupLists
  exact (appendFramedList R).comp
    (seeds.fanout groups)

/-- The seed group frame program computes the seed frames. -/
@[simp] theorem seedGroupFrameProgram_run
    {Source : Type}
    (sourceEncoding : BitEncoding Source)
    (d : ℕ)
    (markers : Program Source (List Unit)
      sourceEncoding Markers_caiChenClassSeedGroupFrameProgram)
    (seed : Program (Source × ℕ)
      (List (List (Fin d)))
      (prodBitEncoding sourceEncoding natBitEncoding)
      (Rows_caiChenClassSeedGroupFrameProgram d))
    (group : Program (Source × (ℕ × List (Fin d)))
      (List (List (Fin d)))
      (prodBitEncoding sourceEncoding (Key_caiChenClassSeedGroupFrameProgram d))
      (Rows_caiChenClassSeedGroupFrameProgram d))
    (source : Source) :
    (seedGroupFrameProgram sourceEncoding d markers
      seed group).run source =
      ((List.range (markers.run source).length).flatMap
        fun index => seed.run (source, index)) ++
      ((List.range (markers.run source).length).flatMap
        fun index =>
          (seed.run (source, index)).flatMap
            fun anchor => group.run (source, (index, anchor))) := by
  simp [seedGroupFrameProgram,
    List.flatMap_def, List.flatten_flatten, List.map_map,
    Function.comp_def]

end SymPlGH.Problem.CaiChen
