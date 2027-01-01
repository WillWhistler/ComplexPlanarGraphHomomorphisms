module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUniformRightDoubleSplitProgram
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Paid doubled-right-row query, conditional on contiguous split planarity

The numeric source transform and its exact value law have no geometric
premise. This module packages them as a typed one-query reduction when
the contiguous right-row split has a planar certificate. That single
premise is kept visible for the cyclic vertex-split theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable abbrev DoubleSourceBits
    (P : Presentation 2) (label : Fin P.palette.right.length) :=
  caiFuEQcRawSourceBitEncoding
    (P.palette.right ++ [caiFuRightDoubleSignature
      (P.palette.right.get label)])

/-- The paid raw split, certified at exactly the planar target type. -/
noncomputable def caiFuRightDoubleTypedSourceProgram
    (P : Presentation 2) (label : Fin P.palette.right.length)
    (hplane : ∀ input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuRightDoubleSignature
        (P.palette.right.get label)]),
      (caiFuRightDoubleSplitCode P.palette.right label input.val).IsPlane) :
    Program
      (CaiFuEQcRawSource
        (P.palette.right ++ [caiFuRightDoubleSignature
          (P.palette.right.get label)]))
      (CaiFuEQcRawSource P.palette.right)
      (DoubleSourceBits P label)
      (caiFuEQcRawSourceBitEncoding P.palette.right) :=
  (caiFuRightDoubleRawSourceProgram P.palette.right label).certifyOutput
    (fun input => ⟨
      caiFuRightDoubleSplitCode_rightValid P.palette.right label input.val
        input.property.rightValid,
      input.property.leftOnce,
      caiFuRightDoubleSplitCode_rightOnce P.palette.right label input.val
        input.property.rightOnce,
      hplane input⟩)

/-- The typed source program computes the split code. -/
@[simp] theorem caiFuRightDoubleTypedSourceProgram_run_val
    (P : Presentation 2) (label : Fin P.palette.right.length)
    (hplane : ∀ input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuRightDoubleSignature
        (P.palette.right.get label)]),
      (caiFuRightDoubleSplitCode P.palette.right label input.val).IsPlane)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuRightDoubleSignature
        (P.palette.right.get label)])) :
    ((caiFuRightDoubleTypedSourceProgram P label hplane).run input).val =
      caiFuRightDoubleSplitCode P.palette.right label input.val := by
  simp [caiFuRightDoubleTypedSourceProgram]

/-- One source-paid query contains the exact typed split. -/
noncomputable def caiFuRightDoubleQueryListProgram
    (P : Presentation 2) (label : Fin P.palette.right.length)
    (hplane : ∀ input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuRightDoubleSignature
        (P.palette.right.get label)]),
      (caiFuRightDoubleSplitCode P.palette.right label input.val).IsPlane) :
    Program
      (CaiFuEQcRawSource
        (P.palette.right ++ [caiFuRightDoubleSignature
          (P.palette.right.get label)]))
      (List (CaiFuEQcRawSource P.palette.right))
      (DoubleSourceBits P label)
      (listBitEncoding (caiFuEQcRawSourceBitEncoding P.palette.right)) :=
  (singletonFramedList (caiFuEQcRawSourceBitEncoding P.palette.right)).comp
    (caiFuRightDoubleTypedSourceProgram P label hplane)

/-- The only answer is returned unchanged; no projective scalar is
created by splitting a doubled signature into consecutive copies. -/
noncomputable def caiFuRightDoubleAnswerProgram
    (P : Presentation 2) (label : Fin P.palette.right.length) :
    Program
      (CaiFuEQcRawSource
        (P.palette.right ++ [caiFuRightDoubleSignature
          (P.palette.right.get label)]) × List P.K)
      P.K
      (prodBitEncoding (DoubleSourceBits P label)
        (listBitEncoding P.bitEncoding))
      P.bitEncoding := by
  let source := DoubleSourceBits P label
  let values := listBitEncoding P.bitEncoding
  let answers := projectSecond source values
  let index := constant (prodBitEncoding source values)
    natBitEncoding 0
  exact (selectFramedListGetD P.bitEncoding 0).comp
    (index.fanout answers)

/-- The answer program returns the first answer, or zero. -/
@[simp] theorem caiFuRightDoubleAnswerProgram_run
    (P : Presentation 2) (label : Fin P.palette.right.length)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuRightDoubleSignature
        (P.palette.right.get label)]) × List P.K) :
    (caiFuRightDoubleAnswerProgram P label).run input =
      input.2[0]?.getD 0 := rfl

/-- Exact one-query reduction for the doubled original right label.
All arithmetic and source printing are costed; `hplane` is precisely
the remaining contiguous-vertex split geometry. -/
noncomputable def caiFuRightDoubleStructuredFiniteQuery
    (P : Presentation 2) (label : Fin P.palette.right.length)
    (hplane : ∀ input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuRightDoubleSignature
        (P.palette.right.get label)]),
      (caiFuRightDoubleSplitCode P.palette.right label input.val).IsPlane) :
    StructuredFiniteQuery
      (DoubleSourceBits P label)
      (caiFuEQcRawSourceBitEncoding P.palette.right)
      P.bitEncoding P.bitEncoding
      (caiFuEQcRawValue
        (P.palette.right ++ [caiFuRightDoubleSignature
          (P.palette.right.get label)]))
      (caiFuEQcRawValue P.palette.right) where
  toFiniteQuery := {
    queries := fun input =>
      [(caiFuRightDoubleTypedSourceProgram P label hplane).run input]
    recover := fun _ answers => answers[0]?.getD 0
    correct := by
      intro input
      simp only [List.map_cons, List.map_nil,
        List.getElem?_cons_zero, Option.getD_some]
      change caiFuEQcRawCodeValue P.palette.right
        (((caiFuRightDoubleTypedSourceProgram P label hplane).run input).val) = _
      rw [caiFuRightDoubleTypedSourceProgram_run_val]
      exact caiFuRightDoubleRawSourceProgram_value
        P.palette.right label input }
  queryProgram := caiFuRightDoubleQueryListProgram P label hplane
  recoveryProgram := caiFuRightDoubleAnswerProgram P label
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

end SymPlGH.Bridge
