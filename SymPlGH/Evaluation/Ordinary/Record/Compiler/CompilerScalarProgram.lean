module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerGroupsProgram
public import SymPlGH.Statement.FieldListProductProgram

/-!
# The program for the scalar of the compiled expression

Lemma 17.27 with Lemma 17.8: the program computing `compiledScalar`: zero when
the lines cannot be collected, the single-vertex value for the single vertex, and otherwise the
product of one copy of `s` per tree edge and per capped edge with the normalizations of the lines.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Geometry Strand PlanarCounting.Statement

variable {N : ℕ} {W : Type} (hN : 0 < N) {L : ExactFieldPresentation} {wBits : BitEncoding W}
  (collectP : Program (List (LineLetter N)) (Option (List W)) (wordBits N) (optionBitEncoding (listBitEncoding wBits)))
  (s single : L.K) (κ : LineLetter N → L.K)

/-- **The scalar of the compiled expression of a plane tree code**, from its steps and caps. -/
def compiledScalarProgram : Program (List WalkStep × List ℕ) L.K walkCapsBits
    L.toValueCodecPresentation.bitEncoding := by
  let FB := L.toValueCodecPresentation.bitEncoding
  let steps := projectFirst (listBitEncoding stepCodeBits) natsBits
  let caps := projectSecond (listBitEncoding stepCodeBits) natsBits
  let ctx := wctxProgram.comp steps
  let r := collectP.comp ((consumedLinesProgram hN).comp ctx)
  let downs := (filterFramedList (equal.comp ((projectFirst natBitEncoding natBitEncoding).fanout
    (constant stepCodeBits natBitEncoding 0)))).comp steps
  let sD := (mapFramedList (constant stepCodeBits FB s)).comp downs
  let sC := (mapFramedList (constant natBitEncoding FB s)).comp caps
  let lines := (retainedWordRow ((vertexLineProgram hN).comp ((projectSecond wctxBits natBitEncoding).fanout
    (projectFirst wctxBits natBitEncoding)))).comp (ctx.fanout (verticesProgram.comp ctx))
  let ks := (mapFramedList (ofFiniteDomain (lineBits N) FB κ)).comp lines
  let main := L.toValueCodecPresentation.fieldListProduct.comp ((appendFramedList FB).comp
    (((appendFramedList FB).comp (sD.fanout sC)).fanout ks))
  let nonempty := lessThan.comp ((constant walkCapsBits natBitEncoding 0).fanout ((lengthFramedList stepCodeBits).comp steps))
  exact (selectByBool FB).comp (((optionIsSome (listBitEncoding wBits)).comp r).fanout
    (((selectByBool FB).comp (nonempty.fanout (main.fanout (constant walkCapsBits FB single)))).fanout
      (constant walkCapsBits FB 0)))

set_option backward.isDefEq.respectTransparency false in
/-- The scalar program computes the scalar of the compiled expression. -/
theorem compiledScalarProgram_run (collect : List (LineLetter N) → Option (List W))
    (hc : ∀ occ, collectP.run occ = collect occ) (code : PlaneTreeCode) :
    (compiledScalarProgram hN collectP s single κ).run code.2 = compiledScalar hN collect s single κ code := by
  obtain ⟨root, steps, caps⟩ := code
  simp only [compiledScalarProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    wctxProgram_run, consumedLinesProgram_run, hc, optionIsSome_run, selectByBool_run, lessThan_run,
    constant_run, lengthFramedList_run, Presentation.fieldListProduct_run, appendFramedList_run,
    mapFramedList_run, filterFramedList_run, retainedWordRow_run, verticesProgram_run, vertexLineProgram_run]
  unfold compiledScalar compiledEdgeCount
  rcases h : collect (consumedLines hN steps) with _ | blocks
  · simp
  · rcases steps with _ | ⟨st, steps⟩
    · simp
    · have hf : List.filter (equal.comp ((projectFirst natBitEncoding natBitEncoding).fanout
          (constant stepCodeBits natBitEncoding 0))).run (st :: steps) =
          (st :: steps).filter fun x => decide (x.1 = 0) := by
        apply List.filter_congr; intro x _; simp
      have h1 : (constant stepCodeBits L.toValueCodecPresentation.bitEncoding s).run = fun _ => s := rfl
      have h2 : (constant natBitEncoding L.toValueCodecPresentation.bitEncoding s).run = fun _ => s := rfl
      have h3 : (ofFiniteDomain (lineBits N) L.toValueCodecPresentation.bitEncoding κ).run = κ := rfl
      simp only [Option.isSome_some, ↓reduceIte, List.length_cons, Nat.zero_lt_succ, decide_true,
        reduceCtorEq, hf, List.prod_append, h1, h2, h3, List.map_const', List.prod_replicate, pow_add]
      rw [List.map_map]
      rfl

end SymPlGH.Evaluation.Ordinary.TypedRecord
