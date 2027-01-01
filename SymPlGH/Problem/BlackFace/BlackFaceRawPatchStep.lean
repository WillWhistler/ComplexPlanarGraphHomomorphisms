module

public import SymPlGH.Problem.BlackFace.BlackFaceHostPatch
public import SymPlGH.Diagram.OrderedGadgetPairGlueMachine
public import SymPlGH.Diagram.OrderedGadgetCastPortCountShape

/-!
# Raw table step for the black-face comb

A product step juxtaposes the ternary coupon on the left and glues
ports two and three. The trace step uses the unary coupon on the left
and glues ports zero and one. These indices are independent of the
number of surviving ports on the tail.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget SymPlGH.Bridge
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev BlackFaceRawPatchStep.Raw := RawShapeCode.bitEncoding
open BlackFaceRawPatchStep

def rawDisjointShapeProgram : Program (RawShapeCode × RawShapeCode) RawShapeCode
    (prodBitEncoding Raw Raw) Raw where
  run := RawShapeCode.disjointUnionFromInput
  outputSize := RawShapeCode.disjointUnion_polynomialOutputSize
  polytime := RawShapeCode.disjointUnion_polytime

/-- The two elementary diagram writers for one comb join. -/
def rawFaceCombJoinProgram (coupon : RawShapeCode) (after : ℕ) : Program RawShapeCode RawShapeCode Raw Raw :=
  (RawShapeCode.gluePairFixedProgram after (after+1)).comp
    (rawDisjointShapeProgram.comp ((constant Raw Raw coupon).fanout (Program.identity Raw)))

/-- The face comb join program takes the disjoint union of the coupon and the tail and glues the
    ports `after` and `after + 1`. -/
@[simp] theorem rawFaceCombJoinProgram_run (coupon tail : RawShapeCode) (after : ℕ) :
    (rawFaceCombJoinProgram coupon after).run tail = (coupon.disjointUnion tail).gluePair after (after+1) := rfl

private theorem rawJoin_exact {K : Type} {d a b : ℕ} (first : OrderedGadget K d (a+1))
    (second : OrderedGadget K d (b+1)) :
    let both := (first.juxtapose second).castPortCount (by omega : (a+1)+(b+1)=(a+b)+2)
    RawShapeCode.ofShapeCode
      (both.closePair (middlePairFirst a b) (middlePairSecond a b) (middlePair_distinct a b)).shape =
      ((RawShapeCode.ofShapeCode first.shape).disjointUnion (RawShapeCode.ofShapeCode second.shape)).gluePair a (a+1) := by
  dsimp only
  let both := (first.juxtapose second).castPortCount (by omega : (a+1)+(b+1)=(a+b)+2)
  change RawShapeCode.ofShapeCode (both.closePair (middlePairFirst a b) (middlePairSecond a b)
    (middlePair_distinct a b)).shape = _
  rw [show (both.closePair (middlePairFirst a b) (middlePairSecond a b) (middlePair_distinct a b)).shape =
    both.shape.gluePair both.wellFormed (both.codePort (middlePairFirst a b))
      (both.codePort (middlePairSecond a b)) (both.codePort_ne (middlePair_distinct a b)) from rfl,
    RawShapeCode.ofShapeCode_gluePair,codePort_val,codePort_val]
  have shapes : both.shape = first.shape.disjointUnion second.shape :=
    castPortCount_shape _ (first.juxtapose second)
  rw [shapes,RawShapeCode.ofShapeCode_disjointUnion]
  rfl

/-- The raw join is the literal shape of the next binary product step. -/
theorem blackFaceOpenHostPatch_raw_succ {K : Type} {d : ℕ}
    (product : (Fin 3 → Domain d) → K) (n : ℕ) :
    RawShapeCode.ofShapeCode (blackFaceOpenHostPatch product (n+1)).shape =
      (rawFaceCombJoinProgram (RawShapeCode.ofShapeCode (corolla d 3 product).shape) 2).run
        (RawShapeCode.ofShapeCode (blackFaceOpenHostPatch product n).shape) := by
  rw [blackFaceOpenHostPatch,castPortCount_shape,rawFaceCombJoinProgram_run]
  exact rawJoin_exact (a := 2) (b := n+1) (corolla d 3 product) (blackFaceOpenHostPatch product n)

/-- The raw trace join is the literal shape of the closed product patch. -/
theorem blackFaceClosedHostPatch_raw_trace {K : Type} {d : ℕ}
    (product : (Fin 3 → Domain d) → K) (trace : (Fin 1 → Domain d) → K) (n : ℕ) :
    RawShapeCode.ofShapeCode (blackFaceClosedHostPatch product trace n).shape =
      (rawFaceCombJoinProgram (RawShapeCode.ofShapeCode (corolla d 1 trace).shape) 0).run
        (RawShapeCode.ofShapeCode (blackFaceOpenHostPatch product n).shape) := by
  rw [blackFaceClosedHostPatch,castPortCount_shape,rawFaceCombJoinProgram_run]
  exact rawJoin_exact (a := 0) (b := n+1) (corolla d 1 trace) (blackFaceOpenHostPatch product n)

end SymPlGH.Record
