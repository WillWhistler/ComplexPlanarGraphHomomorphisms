module

public import SymPlGH.Paper.Witnesses.PinnedShoresOfDoubleFP
public import SymPlGH.Paper.Witnesses.ProperShoreProgram
public import SymPlGH.Paper.Witnesses.PinnedAssemblyStatement

/-!
# Pinned evaluation of the double from pinned evaluation with shores

The pinned value of the bipartite double of a block is zero on an input
without a proper shore, and otherwise the sum of the values of the block with
the two orientations of a proper shore (`pinnedValue_double_eq_add`). The
proper shore is computed in polynomial time (`fp_properShore`), so pinned
evaluation with shores gives pinned one-face evaluation of the double
(`pinnedSheetEvaluation_of_shore`). With `shorePinnedEvaluation_of_double` this
is `ShoresOfDouble` (`shores_of_double`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Bridge
open scoped BigOperators

variable {l r : ℕ}

/-- The side of a vertex under the computed proper shore. -/
def computedSide {q : ℕ} (input : PinnedFaceInput q) (v : Fin input.graph.vertices) : Bool :=
  ((properShore input).getD []).getD v.val false

theorem shorePairs_eq_range {n : ℕ} (L : List Bool) (flip : Bool) :
    shorePairs (fun v : Fin n => (L.getD v.val false).xor flip) =
      (List.range n).map fun i => (i, if (L.getD i false).xor flip then 1 else 0) := by
  unfold shorePairs
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

/-- The success bit and the payload of the proper-shore program. -/
theorem fp_properShoreTagged {q : ℕ} :
    FP (pinnedBits q) (BitEncoding.bool.prod BitEncoding.bool.list)
      (fun input : PinnedFaceInput q => ((properShore input).isSome, (properShore input).getD
          [])) :=
  tm2_pullback fp_properShore id (fun _ => rfl) (fun input => by
    simp only [id]
    cases properShore input <;> rfl)

theorem fp_computedShorePairs (flip : Bool) {q : ℕ} :
    FP (pinnedBits q) (BitEncoding.nat.prod BitEncoding.nat).list
      (fun input : PinnedFaceInput q => shorePairs fun v => (computedSide input v).xor flip) := by
  have hL : FP (pinnedBits q) BitEncoding.bool.list
      (fun input : PinnedFaceInput q => (properShore input).getD []) :=
    (fp_properShoreTagged.comp (fp_snd _ _)).congr fun _ => rfl
  have hn : FP (pinnedBits q) BitEncoding.unaryNat
      (fun input : PinnedFaceInput q => input.graph.vertices) :=
    (fp_pinnedMixedCode.comp MixedCode.fp_vertices).congr fun _ => rfl
  have hrange : FP (pinnedBits q) BitEncoding.nat.list
      (fun input : PinnedFaceInput q => List.range input.graph.vertices) :=
    ((hn.comp PlanarHom.UnaryRangeMachines.fp_range).comp
      (PlanarHom.ListReverseMachines.fp_reverse BitEncoding.nat)).congr fun _ => by simp
  have hentry : FP (BitEncoding.bool.list.prod BitEncoding.nat)
      (BitEncoding.nat.prod BitEncoding.nat)
      (fun p : List Bool × ℕ => (p.2, if (p.1.getD p.2 false).xor flip then 1 else 0)) :=
    ((fp_snd _ _).pair ((PlanarHom.PfaffianList.fp_at BitEncoding.bool false).comp
      (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary BitEncoding.nat
        fun b => if b.xor flip then 1 else 0))).congr fun p => by
      simp [PlanarHom.PfaffianList.lookup, List.getD_eq_getElem?_getD]
  have hmap := (hL.pair hrange).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext _ _ _ _ hentry)
  refine hmap.congr fun input => ?_
  unfold computedSide
  rw [shorePairs_eq_range]
  rfl

/-- The computed shore and its opposite as pinned inputs with shores. -/
theorem fp_withComputedShore (flip : Bool) :
    FP (pinnedBits (l + r)) (shoreBits l r)
      (fun input => (⟨input, fun v => (computedSide input v).xor flip⟩ : PinnedShoreInput l r)) :=
  fp_withShore id _ (fp_id _) (fp_computedShorePairs flip)

theorem computedSide_eq {q : ℕ} (input : PinnedFaceInput q) {L : List Bool}
    (h : properShore input = some L) (hl : L.length = input.graph.vertices)
    (v : Fin input.graph.vertices) :
    computedSide input v = L.get ⟨v.val, v.isLt.trans_eq hl.symm⟩ := by
  unfold computedSide
  rw [h, Option.getD_some, List.getD_eq_getElem _ _ (v.isLt.trans_eq hl.symm)]
  rfl

/-- **Pinned one-face evaluation of the double from pinned evaluation with
shores.** -/
theorem pinnedSheetEvaluation_of_shore (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (hS : ShorePinnedEvaluation F B) : PinnedSheetEvaluation (.sorted F B) := by
  classical
  let P := (SymPlGH.Assembly.EdgeProblem.sorted F B).member.2
  have hP : P.interaction.table = SymPlGH.TwoSorted.symmetricBlock B := rfl
  change PinnedOneFaceEvaluation P
  rw [pinnedOneFaceEvaluation_iff_fp]
  let basis := F.planarHomBasis
  have hshore := fp_of_shoreAlgorithm F hS
  have hsome : FP (pinnedBits (l + r)) BitEncoding.bool
      (fun input : PinnedFaceInput (l + r) => decide ((properShore input).isSome = true)) :=
    (fp_properShoreTagged.comp (fp_fst _ _)).congr fun _ => by simp
  have hsum := (((fp_withComputedShore false).comp hshore).pair
    ((fp_withComputedShore true).comp hshore)).comp
    (PlanarHom.FixedFieldArithmetic.fp_addition basis)
  refine (FP.ite hsome hsum (fp_const _ _ 0)).congr fun input => ?_
  cases h : properShore input with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    exact (pinnedValue_double_eq_zero P B hP input (properShore_complete input h)).symm
  | some L =>
    simp only [Option.isSome_some, ite_true]
    obtain ⟨hl, hs⟩ := properShore_sound input h
    have hV : 0 < input.graph.vertices := Fin.pos input.faceVertex
    have hs' : IsProperShore input.codeMultigraph fun v => (computedSide input v).xor false := by
      simpa [computedSide_eq input h hl] using hs
    refine Eq.trans ?_ (pinnedValue_double_eq_add P B hP input hV hs').symm
    have hneg : (fun v => (computedSide input v).xor true) =
        fun v => !((computedSide input v).xor false) := by
      funext v
      cases computedSide input v <;> rfl
    simp only [Function.comp_apply]
    rw [hneg]
    rfl

/-- **`ShoresOfDouble`.** -/
theorem shores_of_double : ShoresOfDouble := fun F B =>
  ⟨pinnedSheetEvaluation_of_shore F B, shorePinnedEvaluation_of_double F B⟩

end SymPlGH.Paper.Witnesses
