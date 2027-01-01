module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.RecordParts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledFacts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledStepsProgram
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LayerStepsProgram
public import SymPlGH.Evaluation.Ordinary.Record.Strands.StartBlocksProgram
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledAdmissible
public import SymPlGH.Evaluation.Ordinary.Record.WitnessFit
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerBridge
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueIsoBuild

/-!
# The parts of the ordinary record evaluation on strands

See Section 17. `ordinaryStrandParts` assembles `StrandRecordParts` for the
compiled expressions of the plane tree codes of the inputs, from the programs printing their group
codes and scalars, the strand data (strand counts, coupon and reader programs of local entries, the
letter table and the table of letters at configurations) with their facts, a closed record family
containing the records, the squared norms of the states between layers and the kernels of the layer caps, and the
record identity read through the compiled template on strands:
* the entry template, the blocks of the first support and the steps at the layer caps are printed
  from the group codes (`compiledTemplateSProgram`, `startBlocksSProgram`, `compiledStepsLayerProgram`);
* the number of readers is the number of tags of the compiled expression (`readCount_groups`,
  `tagCount_compiledExpr`), and every compiled group is admissible (`admissible_compiledGroupsOf`);
* the cap rule facts are `witnessFacts_compiledLayer`, at the caps of whole layers, the operation the
  common Mal'tsev operation of the family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.BlockFrame SymPlGH.Geometry
open Strand
open scoped Matrix

variable {q : ℕ} {P : Presentation q} {L : ExactFieldPresentation} (ι : P.field.K →ₐ[ℚ] L.K)
  {Tb : TypedRecordTables L} [NeZero Tb.letters] {N : ℕ} {W : Type} (ρ : CompiledRoles Tb N W) (hN : 0 < N)
  {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  (collect : List (LineLetter N) → Option (List W))
  (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
  (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
  (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
    PlaneTreeCorrectOn (farOne G.val.val.val.edges) ((List.range G.val.val.val.vertices).map fun i => (false, i))
      G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
  (scalar : NonemptyConnectedPublicGraphInput → L.K)
  (hval : ∀ G, ι (value P G.val.val) = scalar G * Tb.value (compiledExprOf ρ hN collect (code G)))
  (groupsP : Program NonemptyConnectedPublicGraphInput (List (GroupCode M)) nonemptyConnectedPublicGraphBits
    (listBitEncoding (groupCodeBits M)))
  (hgroups : ∀ G, groupsP.run G = (compiledGroupsOf hN ρ.words collect (code G)).map (encodeGroup roleCode))
  (scalarP : Program NonemptyConnectedPublicGraphInput L.K nonemptyConnectedPublicGraphBits
    L.toValueCodecPresentation.bitEncoding)
  (hscalar : ∀ G, scalarP.run G = scalar G)
  (D : ℕ) [NeZero D] (hr : ∀ a, Tb.readers a ≤ D)
  {m R sd : ℕ} [NeZero m] [NeZero R] [NeZero sd] (s : Fin Tb.letters → ℕ)
  (couponL : Fin Tb.signature.coupons → List (LocalEntry m R))
  (readerL : Fin Tb.letters → List (LocalEntry m R))
  (par : Fin sd → ZMod 2) (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K) (tab : Fin R → Config D → Fin m × ZMod 2)
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)
  (σ : L.K →+* L.K) (hσ : ∀ x, L.complexEmbedding (σ x) = star (L.complexEmbedding x))
  (hid : Tab idLetter = 1) (hadj : ∀ a, Tab (adjLetter a) = ((Tab a).map σ)ᵀ)
  (hconj : ∀ a, Tab (conjLetter a) = (Tab a).map σ)
  (hadjTab : ∀ κ τ, tab (adjTab κ) τ = (adjLetter (tab κ τ).1, (tab κ τ).2))
  (hconjTab : ∀ κ τ, tab (conjTab κ) τ = (conjLetter (tab κ τ).1, (tab κ τ).2))
  (hs : ∀ a, s a ≤ 8) (hc : CouponShape s couponL Tab tab) (hrd : ReaderShape s readerL Tab tab)
  (hHc : ∀ c, ∀ e ∈ couponL c, ∀ τ, MoveHomog par (localMove Tab tab τ e))
  (hHr : ∀ a, ∀ e ∈ readerL a, ∀ τ, MoveHomog par (localMove Tab tab τ e))
  (hplain : ∀ k : CompiledRole N W, isPlain k = true → ∀ τ, couponOK ρ s couponL par Tab tab k τ)
  (hroot : ∀ τ, couponOK ρ s couponL par Tab tab .root τ)
  (family : ClosedRecordFamily (L.toMatrixValuePresentation D))
  (hfin : (projectiveRay (L.toMatrixValuePresentation D).K '' family.functions (D * D)).Finite)
  (hmember : ∀ G, Tb.tupleRecord (d := D) (compiledExprOf ρ hN collect (code G)) = 0 ∨
    Tb.tupleRecord (d := D) (compiledExprOf ρ hN collect (code G)) ∈
      family.scaled.functions (tagCount (compiledExprOf ρ hN collect (code G))))
  (hnorm : ∀ G j, stepNorm idLetter L par Tab tab σ
    (compiledLayersS ρ s couponL readerL (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
      (n := tagCount (compiledExprOf ρ hN collect (code G))) (layerStart (compiledLayersS ρ s couponL readerL (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))) j) ∈
        family.scaled.functions (tagCount (compiledExprOf ρ hN collect (code G))))
  (hker : ∀ G j, j < (compiledLayersS ρ s couponL readerL (stdConfig ρ.words)
      (compiledGroupsOf hN ρ.words collect (code G))).length →
      0 < (layerKs (compiledLayersS ρ s couponL readerL (stdConfig ρ.words)
      (compiledGroupsOf hN ρ.words collect (code G)))).getD j 0 →
    stepKernelL idLetter L par Tab tab σ
      (compiledLayersS ρ s couponL readerL (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
        (n := tagCount (compiledExprOf ρ hN collect (code G))) (layerStart (compiledLayersS ρ s couponL readerL (stdConfig ρ.words)
      (compiledGroupsOf hN ρ.words collect (code G))) j) ((layerKs (compiledLayersS ρ s couponL readerL (stdConfig ρ.words)
      (compiledGroupsOf hN ρ.words collect (code G)))).getD j 0) (layerSlot idLetter (compiledLayersS ρ s couponL readerL (stdConfig ρ.words)
      (compiledGroupsOf hN ρ.words collect (code G))) j) ∈
      family.scaled.functions (tagCount (compiledExprOf ρ hN collect (code G)) +
        tagCount (compiledExprOf ρ hN collect (code G))))
  (heq : ∀ G (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D),
    Tb.tupleRecord (d := D) (compiledExprOf ρ hN collect (code G)) z =
      refTemplateValue Tab tab par (List.ofFn z, List.ofFn z)
        (compiledTemplateS ρ s couponL readerL (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))))

include hcollect hcode in
/-- The compiled groups of a public graph run on the strand letter. -/
theorem compiledGroups_fitS (G : NonemptyConnectedPublicGraphInput) :
    runLayers ρ.words [.even] ((compiledGroupsOf hN ρ.words collect (code G)).flatMap (Group.layers ρ.words)) =
      some [] :=
  compiledGroupsOf_run_of_correct ρ.words hN collect hcollect (hcode G) legsOne_fst_all

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
