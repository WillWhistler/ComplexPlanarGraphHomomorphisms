module

public import SymPlGH.Paper.Section15Theorem1520PrinterGeneralInterface
public import SymPlGH.Paper.Section15Theorem1520PrinterProgramsInput
public import SymPlGH.Paper.Section15Theorem1520ClustersProducer
public import SymPlGH.Paper.Section15Theorem1520ClustersBridge

/-!
# The printers of the tree maps (Theorem 15.20, Step 7)

At every class corner, readings, table at the bound `N`, default block, atom `e'` below the corner and slot twist `g`,
the printer of a tree map at `g` (`printerProgram`), read on the printer input at a covering dictionary
(`printInterface`), prints the word of pieces selected by the reader slots of the tree map with its labels moved by
`g⁻¹`, the blocks of the marginal indices at `e'` at its nonempty clusters, and the zero test and the scalar of the
trace of its cut density at `e'` (`EntryRouteClassInputs.treePrintersAt_printInterface`). The blocks read from the
gated traces are the blocks of the marginal indices (`hullClusterBlocks_eq_xtraceBlocks`), the tree map factoring
through the hull of every nonempty cluster.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record
open RecordDatum RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)
open HullProduct

section Bridge

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {S : VerShared R laws} {c : R.Reg → L.K} {Ch : W.LocalCharts (cutReaders R c S.reader)}
  {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}
  {ρ : ∀ k : W.Atom, W.AtomReading Ch.ty S.spin S.parity k}

/-- **The blocks of the marginal indices of a moved term read on a word of pieces are those read from its traces**,
for a state factoring through the hull of every nonempty group of a built family at every labelling. -/
theorem hullClusterBlocks_moved_eq_xtraceBlocks (proj : R.LetterProjections S.base) (pass : R.Passages S.base)
    (b₀ : Fin S.blockCount) (hL : CornerTreeLaws W S c Ch CL X) (hρ : ∀ k, R.prod k.1 c = k.1 → (ρ k).Laws)
    {e : W.Atom} (he : R.prod e.1 c = e.1) (g : R.Perms) (U : List (Fin S.pieces)) {w : List (Fin R.letters)}
    (hU : U.map S.base = w) (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t)
    (ps : List (List ℕ)) (hBps : Built U.length ps)
    (hps : ∀ ℓ' : Expr.Labels R.Perms R.readerCount t, ∀ q ∈ ps, q ≠ [] → HullFactAny laws t ℓ' (lo q) (len q)) :
    W.hullClusterBlocks Ch ρ proj pass b₀ e U (ocast R rfl hU.symm (movedTerm laws g t ℓ)) ps =
      xtraceBlocks S b₀ U (W.gatedTrace proj pass Ch (ρ e) U (ocast R rfl hU.symm (movedTerm laws g t ℓ)))
        (densTrace laws (cutReaders R c S.reader) e U (ocast R rfl hU.symm (movedTerm laws g t ℓ))) ps := by
  subst hU
  simp only [ocast_rfl]
  exact hullClusterBlocks_eq_xtraceBlocks proj pass b₀ hL.hA hL.hW hL.hC hL.hRd hL.hrb hL.hri hL.hra hL.snake hL.hb
    hL.hlsupp hL.hmul hL.htrp hL.hTS (Fa := fun k => R.prod k.1 c = k.1) hρ
    (fun L' _ _ hk hk' => hL.hFa L' hk hk') hL.hneu hL.hreach U t (VerificationInput.movedLabels g⁻¹ t ℓ) ps hBps
    (fun q hq hne => hps _ q hq hne) he

end Bridge

section Route

variable {p : ℕ} {Pp : Presentation p p} {Rp : ResiduePalette Pp} {D : FramedProductData Pp Rp} {period : ℕ}

set_option hygiene false in
local notation "RW" => (I.datum.adjoinWire A.W)

set_option hygiene false in
local notation "lawsW" => (adjoinWire_laws I.laws A.hW)

set_option hygiene false in
local notation "LW" => (WireCell.lifts A.C)

variable {I : OddRecordInputs D period} {hatoms : ∀ a, I.datum.IsAtomIdem a → I.datum.MinimalCentral a}

/-- The labels of the state of a tree map in the datum with the wire are the labels of its image. -/
theorem wireLabels_eq_treeMapImageLabels (A : EntryRouteClassInputs I hatoms) {N : ℕ}
    {word : List (Fin I.datum.letters)} (u : PrintedTreeMap I.datum N word) :
    wireLabels A.W u = treeMapImageLabels A u :=
  rfl

set_option maxHeartbeats 4000000 in
/-- **The printers of the tree maps at every class corner** (Theorem 15.20, Step 7): at a dictionary covering the
nodes of size at most `N`, the printer of a tree map at the slot twist `g`, with the scalar the inverse of the trace of
the cut at `α_g e'`, prints from the printer input of every tree map its word of pieces, the blocks of the marginal
indices at `e'` and the zero test and scalar of the trace of its cut density at `e'`. -/
theorem EntryRouteClassInputs.treePrintersAt_printInterface (A : EntryRouteClassInputs I hatoms)
    (c₀ : (RW).Reg → I.L.K) (hc₀ : ((LW).scalarLetterAlgebra (WireCell.lifts_laws A.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (RW).reading i * c₀ i = 1) (N : ℕ)
    (hray : ∀ w : List (Fin I.datum.letters), w.length ≤ N →
      (SymPlGH.projectiveRay ℂ '' (cplx '' {f : I.datum.OMap [] w |
        ∃ (e : Expr I.datum.signature [] w) (ℓ : Expr.Labels I.datum.Perms I.datum.readerCount e),
          f = SymPlGH.Evaluation.Odd.Record.termOf I.datum I.laws e ℓ})).Finite)
    (dict : PrintDict I.datum A.W) (hdict : dict.Covers I.laws A.hW N) :
    EntryRouteClassInputs.TreePrintersAt A c₀ hc₀ hζ N (printInterface I.laws A.W A.hW N hray) dict := by
  classical
  intro c hcls par ρT hρT T b₀ e' he' g hLe
  have hWl := WireCell.lifts_laws A.hC
  set S := wireTableShared I A.W A.hW hWl par hρT T with hSdef
  set sel := wirePieceAt A.W (I.datum.slotPieceAt A.b₀ none) with hseldef
  have hbase' : ∀ b o, S.base (sel (wemb b) o) = wemb b := fun b o =>
    base_wirePieceAt_wemb A.W lawsW _ (fun a => hWl.dim_pos _) par _ _ _ _ b o
  refine ⟨printerProgram A.W I.laws A.hW (ρT e') dict sel g b₀
    (Matrix.trace ((RW).leftMul ((RW).slotAction g *ᵥ e'.1)))⁻¹, fun word u => ?_⟩
  have hbase : ∀ a ∈ word.map wemb, ∀ o, S.base (sel a o) = a := fun a ha o => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact hbase' b o
  have hU : (S.readAllPieces sel (u.tree.wembTree A.W).toExpr
      (VerificationInput.movedLabels g⁻¹ (wireState A.W u) (wireLabels A.W u))).map S.base = word.map wemb :=
    S.readAllPieces_map sel hbase _ _
  have hrun := printerProgram_run A.W I.laws A.hW (Wl := LW) (S := S) (Ch := (A.corner c₀ hc₀ hζ c hcls).Ch)
    (fun _ => 0) (fun _ _ => 0) ((RW).rdim_pos lawsW) hLe.hW hLe.hC hLe.hRd hLe.hrb hLe.hri hLe.hra hLe.snake (ρT e')
    dict hdict sel g b₀ (Matrix.trace ((RW).leftMul ((RW).slotAction g *ᵥ e'.1)))⁻¹ u hU
  rw [printInterface_input]
  refine hrun.trans ?_
  have hBps : Built (S.readAllPieces sel (u.tree.wembTree A.W).toExpr
      (VerificationInput.movedLabels g⁻¹ (wireState A.W u) (wireLabels A.W u))).length
        (u.tree.clusters.filter fun pos => decide (0 < pos.length)) := by
    have hl := congrArg List.length hU
    rw [List.length_map, List.length_map] at hl
    rw [hl]
    exact u.tree.built_filter
  have hps : ∀ ℓ' : Expr.Labels (RW).Perms (RW).readerCount (wireState A.W u),
      ∀ q ∈ u.tree.clusters.filter (fun pos => decide (0 < pos.length)), q ≠ [] →
        HullFactAny lawsW (wireState A.W u) ℓ' (lo q) (len q) := fun ℓ' q hq hne =>
    printedTree_hullFactAny_readAll (laws := lawsW) (u.tree.wembTree A.W) ℓ' q
      (by rw [PrintedTree.clusters_wembTree]; exact (List.mem_filter.mp hq).1) hne
  have hbl := hullClusterBlocks_moved_eq_xtraceBlocks (ρ := ρT) (fun _ => 0) (fun _ _ => 0) b₀ hLe hρT he' g _ hU
    (wireState A.W u) (wireLabels A.W u) _ hBps hps
  refine Prod.ext (Prod.ext rfl ?_) rfl
  exact hbl.symm

end Route

end SymPlGH.Paper.EntryForm
