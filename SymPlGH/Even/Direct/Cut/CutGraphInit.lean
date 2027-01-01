module

public import SymPlGH.Even.Direct.Cut.CutGraphRun

/-!
# The nodes of the three runs at the start

See Section 12.

Every vertex of a state starts the three runs (`initC`): the oracle run and the run on the inputs with the members of
the runs of its ports, its oracle values or the inputs of its transports and its carried positions, the frames placed
after the runs of the earlier vertices; the tracking run with the unit prefix at every port, the word node origins of
its keys, its carried positions with their member reads and its offset. The three projections are the starting nodes
of `decoFinalW`, `inputsW` and `finalKt` (`initC_projW`, `initC_projI`, `initC_projK`), so the three final nodes are
the closures of the projections of one run (`decoFinalW_eq`, `inputsW_eq`, `finalKt_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-- Adding reads does not decrease the word count. -/
theorem wordCount_withReads {n : ℕ} {S : CouponSignature n} (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ)
    (addr : ℕ → ℕ) (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S),
      wordCount c ≤ wordCount (withReads letter endOf e0 addr row pieces c)
  | [], _ => le_rfl
  | st :: rest, c => by
      have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
        simp only [withReads, List.foldl_cons]
      rw [hW]
      refine le_trans ?_ (wordCount_withReads letter endOf e0 addr row rest _)
      split_ifs
      · simp only [wordCount]
        omega
      · exact le_rfl

section Init

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState)

/-- **The instrumented node of a vertex**, its frames placed after `base` runs, with the given oracle values. -/
def wNodeOf (turns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm)) (base : ℕ) (v : MacroVertex) :
    NodeW R :=
  (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p v,
    (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT) p v).map (List.map (AccTerm.shiftFrame base)),
    (turns p v).map (fun t => (t.1, t.2.map (AccTerm.shiftFrame base))),
    (decoCarriedOf X NT T Dd p v).map fun e => (AccTerm.shiftFrame base e.1, e.2))

/-- **The tracked node of the vertex `i`**: the unit prefix at every port, the word node origins of its keys, its
carried positions with their member reads, and the vertex at the offset `0`. -/
def kNodeOf (i : ℕ) (v : MacroVertex) : NodeKt R :=
  (nodeExprReadsC X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd) p v, v.2.map fun _ => AccTerm.one,
    (decoTurnsOf X NT Dd hpos transportLabel coreOf rail p v).map fun t => (t.1, KeyOrigin.word i t.1),
    ((decoCarriedOf X NT T Dd p v).zip (nodeCarriedReads NT Dd p i)).map fun cm => (cm.2, cm.1.2), [(i, 0)])

/-- The nodes of the three runs of a list of vertices, the frames after `base` runs, the vertices from `i`. -/
def initFrom : ℕ → ℕ → List MacroVertex → List (List (ℕ × Bool) × NodeC R)
  | _, _, [] => []
  | base, i, v :: vs =>
      (v.2, (wNodeOf X NT T Dd p (decoTurnsOf X NT Dd hpos transportLabel coreOf rail) base v,
        wNodeOf X NT T Dd p (decoInputsOf NT Dd transportLabel) base v,
        kNodeOf X NT T Dd hpos transportLabel coreOf rail p i v)) ::
      initFrom (base + ((nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT) p v).map List.length).sum) (i +
          1) vs

/-- **The nodes of the three runs of a state** at the start. -/
def initC : List (List (ℕ × Bool) × NodeC R) :=
  initFrom X NT T Dd hpos transportLabel coreOf rail p 0 0 p.1.2.2

/-- The starting nodes project to the word nodes. -/
theorem initFrom_projW : ∀ (base i : ℕ) (vs : List MacroVertex),
    (initFrom X NT T Dd hpos transportLabel coreOf rail p base i vs).map projW =
      nodesFrom X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd)
        (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT)) (decoTurnsOf X NT Dd hpos transportLabel
            coreOf rail)
        (decoCarriedOf X NT T Dd) p base vs
  | _, _, [] => rfl
  | base, i, v :: vs => by
      rw [initFrom, List.map_cons, initFrom_projW _ (i + 1) vs]
      rfl

/-- The starting nodes project to the input nodes. -/
theorem initFrom_projI : ∀ (base i : ℕ) (vs : List MacroVertex),
    (initFrom X NT T Dd hpos transportLabel coreOf rail p base i vs).map projI =
      nodesFrom X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd)
        (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT)) (decoInputsOf NT Dd transportLabel)
        (decoCarriedOf X NT T Dd) p base vs
  | _, _, [] => rfl
  | base, i, v :: vs => by
      rw [initFrom, List.map_cons, initFrom_projI _ (i + 1) vs]
      rfl

/-- The starting nodes project to the tracked nodes. -/
theorem initFrom_projK : ∀ (base i : ℕ) (vs : List MacroVertex), (∀ j < vs.length, vertexAt p (i + j) = vs.getD j
      (.inl 0, [])) →
    (initFrom X NT T Dd hpos transportLabel coreOf rail p base i vs).map projK =
      (List.range' i vs.length).map fun j =>
        ((vertexAt p j).2, kNodeOf X NT T Dd hpos transportLabel coreOf rail p j (vertexAt p j))
  | _, _, [], _ => rfl
  | base, i, v :: vs, h => by
      have h0 : vertexAt p i = v := by simpa using h 0 (by simp)
      rw [initFrom, List.map_cons, initFrom_projK _ (i + 1) vs fun j hj => by
        have := h (j + 1) (by simp; omega)
        simpa [show i + (j + 1) = i + 1 + j by omega] using this]
      simp only [List.length_cons, List.range'_succ, List.map_cons, h0]

/-- The initial nodes project to the word nodes of the state. -/
theorem initC_projW :
    (initC X NT T Dd hpos transportLabel coreOf rail p).map projW =
      stateNodesW X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd)
        (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT)) (decoTurnsOf X NT Dd hpos transportLabel
            coreOf rail)
        (decoCarriedOf X NT T Dd) p :=
  initFrom_projW X NT T Dd hpos transportLabel coreOf rail p 0 0 p.1.2.2

/-- The initial nodes project to the input nodes of the state. -/
theorem initC_projI :
    (initC X NT T Dd hpos transportLabel coreOf rail p).map projI =
      stateNodesW X NT T Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd)
        (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT)) (decoInputsOf NT Dd transportLabel)
        (decoCarriedOf X NT T Dd) p :=
  initFrom_projI X NT T Dd hpos transportLabel coreOf rail p 0 0 p.1.2.2

/-- The initial nodes project to the tracked nodes. -/
theorem initC_projK :
    (initC X NT T Dd hpos transportLabel coreOf rail p).map projK =
      trackNodes X NT T Dd hpos transportLabel coreOf rail p := by
  rw [initC, initFrom_projK X NT T Dd hpos transportLabel coreOf rail p 0 0 p.1.2.2 fun j hj => by
    simp only [Nat.zero_add]
    rfl, List.range'_eq_map_range, List.map_map]
  unfold trackNodes
  congr 1
  funext j
  simp only [Function.comp_apply, Nat.zero_add]
  rfl

/-- The run of the three nodes of a state through the elimination. -/
abbrev runC : List (List (ℕ × Bool) × NodeC R) :=
  eliminateC NT Dd p (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p) p.1.ribbonNames.length
    (initC X NT T Dd hpos transportLabel coreOf rail p)

/-- **The oracle of the decorated replay is the closure of the oracle projection of the run.** -/
theorem decoFinalW_eq :
    decoFinalW X NT T Dd hpos transportLabel coreOf rail p =
      closeNodesW (Dd.progOf p).length ((runC X NT T Dd hpos transportLabel coreOf rail p).map projW) := by
  rw [runC, (eliminateC_proj NT Dd p (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p) _ _).1,
    initC_projW]
  rfl

/-- **The run on the inputs is the closure of the input projection of the run.** -/
theorem inputsW_eq :
    inputsW X NT T Dd transportLabel p =
      closeNodesW (Dd.progOf p).length ((runC X NT T Dd hpos transportLabel coreOf rail p).map projI) := by
  rw [runC, (eliminateC_proj NT Dd p (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p) _ _).2.1,
    initC_projI]
  rfl

/-- **The tracking elimination is the closure of the tracking projection of the run.** -/
theorem finalKt_eq :
    finalKt X NT T Dd hpos transportLabel coreOf rail p =
      closeNodesKt (Dd.progOf p).length ((runC X NT T Dd hpos transportLabel coreOf rail p).map projK) := by
  rw [runC, (eliminateC_proj NT Dd p (Dd.segsOf p) (Dd.entOf p) (Dd.progOf p).length (Dd.addrOf p) _ _).2.2,
    initC_projK]
  rfl

/-! ## The structure of the starting nodes -/

/-- Every starting node is the node at some vertex. -/
theorem mem_initFrom : ∀ (base i : ℕ) (vs : List MacroVertex) (n : List (ℕ × Bool) × NodeC R),
    n ∈ initFrom X NT T Dd hpos transportLabel coreOf rail p base i vs →
      ∃ j < vs.length, ∃ b, n.1 = (vs.getD j (.inl 0, [])).2 ∧ n.2.2.2 =
        kNodeOf X NT T Dd hpos transportLabel coreOf rail p (i + j) (vs.getD j (.inl 0, [])) ∧
        n.2.1 = wNodeOf X NT T Dd p (decoTurnsOf X NT Dd hpos transportLabel coreOf rail) b (vs.getD j (.inl 0, []))
  | _, _, [], _, h => absurd h List.not_mem_nil
  | base, i, v :: vs, n, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨0, by simp, base, rfl, rfl, rfl⟩
      · obtain ⟨j, hj, b, h1, h2, h3⟩ := mem_initFrom _ (i + 1) vs n h
        exact ⟨j + 1, by simp; omega, b, by rw [h1, List.getD_cons_succ],
          by rw [h2, List.getD_cons_succ, show i + (j + 1) = i + 1 + j by omega], by rw [h3, List.getD_cons_succ]⟩

/-- The offset keys of the starting nodes from index `i` are the indices `i`, `i + 1`, and so on,
    one per vertex, in order. -/
theorem offs_initFrom : ∀ (base i : ℕ) (vs : List MacroVertex),
    ((initFrom X NT T Dd hpos transportLabel coreOf rail p base i vs).flatMap fun n => (offsC n).map Prod.fst) =
      List.range' i vs.length
  | _, _, [] => rfl
  | base, i, v :: vs => by
      rw [initFrom, List.flatMap_cons, offs_initFrom _ (i + 1) vs]
      simp [offsC, kNodeOf, List.range'_succ]

/-- **The keys of the tracked node of a vertex** are word nodes of its expression, one key per word node. -/
theorem keysOK_kNodeOf (i : ℕ) (v : MacroVertex) :
    KeysOK (kNodeOf X NT T Dd hpos transportLabel coreOf rail p i v) := by
  unfold KeysOK kNodeOf decoTurnsOf nodeTurnsOf
  rcases hv : v.1 with l | r
  · simp
  · simp only [List.map_map]
    refine ⟨fun t ht => ?_, ?_⟩
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      have hk := (passTurns_keys NT _ _ _ _ _ _ _ rail r 0 0 [] t' ht').2
      refine lt_of_lt_of_le hk ?_
      rw [Nat.zero_add]
      refine le_trans (le_of_eq ?_) (wordCount_withReads _ _ _ _ _ _ _)
      simp only [nodeExprC, hv]
      rfl
    · have h := passTurns_nodup NT (compressWords Dd.progOf Dd.addrOf p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
        (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
        (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p v) rail
        r 0 0 []
      exact h

/-- **The starting nodes of a state have the structure of the nodes of the elimination**, its ports distinct. -/
theorem nodesOK_initC (hP : (p.1.2.2.flatMap Prod.snd).Nodup) :
    NodesOK p (initC X NT T Dd hpos transportLabel coreOf rail p) := by
  have hmem := mem_initFrom X NT T Dd hpos transportLabel coreOf rail p 0 0 p.1.2.2
  refine ⟨fun n hn q hq => ?_, fun n hn => ?_, ?_, fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨j, hj, b, h1, -, -⟩ := hmem n hn
    rw [h1] at hq
    obtain ⟨k, hk, rfl⟩ := exists_port_index p (v := j) hq
    exact ⟨(j, k), portVertex_eq hP hj hk⟩
  · obtain ⟨j, hj, b, -, h2, h3⟩ := hmem n hn
    rw [h2, h3]
    rfl
  · rw [initC, offs_initFrom]
    exact List.nodup_range'
  · obtain ⟨j, hj, b, -, h2, -⟩ := hmem n hn
    simp [offsC, h2, kNodeOf]
  · obtain ⟨j, hj, b, -, h2, -⟩ := hmem n hn
    rw [h2]
    exact keysOK_kNodeOf X NT T Dd hpos transportLabel coreOf rail p _ _

end Init

end CutGraph

end SymPlGH.Record.Direct
