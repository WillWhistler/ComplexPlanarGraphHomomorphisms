module

public import SymPlGH.Even.Direct.Tag3.Tag3Growth

/-!
# The interior of the chord of the move of tag 3

Theorem 14.10 and Lemma 14.23 (the count). The interior of the chord the clearing of a
white bigon reads is a part of the old nodes of the cleared drawing, so its ports are at most twice the ribbons there,
its nodes at most the nodes there, and its internal ribbons at most its ports; the clearing grows the drawing by at
most a fixed multiple of the stems, the fringe leaves and the black darts. So the ports, the nodes and the internal
ribbons of the interior are at most a fixed multiple of the darts of the live map, the physical nodes, the decoders and
the macro size of the state (`Shape.tag3Interior_le`), the measure of the fusion of the gather and of its scale.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The interior of the chord of the move of tag 3** (Theorem 14.10 and Lemma 14.23): at the
drawing data of a route-typed shape,
its ports, its nodes and its internal ribbons, and three, are at most `403` times the darts of the live map, the
physical nodes, the decoders and the macro size of the state, and one. -/
theorem Shape.tag3Interior_le [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d)
    {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R) (typed : s.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf) :
    nodeSum (fun v => v.2.length)
        (T.tag3Interior M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length) +
      (T.tag3Interior M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase
        s.1.1.length).length +
      (bigonIO (T.tag3Interior M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length)
        (sweepName s.freshBase 5 4)
        (T.tag3ClearedW M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase
          s.1.1.length)).length + 3 ≤
      403 * (M.count + T.physNodeCount s.1 + T.decoderNodeCount s.1 + s.1.macroSize + 1) := by
  obtain ⟨⟨pDB, qDB, qSB, pSB⟩, -, -, -⟩ := bg.byShore col sh
  obtain ⟨rest, -, -, -, -, -, -, -, -, -, Wc, hold, -⟩ :=
    Shape.tag3Gather_next T X entrance M s hostIn legs physical old shape col sh bg P FR typed vacOne vacTypes
      vacPorts cupsOld W F
  have hc := clearData₀_sameCore s hostIn legs [] old root stem fringe (fun _ => 0) rf
  rw [T.tag3Interior_eq M hc d s.freshBase s.1.1.length, T.tag3ClearedW_eq M hc d s.freshBase s.1.1.length]
  generalize hD₀ : clearData₀ s hostIn legs old root stem fringe rf = D₀ at Wc hold ⊢
  have D₀m : D₀.m = s.1.extendWords [WordNode.empty] := by rw [← hD₀]; rfl
  have D₀stem : D₀.stem = stem := by rw [← hD₀]; rfl
  have D₀fringe : D₀.fringe = fringe := by rw [← hD₀]; rfl
  have oldP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  have phys₀ := WrittenData.physNodeCount_eq T W oldP
  have g₀ : Grows s.1 D₀.m 0 0 1 0 := by rw [D₀m]; exact Grows.extendWords _ _
  have g₁ := T.tag3ClearD_grows M col sh D₀ d s.freshBase s.1.1.length (M.vertexAfter (M.face (M.bigonQ d)))
    (M.vertexAfter (M.face (M.bigonP d))) pDB qDB pSB qSB (length_vertexAfter_le M _) (length_vertexAfter_le M _)
  rw [D₀stem, D₀fringe] at g₁
  have g₀₁ : Grows s.1 (T.tag3ClearedD M D₀ d s.freshBase s.1.1.length).m _ _ _ _ := g₀.trans g₁
  have mS := shape.wellFormed.macroSize_eq
  have subO : (T.tag3Interior M D₀ d s.freshBase s.1.1.length).Subperm
      (T.tag3ClearedD M D₀ d s.freshBase s.1.1.length).old :=
    (List.sublist_append_left _ rest).subperm.trans hold.symm.subperm
  have subC : (T.tag3ClearedD M D₀ d s.freshBase s.1.1.length).old.Subperm
      (T.tag3ClearedD M D₀ d s.freshBase s.1.1.length).m.2.2 :=
    (List.sublist_append_right _ _).subperm.trans Wc.nodes.symm.subperm
  have pO : nodeSum (fun v => v.2.length) (T.tag3Interior M D₀ d s.freshBase s.1.1.length) ≤
      2 * (T.tag3ClearedD M D₀ d s.freshBase s.1.1.length).m.2.1.length := by
    have h₁ := ports_le_of_subperm (subO.trans subC)
    have h₃ := nodeSum_ports_eq (T.tag3ClearedD M D₀ d s.freshBase s.1.1.length).m.2.2
    have h₂ := Wc.wf.portList_length
    simp only [Macro.ribbonNames, List.length_map] at h₂
    exact h₁.trans (h₃.trans h₂).le
  have lO : (T.tag3Interior M D₀ d s.freshBase s.1.1.length).length ≤
      (T.tag3ClearedD M D₀ d s.freshBase s.1.1.length).m.2.2.length := (subO.trans subC).length_le
  have ioO := length_bigonIO_le (T.tag3Interior M D₀ d s.freshBase s.1.1.length) (sweepName s.freshBase 5 4)
    (T.tag3ClearedW M D₀ d s.freshBase s.1.1.length)
  exact arith_inner pO lO ioO g₀₁.ribbons g₀₁.nodes mS phys₀

end ReplayTable

end SymPlGH.Record.Direct
