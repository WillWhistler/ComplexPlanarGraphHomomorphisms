module

public import SymPlGH.Even.Direct.Leaf.LeafNextCloseWords

/-!
# The written data after the black leaf petal without grafts

See Section 14. When every leaf of the interval has the shore of
the hub, the black leaf petal grafts nothing, and the drawing it writes writes the live map after the cut
(`tag2WriteBare_written`): its nodes are the corners and COPY nodes of the live map after the cut, the physical
material after the move and the non-physical nodes; the stems end at the corner legs and the COPY legs are the roots at
their vertex, in the order of the rotation; the host paths pass the fringe leaves; the stems, the leaves and the host
ribbons carry their words; the ribbons are separated as in a written state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The state after the black leaf petal without grafts** (Section 14): the drawing written by
`tag2WriteBare` writes the live map after the cut. -/
theorem tag2WriteBare_written (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (bare : ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d)) :
    WrittenData T M' (T.tag2WriteBare M hostIn legs root stem fringe d b m)
      (hostInPetal M hostIn legs root stem fringe d b) (legsPetal M hostIn legs root stem fringe d b)
      (T.physicalPetal M M' hostIn legs root stem fringe d b)
      (T.nonPhys (T.tag2WriteBare M hostIn legs root stem fringe d b m).2.2)
      (rootPetal M hostIn legs root stem fringe d b) (stemPetal M hostIn legs root stem fringe d b)
      (fringePetal M hostIn legs root stem fringe d b) := by
  have e : T.tag2WriteHub M hostIn legs root stem fringe d b m =
      T.tag2WriteBare M hostIn legs root stem fringe d b m := by
    unfold tag2WriteHub; exact ite_eq_left_iff.mpr fun h' => absurd bare h'
  have hgr : graftsPetal M hostIn legs root stem fringe d b = [] := by
    unfold graftsPetal; rw [sweepGraftsV_bare _ _ _ _ _ _ _ bare,List.map_nil]
  have hry := W.tag2_hry bl hub
  have CW := T.tag2_closeWords M m hostIn legs physical old root stem fringe W d bl hub b hb mates
  obtain ⟨lCY,wCY,oCY,pCY⟩ := CW
  have Sp := T.tag2_separate M M' m hostIn legs physical old root stem fringe W d bl hub b hb mates col' step
  obtain ⟨sO,sY,sA,sL⟩ := Sp
  have wf := (T.tag2WriteHub_value M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
    T.q_nonzero).2.1
  have ch := T.tag2_chains M M' m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP lCY wCY oCY pCY
    step
  have lv := T.tag2_leaves M M' m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP step
  have hw := T.tag2_hostWord M M' m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP step
  have how := T.tag2_hostOutWord M M' m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP step
  rw [e] at wf ch lv hw how
  exact { wf := wf
          coloured := col'
          shored := sh'
          nodes := T.tag2WriteBare_nodes M M' m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP
            col' step bare
          phys := by unfold physicalPetal; rw [hgr]; simp
          ends := T.tag2_ends M M' m hostIn legs physical old root stem fringe W d bl hub b step
          copyLegs := T.tag2_copyLegs M M' m hostIn legs physical old root stem fringe W d bl hub b hb col' step
          copy_rot := T.tag2_copyRot M M' m hostIn legs physical old root stem fringe W d bl hub b hb col' step
          paths := T.tag2_paths M M' m hostIn legs physical old root stem fringe W d bl hub b hb step
          chains := ch
          leaves := lv
          hostWord := hw
          hostOutWord := how
          stemOld := sO
          stemYs := sY
          stemsApart := sA
          leafOlds := sL }

end ReplayTable

end SymPlGH.Record.Direct
