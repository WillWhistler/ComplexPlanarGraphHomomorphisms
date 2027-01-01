module

public import SymPlGH.Even.Direct.CircleCutsGather
public import SymPlGH.Even.Direct.White.WhitePetalStateLabels
public import SymPlGH.Even.Direct.White.WhitePetalStateFoldFacts
public import SymPlGH.Even.Direct.White.WhitePetalStateClear
public import SymPlGH.Even.Direct.White.WhitePetalStateBare
public import SymPlGH.Even.Direct.White.WhitePetalStateAnchor

/-!
# The circle cuts of the move of tag 4

Theorem 14.10 and Lemmas 14.11, 14.23 and 14.34.

The gather of the interior of a white petal fuses it into one owner on the outer ribbon of the loop and unglues the
vacuum of its factor on the bank of the shore; the owner after the gather has at most one circle cut per strand start
more than the interior, a number polynomial in the size of the interior, and four
(`FoldedExtraction.nodeCutCount_gatherOwner_le`), at a state of the bundled drawing with the label invariants and the
replay facts (`FoldedExtraction.nodeCutCount_gatherOwner_le_of_labels`).

The circle cuts of the interior of the petal and of the old nodes outside it, at the program of the bundled front, are
those of the state (`nodeCutSum_tag4Interior_oldOut`). So the move of a white petal whose hub has degree at least four
keeps the circle cuts at a bare petal and at a clear, and at a fold adds at most one circle cut per strand start and a
number polynomial in the size of the interior (`Shape.tag4State_circle`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The owner with its first factor unglued is typed** on the program with the words of the ungluing, when the owner
reads words of the program, its factor and its map are typed, the map reads the current and the factor, and the vacuum
reads the empty word. -/
theorem typed_unglueFirst_of {m : Macro} {κ ω e₀ y : ℕ} {va J : SymPlGH.Record.Direct.Expr}
    (hw : (Expr.comp (.tensor (.coupon ω e₀ y) va) J).Within m.1.length) (hva : va.Typed m.1) (hJ : J.Typed m.1)
    (hsrc : J.src m.1 = m.1.word y ++ va.tgt m.1) (he₀ : m.1.word e₀ = []) :
    (unglueFirst κ e₀ (m.1.length + 1) va J m.1.length).Typed (m.1 ++ unglueWords m y) := by
  obtain ⟨⟨⟨we, wy⟩, wa⟩, wJ⟩ := hw
  obtain ⟨-, oldW, wz, ww, -⟩ := unglueWords_spec m wy
  have ey : (m.1 ++ unglueWords m y).word y = m.1.word y := oldW y wy
  refine Expr.typed_unglueFirst (y := y) (typed_append _ _ va wa hva) (typed_append _ _ J wJ hJ) ?_ ?_ ?_ ?_
  · rw [(Expr.words_append _ _ J wJ).1, (Expr.words_append _ _ va wa).2, wz, dualWord_dualWord]
    exact hsrc
  · rw [oldW e₀ we]
    exact he₀
  · rw [wz, ey]
  · rw [ww, ey]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

namespace FoldedExtraction

variable (X : T.FoldedExtraction)

/-- **A factor of a fused owner reads at most one letter**: the identity of the empty word or a vacuum coupon on its
current. -/
theorem tgtLen_vacuumFactor_le {ws : WordProgram} {F : FuseAddrs} {s : Bool} {o : Option ℕ}
    (h : T.VacuumFactor ws s (X.vexprE F o))
    (hl : ∀ ω ∈ T.vacua s, ws.word (F.letter (X.vacLetter ω) true) = [(X.vacLetter ω, true)]) :
    Expr.tgtLen ws (X.vexprE F o) ≤ 1 := by
  rcases h with ⟨w, hw, hw₀⟩ | ⟨l, hl', x, y, hxy⟩
  · rw [hw]
    show (ws.word w).length ≤ 1
    rw [hw₀]
    exact Nat.zero_le 1
  · cases o with
    | none => cases hxy
    | some ω' =>
      simp only [vexprE, Expr.coupon.injEq] at hxy
      obtain ⟨rfl, -, -⟩ := hxy
      show (ws.word (F.letter (X.vacLetter ω') true)).length ≤ 1
      rw [hl ω' hl']
      exact le_rfl

/-- The factors of a fused owner have no cap. -/
theorem capAddrs_vexprE (F : FuseAddrs) (o : Option ℕ) : Expr.capAddrs (X.vexprE F o) = [] := by
  cases o <;> rfl

/-- The factors of a fused owner are typed. -/
theorem typed_vexprE (F : FuseAddrs) (o : Option ℕ) (ws : WordProgram) : (X.vexprE F o).Typed ws := by
  cases o <;> trivial

/-- **The owner of the gathered interior of a petal has at most one circle cut per strand start more than the
interior** and a number polynomial in its size (Section 14): the fused owner, at a
state of the bundled drawing whose letters of one label are passage components and whose letters of the internal
ribbons are labelled (`nodeCutCount_fusedOwner_le`), with its vacuum on the bank of the shore unglued, which adds at
most four (`nodeCutCount_unglueLast_le`, `nodeCutCount_unglueFirst_le`: the other factor reads at most one letter). -/
theorem nodeCutCount_gatherOwner_le (htr : T.TransportContinues listOne tsrc)
    (hvac : ∀ s, ∀ ω ∈ T.vacua s, ∀ j, tsrc ω 0 1 j = none) (R : RouteTyping) (FR : X.FuseRouteTyped R)
    {mL : Macro} {s : Bool} {ℓ₁ ℓ₂ la u vo a b : ℕ} {X₁ IO : List ℕ} {Oold Z : List MacroVertex} {base : ℕ}
    (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) (recNodes : ∀ v ∈ Oold, T.RecordNode mL v)
    {ω : ℕ} (hω : (X.fusedNode mL Oold IO [(u,false)]).2.bankFactor s = some ω) {st : MacroState} (hst : st.1 = mL)
    (hLC : LabelComponents T listOne tsrc st)
    (hlab : ∀ e ∈ IO, ∀ j < (macroWord mL e).length, (positionLabel st (e, j)).isSome) :
    nodeCutCount listOne tsrc rail (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)).1
        (X.gatherOwner mL Oold IO u s ω (sweepName base 6 0)) ≤
      nodeCutSum listOne tsrc rail mL.1 Oold + st.strands.length +
        ((4 * (Oold.flatMap Prod.snd).length + 12) * IO.length + 12 * Oold.length + 10) := by
  have hfacts := X.gatherOwner_facts R FR H recNodes hω
  obtain ⟨-, hωv, -, -, -, progG, letterW⟩ := hfacts
  have P := X.petalFused R FR H
  have vIn : X.fusedOwner mL Oold IO [(u,false)] ∈ (X.fuseWrite mL Oold IO [(u,false)]).2.2 :=
    P.nodes.symm.subset List.mem_cons_self
  -- the fused owner
  have hF : nodeCutCount listOne tsrc rail (X.fuseWrite mL Oold IO [(u,false)]).1 (X.fusedOwner mL Oold IO [(u,false)])
      ≤ nodeCutSum listOne tsrc rail mL.1 Oold + st.strands.length +
        ((4 * (Oold.flatMap Prod.snd).length + 12) * IO.length + 12 * Oold.length + 4 * [(u,false)].length + 2) := by
    subst hst
    exact X.nodeCutCount_fusedOwner_le rail htr hvac H.wf H.hn H.kinds recNodes H.ports H.nodup H.bd_out (by simp)
      H.in_names H.oldBased H.plane H.joined hLC hlab
  simp only [List.length_cons, List.length_nil] at hF
  rw [progG]
  cases s with
  | false =>
    have hfa : (X.fusedNode mL Oold IO [(u,false)]).2.fa = some ω := hω
    have hv : (X.fusedOwner mL Oold IO [(u,false)]).1 = .inr (.comp (.tensor
        (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fb)
        (.coupon ω (X.fuseF mL Oold IO [(u,false)]).e₀ ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)))
        (X.fusedNode mL Oold IO [(u,false)]).2.map) := by
      show Sum.inr (X.ownerRecipe _ _) = _
      rw [ownerRecipe_fa hfa]
    have hw := P.wf.recipes _ vIn _ hv
    have hsrc : (X.fusedNode mL Oold IO [(u,false)]).2.map.src (X.fuseWrite mL Oold IO [(u,false)]).1 =
        (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fb).tgt
          (X.fuseWrite mL Oold IO [(u,false)]).1 ++
        (X.fuseWrite mL Oold IO [(u,false)]).1.word ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true) := by
      rw [P.mapSrc, hfa]
      rfl
    have hU := nodeCutCount_unglueLast_le listOne tsrc rail P.wf vIn (κ := X.currentCup ω)
      (r := sweepName base 6 0) hv (X.capAddrs_vexprE _ _) (by rw [letterW]; rfl)
      (typed_unglueLast_of hw (X.typed_vexprE _ _ _) P.mapTyped hsrc P.empty)
    have htl := X.tgtLen_vacuumFactor_le P.factorB fun ω' hω' => P.letter true ω' hω' true
    exact (show nodeCutCount listOne tsrc rail
        ((X.fuseWrite mL Oold IO [(u,false)]).1 ++ unglueWords (X.fuseWrite mL Oold IO [(u,false)])
          ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))
        (X.gatherOwner mL Oold IO u false ω (sweepName base 6 0)) ≤ _ from hU).trans (by omega)
  | true =>
    have hfb : (X.fusedNode mL Oold IO [(u,false)]).2.fb = some ω := hω
    have hv : (X.fusedOwner mL Oold IO [(u,false)]).1 = .inr (.comp (.tensor
        (.coupon ω (X.fuseF mL Oold IO [(u,false)]).e₀ ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))
        (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fa))
        (X.fusedNode mL Oold IO [(u,false)]).2.map) := by
      show Sum.inr (X.ownerRecipe _ _) = _
      rw [ownerRecipe_fb hfb]
    have hw := P.wf.recipes _ vIn _ hv
    have hsrc : (X.fusedNode mL Oold IO [(u,false)]).2.map.src (X.fuseWrite mL Oold IO [(u,false)]).1 =
        (X.fuseWrite mL Oold IO [(u,false)]).1.word ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true) ++
        (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fa).tgt
          (X.fuseWrite mL Oold IO [(u,false)]).1 := by
      rw [P.mapSrc, hfb]
      rfl
    have hU := nodeCutCount_unglueFirst_le listOne tsrc rail P.wf vIn (κ := X.currentCup ω)
      (r := sweepName base 6 0) hv (X.capAddrs_vexprE _ _) (by rw [letterW]; rfl)
      (typed_unglueFirst_of hw (X.typed_vexprE _ _ _) P.mapTyped hsrc P.empty)
    have htl := X.tgtLen_vacuumFactor_le P.factorA fun ω' hω' => P.letter false ω' hω' true
    exact (show nodeCutCount listOne tsrc rail
        ((X.fuseWrite mL Oold IO [(u,false)]).1 ++ unglueWords (X.fuseWrite mL Oold IO [(u,false)])
          ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))
        (X.gatherOwner mL Oold IO u true ω (sweepName base 6 0)) ≤ _ from hU).trans (by omega)

/-- **The owner of the gathered interior of a petal at a state with the label invariants and the replay facts** has at
most one circle cut per strand start more than the interior and a number polynomial in its size
(Lemmas 14.23 and 14.34): the internal ribbons of the interior carry old letters, which are labelled. -/
theorem nodeCutCount_gatherOwner_le_of_labels (htr : T.TransportContinues listOne tsrc)
    (hvac : ∀ s, ∀ ω ∈ T.vacua s, ∀ j, tsrc ω 0 1 j = none) (R : RouteTyping) (FR : X.FuseRouteTyped R)
    {mL : Macro} {s : Bool} {ℓ₁ ℓ₂ la u vo a b : ℕ} {X₁ IO : List ℕ} {Oold Z : List MacroVertex} {base : ℕ}
    (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) (recNodes : ∀ v ∈ Oold, T.RecordNode mL v)
    {ω : ℕ} (hω : (X.fusedNode mL Oold IO [(u,false)]).2.bankFactor s = some ω) {st : MacroState} (hst : st.1 = mL)
    (hRL : T.RouteLabels listOne tsrc st) {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    nodeCutCount listOne tsrc rail (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)).1
        (X.gatherOwner mL Oold IO u s ω (sweepName base 6 0)) ≤
      nodeCutSum listOne tsrc rail mL.1 Oold + st.strands.length +
        ((4 * (Oold.flatMap Prod.snd).length + 12) * IO.length + 12 * Oold.length + 10) := by
  refine X.nodeCutCount_gatherOwner_le listOne tsrc rail htr hvac R FR H recNodes hω hst hRL.2.1 fun e he j hj => ?_
  have hin := H.in_names e (List.mem_append_left _ he)
  have hold := (H.oldBased e (List.mem_append_left _ he)).1
  rw [← hst] at hin hold hj
  exact lr.positionLabel_isSome hin hold hj

/-- The fusion writer extends the program by the words of the fusion. -/
theorem fuseWrite_prog_eq (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    (X.fuseWrite m O IO Bd).1 = m.1 ++ X.fuseMoreOf m O IO Bd := rfl

end FoldedExtraction

/-- The arithmetic of the circle cuts of a fold. -/
theorem tag4Circle_arith {A c I S Q Φ : ℕ} (hA : c ≤ I + S + Q) (hsum : I + A = Φ) : A + c ≤ Φ + S + Q := by
  omega

/-- **The interior of the petal and the old nodes outside it carry the circle cuts of the state**
(Section 14): the bundled front is a step on old nodes of a written state, and its nodes that are not physical, the old
nodes renamed and the junctions of the move, are the interior and the others. -/
theorem nodeCutSum_tag4Interior_oldOut (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (oldNP : ∀ v ∈ old, T.physNode v = false) :
    nodeCutSum listOne tsrc rail (T.tag4WriteLoop M hostIn legs root stem fringe d base m).1
        (T.tag4Interior M hostIn legs root stem fringe d base m) +
      nodeCutSum listOne tsrc rail (T.tag4WriteLoop M hostIn legs root stem fringe d base m).1
        (T.tag4OldOut M hostIn legs root stem fringe old d base m) =
      nodeCutSum listOne tsrc rail m.1 m.2.2 := by
  have split := T.tag4Interior_split R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb step oldNP
  have pm := T.tag4Loop_nonPhys R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb step oldNP
  have hS := T.nodeCutSum_oldSteps listOne tsrc rail (T.tag4WriteLoop_oldSteps R Pone M m hostIn legs physical old
    root stem fringe W d w hub mates base hbase Ob₁ order nb) W.wf.recipes
  rw [← nodeCutSum_append_nodes, ← nodeCutSum_perm listOne tsrc rail _ (pm.trans split), T.nodeCutSum_nonPhys, hS]

/-- **The move of a white petal adds at most one circle cut per strand start** and a number polynomial in the size of
the interior of the petal (Section 14), at the host ribbons and COPY legs of a
route-typed shape with the label invariants and roots, stems and fringe leaves of written data of it, with a face
assignment of its stems, at a white leaf petal whose hub has degree at least four. The swept front of a bare petal and
the bundled front are steps on old nodes; the clear keeps the interior; the fold replaces the interior by the owner of
its gather (`FoldedExtraction.nodeCutCount_gatherOwner_le_of_labels`) at the state of the bundled front, which carries
the label invariants (`tag4Bundled_routeStep`). The typing data take the physical coupons, the fusion and the vacuum
decoders, the vacua are not of list `1` and are typed at their current only, the transport continues the letters it
copies and the vacua have no table source. -/
theorem Shape.tag4State_circle [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) {d : ℕ} (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R)
    (typed : s.RouteTyped T R) (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    (decTyped : ∀ s', ∀ ω ∈ T.vacua s', R.listOne (X.vacDecoder ω) = false →
      (([] : Word), [(X.vacLetter ω, true), (T.L.strand s', false)]) ∈ R.types (X.vacDecoder ω) ∧
        (X.vacDecoder ω ∈ T.oldLabels ∨ X.vacDecoder ω ∈ R.extraLabels))
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf)
    (htr : T.TransportContinues listOne tsrc) (hvac : ∀ s', ∀ ω ∈ T.vacua s', ∀ j, tsrc ω 0 1 j = none)
    (hRL : T.RouteLabels listOne tsrc s) :
    (Tag4Bare M stem fringe d → nodeCutSum listOne tsrc rail (T.tag4State X M hostIn legs root stem fringe d s).1.1
        (T.tag4State X M hostIn legs root stem fringe d s).1.2.2 = nodeCutSum listOne tsrc rail s.1.1 s.1.2.2) ∧
      nodeCutSum listOne tsrc rail (T.tag4State X M hostIn legs root stem fringe d s).1.1
          (T.tag4State X M hostIn legs root stem fringe d s).1.2.2 ≤
        nodeCutSum listOne tsrc rail s.1.1 s.1.2.2 + s.strands.length +
          ((4 * ((T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1).flatMap Prod.snd).length + 12) *
              (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1).length +
            12 * (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1).length + 10) := by
  have col := W.coloured
  have sh := W.shored
  have hbase : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun e he => s.drawingName_lt_freshBase he
  have mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W := fun W h => T.matesOn_old W h
  obtain ⟨-, -, blt, -, -, bb, -, -, -, -, -, -, -, -, -, -, -⟩ := w.facts col sh
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt, bb⟩
  obtain ⟨Ob₁, order⟩ := W.tag4_order w hub
  have e₀ : (T.tag4State X M hostIn legs root stem fringe d s).1 =
      T.tag4Write X M hostIn legs root stem fringe d s.freshBase s.1 := rfl
  rw [e₀]
  -- the bare petal: the swept front is a step on old nodes
  have hbare : Tag4Bare M stem fringe d →
      nodeCutSum listOne tsrc rail (T.tag4Write X M hostIn legs root stem fringe d s.freshBase s.1).1
        (T.tag4Write X M hostIn legs root stem fringe d s.freshBase s.1).2.2 =
      nodeCutSum listOne tsrc rail s.1.1 s.1.2.2 := fun hb => by
    rw [T.tag4Write_bare X M hostIn legs root stem fringe d s.freshBase s.1 hb]
    exact T.nodeCutSum_oldSteps listOne tsrc rail (T.tag4WriteSwept_oldSteps R P M s.1 hostIn legs physical old root
      stem fringe W d w hub mates s.freshBase hbase) W.wf.recipes
  refine ⟨hbare, ?_⟩
  by_cases hb : Tag4Bare M stem fringe d
  · rw [hbare hb, Nat.add_assoc]
    exact Nat.le_add_right _ _
  have nb := nb_of_not_bare hb
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  have hsum := nodeCutSum_tag4Interior_oldOut listOne tsrc rail R P M M' s.1 hostIn legs physical old root stem
    fringe W d w hub mates s.freshBase hbase Ob₁ order nb step oldNP
  have gOld : ∀ v ∈ old, T.GatherNode s.1 v := fun v hv =>
    ⟨shape.oldNodes v hv, shape.oldNatural v hv, shape.normalForm v hv, shape.oldPorts v hv⟩
  have kindsOld := X.fuseNode_of_shape vacOne vacTypes shape typed vacPorts cupsOld
  have typedAll := nodeTypedAt_of_routeTyped T R s typed
  obtain ⟨ds, cB, dsMem, -⟩ := W.chainAt bB s.freshBase 2
  cases hf : T.tag4Factor X M hostIn legs root stem fringe d s.freshBase s.1 with
  | none =>
    -- the clear: the interior read through the outer ribbon of the loop and the old nodes outside it
    obtain ⟨-, -, -, W', -⟩ := T.tag4Clear_facts R P X FR M M' s.1 hostIn legs physical old root stem fringe W d w hub
      mates s.freshBase hbase Ob₁ order nb col' sh' step F cB dsMem gOld shape.opposite shape.oldBased
      shape.plane.planar kindsOld typedAll hf
    rw [T.tag4Write_clear X M hostIn legs root stem fringe d s.freshBase s.1 hb hf, W'.nodeCutSum_eq listOne tsrc rail,
      nodeCutSum_append_nodes, nodeCutSum_renameNode]
    change nodeCutSum listOne tsrc rail (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1).1 _ +
      nodeCutSum listOne tsrc rail (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1).1 _ ≤ _
    rw [Nat.add_comm, hsum, Nat.add_assoc]
    exact Nat.le_add_right _ _
  | some ω =>
    -- the fold: the old nodes outside the interior and the owner of its gather
    obtain ⟨-, -, -, -, W', -⟩ := T.tag4Fold_facts R P X FR M M' s.1 hostIn legs physical old root stem fringe W d w
      hub mates s.freshBase hbase Ob₁ order nb col' sh' step F cB dsMem gOld shape.opposite shape.oldBased
      shape.plane.planar kindsOld typedAll decTyped hf
    -- the state of the bundled front carries the label invariants
    obtain ⟨Wh, -, -, lr, emptyB⟩ := shape.labelReplay
    have empty : ∀ k j, replayRecord (entranceLabel Wh) s.wiring (sweepName s.freshBase k j) = [] :=
      fun k j => emptyB _ (by unfold sweepName; omega)
    obtain ⟨wE, oE⟩ := T.tag4Events_wf R P M s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase
      hbase Ob₁ order
    have recAll : WiringWellFormed (s.wiring ++ T.tag4Events M hostIn legs root stem fringe d s.freshBase s.1) :=
      wiringWellFormed_append_steps s.freshBase 0 _ _ shape.wiring wE
        (fun ev hev iv hiv => Or.inl (s.recordName_lt_freshBase hev hiv)) oE
    have eE := T.tag4Events_eq M hostIn legs root stem fringe d s.freshBase s.1 hb
    have rec₂ : WiringWellFormed (s.wiring ++ T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1 ++
        T.tag4BundleEvents M hostIn legs root stem fringe d s.freshBase s.1) := by
      rw [List.append_assoc, ← eE]; exact recAll
    have FB := T.tag4Bundled_routeStep listOne tsrc P M s hostIn legs physical old root stem fringe W shape.opposite w
      hub Ob₁ order nb rec₂ lr empty
    -- the owner of the gather of the interior
    have recNodes : ∀ v ∈ old, T.RecordNode s.1 v := fun v hv => (gOld v hv).1
    have oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord s.1 p.1, a.1 ∈ T.oldLetters :=
      fun v hv => (gOld v hv).2.2.2
    have H := T.tag4Loop_fuseHyps R P X M M' s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase
      hbase Ob₁ order nb col' step F cB dsMem recNodes oldPorts shape.opposite shape.oldBased shape.plane.planar
      kindsOld typedAll
    have gL := T.tag4Loop_gatherNodes R P M s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase
      hbase Ob₁ order nb oldNP gOld
    have recInt : ∀ v ∈ T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1,
        T.RecordNode (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1) v :=
      fun v hv => (gL v (mem_bigonInterior.mp hv).1).1
    have hω' : (X.fusedNode (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1)
        [(sweepName s.freshBase 4 1, false)]).2.bankFactor (M.shore (M.pair d)) = some ω := hf
    have FB1 := FB.1 hRL
    have hA := X.nodeCutCount_gatherOwner_le_of_labels listOne tsrc rail htr hvac R FR H recInt hω' rfl FB1 FB.2
    simp only [MacroState.afterMove_strands] at hA
    -- the gather extends the program of the bundled front, whose old nodes outside the interior it keeps
    obtain ⟨-, -, -, -, -, progG, -⟩ := X.gatherOwner_facts R FR H recInt hω'
    have pm := T.tag4Loop_nonPhys R P M M' s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase
      hbase Ob₁ order nb step oldNP
    have hwL : ∀ v ∈ T.tag4OldOut M hostIn legs root stem fringe old d s.freshBase s.1, ∀ recipe,
        v.1 = .inr recipe → recipe.Within (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1).1.length :=
      fun v hv recipe hr => H.wf.recipes v (List.mem_filter.mp (pm.symm.subset (List.mem_filter.mp hv).1)).1 recipe hr
    have hOut : nodeCutSum listOne tsrc rail (T.tag4Gathered X M hostIn legs root stem fringe d s.freshBase s.1 ω).1
        (T.tag4OldOut M hostIn legs root stem fringe old d s.freshBase s.1) =
        nodeCutSum listOne tsrc rail (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1).1
          (T.tag4OldOut M hostIn legs root stem fringe old d s.freshBase s.1) := by
      rw [progG, X.fuseWrite_prog_eq, List.append_assoc, nodeCutSum_append listOne tsrc rail _ hwL]
    rw [T.tag4Write_folded X M hostIn legs root stem fringe d s.freshBase s.1 hb hf,
      W'.nodeCutSum_eq listOne tsrc rail, nodeCutSum_append_nodes, nodeCutSum_renameNode, nodeCutSum_singleton]
    change nodeCutSum listOne tsrc rail (T.tag4Gathered X M hostIn legs root stem fringe d s.freshBase s.1 ω).1 _ +
      nodeCutCount listOne tsrc rail (T.tag4Gathered X M hostIn legs root stem fringe d s.freshBase s.1 ω).1 _ ≤ _
    rw [hOut]
    exact tag4Circle_arith hA hsum

end ReplayTable

end SymPlGH.Record.Direct
