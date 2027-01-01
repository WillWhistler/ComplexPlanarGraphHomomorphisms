module

public import SymPlGH.Even.Direct.White.WhitePetalStateCore
public import SymPlGH.Even.Direct.RecipeAnchorsMoves
public import SymPlGH.Even.Direct.Tag3.Tag3Anchor
public import SymPlGH.Even.Direct.FuseConnRot

/-!
# The shapes of the owners through the move of a white petal

Lemmas 14.11, 14.23 and 14.34. The shapes of the owners of a state (`RouteOwnerShapes`:
every owner recipe has a shape of the route, is anchored over every spelling, its occurrences read the empty word, its
decoders have leg targets, its caps are pure, its caps outside the island cores off the rails, its transports cross
words that are not empty and, as a typed state of old letters, it reads old letters at its ports outside the island
cores and at the ends of the cores) pass through the move of a white leaf petal whose hub has degree at least four
(`ReplayTable.Shape.tag4State_ownerShapes`), when the transport continues the letters it copies, no old label is of
list `1` or a decoder, the transport label is no decoder, the rails are kept by the duals of letters and the old letters
are off the rails.

Old steps keep them (`RouteOwnerShapes.of_oldSteps`): the nodes that are not physical after the step are the old ones,
renamed, and grouping junctions. So does the swept front of a bare petal, and so does the bundled front: there the
nodes that are not physical are renamed old nodes and junctions (`ReplayTable.tag4Loop_recipes`). The loop leaving
around a transparent interior writes no owner besides renamed owners of the bundled front. The fold writes one owner,
the fused owner of the interior with its vacuum on the bank of the shore unglued onto the born wire
(`ReplayTable.FoldedExtraction.gatherOwner_shapes`): the fused owner has the shape of the fusion, and the ungluing of
its last factor (shore `false`, `ownerShapes_unglueFused`) or of its first factor (shore `true`,
`ownerShapes_unglueFusedFirst`) through the current cup keeps it, the cup closing the dual of the word of an old
current, off the rails (`ReplayTable.FoldedExtraction.dualCurrent_off`). The core form
(`CoreProg.tag4OwnerShapes_of_eq`) holds for every state with the values of the move at a state and a row.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

section Owners

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {listOne decoder : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

end Owners

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **The dual of the word of a current is off the rails** when the current letter is old and the old letters are off
the rails: the dual letter keeps the name of the letter. -/
theorem dualCurrent_off {rail : Letter → Bool} (oldOff : ∀ a : Letter, a.1 ∈ T.oldLetters → rail a = false)
    {ws : WordProgram} {y z M : ℕ}
    (hy : ws.word y = [(M,true)]) {ws' : WordProgram} (wz : ws'.word z = WordNode.dualWord (ws.word y))
    (hM : M ∈ T.oldLetters) : ∀ a ∈ ws'.word z, rail a = false := by
  intro a ha
  rw [wz, hy] at ha
  simp only [WordNode.dualWord, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.mem_singleton] at ha
  rw [ha]
  exact oldOff _ hM

variable {listOne decoder : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} in
/-- **The owner of the gathered interior of a petal has a shape of the route** (Section 14): the
fused owner of the interior has the shape of the fusion when the owners of the bundled drawing
have shapes and the coupon nodes of the interior are not of list `1`; its vacuum on the bank of the shore is unglued
through the current cup, an old coupon not of list `1`, onto the born wire. It is anchored over every spelling, its
occurrences read the empty word, its decoders have leg targets, its caps are pure, its caps outside the island
cores close words off the rails, its transports cross words that are not empty, and it reads old letters at its ports
outside the island cores and at the ends of the cores as a typed state, in the program of the gathered drawing. -/
theorem gatherOwner_shapes [CharZero K] (htc : T.TransportContinues listOne tsrc)
    (oldNot : ∀ l ∈ T.oldLabels, listOne l = false) (decNot : ∀ l ∈ T.oldLabels, decoder l = false)
    (decTr : decoder T.transportLabel = false) (hdual : ∀ a, rail (dualLetter a) = rail a)
    (oldOff : ∀ a : Letter, a.1 ∈ T.oldLetters → rail a = false)
    (R : RouteTyping) (FR : X.FuseRouteTyped R) {mL : Macro} {s : Bool} {ℓ₁ ℓ₂ la u vo a b : ℕ} {X₁ IO : List ℕ}
    {Oold Z : List MacroVertex} {base : ℕ} (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) {ω : ℕ}
    (hω : (X.fusedNode mL Oold IO [(u,false)]).2.bankFactor s = some ω) {st : MacroState} (hst : st.1 = mL)
    (hs : RouteOwnerShapes T X listOne decoder tsrc rail T.transportLabel st) :
    ∀ r, (X.gatherOwner mL Oold IO u s ω (sweepName base 6 0)).1 = .inr r →
      RouteRecipeShape T X listOne decoder r ∧
        r.AnchoredRecipe (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)).1 listOne tsrc rail
          T.transportLabel ∧
        r.OccEmpty (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)).1 listOne ∧
        r.LegsOn (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)).1 decoder ∧
        r.PureCaps (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)).1 rail ∧
        r.CapsOff T.coreClose (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)).1 rail ∧
        r.TransportsLong (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)).1 T.transportLabel ∧
        r.PortsInTyped T.coreClose (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)).1
          (fun a => a.1 ∈ T.oldLetters) ∧
        Expr.IslandsR (T.ownerClose listOne)
          (fun e => e.StripWordsR T.CoreStrip (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)).1) r ∧
        Expr.IslandsR (T.ownerClose listOne)
          (Expr.CapRails rail (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)).1) r := by
  have hl := htc.1
  have htr := htc.2
  have hpa : ∀ L R, listOne (X.productAdjoint L R) = false := fun L R => oldNot _ (X.productAdjointOld L R).1
  have hvac : ∀ s, ∀ ω ∈ T.vacua s, listOne ω = false := fun s ω hω => oldNot ω (T.vacuaOld s ω hω)
  have hcup : ∀ s, ∀ ω ∈ T.vacua s, listOne (X.currentCup ω) = false :=
    fun s ω hω => oldNot _ (X.cupOld s ω hω).1
  obtain ⟨dr,rr⟩ := st
  obtain rfl : mL = dr := hst.symm
  have P := X.petalFused R FR H
  have hcoup : ∀ v ∈ Oold, ∀ l, v.1 = .inl l → listOne l = false := fun v hv l hl => oldNot l (H.oldNodes v hv l hl)
  have hcoupd : ∀ v ∈ Oold, ∀ l, v.1 = .inl l → decoder l = false := fun v hv l hl => decNot l (H.oldNodes v hv l hl)
  have F₀ := ownerShapes_fusedOwner hl htr hpa hvac hs Oold IO [(u,false)] H.wf H.hn H.kinds H.ports H.nodup H.bd_out
    (by simp) H.in_names H.oldBased H.plane H.joined hcoup hcoupd decTr
    (fun L R => decNot _ (X.productAdjointOld L R).1) (fun s ω hω => decNot ω (T.vacuaOld s ω hω)) oldOff
  have ownIn : X.fusedOwner mL Oold IO [(u,false)] ∈ (X.fuseWrite mL Oold IO [(u,false)]).2.2 :=
    P.nodes.symm.subset List.mem_cons_self
  have hin : (X.ownerRecipe (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2).Within
      (X.fuseWrite mL Oold IO [(u,false)]).1.length := P.wf.recipes _ ownIn _ rfl
  cases s with
  | false =>
    have hfa : (X.fusedNode mL Oold IO [(u,false)]).2.fa = some ω := hω
    have hωv : ω ∈ T.vacua false := by
      have hva := P.factorA
      rw [hfa] at hva
      rcases hva with ⟨w,hw,-⟩ | ⟨l,hl',x,y,hxy⟩
      · cases hw
      · simp only [vexprE,Expr.coupon.injEq] at hxy
        rw [hxy.1]; exact hl'
    have hv := P.wf.recipes _ ownIn
      (.comp (.tensor (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fb)
        (.coupon ω (X.fuseF mL Oold IO [(u,false)]).e₀
          ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)))
        (X.fusedNode mL Oold IO [(u,false)]).2.map) (by
          show Sum.inr (X.ownerRecipe _ _) = _
          rw [ownerRecipe,hfa]
          rfl)
    have ix := hv.1.2.1
    have iy := hv.1.2.2
    obtain ⟨-,old,wz,ww,-⟩ := unglueWords_spec (X.fuseWrite mL Oold IO [(u,false)]) iy
    intro r hr
    obtain rfl := Sum.inr.inj hr
    have gw : (X.gatherWrite mL Oold IO u false ω (sweepName base 6 0)).1 =
        (X.fuseWrite mL Oold IO [(u,false)]).1 ++ unglueWords (X.fuseWrite mL Oold IO [(u,false)])
          ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true) := rfl
    rw [gw]
    exact ownerShapes_unglueFused hfa ⟨F₀.1,F₀.2.1.append hin _,F₀.2.2.1.append hin _,F₀.2.2.2.1.append hin _,
        F₀.2.2.2.2.1.append hin _,F₀.2.2.2.2.2.1.append hin _,
        F₀.2.2.2.2.2.2.1.append hin _,F₀.2.2.2.2.2.2.2.1.append hin _,
        F₀.2.2.2.2.2.2.2.2.1.stripWords_append _ hin, F₀.2.2.2.2.2.2.2.2.2.capRails_append _ hin⟩
      (X.cupOld false ω hωv).1 (hvac false ω hωv) (hcup false ω hωv) ((old _ ix).trans P.empty)
      (by rw [ww,wz,List.length_append,length_dualWord]; omega) (by rw [wz,length_dualWord,old _ iy])
      (decNot _ (X.cupOld false ω hωv).1) (dualCurrent_off oldOff (P.letter false ω hωv true) wz
        (X.letterOld false ω hωv))
  | true =>
    have hfb : (X.fusedNode mL Oold IO [(u,false)]).2.fb = some ω := hω
    have hωv : ω ∈ T.vacua true := by
      have hvb := P.factorB
      rw [hfb] at hvb
      rcases hvb with ⟨w,hw,-⟩ | ⟨l,hl',x,y,hxy⟩
      · cases hw
      · simp only [vexprE,Expr.coupon.injEq] at hxy
        rw [hxy.1]; exact hl'
    have hv := P.wf.recipes _ ownIn
      (.comp (.tensor (.coupon ω (X.fuseF mL Oold IO [(u,false)]).e₀
          ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))
        (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fa))
        (X.fusedNode mL Oold IO [(u,false)]).2.map) (by
          show Sum.inr (X.ownerRecipe _ _) = _
          rw [ownerRecipe,hfb]
          rfl)
    have ix := hv.1.1.1
    have iy := hv.1.1.2
    obtain ⟨-,old,wz,ww,-⟩ := unglueWords_spec (X.fuseWrite mL Oold IO [(u,false)]) iy
    intro r hr
    obtain rfl := Sum.inr.inj hr
    have gw : (X.gatherWrite mL Oold IO u true ω (sweepName base 6 0)).1 =
        (X.fuseWrite mL Oold IO [(u,false)]).1 ++ unglueWords (X.fuseWrite mL Oold IO [(u,false)])
          ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true) := rfl
    rw [gw]
    exact ownerShapes_unglueFusedFirst hfb ⟨F₀.1,F₀.2.1.append hin _,F₀.2.2.1.append hin _,
        F₀.2.2.2.1.append hin _,F₀.2.2.2.2.1.append hin _,F₀.2.2.2.2.2.1.append hin _,
        F₀.2.2.2.2.2.2.1.append hin _,F₀.2.2.2.2.2.2.2.1.append hin _,
        F₀.2.2.2.2.2.2.2.2.1.stripWords_append _ hin, F₀.2.2.2.2.2.2.2.2.2.capRails_append _ hin⟩
      (X.cupOld true ω hωv).1 (hvac true ω hωv) (hcup true ω hωv) ((old _ ix).trans P.empty)
      (by rw [ww,wz,List.length_append,length_dualWord]; omega) (by rw [wz,old _ iy]) hdual
      (decNot _ (X.cupOld true ω hωv).1) (dualCurrent_off oldOff (P.letter true ω hωv true) wz
        (X.letterOld true ω hωv))

end ReplayTable.FoldedExtraction

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The nodes of the bundled front that are not physical are renamed old nodes or grouping
junctions** (Lemmas 14.11 and 14.23). -/
theorem tag4Loop_recipes (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (base : ℕ)
    (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (oldNP : ∀ v ∈ old, T.physNode v = false) :
    ∀ v ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2, ∀ r, v.1 = .inr r →
      (∃ u ∈ old, u.1 = .inr r) ∨ ∃ w, r = junctionRecipe m.1.length w := by
  have pmM := T.nonPhys_written W oldNP
  obtain ⟨⟨J,eJ,hJ⟩,-⟩ := T.tag4WriteLoop_oldSteps R Pone M m hostIn legs physical old root stem fringe W d w hub
    mates base hbase Ob₁ order nb
  intro v hv r hr
  have hvN : v ∈ T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2 :=
    List.mem_filter.mpr ⟨hv,by simp [ReplayTable.physNode,hr]⟩
  rw [eJ] at hvN
  rcases List.mem_append.mp hvN with hvN | hvN
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hvN
    exact Or.inl ⟨u,pmM.subset hu,hr⟩
  · obtain ⟨w',hw,-,-⟩ := hJ v hvN
    rw [hw] at hr
    exact Or.inr ⟨w',(Sum.inr.inj hr).symm⟩

variable (listOne decoder : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) in
/-- **The move of a white petal keeps the shapes of the owners** (Section 14): at the host ribbons
and COPY legs of a route-typed shape and roots, stems and fringe leaves of written data
of it, with a face assignment of its stems, at a white leaf petal whose hub has degree at least four. Hypotheses: the
transport is of list `1` and continues the letters it copies; no old label is of list `1` or a decoder (the product
adjoints, the vacua, their current cups and the coupons of the old nodes are old labels); the transport label is no
decoder; the rails are kept by the duals of letters; the old letters are off the rails. -/
theorem Shape.tag4State_ownerShapes [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) {d : ℕ} (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R)
    (typed : s.RouteTyped T R) (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word),[(X.vacLetter ω,true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf)
    (htc : T.TransportContinues listOne tsrc) (oldNot : ∀ l ∈ T.oldLabels, listOne l = false)
    (decNot : ∀ l ∈ T.oldLabels, decoder l = false) (decTr : decoder T.transportLabel = false)
    (hdual : ∀ a, rail (dualLetter a) = rail a) (oldOff : ∀ a : Letter, a.1 ∈ T.oldLetters → rail a = false) :
    RouteOwnerShapes T X listOne decoder tsrc rail T.transportLabel s →
      RouteOwnerShapes T X listOne decoder tsrc rail T.transportLabel
        (T.tag4State X M hostIn legs root stem fringe d s) := by
  intro hs
  have oldOne : ∀ v ∈ old, ∀ l, v.1 = .inl l → listOne l = false := by
    intro v hv l hl
    rcases shape.oldNodes v hv with ⟨l', hl', hvl⟩ | ⟨r, hr, -⟩
    · rw [hl] at hvl
      cases hvl
      exact oldNot _ hl'
    · rw [hl] at hr
      cases hr
  have col := W.coloured
  have sh := W.shored
  have hbase : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun e he => s.drawingName_lt_freshBase he
  have mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W := fun W h => T.matesOn_old W h
  have hwf : ∀ v ∈ s.1.2.2, ∀ r, v.1 = .inr r → r.Within s.1.1.length := W.wf.recipes
  have oldIn : ∀ v ∈ old, v ∈ s.1.2.2 := fun v hv => W.nodes.symm.subset (List.mem_append_right _ hv)
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col sh
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  obtain ⟨Ob₁,order⟩ := W.tag4_order w hub
  by_cases hb : Tag4Bare M stem fringe d
  · -- the swept front: an old step
    have e : (T.tag4State X M hostIn legs root stem fringe d s).1 =
        T.tag4WriteSwept M hostIn legs root stem fringe d s.freshBase s.1 :=
      T.tag4Write_bare X M hostIn legs root stem fringe d s.freshBase s.1 hb
    have hO := T.tag4WriteSwept_oldSteps R P M s.1 hostIn legs physical old root stem fringe W d w hub mates
      s.freshBase hbase
    rw [← e] at hO
    exact hs.of_oldSteps hwf hO
  · have nb := nb_of_not_bare hb
    have kindsOld := X.fuseNode_of_shape vacOne vacTypes shape typed vacPorts cupsOld
    have typedAll := nodeTypedAt_of_routeTyped T R s typed
    obtain ⟨ds,cB,dsMem,-⟩ := W.chainAt bB s.freshBase 2
    have H := T.tag4Loop_fuseHyps R P X M M' s.1 hostIn legs physical old root stem fringe W d w hub mates
      s.freshBase hbase Ob₁ order nb col' step F cB dsMem (fun v hv => shape.oldNodes v hv) shape.oldPorts
      shape.opposite shape.oldBased shape.plane.planar kindsOld typedAll
    have rL := T.tag4Loop_recipes R P M s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase
      hbase Ob₁ order nb oldNP
    obtain ⟨-,moreL,hmoreL,-⟩ := T.tag4WriteLoop_oldSteps R P M s.1 hostIn legs physical old root stem fringe W d w
      hub mates s.freshBase hbase Ob₁ order nb
    -- an owner of the bundled front is an old owner or a junction
    have ownL : ∀ v ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1).2.2, ∀ r, v.1 = .inr r →
        (∃ u ∈ s.1.2.2, u.1 = .inr r) ∨ (RouteRecipeShape T X listOne decoder r ∧
          ∀ ws : WordProgram, r.AnchoredRecipe ws listOne tsrc rail T.transportLabel ∧ r.OccEmpty ws listOne ∧
            r.LegsOn ws decoder ∧ r.PureCaps ws rail ∧ r.CapsOff T.coreClose ws rail ∧
              r.TransportsLong ws T.transportLabel ∧ r.PortsInTyped T.coreClose ws (fun a => a.1 ∈ T.oldLetters) ∧
                Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip ws) r ∧
                  Expr.IslandsR (T.ownerClose listOne) (Expr.CapRails rail ws) r) := by
      intro v hv r hr
      rcases rL v hv r hr with ⟨u,hu,hur⟩ | ⟨w',rfl⟩
      · exact Or.inl ⟨u,oldIn u hu,hur⟩
      · exact Or.inr ⟨(ownerShapes_junction (T := T) (X := X) (listOne := listOne) (decoder := decoder) (tsrc := tsrc)
          (rail := rail) (tl := T.transportLabel) (ws := []) _ w').1,fun ws =>
          (ownerShapes_junction (T := T) (X := X) (listOne := listOne) (decoder := decoder) (tsrc := tsrc)
            (rail := rail) (tl := T.transportLabel) (ws := ws) _ w').2⟩
    cases hf : T.tag4Factor X M hostIn legs root stem fringe d s.freshBase s.1 with
    | none =>
      -- the clear: the interior read through the outer ribbon of the loop, the other nodes kept
      have C := X.petalGather_clear R FR H hf
      obtain ⟨-,-,-,-,-,-,wuL,-,-⟩ := T.tag4WriteLoop_words R P M s.1 hostIn legs physical old root stem fringe W d w
        hub mates s.freshBase hbase Ob₁ order nb
      have C' := C
      rw [wuL] at C'
      obtain ⟨-,-,-,-,nodesC,-⟩ := T.tag4WriteClear_spec R P M s.1 hostIn legs physical old root stem fringe W d w hub
        mates s.freshBase hbase Ob₁ order nb (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1) _ C'
      have e : (T.tag4State X M hostIn legs root stem fringe d s).1 =
          T.tag4WriteClear M hostIn legs root stem fringe d s.freshBase
            (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1)
            (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1) s.1 :=
        T.tag4Write_clear X M hostIn legs root stem fringe d s.freshBase s.1 hb hf
      refine hs.of_owners hwf (more := moreL) (by rw [e]; exact hmoreL) fun v hv r hr => ?_
      rw [e] at hv ⊢
      have inL : ∃ v₀ ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1).2.2, v₀.1 = v.1 := by
        rcases List.mem_append.mp (nodesC.subset hv) with hv' | hv'
        · exact ⟨v,C.hn.symm.subset (List.mem_append_right _ hv'),rfl⟩
        · rcases List.mem_append.mp hv' with hv' | hv'
          · obtain ⟨v₀,hv₀,rfl⟩ := List.mem_map.mp hv'
            exact ⟨v₀,C.hn.symm.subset (List.mem_append_left _ (by simp [clearRegion,hv₀])),rfl⟩
          · rw [List.mem_singleton] at hv'
            rw [hv'] at hr
            exact absurd hr (by simp [copyNode])
      obtain ⟨v₀,hv₀,e₀⟩ := inL
      rcases ownL v₀ hv₀ r (e₀.trans hr) with h' | ⟨h₁,h₂⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h₁,h₂ _⟩
    | some ω =>
      -- the fold: the owner of the gathered interior, the other nodes kept
      have hω' : (X.fusedNode (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1)
          (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1)
          (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1)
          [(sweepName s.freshBase 4 1,false)]).2.bankFactor (M.shore (M.pair d)) = some ω := hf
      obtain ⟨sc,-,G,-,-⟩ := X.petalGather_fold R FR H hω'
      obtain ⟨-,-,-,-,-,-,wuL,-,-⟩ := T.tag4WriteLoop_words R P M s.1 hostIn legs physical old root stem fringe W d w
        hub mates s.freshBase hbase Ob₁ order nb
      have G' := G
      rw [wuL] at G'
      obtain ⟨-,-,-,-,nodesF,-⟩ := T.tag4WriteFold_spec R P M s.1 hostIn legs physical old root stem fringe W d w hub
        mates s.freshBase hbase Ob₁ order nb X ω (sweepName s.freshBase 6 0) []
        (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1)
        [T.tag4FoldOwner X M hostIn legs root stem fringe d s.freshBase s.1 ω]
        (T.tag4Outer M hostIn legs root stem fringe old d s.freshBase s.1)
        (T.tag4Gathered X M hostIn legs root stem fringe d s.freshBase s.1 ω) sc G'
      have hsL : RouteOwnerShapes T X listOne decoder tsrc rail T.transportLabel
          ((T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1,s.2) : MacroState) :=
        hs.of_oldSteps hwf (T.tag4WriteLoop_oldSteps R P M s.1 hostIn legs physical old root stem fringe W d w hub
          mates s.freshBase hbase Ob₁ order nb)
      have gO := X.gatherOwner_shapes htc oldNot decNot decTr hdual oldOff R FR H hω'
        (st := (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1,s.2)) rfl hsL
      have e : (T.tag4State X M hostIn legs root stem fringe d s).1 =
          T.tag4Folded X M hostIn legs root stem fringe d s.freshBase s.1 ω :=
        T.tag4Write_folded X M hostIn legs root stem fringe d s.freshBase s.1 hb hf
      have pW := (X.fuseWrite_spec (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1) [(sweepName s.freshBase 4 1,false)] H.wf H.hn
        H.kinds H.ports H.nodup H.bd_out (by simp) H.in_names H.oldBased H.plane H.joined).2.2.2.2.2.2.2.2.1
      obtain ⟨-,-,-,-,-,progG,-⟩ := X.gatherOwner_facts R FR H (fun v hv =>
        (T.tag4Loop_gatherNodes R P M s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase hbase
          Ob₁ order nb oldNP (fun v hv => ⟨shape.oldNodes v hv,shape.oldNatural v hv,shape.normalForm v hv,
            shape.oldPorts v hv⟩) v (mem_bigonInterior.mp hv).1).1) hω'
      refine hs.of_owners hwf (more := moreL ++ (X.fuseMoreOf (T.tag4WriteLoop M hostIn legs root stem fringe d
        s.freshBase s.1) (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1) [(sweepName s.freshBase 4 1,false)] ++
        unglueWords (X.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1)
          (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1)
          (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1) [(sweepName s.freshBase 4 1,false)])
          ((X.fuseF (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1)
            (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1)
            (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1)
            [(sweepName s.freshBase 4 1,false)]).letter (X.vacLetter ω) true)))
        (by rw [e]; show (T.tag4Gathered X M hostIn legs root stem fringe d s.freshBase s.1 ω).1 = _
            rw [progG,pW,hmoreL]; simp only [List.append_assoc]) fun v hv r hr => ?_
      rw [e] at hv ⊢
      have progF : (T.tag4Folded X M hostIn legs root stem fringe d s.freshBase s.1 ω).1 =
          (T.tag4Gathered X M hostIn legs root stem fringe d s.freshBase s.1 ω).1 := rfl
      rcases List.mem_append.mp (nodesF.subset hv) with hv' | hv'
      · rcases ownL v (G.before.symm.subset (List.mem_append_right _ hv')) r hr with h' | ⟨h₁,h₂⟩
        · exact Or.inl h'
        · exact Or.inr ⟨h₁,h₂ _⟩
      · rcases List.mem_append.mp hv' with hv' | hv'
        · obtain ⟨v₀,hv₀,rfl⟩ := List.mem_map.mp hv'
          rw [List.mem_singleton] at hv₀
          subst hv₀
          refine Or.inr ?_
          rw [progF]
          exact gO r hr
        · exfalso
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hv'
          rcases hv' with rfl | rfl | rfl | rfl <;> simp [copyNode,decoderNode,cornerNode] at hr

end ReplayTable

namespace CoreProg

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.UnitEquation

section Core

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {G : Type} [CommGroup G] {k : ℕ}
  (lt : ScaleLedgers G k)

variable (listOne decoder : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) in
/-- **A state with the values of the move of tag 4 keeps the shapes of the owners** (Section 14):
for a state `u` with the values of `tag4Next_of_eq` on a route-typed shape, under the
hypotheses of `ReplayTable.Shape.tag4State_ownerShapes`. At a hub of degree two the shapes after the move of the black
leaf petal at the corner `rot d` of the leaf enter as `shapes2`. -/
theorem tag4OwnerShapes_of_eq [CharZero K] (X : T.FoldedExtraction) (val : ScalarLedger G k →* K)
    (entrance : MacroState) (M M' : LiveMap) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s.1 hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (noPass : ∀ v ∈ physical, v.1 ≠ .inl T.hostPass) (mv : M.WhitePetalAt (stepDart step)) (col' : M'.Coloured)
    (cut : M.CutStep M' (dartCrosswalk M.count (M.vertexErased (stepDart step)))
      (fun o => M.vertexSplice (stepDart step) (M.rot o)) M.pair)
    {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R) (typed : s.1.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w))
    (htc : T.TransportContinues listOne tsrc) (oldNot : ∀ l ∈ T.oldLabels, listOne l = false)
    (decNot : ∀ l ∈ T.oldLabels, decoder l = false) (decTr : decoder T.transportLabel = false)
    (hdual : ∀ a, rail (dualLetter a) = rail a) (oldOff : ∀ a : Letter, a.1 ∈ T.oldLetters → rail a = false)
    (shapes2 : M.face (M.rot (stepDart step)) = M.pair (stepDart step) →
      ∀ {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf},
        WrittenData T M s.1.1 hostIn legs physical old root stem fringe →
        RouteOwnerShapes T X listOne decoder tsrc rail T.transportLabel s.1 →
          RouteOwnerShapes T X listOne decoder tsrc rail T.transportLabel
            (T.tag2State M hostIn legs root stem fringe (M.rot (stepDart step)) s.1))
    (u : DirectState MacroState G k) (sc : K)
    (heq : ∀ {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf},
      WrittenData T M s.1.1 hostIn legs physical old root stem fringe →
      (M.face (M.rot (stepDart step)) ≠ M.pair (stepDart step) →
        (¬Tag4Bare M stem fringe (stepDart step) →
          X.FuseTakes (T.tag4WriteLoop M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1)
            (T.tag4Interior M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1)
            (T.tag4IO M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1)
            [(sweepName s.1.freshBase 4 1, false)]) →
        u.1 = T.tag4State X M hostIn legs root stem fringe (stepDart step) s.1 ∧ val u.2 = val s.2 * sc ∧
          sc = T.tag4Scale X M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1) ∧
      (M.face (M.rot (stepDart step)) = M.pair (stepDart step) →
        u = (T.tag2State M hostIn legs root stem fringe (M.rot (stepDart step)) s.1,
          s.2 * lt.q ^ tag2Exp M hostIn fringe (M.rot (stepDart step)) s.1.freshBase) ∧
          val u.2 = val s.2 * sc ∧ sc = (T.q : K) ^ tag2Exp M hostIn fringe (M.rot (stepDart step)) s.1.freshBase)) :
    RouteOwnerShapes T X listOne decoder tsrc rail T.transportLabel s.1 →
      RouteOwnerShapes T X listOne decoder tsrc rail T.transportLabel u.1 := by
  intro hs
  by_cases hub : M.face (M.rot (stepDart step)) = M.pair (stepDart step)
  · -- the hub has degree two: the shapes after the move of the black leaf petal at the corner of the leaf
    obtain ⟨root,stem,fringe,W⟩ := shape.writtenData col sh noPass
    obtain ⟨e₁,-,-⟩ := (heq W).2 hub
    have e₁' : u.1 = T.tag2State M hostIn legs root stem fringe (M.rot (stepDart step)) s.1 := by rw [e₁]
    rw [e₁']
    exact shapes2 hub W hs
  · -- the hub has degree at least four: the move of the white petal at written data with a face assignment
    obtain ⟨root,stem,fringe,W,rf,f₁,f₂,f₃,f₄⟩ := shape.writtenFaces T col sh noPass
    have F : StemFaces T M s.1.1 old stem fringe rf := ⟨f₁,f₂,f₃,f₄⟩
    obtain ⟨e₁,-,-⟩ := (heq W).1 hub (ReplayTable.Shape.tag4Fuses T X entrance M M' s.1 hostIn legs physical old
      shape mv hub P typed vacOne vacTypes vacPorts cupsOld col' cut W F)
    rw [e₁]
    exact ReplayTable.Shape.tag4State_ownerShapes T listOne decoder tsrc rail X entrance M M' s.1 hostIn legs physical
      old shape mv hub P FR typed vacOne vacTypes vacPorts cupsOld col' cut W F htc oldNot decNot decTr hdual oldOff hs

end Core

end CoreProg

end SymPlGH.Record.Direct
