module

public import SymPlGH.Even.Direct.White.WhitePetalStateCore
public import SymPlGH.Even.Direct.Tag3.Tag3Anchor
public import SymPlGH.Even.Direct.RecipeRanges

/-!
# The anchor clauses through the move of a white petal

Lemma 14.11 and Section 14. A step writing old junctions keeps the anchor clauses of the
non-physical nodes: they are those before,
renamed, over the extended program, and grouping junctions (`ReplayTable.OldSteps.oldAnchor`). The owner of the
gathered interior of a petal satisfies them: it reads the labels of the fused owner, which avoids every label read by
no owner writer, and the current cup of the vacuum, an old coupon; its new cup reads the current of the vacuum or its
dual (`ReplayTable.FoldedExtraction.gatherOwner_oldAnchor`). So the move of a white petal whose hub has degree at least
four keeps the four clauses of the anchor at every node: no node a host passage, the owners avoiding every label read
by no writer of an owner, every vacuum reading one wire unflagged, and every cup factor of an owner reading a word of
old letters (`ReplayTable.Shape.tag4State_anchor`). So does a state with the values of the move of tag 4 at a state
and a row, the clauses after the move of the black leaf petal at a hub of degree two given
(`CoreProg.tag4Anchor_of_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **A step writing old junctions keeps the anchor clauses of the non-physical nodes** (for Lemma 14.13): they
are those before, renamed, over the extended program, and grouping junctions, which read the program after the step. -/
theorem OldSteps.oldAnchor {ws₀ : WordProgram} {e₀ : ℕ} {σ : ℕ → ℕ} {m m' : Macro} (h : T.OldSteps ws₀ e₀ σ m m')
    (wf' : m'.WellFormed) (hm : T.OldAnchor m.1 (T.nonPhys m.2.2)) : T.OldAnchor m'.1 (T.nonPhys m'.2.2) := by
  obtain ⟨⟨J,e,hJ⟩,more,hmore,-⟩ := h
  have inJ : ∀ v ∈ J, v ∈ m'.2.2 := fun v hv => by
    have : v ∈ T.nonPhys m'.2.2 := by rw [e]; exact List.mem_append_right _ hv
    exact (List.mem_filter.mp this).1
  rw [e,hmore]
  refine ((hm.rename σ).extend more).append (OldAnchor.of_junctions (e₀ := e₀) (fun v hv => ?_)
    (fun v hv recipe hr => ?_))
  · obtain ⟨w,ew,-⟩ := hJ v hv
    exact ⟨w,ew⟩
  · rw [← hmore]
    exact wf'.recipes v (inJ v hv) recipe hr

/-- The non-physical nodes of a drawing whose nodes satisfy the clauses carry the anchor clauses. -/
theorem oldAnchor_nonPhys {m : Macro} (wf : m.WellFormed) (noHostPass : ∀ v ∈ m.2.2, v.1 ≠ .inl T.hostPass)
    (clauses : T.NodeClauses m.1 m.2.2) : T.OldAnchor m.1 (T.nonPhys m.2.2) :=
  ⟨clauses.of_subset fun _ hv => (List.mem_filter.mp hv).1, fun v hv => noHostPass v (List.mem_filter.mp hv).1,
    fun v hv recipe hr => wf.recipes v (List.mem_filter.mp hv).1 recipe hr⟩

/-- The owner of a fused disk with a vacuum of the bank `false` is its map fed by the factor of the bank `true` beside
the coupon of the vacuum. -/
theorem ownerRecipe_fa {X : T.FoldedExtraction} {F : FuseAddrs} {pay : NFPay K} {ω : ℕ} (h : pay.fa = some ω) :
    X.ownerRecipe F pay =
      .comp (.tensor (X.vexprE F pay.fb) (.coupon ω F.e₀ (F.letter (X.vacLetter ω) true))) pay.map := by
  simp [FoldedExtraction.ownerRecipe, FoldedExtraction.vexprE, h]

/-- The owner of a fused disk with a vacuum of the bank `true` is its map fed by the coupon of the vacuum beside the
factor of the bank `false`. -/
theorem ownerRecipe_fb {X : T.FoldedExtraction} {F : FuseAddrs} {pay : NFPay K} {ω : ℕ} (h : pay.fb = some ω) :
    X.ownerRecipe F pay =
      .comp (.tensor (.coupon ω F.e₀ (F.letter (X.vacLetter ω) true)) (X.vexprE F pay.fa)) pay.map := by
  simp [FoldedExtraction.ownerRecipe, FoldedExtraction.vexprE, h]

/-- A factor of a fused owner is no cup. -/
theorem vexprE_ne_cup {X : T.FoldedExtraction} {F : FuseAddrs} (o : Option ℕ) (w : ℕ) : X.vexprE F o ≠ .cup w := by
  cases o <;> simp [FoldedExtraction.vexprE]

/-- The word written at the length of a program by the words of an ungluing is the dual of the word it unglues. -/
theorem word_unglueWords_dual (m : Macro) (y : ℕ) :
    (m.1 ++ unglueWords m y).word m.1.length = WordNode.dualWord (m.1.word y) := by
  have e : m.1 ++ unglueWords m y =
      (m.1 ++ [WordNode.dual y]) ++ [WordNode.cat m.1.length y, unglueLetter (m.1.word y)] := by
    simp [unglueWords]
  rw [e,WordProgram.word_append _ _ (by simp),word_dual_snoc]

namespace FoldedExtraction

variable (X : T.FoldedExtraction)

/-- **The owner of the gathered interior of a petal satisfies the anchor clauses** (for Lemma 14.13): it
reads the labels of the fused owner of the interior, which avoids every label read by no owner writer, and the current
cup of the vacuum, an old coupon; its new cup reads the current of the vacuum (bank `false`) or its dual (bank
`true`). -/
theorem gatherOwner_oldAnchor (R : RouteTyping) (FR : X.FuseRouteTyped R) {mL : Macro} {s : Bool}
    {ℓ₁ ℓ₂ la u vo a b : ℕ} {X₁ IO : List ℕ} {Oold Z : List MacroVertex} {base : ℕ}
    (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base)
    (recNodes : ∀ v ∈ Oold, T.RecordNode mL v) (avoid : ∀ l₀, T.OwnerFree l₀ → NodesAvoid l₀ Oold) {ω : ℕ}
    (hω : (X.fusedNode mL Oold IO [(u,false)]).2.bankFactor s = some ω)
    (within : ∀ recipe, (X.gatherOwner mL Oold IO u s ω (sweepName base 6 0)).1 = .inr recipe →
      recipe.Within (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)).1.length) :
    T.OldAnchor (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)).1
      [X.gatherOwner mL Oold IO u s ω (sweepName base 6 0)] := by
  have hfacts := X.gatherOwner_facts R FR H recNodes hω
  obtain ⟨-,hωv,-,-,-,progG,letterW⟩ := hfacts
  have hspec := X.fuseWrite_spec mL Oold IO [(u,false)] H.wf H.hn H.kinds H.ports H.nodup H.bd_out (by simp)
    H.in_names H.oldBased H.plane H.joined
  obtain ⟨-,-,wf₁,hw,-,-,-,triples,-,-,-,-⟩ := hspec
  have hinl : ∀ v ∈ Oold, ∀ l, v.1 = .inl l → l ∈ T.oldLabels := by
    intro v hv l hl
    rcases recNodes v hv with ⟨l',hl',e⟩ | ⟨recipe,e,-,-⟩
    · rw [hl,Sum.inl.injEq] at e
      rw [e]
      exact hl'
    · rw [hl] at e
      cases e
  have ownIn : X.fusedOwner mL Oold IO [(u,false)] ∈ (X.fuseWrite mL Oold IO [(u,false)]).2.2 :=
    hw.symm.subset (List.mem_append_right _ (List.mem_singleton_self _))
  have fusedWithin := wf₁.recipes _ ownIn _ rfl
  have hfo : ∀ l₀, T.OwnerFree l₀ → l₀ ∉ (X.ownerRecipe (X.fuseF mL Oold IO [(u,false)])
      (X.fusedNode mL Oold IO [(u,false)]).2).labels := fun l₀ hl₀ hl =>
    X.nodesAvoid_fusedOwner T hl₀ mL Oold IO [(u,false)] triples (avoid l₀ hl₀) hinl _ List.mem_cons_self _ rfl hl
  have κold := (X.cupOld s ω hωv).1
  have y_old : ∀ a ∈ [(X.vacLetter ω,true)], a.1 ∈ T.oldLetters := fun a ha => by
    rw [List.mem_singleton.mp ha]
    exact X.letterOld s ω hωv
  cases s with
  | false =>
    have hfa : (X.fusedNode mL Oold IO [(u,false)]).2.fa = some ω := hω
    have eR := ownerRecipe_fa (X := X) (F := X.fuseF mL Oold IO [(u,false)]) hfa
    rw [eR] at fusedWithin hfo
    obtain ⟨⟨-,-,yLt⟩,-⟩ := fusedWithin
    refine OldAnchor.owner (fun l₀ hl₀ hl => ?_) (fun vb' va J₀ e => ?_) (within _ rfl)
    · rcases unglueLast_labels (ω := ω) (x := (X.fuseF mL Oold IO [(u,false)]).e₀) hl with hl | rfl
      · exact hfo l₀ hl₀ hl
      · exact hl₀.old κold
    · simp only [gatherOwner,unglueLast,Expr.comp.injEq,Expr.tensor.injEq] at e
      obtain ⟨⟨e₁,e₂⟩,-⟩ := e
      refine ⟨fun w hw' => absurd (e₁.trans hw') (vexprE_ne_cup _ _),fun w hw' => ?_⟩
      rw [← e₂] at hw'
      cases hw'
      show MagicBlocks.OnWord T.oldLetters ((X.gatherWrite mL Oold IO u false ω (sweepName base 6 0)).1.word _)
      rw [progG,WordProgram.word_append _ _ yLt,letterW]
      exact y_old
  | true =>
    have hfb : (X.fusedNode mL Oold IO [(u,false)]).2.fb = some ω := hω
    have eR := ownerRecipe_fb (X := X) (F := X.fuseF mL Oold IO [(u,false)]) hfb
    rw [eR] at fusedWithin hfo
    obtain ⟨⟨⟨-,yLt⟩,-⟩,-⟩ := fusedWithin
    refine OldAnchor.owner (fun l₀ hl₀ hl => ?_) (fun vb' va J₀ e => ?_) (within _ rfl)
    · rcases unglueFirst_labels (ω := ω) (x := (X.fuseF mL Oold IO [(u,false)]).e₀)
        (y := (X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true) hl with hl | rfl
      · exact hfo l₀ hl₀ hl
      · exact hl₀.old κold
    · simp only [gatherOwner,unglueFirst,Expr.comp.injEq,Expr.tensor.injEq] at e
      obtain ⟨⟨e₁,e₂⟩,-⟩ := e
      refine ⟨fun w hw' => ?_,fun w hw' => absurd (e₂.trans hw') (vexprE_ne_cup _ _)⟩
      rw [← e₁] at hw'
      cases hw'
      show MagicBlocks.OnWord T.oldLetters ((X.gatherWrite mL Oold IO u true ω (sweepName base 6 0)).1.word _)
      rw [progG,word_unglueWords_dual,letterW]
      intro a ha
      obtain ⟨c,hc,e⟩ := mem_dualWord_fst ha
      rw [← e]
      exact y_old c hc

end FoldedExtraction

variable (T)

/-- **The move of a white petal whose hub has degree at least four keeps the anchor clauses at every
node** (for Lemma 14.13): at written data of a route-typed shape with a face assignment of
its stems, when no node of the state is a host passage and every node satisfies the node clauses, the same holds at
every node of the state after the move. The swept front renames the old nodes over the extended program; the clear
keeps the old nodes outside the interior of the petal and reads the interior through the outer ribbon of the loop; the
fold keeps the old nodes outside the interior and adds the owner of the gathered interior. -/
theorem Shape.tag4State_anchor [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) {d : ℕ} (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R)
    (typed : s.RouteTyped T R) (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word),[(X.vacLetter ω,true)]))
    (decTyped : ∀ s', ∀ ω ∈ T.vacua s', R.listOne (X.vacDecoder ω) = false →
      (([] : Word),[(X.vacLetter ω,true),(T.L.strand s',false)]) ∈ R.types (X.vacDecoder ω) ∧
        (X.vacDecoder ω ∈ T.oldLabels ∨ X.vacDecoder ω ∈ R.extraLabels))
    (col' : M'.Coloured) (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf)
    (noHostPass : ∀ v ∈ s.1.2.2, v.1 ≠ .inl T.hostPass) (clauses : T.NodeClauses s.1.1 s.1.2.2) :
    (∀ v ∈ (T.tag4State X M hostIn legs root stem fringe d s).1.2.2, v.1 ≠ .inl T.hostPass) ∧
      T.NodeClauses (T.tag4State X M hostIn legs root stem fringe d s).1.1
        (T.tag4State X M hostIn legs root stem fringe d s).1.2.2 := by
  have col := W.coloured
  have sh := W.shored
  have hbase : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun e he => s.drawingName_lt_freshBase he
  have mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W := fun W h => T.matesOn_old W h
  have oldIn : ∀ v ∈ old, v ∈ s.1.2.2 := fun v hv => W.nodes.symm.subset (List.mem_append_right _ hv)
  have gOld : ∀ v ∈ old, T.GatherNode s.1 v := fun v hv =>
    ⟨shape.oldNodes v hv,shape.oldNatural v hv,shape.normalForm v hv,shape.oldPorts v hv⟩
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col sh
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  obtain ⟨ds,cB,dsMem,-⟩ := W.chainAt bB s.freshBase 2
  obtain ⟨Ob₁,order⟩ := W.tag4_order w hub
  by_cases hb : Tag4Bare M stem fringe d
  · -- the swept front: the old nodes renamed by the contraction of the stem of the leaf, over the extended program
    have hF := T.tag4Bare_facts R P M M' s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase
      hbase Ob₁ order hb col' sh' step gOld shape.opposite shape.oldBased shape.plane.planar
    obtain ⟨-,-,-,W',⟨more,hm,-⟩,-⟩ := hF
    have anchor₀ : T.OldAnchor s.1.1 old :=
      ⟨clauses.of_subset oldIn, fun v hv => noHostPass v (oldIn v hv),
        fun v hv recipe hr => W.wf.recipes v (oldIn v hv) recipe hr⟩
    have a' : T.OldAnchor (T.tag4WriteSwept M hostIn legs root stem fringe d s.freshBase s.1).1
        (old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
          (stem (M.rot d)))))) := by
      rw [hm]
      exact (anchor₀.rename _).extend more
    have e : (T.tag4State X M hostIn legs root stem fringe d s).1 =
        T.tag4WriteSwept M hostIn legs root stem fringe d s.freshBase s.1 :=
      T.tag4Write_bare X M hostIn legs root stem fringe d s.freshBase s.1 hb
    rw [e]
    exact W'.anchorClauses a'
  · have nb := nb_of_not_bare hb
    have kindsOld := X.fuseNode_of_shape vacOne vacTypes shape typed
      (fun v hv => clauses.vacuumPorts v (oldIn v hv)) (fun v hv => clauses.cupsOld v (oldIn v hv))
    have typedAll := nodeTypedAt_of_routeTyped T R s typed
    -- the bundled front keeps the clauses of the nodes that are not physical
    have hL := T.tag4WriteLoop_spec R P M s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase
      hbase Ob₁ order nb
    obtain ⟨-,wfL,-⟩ := hL
    have sL := T.tag4WriteLoop_oldSteps R P M s.1 hostIn legs physical old root stem fringe W d w hub mates
      s.freshBase hbase Ob₁ order nb
    have anchorL := sL.oldAnchor wfL (oldAnchor_nonPhys W.wf noHostPass clauses)
    have pm := T.tag4Loop_nonPhys R P M M' s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase
      hbase Ob₁ order nb step oldNP
    have outSub : ∀ v ∈ T.tag4OldOut M hostIn legs root stem fringe old d s.freshBase s.1,
        v ∈ T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1).2.2 :=
      fun v hv => pm.symm.subset (List.mem_filter.mp hv).1
    have intSub : ∀ v ∈ T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1,
        v ∈ T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1).2.2 :=
      fun v hv => (mem_bigonInterior.mp hv).1
    cases hf : T.tag4Factor X M hostIn legs root stem fringe d s.freshBase s.1 with
    | none =>
      -- the clear: the old nodes outside the interior, and the interior read through the outer ribbon of the loop
      have hC := T.tag4Clear_facts R P X FR M M' s.1 hostIn legs physical old root stem fringe W d w hub mates
        s.freshBase hbase Ob₁ order nb col' sh' step F cB dsMem gOld shape.opposite shape.oldBased shape.plane.planar
        kindsOld typedAll hf
      obtain ⟨-,-,-,W',-⟩ := hC
      have aC : T.OldAnchor (T.tag4WriteClear M hostIn legs root stem fringe d s.freshBase
          (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1)
          (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1) s.1).1
          (T.tag4OldOut M hostIn legs root stem fringe old d s.freshBase s.1 ++
            (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1).map
              (renameNode (loopRename (sweepName s.freshBase 4 1) (sweepName s.freshBase 4 0)))) :=
        (anchorL.of_subset outSub).append ((anchorL.of_subset intSub).rename _)
      have e : (T.tag4State X M hostIn legs root stem fringe d s).1 =
          T.tag4WriteClear M hostIn legs root stem fringe d s.freshBase
            (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1)
            (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1) s.1 :=
        T.tag4Write_clear X M hostIn legs root stem fringe d s.freshBase s.1 hb hf
      rw [e]
      exact W'.anchorClauses aC
    | some ω =>
      -- the fold: the old nodes outside the interior, and the owner of the gathered interior
      have hF := T.tag4Fold_facts R P X FR M M' s.1 hostIn legs physical old root stem fringe W d w hub mates
        s.freshBase hbase Ob₁ order nb col' sh' step F cB dsMem gOld shape.opposite shape.oldBased shape.plane.planar
        kindsOld typedAll decTyped hf
      obtain ⟨-,-,-,-,W',-⟩ := hF
      have H := T.tag4Loop_fuseHyps R P X M M' s.1 hostIn legs physical old root stem fringe W d w hub mates
        s.freshBase hbase Ob₁ order nb col' step F cB dsMem (fun v hv => shape.oldNodes v hv) shape.oldPorts
        shape.opposite shape.oldBased shape.plane.planar kindsOld typedAll
      have hω : (X.fusedNode (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1)
          (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1)
          (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1)
          [(sweepName s.freshBase 4 1,false)]).2.bankFactor (M.shore (M.pair d)) = some ω := hf
      have gL := T.tag4Loop_gatherNodes R P M s.1 hostIn legs physical old root stem fringe W d w hub mates
        s.freshBase hbase Ob₁ order nb oldNP gOld
      have recInt : ∀ v ∈ T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1,
          T.RecordNode (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1) v :=
        fun v hv => (gL v (intSub v hv)).1
      have hG := X.gatherOwner_facts R FR H recInt hω
      obtain ⟨-,-,-,-,-,progG,-⟩ := hG
      have hW := X.fuseWrite_spec (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1) [(sweepName s.freshBase 4 1,false)] H.wf H.hn
        H.kinds H.ports H.nodup H.bd_out (by simp) H.in_names H.oldBased H.plane H.joined
      obtain ⟨-,-,-,-,-,-,-,-,ext₁,-⟩ := hW
      have ownIn : renameNode (loopRename (sweepName s.freshBase 4 1) (sweepName s.freshBase 4 0))
          (T.tag4FoldOwner X M hostIn legs root stem fringe d s.freshBase s.1 ω) ∈
          (T.tag4Folded X M hostIn legs root stem fringe d s.freshBase s.1 ω).2.2 :=
        W'.nodes.symm.subset (List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_,List.mem_singleton_self _,rfl⟩)))
      have aOwn := X.gatherOwner_oldAnchor R FR H recInt (anchorL.of_subset intSub).clauses.avoid hω
        (fun recipe hr => W'.wf.recipes _ ownIn recipe hr)
      have aOut : T.OldAnchor (X.gatherWrite (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1)
          (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1)
          (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1) (sweepName s.freshBase 4 1) (M.shore (M.pair d))
          ω (sweepName s.freshBase 6 0)).1 (T.tag4OldOut M hostIn legs root stem fringe old d s.freshBase s.1) := by
        rw [progG,ext₁]
        exact ((anchorL.of_subset outSub).extend _).extend _
      have aF : T.OldAnchor (T.tag4Folded X M hostIn legs root stem fringe d s.freshBase s.1 ω).1
          (T.tag4OldOut M hostIn legs root stem fringe old d s.freshBase s.1 ++
            [T.tag4FoldOwner X M hostIn legs root stem fringe d s.freshBase s.1 ω].map
              (renameNode (loopRename (sweepName s.freshBase 4 1) (sweepName s.freshBase 4 0)))) :=
        aOut.append (aOwn.rename _)
      have e : (T.tag4State X M hostIn legs root stem fringe d s).1 =
          T.tag4Folded X M hostIn legs root stem fringe d s.freshBase s.1 ω :=
        T.tag4Write_folded X M hostIn legs root stem fringe d s.freshBase s.1 hb hf
      rw [e]
      exact W'.anchorClauses aF

end ReplayTable

namespace CoreProg

open SymPlGH.Record SymPlGH.Record.Direct

section Core

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {G : Type} [CommGroup G] {k : ℕ}
  (lt : ScaleLedgers G k)

end Core

end CoreProg

end SymPlGH.Record.Direct
