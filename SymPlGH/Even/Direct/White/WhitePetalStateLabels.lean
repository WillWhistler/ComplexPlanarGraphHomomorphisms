module

public import SymPlGH.Even.Direct.White.WhitePetalStateCore
public import SymPlGH.Even.Direct.White.WhitePetalFoldLabels
public import SymPlGH.Even.Direct.White.WhitePetalUnglueFirstLabels
public import SymPlGH.Even.Direct.White.WhitePetalBundleLabels
public import SymPlGH.Even.Direct.Tag3.Tag3GatherLabels
public import SymPlGH.Even.Direct.Tag3.Tag3NamesRun

/-!
# The label invariants through the move of a white petal

Lemmas 14.11 and 14.34. The
move of a white leaf petal whose hub has degree at least four (`ReplayTable.tag4State`) is reached from a written
route-typed shape by steps that carry the label invariants of a state. The swept front, with the pass of `P_i` over `F`
and the clearing of the stem of `P_j`, and the bundle of the loop chain come first
(`ReplayTable.tag4Bundled_routeStep`). At a clear the loop leaves around the transparent interior
(`ReplayTable.tag4Clear_routeStep`). At a fold the born wire `sweepName base 6 0` starts, the interior is fused, the
vacuum of the fused owner on the bank of the shore is unglued onto the born wire
(`ReplayTable.FoldedExtraction.gatherUnglue_routeStep`), the hub is folded and the born wire continues onto itself
(`ReplayTable.tag4Fold_routeStep`). The born wire names no event of the move (`ReplayTable.tag4Events_namesBefore`),
the fusion keeps the two ends of the old ribbons (`ReplayTable.FoldedExtraction.fuseWrite_opposite`) and the other legs
of the hub COPY node carry strand words (`ReplayTable.tag4OtherLegs_words`).

So the move carries the label invariants of a state (`ReplayTable.Shape.tag4State_routeLabels`), and so does a state
with the values of the move at a state and a row (`CoreProg.tag4RouteLabels_of_eq`), when the transport continues the
letters it copies, the old labels have no table source, the owner recipes of the old nodes continue every letter at most
once and the strand correspondence of the fusion holds; at a hub of degree two the labels after the move of the black
leaf petal at the corner of the leaf enter as a hypothesis.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- Six of the eight distinct ribbons of the gathered region of a petal, the born wire last. -/
theorem nodup_fold_six {α : Type} {a b c d e f g h : α} (H : [a,b,c,d,e,f,g,h].Nodup) : [a,b,d,e,f,c].Nodup := by
  have p : [a,b,d,e,f,c].Perm [a,b,c,d,e,f] :=
    ((List.perm_middle (a := c) (l₁ := [d,e,f]) (l₂ := [])).cons b).cons a
  exact p.nodup_iff.mpr (H.sublist (List.sublist_append_left [a,b,c,d,e,f] [g,h]))

/-- The leg of `P_j` and the two host ribbons of its corner are not the ribbons the fold removes or the two it adds. -/
theorem fold_ports_apart {α : Type} {a b c d e f g h x y : α} (H : [a,b,c,d,e,f,g,h].Nodup)
    (hx : f ≠ x ∧ g ≠ x ∧ h ≠ x) (hy : f ≠ y ∧ g ≠ y ∧ h ≠ y) :
    f ∉ [a,b,d,x,y] ∧ g ∉ [a,b,d,x,y] ∧ h ∉ [a,b,d,x,y] := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at H ⊢
  obtain ⟨⟨-,-,-,-,af,ag,ah⟩,⟨-,-,-,bf,bg,bh⟩,-,⟨-,df,dg,dh⟩,-,-,-⟩ := H
  exact ⟨⟨fun e => af e.symm,fun e => bf e.symm,fun e => df e.symm,hx.1,hy.1⟩,
    ⟨fun e => ag e.symm,fun e => bg e.symm,fun e => dg e.symm,hx.2.1,hy.2.1⟩,
    ⟨fun e => ah e.symm,fun e => bh e.symm,fun e => dh e.symm,hx.2.2,hy.2.2⟩⟩

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **The fusion of a disk keeps the two ends of the old ribbons** (Section 14): the ribbons left are those outside the
internal ones, with their words; their ports on the disk are boundary ports, which the fused owner reads. -/
theorem fuseWrite_opposite {m : Macro} {O Z : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)}
    (wf : m.WellFormed) (hn : m.2.2.Perm (O ++ Z)) (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v)
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO)
    (bdNd : (Bd.map Prod.fst).Nodup) (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e))
    (plane : PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse])) (joined : RowsJoined (O.map Prod.snd) Bd)
    (opp : OldOpposite T.oldLetters m) : OldOpposite T.oldLetters (X.fuseWrite m O IO Bd) := by
  obtain ⟨-,-,-,nodes₁,rowEq,-,-,-,-,names₁,words₁,-⟩ := X.fuseWrite_spec m O IO Bd wf hn kinds ports nd bd_out bdNd
    in_names oldBased plane joined
  intro e he hold
  obtain ⟨he₀,hI⟩ := (names₁ e).mp he
  rw [words₁ e he₀ hI] at hold
  have keep : ∀ q ∈ m.2.2.flatMap Prod.snd, q.1 = e → q ∈ (X.fuseWrite m O IO Bd).2.2.flatMap Prod.snd := by
    intro q hq hqe
    obtain ⟨v,hv,hqv⟩ := List.mem_flatMap.mp hq
    rcases List.mem_append.mp (hn.subset hv) with hv' | hv'
    · have hq' : q ∈ O.flatMap Prod.snd := List.mem_flatMap.mpr ⟨v,hv',hqv⟩
      rcases List.mem_append.mp (ports.subset hq') with h | h
      · exact absurd (by rw [← hqe]; exact mem_bothEnds.mp h) hI
      · have e₁ : (X.fusedOwner m O IO Bd).2 = Bd := rowEq
        refine List.mem_flatMap.mpr ⟨X.fusedOwner m O IO Bd,
          nodes₁.symm.subset (List.mem_append_right _ (List.mem_singleton_self _)),?_⟩
        rw [e₁]
        exact h
    · exact List.mem_flatMap.mpr ⟨v,nodes₁.symm.subset (List.mem_append_left _ hv'),hqv⟩
  obtain ⟨hf,ht⟩ := opp e he₀ hold
  exact ⟨keep _ hf rfl,keep _ ht rfl⟩

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) in
/-- **The ungluing of the vacuum of the fused interior of a petal carries the label invariants of a state**
(Lemmas 14.11 and 14.34), with the same labelled letters: the vacuum `ω` of the bank of the shore is
unglued onto the born wire `sweepName base 6 0`, from a state on the fused drawing that keeps the two ends of its old
ribbons, when the labelled letters of the born wire read the current letter of the vacuum, its labels stay on it and
the old labels have no table source. -/
theorem gatherUnglue_routeStep [CharZero K] (hold : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    (R : RouteTyping) (FR : X.FuseRouteTyped R) {mL : Macro} {s : Bool} {ℓ₁ ℓ₂ la u vo a b : ℕ} {X₁ IO : List ℕ}
    {Oold Z : List MacroVertex} {base : ℕ} (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) {ω : ℕ}
    (hω : (X.fusedNode mL Oold IO [(u,false)]).2.bankFactor s = some ω) (st : MacroState)
    (hst : st.1 = X.fuseWrite mL Oold IO [(u,false)]) (rec : WiringWellFormed st.wiring)
    (opp : OldOpposite T.oldLetters st.1) (own : OwnLabels (· = sweepName base 6 0) st) {L : ℕ → LabelledWord}
    (lr : LabelReplay T st L) (hLr : (L (sweepName base 6 0)).map Prod.fst = [(X.vacLetter ω,true)]) :
    RouteStep T listOne tsrc st (st.afterMove (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)) []) L := by
  obtain ⟨dr,more⟩ := st
  obtain rfl : dr = X.fuseWrite mL Oold IO [(u,false)] := hst
  have P := X.petalFused R FR H
  obtain ⟨sc,-,G,-,-⟩ := X.petalGather_fold R FR H hω
  have ownIn : X.fusedOwner mL Oold IO [(u,false)] ∈ (X.fuseWrite mL Oold IO [(u,false)]).2.2 :=
    P.nodes.symm.subset List.mem_cons_self
  cases s with
  | false =>
    have hfa : (X.fusedNode mL Oold IO [(u,false)]).2.fa = some ω := hω
    have hωv : ω ∈ T.vacua false := by
      have hva := P.factorA
      rw [hfa] at hva
      rcases hva with ⟨w,hw,-⟩ | ⟨l,hl,x,y,hxy⟩
      · cases hw
      · simp only [vexprE,Expr.coupon.injEq] at hxy
        rw [hxy.1]; exact hl
    have letterWord := P.letter false ω hωv true
    have hv : (X.fusedOwner mL Oold IO [(u,false)]).1 = .inr (.comp
        (.tensor (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fb)
          (.coupon ω (X.fuseF mL Oold IO [(u,false)]).e₀
            ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)))
        (X.fusedNode mL Oold IO [(u,false)]).2.map) := by
      show Sum.inr (X.ownerRecipe _ _) = _
      rw [ownerRecipe,hfa]
      rfl
    have y_old : ∀ c ∈ (X.fuseWrite mL Oold IO [(u,false)]).1.word
        ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true), c.1 ∈ T.oldLetters := by
      rw [letterWord]
      intro c hc
      rw [List.mem_singleton] at hc
      rw [hc]
      exact X.letterOld false ω hωv
    have hone : ((X.fuseWrite mL Oold IO [(u,false)]).1.word
        ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)).length = 1 := by
      rw [letterWord]; rfl
    exact unglueWriteLast_routeStep T listOne tsrc hold (X.fuseWrite mL Oold IO [(u,false)],more)
      (X.fusedOwner mL Oold IO [(u,false)])
      (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fb)
      (X.fusedNode mL Oold IO [(u,false)]).2.map (X.currentCup ω) ω (X.fuseF mL Oold IO [(u,false)]).e₀
      ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true) (sweepName base 6 0) rec P.wf G.wf ownIn
      P.fresh hv (T.vacuaOld false ω hωv) (X.cupOld false ω hωv).1 P.empty y_old hone opp own lr
      (hLr.trans letterWord.symm)
  | true =>
    have hfb : (X.fusedNode mL Oold IO [(u,false)]).2.fb = some ω := hω
    have hωv : ω ∈ T.vacua true := by
      have hvb := P.factorB
      rw [hfb] at hvb
      rcases hvb with ⟨w,hw,-⟩ | ⟨l,hl,x,y,hxy⟩
      · cases hw
      · simp only [vexprE,Expr.coupon.injEq] at hxy
        rw [hxy.1]; exact hl
    have letterWord := P.letter true ω hωv true
    have hv : (X.fusedOwner mL Oold IO [(u,false)]).1 = .inr (.comp
        (.tensor (.coupon ω (X.fuseF mL Oold IO [(u,false)]).e₀
            ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))
          (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fa))
        (X.fusedNode mL Oold IO [(u,false)]).2.map) := by
      show Sum.inr (X.ownerRecipe _ _) = _
      rw [ownerRecipe,hfb]
      rfl
    have y_old : ∀ c ∈ (X.fuseWrite mL Oold IO [(u,false)]).1.word
        ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true), c.1 ∈ T.oldLetters := by
      rw [letterWord]
      intro c hc
      rw [List.mem_singleton] at hc
      rw [hc]
      exact X.letterOld true ω hωv
    have hone : ((X.fuseWrite mL Oold IO [(u,false)]).1.word
        ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true)).length = 1 := by
      rw [letterWord]; rfl
    exact unglueWriteFirst_routeStep T listOne tsrc hold (X.fuseWrite mL Oold IO [(u,false)],more)
      (X.fusedOwner mL Oold IO [(u,false)])
      (X.vexprE (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2.fa)
      (X.fusedNode mL Oold IO [(u,false)]).2.map (X.currentCup ω) ω (X.fuseF mL Oold IO [(u,false)]).e₀
      ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true) (sweepName base 6 0) rec P.wf G.wf ownIn
      P.fresh hv (T.vacuaOld true ω hωv) (X.cupOld true ω hωv).1 P.empty y_old hone opp own lr
      (hLr.trans letterWord.symm)

end ReplayTable.FoldedExtraction

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The other legs of the hub COPY node of the bundled front carry strand words** (Lemma 14.11): they are legs of the
COPY node of the hub after the move. -/
theorem tag4OtherLegs_words (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ x ∈ tag4OtherLegs M legs root stem d base, ∃ t,
      macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m) x = [(T.L.strand t,false)] := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col sh
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  set mL := T.tag4WriteLoop M hostIn legs root stem fringe d base m with hmL
  obtain ⟨-,-,-,w₂,-,-,-,-,-⟩ := T.tag4WriteLoop_words R Pone M m hostIn legs physical old root stem fringe W d w hub
    mates base hbase Ob₁ order nb
  have hF : ∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
      T.tag4LoopPhysical M hostIn legs root stem fringe d base),
      macroWord mL e = macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e := fun e he =>
    (T.tag4Loop_wordsR R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁ order nb e
      he).2.2
  have legB : macroWord mL (legName (M.name (M.face (M.rot d)))) = [(T.L.strand (M.shore (M.pair d)),false)] := by
    rw [← W.ends _ bB]; exact w₂
  have CW := T.chains4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁ order
    step mL hF legB
  have CL := T.copy_legs4 M M' m hostIn legs physical old root stem fringe W d base w hub Ob₁ order col' step
  have hubCopy : copyNode T.L (legName (M.name (M.face (M.rot d))) :: tag4OtherLegs M legs root stem d base) ∈
      M'.copies T.L (legs4 M legs root stem d base) :=
    (T.copies4_perm M M' col col' sh legs root stem d base w hub step).symm.subset
      (List.mem_append_right _ (List.mem_singleton_self _))
  intro x hx
  obtain ⟨v₀,hv₀,e⟩ := List.mem_map.mp hubCopy
  have e' := congrArg (fun v : MacroVertex => v.2.map Prod.fst) e
  simp only [copyNode,List.map_map,Function.comp_def,List.map_id'] at e'
  have hx' : x ∈ legs4 M legs root stem d base v₀ := by rw [e']; exact List.mem_cons_of_mem _ hx
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ((CL v₀ hv₀).subset hx')
  have kB : k ∈ M'.blackDarts := (List.mem_filter.mp hk).1
  exact ⟨_,(CW k kB).1 _ (by rw [linkLegs_eq_cons_tail]; exact List.mem_cons_self)⟩

/-- **The events of the move of a white petal name old ribbons and slots of the steps before `5`**
(for Lemma 14.13): the pass
of `P_i` over `F` reads old ribbons and slots of the steps `0` and `1`, the clearing of the stem of `P_j` old ribbons
and slots of the step `2`, the bundle of the loop chain ribbons of the swept front and slots of the step `4`. -/
theorem tag4Events_namesBefore (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (base : ℕ)
    (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)]) :
    NamesBefore base 5 (T.tag4Events M hostIn legs root stem fringe d base m) := by
  have col := W.coloured
  obtain ⟨alt,dvlt,blt,ab,dvb,bb,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col W.shored
  have aB : M.pair d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨alt,ab⟩
  have dvB : M.rot d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨dvlt,dvb⟩
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  by_cases hb : Tag4Bare M stem fringe d
  · rw [T.tag4Events_bare M hostIn legs root stem fringe d base m hb]
    exact fun _ h => absurd h List.not_mem_nil
  rw [tag4Events,ite_eq_right hb]
  have nb := nb_of_not_bare hb
  -- the pass
  have olds := tag4Leaves_leafOld W w hub
  obtain ⟨fresh,-,-⟩ := T.tag4Swept_fresh M m hostIn legs physical old root stem fringe W d w hub base hbase
  have ndOld : ((tag4Leaves M hostIn stem fringe d).flatMap leafOld).Nodup := by
    rw [olds]
    exact List.Nodup.of_map _ (List.nodup_append.mp (List.nodup_append.mp fresh).1).1
  have oldLt : ∀ e ∈ (tag4Leaves M hostIn stem fringe d).flatMap leafOld, e < base := by
    intro e he
    rw [olds,List.flatMap_append] at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨f,hf,he'⟩ := List.mem_flatMap.mp he
      exact hbase e (W.fringe_names aB e (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he'⟩))
    · obtain ⟨f,hf,he'⟩ := List.mem_flatMap.mp he
      exact hbase e (W.fringe_names dvB e (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he'⟩))
  have hσ : PassSlots base 0 3 (tag4Rename M fringe d base) ((tag4Leaves M hostIn stem fringe d).flatMap leafOld) :=
    ⟨fun e _ => ⟨3 + oldIndex (tag4Olds M fringe d) e,by omega,rfl⟩,
      fun e _ e' _ h => tag4Rename_injective M fringe d base h⟩
  have Pn : NamesBefore base 2 (if tag4Leaves M hostIn stem fringe d = [] then [] else
      passEvents (fun e => (macroWord (T.tag4Merged M hostIn legs root stem d m) e).length)
        (fun j => sweepName base 1 (3 + j)) (tag4Rename M fringe d base) (tag4Leaves M hostIn stem fringe d)
        (sweepName base 0 1) (sweepName base 0 2)) := by
    split_ifs
    · exact fun _ h => absurd h List.not_mem_nil
    · exact (passEvents_step_wf_of _ base 0 1 2 3 _ _ (by decide) (by decide) ndOld hσ
        fun e he => Or.inl (oldLt e he)).2.1
  -- the clearing
  have one : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail ≠ [] := by
    rw [order]; simp
  have crossOld : ∀ p ∈ chainCross (stem (M.face (M.rot d))),
      p.1 < base ∨ ∃ k' j, k' < 2 ∧ p.1 = sweepName base k' j := by
    intro p hp
    have hp' : p.1 ∈ (chainCross (stem (M.face (M.rot d)))).map Prod.fst := List.mem_map_of_mem hp
    rw [chainCross_fst] at hp'
    obtain ⟨l,hl,e⟩ := List.mem_map.mp hp'
    refine Or.inl (hbase _ (W.stemNames bB _ (List.mem_append_right _ ?_)))
    rw [← e]
    rcases linkOuter_mem l with h | h <;> rw [h] <;> exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
  have Cn := clearStepEvents_names (T.tag4Passed M hostIn legs root stem fringe d base m) base 2 _ _ one crossOld
  -- the bundle of the loop chain
  obtain ⟨-,wfF,-,nodesF,-,-,-,namesSw,-⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old root stem
    fringe W d w hub mates base hbase Ob₁ order nb
  have inF : ∀ y ∈ chainYs (tag4LoopLinks M hostIn legs root stem fringe d base),
      y ∈ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.1.map Prod.fst := fun y hy =>
    Macro.portList_mem _ wfF ((List.sublist_append_left _ _).subperm.trans nodesF.symm.subperm)
      (chainYs_mem_portList _ _ _ y hy)
  have Pf : ∀ y ∈ chainYs (tag4LoopLinks M hostIn legs root stem fringe d base),
      y < base ∨ ∃ k j, k < 5 ∧ y = sweepName base k j := by
    intro y hy
    rcases namesSw y (inF y hy) with h | ⟨k,j,hk,e⟩
    · exact Or.inl (hbase y h)
    · exact Or.inr ⟨k,j,by omega,e⟩
  have Bn := clearEvents_names_in (P := fun e => e < base ∨ ∃ k j, k < 5 ∧ e = sweepName base k j)
    (fun e => (macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e).length)
    (fun j => sweepName base 4 (2 + j)) (tag4LoopLinks M hostIn legs root stem fringe d base) []
    (sweepName base 4 0) (sweepName base 4 1) (Or.inr ⟨4,0,by omega,rfl⟩) (Or.inr ⟨4,1,by omega,rfl⟩)
    (fun l hl => ⟨Pf _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩),Pf _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)⟩)
    (fun j _ => Or.inr ⟨4,2 + j,by omega,rfl⟩) (fun x hx => by simp [chainMiddles] at hx)
  exact ((Pn.mono (by omega)).append (Cn.mono (by omega))).append fun ev hev iv hiv =>
    Bn iv.1 (List.mem_flatMap.mpr ⟨ev,hev,List.mem_map_of_mem hiv⟩)

/-- **The swept front and the bundle of the loop chain carry the label invariants of a state** (for
Lemma 14.13): from a state on a written drawing that keeps the two ends of its old ribbons, with the replay facts
and no labelled letters on the slots of the move, when the record stays well formed with the events of both. -/
theorem tag4Bundled_routeStep {R : RouteTyping} (P : T.PhysicalOne R) (M : LiveMap) (s : MacroState)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (opp : OldOpposite T.oldLetters s.1) {d : ℕ}
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (rec : WiringWellFormed (s.wiring ++ T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1 ++
      T.tag4BundleEvents M hostIn legs root stem fringe d s.freshBase s.1))
    {L : ℕ → LabelledWord} (lr : LabelReplay T s L) (emptyL : ∀ k j, L (sweepName s.freshBase k j) = []) :
    RouteStep T listOne tsrc s
      ((s.afterMove (T.tag4WriteSwept M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1)).afterMove
          (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1)
          (T.tag4BundleEvents M hostIn legs root stem fringe d s.freshBase s.1))
      (replayRecord (replayRecord L (T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1))
        (T.tag4BundleEvents M hostIn legs root stem fringe d s.freshBase s.1)) := by
  have hbase : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun e he => s.drawingName_lt_freshBase he
  have one : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail ≠ [] := by
    rw [order]; simp
  have Fr := T.tag4Swept_labelStep listOne tsrc P M s hostIn legs physical old root stem fringe W opp w hub
    (wiringWellFormed_of_append_left rec) lr emptyL
  have Bu := T.tag4Loop_labelStep listOne tsrc P M s.1 hostIn legs physical old root stem fringe W w hub s.freshBase
    hbase Ob₁ order nb (s.afterMove (T.tag4WriteSwept M hostIn legs root stem fringe d s.freshBase s.1)
      (T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1)) rfl rec Fr.1.2 (fun j => by
        rw [T.tag4FrontEvents_off M hostIn legs root stem fringe d s.freshBase s.1 one L 4 j (by omega)]
        exact emptyL 4 j)
  have R₁ : RouteStep T listOne tsrc s (s.afterMove (T.tag4WriteSwept M hostIn legs root stem fringe d s.freshBase s.1)
      (T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1))
      (replayRecord L (T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1)) :=
    ⟨fun hs => RouteLabels.of_carriesOn Fr.1.1 Fr.2 hs,Fr.1.2⟩
  exact R₁.trans Bu.route

/-- **The loop leaving around a transparent interior carries the label invariants of a state** (for
Lemma 14.13), with the same labelled letters: from a state on the bundled front of a written drawing whose fused
interior has no vacuum on the bank of the shore. -/
theorem tag4Clear_routeStep [CharZero K] (X : T.FoldedExtraction) (R : RouteTyping) (Pone : T.PhysicalOne R)
    (FR : X.FuseRouteTyped R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base) ds)
    (dsMem : ∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.rot d)) ∧ k ≠ M.face (M.rot d))
    (gOld : ∀ v ∈ old, T.GatherNode m v) (opp : OldOpposite T.oldLetters m) (based : T.OldBased m)
    (planar : m.toMap.IsPlanar) (kindsOld : ∀ v ∈ old, X.FuseNode m.1 (macroWord m) v)
    (typedAll : ∀ v ∈ m.2.2, NodeTypedAt T R m v)
    (hf : T.tag4Factor X M hostIn legs root stem fringe d base m = none) (st : MacroState)
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L)
    (hst : st.1 = T.tag4WriteLoop M hostIn legs root stem fringe d base m) :
    RouteStep T listOne tsrc st (st.afterMove (T.tag4WriteClear M hostIn legs root stem fringe d base
      (T.tag4IO M hostIn legs root stem fringe d base m) (T.tag4Interior M hostIn legs root stem fringe d base m) m)
      []) L := by
  obtain ⟨dr,rr⟩ := st
  obtain rfl : dr = T.tag4WriteLoop M hostIn legs root stem fringe d base m := hst
  have recNodes : ∀ v ∈ old, T.RecordNode m v := fun v hv => (gOld v hv).1
  have oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters := fun v hv => (gOld v hv).2.2.2
  have H := T.tag4Loop_fuseHyps R Pone X M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb col' step F cB dsMem recNodes oldPorts opp based planar kindsOld typedAll
  have C := X.petalGather_clear R FR H hf
  obtain ⟨-,-,-,w₂L,-,-,wuL,wvoL,-⟩ := T.tag4WriteLoop_words R Pone M m hostIn legs physical old root stem fringe W d
    w hub mates base hbase Ob₁ order nb
  have otherL := T.tag4OtherLegs_words R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base
    hbase Ob₁ order nb col' step
  have wX : ∀ o ∈ linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d))) ::
      (tag4OtherLegs M legs root stem d base ++ []), ∀ c ∈ macroWord
        (T.tag4WriteLoop M hostIn legs root stem fringe d base m) o, c.1 ∉ T.oldLetters := by
    intro o ho c hc
    rcases List.mem_cons.mp ho with rfl | ho
    · rw [w₂L,List.mem_singleton] at hc
      rw [hc]
      exact T.strand_notOld _
    · obtain ⟨t,ht⟩ := otherL o (by simpa using ho)
      rw [ht,List.mem_singleton] at hc
      rw [hc]
      exact T.strand_notOld _
  have cl := T.petalClear_labelStepOn listOne tsrc (T.tag4WriteLoop M hostIn legs root stem fringe d base m,rr) H.wf
    (M.shore (M.pair d))
    (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
    (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
    (sweepName base 4 1) (sweepName base 4 0) (tag4OtherLegs M legs root stem d base) []
    (T.tag4IO M hostIn legs root stem fringe d base m) (T.tag4Interior M hostIn legs root stem fringe d base m) _
    (macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m) (sweepName base 4 1)) C.hn C.distinct
    (fun e he => C.apart e (by simpa using he)) C.ioApart C.interior.nodup C.interior.ports wX rfl
    (wvoL.trans wuL.symm) lr
  exact ⟨fun hs => RouteLabels.of_carriesOn cl.1.1 cl.2 hs,cl.1.2⟩

/-- The state after starts and three moves without events keeps the record and has the starts after those of the
state. -/
theorem MacroState.withStarts_afterMove₃ (p : MacroState) (S : List StrandStart) (d₁ d₂ d₃ : Macro) :
    ((((p.withStarts S).afterMove d₁ []).afterMove d₂ []).afterMove d₃ []).wiring = p.wiring ∧
      ((((p.withStarts S).afterMove d₁ []).afterMove d₂ []).afterMove d₃ []).strands = p.strands ++ S := by
  simp [MacroState.afterMove,MacroState.withStarts,MacroState.wiring,MacroState.strands]

/-- **The fold of a petal carries the label invariants of a state** (for Lemma 14.13): from a state
on the bundled front of a written drawing whose fused interior has the vacuum `ω` on
the bank of the shore, the start of the born wire `sweepName base 6 0`, the fusion of the interior, the ungluing of its
vacuum onto the born wire and the fold reach every state on the folded drawing whose replay is that of the state with
the starts of the born wire; when the born wire names no event of the record and no strand start, the transport
continues the letters it copies, the old labels have no table source, the strand correspondence of the fusion holds and
the owner recipes of the old nodes continue every letter at most once. -/
theorem tag4Fold_routeStep [CharZero K] (X : T.FoldedExtraction) (R : RouteTyping) (Pone : T.PhysicalOne R)
    (FR : X.FuseRouteTyped R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base) ds)
    (dsMem : ∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.rot d)) ∧ k ≠ M.face (M.rot d))
    (gOld : ∀ v ∈ old, T.GatherNode m v) (opp : OldOpposite T.oldLetters m) (based : T.OldBased m)
    (planar : m.toMap.IsPlanar) (kindsOld : ∀ v ∈ old, X.FuseNode m.1 (macroWord m) v)
    (typedAll : ∀ v ∈ m.2.2, NodeTypedAt T R m v)
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hold : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    (FJ : X.FuseJoinsStmt listOne tsrc) (FS : X.FuseStartsStmt listOne tsrc)
    (once : ∀ v ∈ old, ∀ r, v.1 = .inr r → r.TablesOnce m.1 listOne tsrc) {ω : ℕ}
    (hf : T.tag4Factor X M hostIn legs root stem fringe d base m = some ω) (st : MacroState)
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L)
    (hst : st.1 = T.tag4WriteLoop M hostIn legs root stem fringe d base m) (rec : WiringWellFormed st.wiring)
    (rRec : sweepName base 6 0 ∉ recordNames st.wiring) (rStr : ∀ x ∈ st.strands, x.1 ≠ sweepName base 6 0) :
    ∃ L' : ℕ → LabelledWord, ∀ p : MacroState, p.1 = T.tag4Folded X M hostIn legs root stem fringe d base m ω →
      (∀ e, replayRecord (startsLabelled p.strands) p.wiring e =
        replayRecord (startsLabelled (st.strands ++ bornStarts [(sweepName base 6 0,[(X.vacLetter ω,true)])]))
          st.wiring e) →
      RouteStep T listOne tsrc st p L' := by
  obtain ⟨dr,rr⟩ := st
  obtain rfl : dr = T.tag4WriteLoop M hostIn legs root stem fringe d base m := hst
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (gOld v hv).1
  have recNodes : ∀ v ∈ old, T.RecordNode m v := fun v hv => (gOld v hv).1
  have oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters := fun v hv => (gOld v hv).2.2.2
  have H := T.tag4Loop_fuseHyps R Pone X M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb col' step F cB dsMem recNodes oldPorts opp based planar kindsOld typedAll
  have hω' : (X.fusedNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
      (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
      [(sweepName base 4 1,false)]).2.bankFactor (M.shore (M.pair d)) = some ω := hf
  obtain ⟨sc,-,G,keepG,-⟩ := X.petalGather_fold R FR H hω'
  have gL := T.tag4Loop_gatherNodes R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb oldNP gOld
  have pmM := T.nonPhys_written W oldNP
  obtain ⟨⟨J,eJ,hJ⟩,more,hmore,-⟩ := T.tag4WriteLoop_oldSteps R Pone M m hostIn legs physical old root stem fringe W
    d w hub mates base hbase Ob₁ order nb
  obtain ⟨-,-,-,-,namesL,-⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe W d w hub
    mates base hbase Ob₁ order nb
  obtain ⟨-,-,-,-,-,-,-,namesSw,-⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old root stem fringe W d w
    hub mates base hbase Ob₁ order nb
  obtain ⟨-,-,-,w₂L,waL,wbL,wuL,wvoL,-⟩ := T.tag4WriteLoop_words R Pone M m hostIn legs physical old root stem fringe W
    d w hub mates base hbase Ob₁ order nb
  have otherL := T.tag4OtherLegs_words R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base
    hbase Ob₁ order nb col' step
  have oppL := T.tag4WriteLoop_opposite R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb opp
  have G' := G
  rw [wuL] at G'
  obtain ⟨-,wfF,-,-,nodesF,namesF,wordsF,w51,w52⟩ := T.tag4WriteFold_spec R Pone M m hostIn legs physical old root
    stem fringe W d w hub mates base hbase Ob₁ order nb X ω (sweepName base 6 0) []
    (T.tag4Interior M hostIn legs root stem fringe d base m)
    [T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω]
    (T.tag4Outer M hostIn legs root stem fringe old d base m)
    (T.tag4Gathered X M hostIn legs root stem fringe d base m ω) sc G'
  -- the owner recipes of the interior continue every letter at most once
  have intSub : ∀ v ∈ T.tag4Interior M hostIn legs root stem fringe d base m,
      v ∈ T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2 :=
    fun v hv => (mem_bigonInterior.mp hv).1
  have recInt : ∀ v ∈ T.tag4Interior M hostIn legs root stem fringe d base m,
      T.RecordNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m) v := fun v hv => (gL v (intSub v hv)).1
  have onceInt : ∀ v ∈ T.tag4Interior M hostIn legs root stem fringe d base m, ∀ q, v.1 = .inr q →
      q.TablesOnce (T.tag4WriteLoop M hostIn legs root stem fringe d base m).1 listOne tsrc := by
    intro v hv q hq
    have hvN := intSub v hv
    rw [eJ] at hvN
    rcases List.mem_append.mp hvN with hvN | hvN
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hvN
      have hq' : u.1 = .inr q := hq
      rw [hmore]
      exact Expr.tablesOnce_append more q (W.wf.recipes u (List.mem_filter.mp hu).1 q hq')
        (once u (pmM.subset hu) q hq')
    · obtain ⟨w',hw',-⟩ := hJ v hvN
      rw [hw'] at hq
      cases hq
      exact ⟨⟨trivial,trivial⟩,trivial⟩
  -- the start of the born wire
  classical
  obtain ⟨L₃,hL₃⟩ : ∃ L₃ : ℕ → LabelledWord, L₃ = fun e => if e = sweepName base 6 0 then
      entranceLabel (bornWb [(sweepName base 6 0,[(X.vacLetter ω,true)])]) e else L e := ⟨_,rfl⟩
  have bornNodup : ([(sweepName base 6 0,[(X.vacLetter ω,true)])].map Prod.fst).Nodup := by simp
  obtain ⟨E3,own₃⟩ := labelStep_withStarts (T := T) (listOne := listOne) (tsrc := tsrc) lr H.wf
    (bornStarts [(sweepName base 6 0,[(X.vacLetter ω,true)])]) (· = sweepName base 6 0) L₃
    (fun e he => by subst he; exact ⟨H.fresh,rRec,rStr⟩)
    (fun x hx => by
      obtain ⟨p,hp,hx'⟩ := List.mem_flatMap.mp hx
      obtain ⟨j,-,rfl⟩ := List.mem_map.mp hx'
      rw [List.mem_singleton] at hp
      rw [hp])
    (fun e he => by rw [hL₃]; dsimp only; rw [ite_eq_right he])
    (fun e he => by
      rw [hL₃]; dsimp only; rw [ite_eq_left he]
      exact (startsLabelled_bornStarts_length bornNodup e).symm)
    (fun e _ i t ht => startsLabelled_bornStarts_get bornNodup e i t ht)
  -- the fusion of the interior
  have Fu := X.fuseWrite_routeStep listOne tsrc htr hold FJ FS
    (MacroState.withStarts (T.tag4WriteLoop M hostIn legs root stem fringe d base m,rr)
      (bornStarts [(sweepName base 6 0,[(X.vacLetter ω,true)])]))
    (T.tag4Interior M hostIn legs root stem fringe d base m) _ (T.tag4IO M hostIn legs root stem fringe d base m)
    [(sweepName base 4 1,false)] rec H.wf H.hn H.kinds recInt H.ports H.nodup H.bd_out (by simp) H.in_names
    H.oldBased H.plane H.joined onceInt E3.1.2
  -- the ungluing of the vacuum onto the born wire
  have oppW := X.fuseWrite_opposite H.wf H.hn H.kinds H.ports H.nodup H.bd_out (by simp) H.in_names H.oldBased H.plane
    H.joined oppL
  have Un := X.gatherUnglue_routeStep listOne tsrc hold R FR H hω'
    ((MacroState.withStarts (T.tag4WriteLoop M hostIn legs root stem fringe d base m,rr)
      (bornStarts [(sweepName base 6 0,[(X.vacLetter ω,true)])])).afterMove
      (X.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1,false)]) []) rfl
    (by rw [MacroState.wiring_afterMove,List.append_nil]; exact rec) oppW (own₃.afterMove _ [] (by simp)) Fu.2
    (by rw [hL₃]; dsimp only; rw [ite_eq_left rfl,entranceLabel_words]; simp [bornWb])
  -- the fold
  have fiveOut : ∀ j, sweepName base 5 j ∉
      (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.1.map Prod.fst := by
    intro j h
    rcases (namesL _).mp h with ⟨h,-⟩ | h | h
    · rcases namesSw _ h with h | ⟨k,j',hk,e⟩
      · exact sweepName_out m base hbase 5 j h
      · have := (sweepName_injective base e).1
        rcases hk with rfl | rfl <;> omega
    · have := (sweepName_injective base h).1; omega
    · have := (sweepName_injective base h).1; omega
  have fiveG : ∀ j, sweepName base 5 j ∉
      (T.tag4Gathered X M hostIn legs root stem fringe d base m ω).2.1.map Prod.fst := by
    intro j h
    rcases G.names _ h with h | ⟨j',h⟩
    · exact fiveOut j h
    · have := (sweepName_injective base h).1; omega
  have hn5 : ∀ e ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.1.map Prod.fst, ∀ j,
      e ≠ sweepName base 5 j := fun e he j h => fiveOut j (h ▸ he)
  have abN := fold_ports_apart G.distinct
    ⟨hn5 _ (H.hub_names _ (by simp)).1 1,hn5 _ (H.hub_names _ (by simp)).1 1,hn5 _ (H.hub_names _ (by simp)).1 1⟩
    ⟨hn5 _ (H.hub_names _ (by simp)).1 2,hn5 _ (H.hub_names _ (by simp)).1 2,hn5 _ (H.hub_names _ (by simp)).1 2⟩
  have apart : ∀ e ∈ tag4OtherLegs M legs root stem d base ++ [],
      e ∉ [linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base),
        tag4LoopLeg M legs root stem d base,sweepName base 4 1] := by
    intro e he
    have h := (G.apart e (by simpa using he)).1
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h ⊢
    exact ⟨h.1,h.2.1,h.2.2.2⟩
  have wX : ∀ o ∈ linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d))) ::
      (tag4OtherLegs M legs root stem d base ++ []), ∀ c ∈ macroWord
        (T.tag4Gathered X M hostIn legs root stem fringe d base m ω) o, c.1 ∉ T.oldLetters := by
    intro o ho c hc
    rcases List.mem_cons.mp ho with rfl | ho
    · rw [G.keepWords (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (by simp),w₂L,
        List.mem_singleton] at hc
      rw [hc]
      exact T.strand_notOld _
    · have ho' : o ∈ tag4OtherLegs M legs root stem d base := by simpa using ho
      have hk := H.hub_names o (by simp [ho'])
      obtain ⟨t,ht⟩ := otherL o ho'
      rw [keepG o hk.1 hk.2,ht,List.mem_singleton] at hc
      rw [hc]
      exact T.strand_notOld _
  have wa := (G.keepWords (tag4LoopIn M hostIn stem fringe d) (by simp)).trans waL
  have wb := (G.keepWords (hostName (M.name (M.face (M.rot d)))) (by simp)).trans wbL
  have wu := G.keepWords (sweepName base 4 1) (by simp)
  have wvo := (G.keepWords (sweepName base 4 0) (by simp)).trans (wvoL.trans wuL.symm)
  have Fo := T.foldOut_labelStepOn listOne tsrc
    (((MacroState.withStarts (T.tag4WriteLoop M hostIn legs root stem fringe d base m,rr)
      (bornStarts [(sweepName base 6 0,[(X.vacLetter ω,true)])])).afterMove
      (X.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1,false)]) []).afterMove (T.tag4Gathered X M hostIn legs root stem fringe d base m ω) [])
    ((((MacroState.withStarts (T.tag4WriteLoop M hostIn legs root stem fringe d base m,rr)
      (bornStarts [(sweepName base 6 0,[(X.vacLetter ω,true)])])).afterMove
      (X.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1,false)]) []).afterMove (T.tag4Gathered X M hostIn legs root stem fringe d base m ω)
      []).afterMove (T.tag4Folded X M hostIn legs root stem fringe d base m ω) [])
    G.wf (M.shore (M.pair d)) X ω
    (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
    (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
    (sweepName base 4 1) (sweepName base 4 0) (sweepName base 6 0) (tag4LoopIn M hostIn stem fringe d)
    (hostName (M.name (M.face (M.rot d)))) (sweepName base 5 1) (sweepName base 5 2)
    (tag4OtherLegs M legs root stem d base) [] [] [T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω]
    (T.tag4Outer M hostIn legs root stem fringe old d base m)
    (macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m) (sweepName base 4 1))
    G.after nodesF namesF wordsF w51 w52 rfl rfl (List.append_nil _) (nodup_fold_six G.distinct) ⟨fiveG 1,fiveG 2⟩
    apart (fun e he => absurd he List.not_mem_nil) G.interior.ports G.vacuum wX wa wb abN wu wvo Un.2
  -- the continuation of the born wire onto itself
  refine ⟨L₃,fun p hp hrp => ?_⟩
  have Sm := labelStep_sameReplay (T := T) (listOne := listOne) (tsrc := tsrc)
    (p := ((((MacroState.withStarts (T.tag4WriteLoop M hostIn legs root stem fringe d base m,rr)
      (bornStarts [(sweepName base 6 0,[(X.vacLetter ω,true)])])).afterMove
      (X.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1,false)]) []).afterMove (T.tag4Gathered X M hostIn legs root stem fringe d base m ω)
      []).afterMove (T.tag4Folded X M hostIn legs root stem fringe d base m ω) [])) (p' := p) hp wfF (fun e => by
      rw [hrp e,(MacroState.withStarts_afterMove₃ _ _ _ _ _).1,(MacroState.withStarts_afterMove₃ _ _ _ _ _).2]) Fo.1.2
  exact (((E3.route.trans Fu).trans Un).trans ⟨fun hs => RouteLabels.of_carriesOn Fo.1.1 Fo.2 hs,Fo.1.2⟩).trans
    Sm.route

/-- **The move of a white petal carries the label invariants of a state** (for Lemma 14.13): at the
host ribbons and COPY legs of a route-typed shape and roots, stems and fringe leaves of written data
of it, with a face assignment of its stems, at a white leaf petal whose hub has degree at least four; when the transport
continues the letters it copies, the old labels have no table source, the strand correspondence of the fusion holds and
the owner recipes of the old nodes of the shape continue every letter at most once. The typing data take the physical
coupons and the fusion, the vacua are not of list `1` and are typed at their current only, and the node clauses hold at
the old nodes of the shape. -/
theorem Shape.tag4State_routeLabels [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap)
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
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hold : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    (FJ : X.FuseJoinsStmt listOne tsrc) (FS : X.FuseStartsStmt listOne tsrc)
    (once : ∀ v ∈ old, ∀ r, v.1 = .inr r → r.TablesOnce s.1.1 listOne tsrc) :
    T.RouteLabels listOne tsrc s → T.RouteLabels listOne tsrc (T.tag4State X M hostIn legs root stem fringe d s) := by
  intro hs
  have col := W.coloured
  have sh := W.shored
  have hbase : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun e he => s.drawingName_lt_freshBase he
  have mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W := fun W h => T.matesOn_old W h
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col sh
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  obtain ⟨Ob₁,order⟩ := W.tag4_order w hub
  obtain ⟨Wh,-,-,lr,emptyB⟩ := shape.labelReplay
  have empty : ∀ k j, replayRecord (entranceLabel Wh) s.wiring (sweepName s.freshBase k j) = [] :=
    fun k j => emptyB _ (by unfold sweepName; omega)
  obtain ⟨wE,oE⟩ := T.tag4Events_wf R P M s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase
    hbase Ob₁ order
  have recAll : WiringWellFormed (s.wiring ++ T.tag4Events M hostIn legs root stem fringe d s.freshBase s.1) :=
    wiringWellFormed_append_steps s.freshBase 0 _ _ shape.wiring wE
      (fun ev hev iv hiv => Or.inl (s.recordName_lt_freshBase hev hiv)) oE
  by_cases hb : Tag4Bare M stem fringe d
  · -- the bare petal: the swept front
    have hFb := T.tag4FrontEvents_bare M hostIn legs root stem fringe d s.freshBase s.1 hb
    have rec₀ : WiringWellFormed (s.wiring ++ T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1) := by
      rw [hFb,List.append_nil]; exact shape.wiring
    have Fr := T.tag4Swept_labelStep listOne tsrc P M s hostIn legs physical old root stem fringe W shape.opposite w hub
      rec₀ lr empty
    have e : T.tag4State X M hostIn legs root stem fringe d s = s.afterMove
        (T.tag4WriteSwept M hostIn legs root stem fringe d s.freshBase s.1)
        (T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1) := by
      rw [tag4State,T.tag4Write_bare X M hostIn legs root stem fringe d s.freshBase s.1 hb,
        T.tag4Born_bare X M hostIn legs root stem fringe d s.freshBase s.1 hb,
        T.tag4Events_bare M hostIn legs root stem fringe d s.freshBase s.1 hb,MacroState.afterBorn_nil,hFb]
    rw [e]
    exact RouteLabels.of_carriesOn Fr.1.1 Fr.2 hs
  · have nb := nb_of_not_bare hb
    have eE := T.tag4Events_eq M hostIn legs root stem fringe d s.freshBase s.1 hb
    have rec₂ : WiringWellFormed (s.wiring ++ T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1 ++
        T.tag4BundleEvents M hostIn legs root stem fringe d s.freshBase s.1) := by
      rw [List.append_assoc,← eE]; exact recAll
    have FB := T.tag4Bundled_routeStep listOne tsrc P M s hostIn legs physical old root stem fringe W shape.opposite w
      hub Ob₁ order nb rec₂ lr empty
    have gOld : ∀ v ∈ old, T.GatherNode s.1 v := fun v hv =>
      ⟨shape.oldNodes v hv,shape.oldNatural v hv,shape.normalForm v hv,shape.oldPorts v hv⟩
    have kindsOld := X.fuseNode_of_shape vacOne vacTypes shape typed vacPorts cupsOld
    have typedAll := nodeTypedAt_of_routeTyped T R s typed
    obtain ⟨ds,cB,dsMem,-⟩ := W.chainAt bB s.freshBase 2
    cases hf : T.tag4Factor X M hostIn legs root stem fringe d s.freshBase s.1 with
    | none =>
      have C := T.tag4Clear_routeStep listOne tsrc X R P FR M M' s.1 hostIn legs physical old root stem fringe W d w hub
        mates s.freshBase hbase Ob₁ order nb col' step F cB dsMem gOld shape.opposite shape.oldBased shape.plane.planar
        kindsOld typedAll hf _ FB.2 rfl
      have e : T.tag4State X M hostIn legs root stem fringe d s = ((s.afterMove
          (T.tag4WriteSwept M hostIn legs root stem fringe d s.freshBase s.1)
          (T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1)).afterMove
          (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1)
          (T.tag4BundleEvents M hostIn legs root stem fringe d s.freshBase s.1)).afterMove
          (T.tag4WriteClear M hostIn legs root stem fringe d s.freshBase
            (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1)
            (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1) s.1) [] := by
        rw [tag4State,T.tag4Write_clear X M hostIn legs root stem fringe d s.freshBase s.1 hb hf,
          T.tag4Born_clear X M hostIn legs root stem fringe d s.freshBase s.1 hb hf,MacroState.afterBorn_nil,eE,
          MacroState.afterMove_afterMove,MacroState.afterMove_afterMove,List.append_nil]
      rw [e]
      exact (FB.trans C).1 hs
    | some ω =>
      have nmE := T.tag4Events_namesBefore R P M s.1 hostIn legs physical old root stem fringe W d w hub mates
        s.freshBase hbase Ob₁ order
      rw [eE] at nmE
      have rRec : sweepName s.freshBase 6 0 ∉ recordNames (s.wiring ++
          T.tag4FrontEvents M hostIn legs root stem fringe d s.freshBase s.1 ++
          T.tag4BundleEvents M hostIn legs root stem fringe d s.freshBase s.1) := by
        intro h
        obtain ⟨ev,hev,iv,hiv,e⟩ := mem_recordNames h
        rw [List.append_assoc] at hev
        rcases List.mem_append.mp hev with hev | hev
        · have := s.recordName_lt_freshBase hev hiv
          rw [e] at this
          unfold sweepName at this
          omega
        · rcases nmE ev hev iv hiv with h' | ⟨k,j,hk,h'⟩
          · rw [e] at h'
            unfold sweepName at h'
            omega
          · rw [e] at h'
            have := (sweepName_injective _ h').1
            omega
      have rStr : ∀ x ∈ s.strands, x.1 ≠ sweepName s.freshBase 6 0 := by
        intro x hx h
        have := startsBelow_of_named shape.strands x hx
        rw [h] at this
        unfold sweepName at this
        omega
      obtain ⟨L',hL'⟩ := T.tag4Fold_routeStep listOne tsrc X R P FR M M' s.1 hostIn legs physical old root stem fringe W
        d w hub mates s.freshBase hbase Ob₁ order nb col' step F cB dsMem gOld shape.opposite shape.oldBased
        shape.plane.planar kindsOld typedAll htr hold FJ FS once hf _ FB.2 rfl rec₂ rRec rStr
      have Fo := hL' (T.tag4State X M hostIn legs root stem fringe d s)
        (T.tag4Write_folded X M hostIn legs root stem fringe d s.freshBase s.1 hb hf) (fun e => by
          show replayRecord (startsLabelled (s.strands ++
              bornStarts (T.tag4Born X M hostIn legs root stem fringe d s.freshBase s.1)))
            (s.wiring ++ T.tag4Events M hostIn legs root stem fringe d s.freshBase s.1 ++
              bornEvents (T.tag4Born X M hostIn legs root stem fringe d s.freshBase s.1)) e = _
          rw [replayRecord_afterBorn,T.tag4Born_fold X M hostIn legs root stem fringe d s.freshBase s.1 hb hf,eE,
            ← List.append_assoc]
          rfl)
      exact (FB.trans Fo).1 hs

end ReplayTable

namespace CoreProg

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.UnitEquation

section Core

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {G : Type} [CommGroup G] {k : ℕ}
  (lt : ScaleLedgers G k)

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) in
/-- **A state with the values of the move of tag 4 carries the label invariants of a state** (for
Lemma 14.13): for a state `u` with the values of `tag4Next_of_eq` on a route-typed shape, when the
transport continues the letters it copies, the old labels have no table source, the strand correspondence of the fusion
holds and the owner recipes of the old nodes of the shape continue every letter at most once. At a hub of degree two
the labels after the move of the black leaf petal at the corner `rot d` of the leaf enter as `labels2`. -/
theorem tag4RouteLabels_of_eq [CharZero K] (X : T.FoldedExtraction) (val : ScalarLedger G k →* K)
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
    (htr : listOne T.transportLabel = true →
      ∀ n k j, tsrc T.transportLabel n k j = if j = 0 then none else some (j - 1))
    (hold : ∀ l ∈ T.oldLabels, listOne l = true → ∀ n k j, tsrc l n k j = none)
    (FJ : X.FuseJoinsStmt listOne tsrc) (FS : X.FuseStartsStmt listOne tsrc)
    (once : ∀ v ∈ old, ∀ r, v.1 = .inr r → r.TablesOnce s.1.1.1 listOne tsrc)
    (labels2 : M.face (M.rot (stepDart step)) = M.pair (stepDart step) →
      ∀ {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf},
        WrittenData T M s.1.1 hostIn legs physical old root stem fringe →
        T.RouteLabels listOne tsrc s.1 →
          T.RouteLabels listOne tsrc (T.tag2State M hostIn legs root stem fringe (M.rot (stepDart step)) s.1))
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
    T.RouteLabels listOne tsrc s.1 → T.RouteLabels listOne tsrc u.1 := by
  intro hs
  by_cases hub : M.face (M.rot (stepDart step)) = M.pair (stepDart step)
  · -- the hub has degree two: the labels after the move of the black leaf petal at the corner of the leaf
    obtain ⟨root,stem,fringe,W⟩ := shape.writtenData col sh noPass
    obtain ⟨e₁,-,-⟩ := (heq W).2 hub
    have e₁' : u.1 = T.tag2State M hostIn legs root stem fringe (M.rot (stepDart step)) s.1 := by rw [e₁]
    rw [e₁']
    exact labels2 hub W hs
  · -- the hub has degree at least four: the move of the white petal at written data with a face assignment
    obtain ⟨root,stem,fringe,W,rf,f₁,f₂,f₃,f₄⟩ := shape.writtenFaces T col sh noPass
    have F : StemFaces T M s.1.1 old stem fringe rf := ⟨f₁,f₂,f₃,f₄⟩
    obtain ⟨e₁,-,-⟩ := (heq W).1 hub (ReplayTable.Shape.tag4Fuses T X entrance M M' s.1 hostIn legs physical old
      shape mv hub P typed vacOne vacTypes vacPorts cupsOld col' cut W F)
    rw [e₁]
    exact ReplayTable.Shape.tag4State_routeLabels T listOne tsrc X entrance M M' s.1 hostIn legs physical old shape mv
      hub P FR typed vacOne vacTypes vacPorts cupsOld col' cut W F htr hold FJ FS once hs

end Core

end CoreProg

end SymPlGH.Record.Direct
