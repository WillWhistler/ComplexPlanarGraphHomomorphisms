module

public import SymPlGH.Even.Direct.DeadTag3Gather
public import SymPlGH.Even.Direct.White.WhitePetalStateOwners
public import SymPlGH.Even.Direct.Leaf.LeafTag2Shapes

/-!
# The dead ends and the ports of the owners through the moves of tags 2 and 4

Lemma 14.9, Theorem 14.10 and Lemmas 14.11, 14.20 and 14.23.

The move of a black leaf petal writes old steps (`ReplayTable.tag2State_deadShapes`). The move of a white petal writes
the bundled front by old steps, then either clears the interior, renaming its owners with their ports, or gathers it
into the owner of the fused interior with its vacuum unglued, which feeds its dead ends
(`ReplayTable.FoldedExtraction.gatherOwner_deadFed`) and sits on the outer ribbon of the loop and the born wire; so the
move of tag 4 keeps the shapes of the owners with their dead ends fed and their ports
(`ReplayTable.Shape.tag4State_deadShapes`, `CoreProg.tag4DeadShapes_of_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

section Base

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction} {listOne decoder : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}

/-- **A move keeping the shapes keeps the dead ends fed and the ports** when every owner after it carries the recipe of
an owner before it, with a port when that owner had one, or is a grouping junction, or is a new owner feeding its dead
ends with a port. -/
theorem RouteDeadShapes.of_nodes' {s s' : MacroState} (hs : RouteDeadShapes T X listOne decoder tsrc rail tl s)
    (hwf : ∀ v ∈ s.1.2.2, ∀ r, v.1 = .inr r → r.Within s.1.1.length) {more : WordProgram}
    (hprog : s'.1.1 = s.1.1 ++ more) (hR : RouteOwnerShapes T X listOne decoder tsrc rail tl s')
    (hnodes : ∀ v ∈ s'.1.2.2, ∀ r, v.1 = .inr r → (∃ u ∈ s.1.2.2, u.1 = v.1 ∧ (u.2 ≠ [] → v.2 ≠ [])) ∨
      (∃ e₀ w, r = junctionRecipe e₀ w) ∨ (Expr.DeadFedRecipe s'.1.1 listOne tsrc rail tl r ∧ v.2 ≠ [])) :
    RouteDeadShapes T X listOne decoder tsrc rail tl s' := by
  refine ⟨hR, hs.2.1.of_owners hwf hprog fun v hv r hr => ?_, fun v hv r hr => ?_⟩
  · rcases hnodes v hv r hr with ⟨u, hu, e, -⟩ | ⟨e₀, w, rfl⟩ | ⟨h, -⟩
    · exact Or.inl ⟨u, hu, e.trans hr⟩
    · exact Or.inr (Expr.deadFedRecipe_junction e₀ w)
    · exact Or.inr h
  · rcases hnodes v hv r hr with ⟨u, hu, e, hp⟩ | h | ⟨-, h⟩
    · rcases hs.2.2 u hu r (e.trans hr) with h' | h'
      · exact Or.inl (hp h')
      · exact Or.inr h'
    · exact Or.inr h
    · exact Or.inl h

end Base

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The state after the black leaf petal keeps the dead ends fed and the ports** (Lemmas 14.9, 14.11 and 14.23): old
steps. -/
theorem tag2State_deadShapes {X : T.FoldedExtraction} {listOne decoder : ℕ → Bool}
    {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ} (M : LiveMap) (s : MacroState)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hs : RouteDeadShapes T X listOne decoder tsrc rail tl s) :
    RouteDeadShapes T X listOne decoder tsrc rail tl (T.tag2State M hostIn legs root stem fringe d s) := by
  obtain ⟨σ, h⟩ := T.tag2State_oldSteps M s hostIn legs physical old root stem fringe W d bl T.matesOn_old
  exact hs.of_oldSteps W.wf.recipes h

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

variable {listOne decoder : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} in
/-- **The owner of the gathered interior of a petal feeds its dead ends** (Section 14): the fused
owner of the interior feeds them when the owners of the bundled drawing do, and its vacuum on the
bank of the shore is unglued through the current cup, an occurrence. -/
theorem gatherOwner_deadFed [CharZero K] (htc : T.TransportContinues listOne tsrc)
    (oldNot : ∀ l ∈ T.oldLabels, listOne l = false) (hdual : ∀ a, rail (dualLetter a) = rail a)
    (R : RouteTyping) (FR : X.FuseRouteTyped R) {mL : Macro} {s : Bool} {ℓ₁ ℓ₂ la u vo a b : ℕ} {X₁ IO : List ℕ}
    {Oold Z : List MacroVertex} {base : ℕ} (H : T.PetalFuseHyps R X mL s ℓ₁ ℓ₂ la u vo a b X₁ IO Oold Z base) {ω : ℕ}
    (hω : (X.fusedNode mL Oold IO [(u,false)]).2.bankFactor s = some ω) {st : MacroState} (hst : st.1 = mL)
    (hs : RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel st) :
    ∀ r, (X.gatherOwner mL Oold IO u s ω (sweepName base 6 0)).1 = .inr r →
      Expr.DeadFedRecipe (X.gatherWrite mL Oold IO u s ω (sweepName base 6 0)).1 listOne tsrc rail T.transportLabel
        r := by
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
  have inO : ∀ v ∈ Oold, v ∈ mL.2.2 := fun v hv => H.hn.symm.subset (List.mem_append_left _ hv)
  have F₀ := X.fusedOwner_deadFed (st := (mL, rr)) hl htr hpa hvac Oold IO [(u,false)] H.wf H.hn H.kinds H.ports
    H.in_names H.oldBased hcoup fun v hv r hr => ⟨(hs.1 v (inO v hv) r hr).2.1, (hs.1 v (inO v hv) r hr).2.2.1,
      hs.2.1 v (inO v hv) r hr⟩
  have ownIn : X.fusedOwner mL Oold IO [(u,false)] ∈ (X.fuseWrite mL Oold IO [(u,false)]).2.2 :=
    P.nodes.symm.subset List.mem_cons_self
  have hin : (X.ownerRecipe (X.fuseF mL Oold IO [(u,false)]) (X.fusedNode mL Oold IO [(u,false)]).2).Within
      (X.fuseWrite mL Oold IO [(u,false)]).1.length := P.wf.recipes _ ownIn _ rfl
  have F₁ := F₀.append hin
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
    have F₂ := F₁ (unglueWords (X.fuseWrite mL Oold IO [(u,false)])
      ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))
    rw [ownerRecipe_of_fa hfa] at F₂
    have he := (old _ ix).trans P.empty
    exact Expr.deadFedRecipe_unglueLast F₂ (hvac false ω hωv) (hcup false ω hωv) he he
      (by rw [ww,wz,List.length_append,length_dualWord]; omega) (by rw [wz,length_dualWord,old _ iy])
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
    have F₂ := F₁ (unglueWords (X.fuseWrite mL Oold IO [(u,false)])
      ((X.fuseF mL Oold IO [(u,false)]).letter (X.vacLetter ω) true))
    rw [ownerRecipe_of_fb hfb] at F₂
    have he := (old _ ix).trans P.empty
    exact Expr.deadFedRecipe_unglueFirst F₂ (hvac true ω hωv) (hcup true ω hωv) he he
      (by rw [ww,wz,List.length_append,length_dualWord]; omega) (by rw [wz,old _ iy]) hdual

end ReplayTable.FoldedExtraction

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The owners of the bundled front are old owners renamed with their ports, or grouping
junctions** (Lemmas 14.11 and 14.23). -/
theorem tag4Loop_owners (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (s : MacroState)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (base : ℕ)
    (hbase : ∀ e ∈ s.1.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ []) :
    ∀ v ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base s.1).2.2, ∀ r, v.1 = .inr r →
      (∃ u ∈ s.1.2.2, u.1 = v.1 ∧ (u.2 ≠ [] → v.2 ≠ [])) ∨ ∃ e₀ w, r = junctionRecipe e₀ w := by
  obtain ⟨⟨J,eJ,hJ⟩,-⟩ := T.tag4WriteLoop_oldSteps R Pone M s.1 hostIn legs physical old root stem fringe W d w hub
    mates base hbase Ob₁ order nb
  intro v hv r hr
  have hvN : v ∈ T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base s.1).2.2 :=
    List.mem_filter.mpr ⟨hv,by simp [ReplayTable.physNode,hr]⟩
  rw [eJ] at hvN
  rcases List.mem_append.mp hvN with hvN | hvN
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hvN
    exact Or.inl ⟨u,(List.mem_filter.mp hu).1,rfl,fun h => by simpa [renameNode] using h⟩
  · obtain ⟨w',hw,-,-⟩ := hJ v hvN
    rw [hw] at hr
    exact Or.inr ⟨_,w',(Sum.inr.inj hr).symm⟩

/-- The gathered owner has ports. -/
theorem gatherOwner_ports {X : T.FoldedExtraction} (m : Macro) (O : List MacroVertex) (IO : List ℕ) (u : ℕ)
    (s : Bool) (ω r : ℕ) : (X.gatherOwner m O IO u s ω r).2 ≠ [] := by
  cases s <;> simp [FoldedExtraction.gatherOwner]

variable (listOne decoder : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) in
/-- **The move of a white petal keeps the dead ends fed and the ports** (Section 14), under the
hypotheses of `ReplayTable.Shape.tag4State_ownerShapes`. -/
theorem Shape.tag4State_deadShapes [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap)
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
    RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel s →
      RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel
        (T.tag4State X M hostIn legs root stem fringe d s) := by
  intro hs
  have hR := Shape.tag4State_ownerShapes T listOne decoder tsrc rail X entrance M M' s hostIn legs physical old shape w
    hub P FR typed vacOne vacTypes vacPorts cupsOld col' step W F htc oldNot decNot decTr hdual oldOff hs.1
  have col := W.coloured
  have sh := W.shored
  have hbase : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun e he => s.drawingName_lt_freshBase he
  have mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W := fun W h => T.matesOn_old W h
  have hwf : ∀ v ∈ s.1.2.2, ∀ r, v.1 = .inr r → r.Within s.1.1.length := W.wf.recipes
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col sh
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  obtain ⟨Ob₁,order⟩ := W.tag4_order w hub
  by_cases hb : Tag4Bare M stem fringe d
  · have e : (T.tag4State X M hostIn legs root stem fringe d s).1 =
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
    have ownL := T.tag4Loop_owners R P M s hostIn legs physical old root stem fringe W d w hub mates s.freshBase hbase
      Ob₁ order nb
    obtain ⟨-,moreL,hmoreL,-⟩ := T.tag4WriteLoop_oldSteps R P M s.1 hostIn legs physical old root stem fringe W d w
      hub mates s.freshBase hbase Ob₁ order nb
    cases hf : T.tag4Factor X M hostIn legs root stem fringe d s.freshBase s.1 with
    | none =>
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
      refine hs.of_nodes hwf (more := moreL) (by rw [e]; exact hmoreL) hR fun v hv r hr => ?_
      rw [e] at hv
      have inL : ∃ v₀ ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1).2.2, v₀.1 = v.1 ∧
          (v₀.2 ≠ [] → v.2 ≠ []) := by
        rcases List.mem_append.mp (nodesC.subset hv) with hv' | hv'
        · exact ⟨v,C.hn.symm.subset (List.mem_append_right _ hv'),rfl,id⟩
        · rcases List.mem_append.mp hv' with hv' | hv'
          · obtain ⟨v₀,hv₀,rfl⟩ := List.mem_map.mp hv'
            exact ⟨v₀,C.hn.symm.subset (List.mem_append_left _ (by simp [clearRegion,hv₀])),rfl,
              fun h => by simpa [renameNode] using h⟩
          · rw [List.mem_singleton] at hv'
            rw [hv'] at hr
            exact absurd hr (by simp [copyNode])
      obtain ⟨v₀,hv₀,e₀,hp₀⟩ := inL
      rcases ownL v₀ hv₀ r (e₀.trans hr) with ⟨u,hu,eu,hu₂⟩ | h'
      · exact Or.inl ⟨u,hu,eu.trans e₀,fun h => hp₀ (hu₂ h)⟩
      · exact Or.inr h'
    | some ω =>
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
      have hsL : RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel
          ((T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1,s.2) : MacroState) :=
        hs.of_oldSteps hwf (T.tag4WriteLoop_oldSteps R P M s.1 hostIn legs physical old root stem fringe W d w hub
          mates s.freshBase hbase Ob₁ order nb)
      have gO := X.gatherOwner_deadFed htc oldNot hdual R FR H hω'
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
      refine hs.of_nodes' hwf (more := moreL ++ (X.fuseMoreOf (T.tag4WriteLoop M hostIn legs root stem fringe d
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
            rw [progG,pW,hmoreL]; simp only [List.append_assoc]) hR fun v hv r hr => ?_
      rw [e] at hv
      have progF : (T.tag4Folded X M hostIn legs root stem fringe d s.freshBase s.1 ω).1 =
          (T.tag4Gathered X M hostIn legs root stem fringe d s.freshBase s.1 ω).1 := rfl
      rcases List.mem_append.mp (nodesF.subset hv) with hv' | hv'
      · rcases ownL v (G.before.symm.subset (List.mem_append_right _ hv')) r hr with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · rcases List.mem_append.mp hv' with hv' | hv'
        · obtain ⟨v₀,hv₀,rfl⟩ := List.mem_map.mp hv'
          rw [List.mem_singleton] at hv₀
          subst hv₀
          refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · rw [e, progF]
            exact gO r hr
          · simpa [renameNode] using gatherOwner_ports T (X := X) _ _ _ _ _ _ _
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
/-- **A state with the values of the move of tag 4 keeps the dead ends fed and the ports**
(Section 14), under the hypotheses of `CoreProg.tag4OwnerShapes_of_eq`. -/
theorem tag4DeadShapes_of_eq [CharZero K] (X : T.FoldedExtraction) (val : ScalarLedger G k →* K)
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
        RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel s.1 →
          RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel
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
    RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel s.1 →
      RouteDeadShapes T X listOne decoder tsrc rail T.transportLabel u.1 := by
  intro hs
  by_cases hub : M.face (M.rot (stepDart step)) = M.pair (stepDart step)
  · obtain ⟨root,stem,fringe,W⟩ := shape.writtenData col sh noPass
    obtain ⟨e₁,-,-⟩ := (heq W).2 hub
    have e₁' : u.1 = T.tag2State M hostIn legs root stem fringe (M.rot (stepDart step)) s.1 := by rw [e₁]
    rw [e₁']
    exact shapes2 hub W hs
  · obtain ⟨root,stem,fringe,W,rf,f₁,f₂,f₃,f₄⟩ := shape.writtenFaces T col sh noPass
    have F : StemFaces T M s.1.1 old stem fringe rf := ⟨f₁,f₂,f₃,f₄⟩
    obtain ⟨e₁,-,-⟩ := (heq W).1 hub (ReplayTable.Shape.tag4Fuses T X entrance M M' s.1 hostIn legs physical old
      shape mv hub P typed vacOne vacTypes vacPorts cupsOld col' cut W F)
    rw [e₁]
    exact ReplayTable.Shape.tag4State_deadShapes T listOne decoder tsrc rail X entrance M M' s.1 hostIn legs physical
      old shape mv hub P FR typed vacOne vacTypes vacPorts cupsOld col' cut W F htc oldNot decNot decTr hdual oldOff hs

end Core

end CoreProg

end SymPlGH.Record.Direct
