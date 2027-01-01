module

public import SymPlGH.Even.Direct.White.WhitePetalStateNext

/-!
# The state after the move of a white petal is a shape of the live map after the cut

Lemma 14.11. At
a white leaf petal of a route-typed shape whose hub has degree at least four, at written data of the shape with a face
assignment of its stems, the state after the move (`tag4State`) is a shape of the live map after the cut written by the
data after the move, with the face assignment after the cut, is route-typed, and has the value of the state up to
`tag4Scale`, which is not zero: for a bare petal (`tag4Next_bare`), at the clear of a transparent interior
(`tag4Next_clear`) and at the fold of a gathered vacuum (`tag4Next_fold`). So at the drawing data of any such shape the
move gives a shape of the live map after the cut (`ReplayTable.Shape.tag4State_next`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The move of a white petal at a fold of a gathered vacuum** (for Lemma 14.13). -/
theorem tag4Next_fold [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) {d : ℕ} (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R)
    (typed : s.RouteTyped T R)
    (decTyped : ∀ s', ∀ ω ∈ T.vacua s', R.listOne (X.vacDecoder ω) = false →
      (([] : Word),[(X.vacLetter ω,true),(T.L.strand s',false)]) ∈ R.types (X.vacDecoder ω) ∧
        (X.vacDecoder ω ∈ T.oldLabels ∨ X.vacDecoder ω ∈ R.extraLabels))
    (col' : M'.Coloured) (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {rf : ℕ → ℕ}
    (F : StemFaces T M s.1 old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName s.freshBase 2 0) (tag4Chain M legs root d s.freshBase) ds)
    (dsMem : ∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.rot d)) ∧ k ≠ M.face (M.rot d))
    (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (kindsOld : ∀ v ∈ old, X.FuseNode s.1.1 (macroWord s.1) v) (hb : ¬Tag4Bare M stem fringe d) {ω : ℕ}
    (hf : T.tag4Factor X M hostIn legs root stem fringe d s.freshBase s.1 = some ω) :
    ∃ (hostIn' : ℕ → ℕ) (legs' : ℕ → List ℕ) (physical' old' : List MacroVertex),
      Shape T entrance M' (T.tag4State X M hostIn legs root stem fringe d s) hostIn' legs' [] physical' old' ∧
      (T.tag4State X M hostIn legs root stem fringe d s).RouteTyped T R ∧
      macroDenote T.alphabet s.1 = T.tag4Scale X M hostIn legs root stem fringe d s.freshBase s.1 *
        macroDenote T.alphabet (T.tag4State X M hostIn legs root stem fringe d s).1 ∧
      T.tag4Scale X M hostIn legs root stem fringe d s.freshBase s.1 ≠ 0 := by
  have col := W.coloured
  have sh := W.shored
  have hbase : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun e he => s.drawingName_lt_freshBase he
  have mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W := fun W h => T.matesOn_old W h
  have nb := nb_of_not_bare hb
  have gOld : ∀ v ∈ old, T.GatherNode s.1 v := fun v hv =>
    ⟨shape.oldNodes v hv,shape.oldNatural v hv,shape.normalForm v hv,shape.oldPorts v hv⟩
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  have typedAll := nodeTypedAt_of_routeTyped T R s typed
  obtain ⟨val,unit,typ,plan,W',prog,basedF,oppF,gD⟩ := T.tag4Fold_facts R P X FR M M' s.1 hostIn legs physical old
    root stem fringe W d w hub mates s.freshBase hbase Ob₁ order nb col' sh' step F cB dsMem gOld shape.opposite
    shape.oldBased shape.plane.planar kindsOld typedAll decTyped hf
  obtain ⟨wfE,outE⟩ := T.tag4Events_wf R P M s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase
    hbase Ob₁ order
  have hst : T.tag4State X M hostIn legs root stem fringe d s =
      s.afterBorn (T.tag4Folded X M hostIn legs root stem fringe d s.freshBase s.1 ω)
        (T.tag4Events M hostIn legs root stem fringe d s.freshBase s.1)
        [(sweepName s.freshBase 6 0,[(X.vacLetter ω,true)])] := by
    unfold tag4State
    rw [T.tag4Write_folded X M hostIn legs root stem fringe d s.freshBase s.1 hb hf,
      T.tag4Born_fold X M hostIn legs root stem fringe d s.freshBase s.1 hb hf]
  obtain ⟨-,-,-,-,-,vV⟩ := tag4Face_values col hostIn stem fringe rf cB
  obtain ⟨hOut,h₆Out⟩ := T.tag4OldOut_faces R P M M' s.1 hostIn legs physical old root stem fringe W d w hub mates
    s.freshBase hbase Ob₁ order nb step F cB dsMem oldNP shape.oldPorts
  have hOwner : ∀ p ∈ (T.tag4FoldOwner X M hostIn legs root stem fringe d s.freshBase s.1 ω).2,
      p.1 = sweepName s.freshBase 6 0 ∨ p.1 = sweepName s.freshBase 4 1 := by
    intro p hp
    simp only [tag4FoldOwner,FoldedExtraction.gatherOwner] at hp
    split at hp <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hp <;> rcases hp with rfl | rfl <;> simp
  have rep : ∀ L : ℕ → LabelledWord, ReplaysOn T.oldLetters s.1 L →
      (∀ k j, L (sweepName s.freshBase k j) =
        entranceLabel (bornWb [(sweepName s.freshBase 6 0,[(X.vacLetter ω,true)])]) (sweepName s.freshBase k j)) →
      ReplaysOn T.oldLetters (T.tag4Folded X M hostIn legs root stem fringe d s.freshBase s.1 ω)
        (replayRecord L (T.tag4Events M hostIn legs root stem fringe d s.freshBase s.1)) := by
    intro L hL slots
    have h := T.tag4_replays R P X FR M M' s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase
      hbase Ob₁ order col' step F cB dsMem gOld shape.opposite shape.oldBased shape.plane.planar kindsOld typedAll
      (bornWb [(sweepName s.freshBase 6 0,[(X.vacLetter ω,true)])])
      (fun e _ => by rw [T.tag4Born_fold X M hostIn legs root stem fringe d s.freshBase s.1 hb hf]) L hL slots
    rwa [T.tag4Write_folded X M hostIn legs root stem fringe d s.freshBase s.1 hb hf] at h
  rw [hst,T.tag4Scale_fold X M hostIn legs root stem fringe d s.freshBase s.1 hb hf]
  have hS := Shape.afterBornAt T entrance M M' s hostIn legs physical old shape
    (T.tag4Folded X M hostIn legs root stem fringe d s.freshBase s.1 ω)
    (T.tag4Events M hostIn legs root stem fringe d s.freshBase s.1)
    [(sweepName s.freshBase 6 0,[(X.vacLetter ω,true)])]
    (bornWb [(sweepName s.freshBase 6 0,[(X.vacLetter ω,true)])])
    (tag4FaceAfter M hostIn legs root stem fringe d s.freshBase rf ds) W'
    (fun _ e _ _ => tag4FaceAfter_dart col sh w hub hostIn legs root stem fringe s.freshBase rf ds step e)
    ((tag4_faceOlds col sh w hostIn legs root stem fringe s.freshBase rf ds step hOut h₆Out).append
      (tag4_faceOwner col sh w hub hostIn legs root stem fringe s.freshBase rf ds hOwner vV))
    (tag4_faceLeaves W w hbase F cB step _ fun f hf => by
      rw [List.mem_singleton] at hf
      subst hf
      exact ⟨rfl,rfl⟩)
    (tag4_faceStems W w hbase F cB dsMem step) plan gD prog basedF oppF wfE outE rep
    (fun p hp => by rw [List.mem_singleton] at hp; subst hp; exact sweepName_ge _ _ _) (by simp)
    (fun e _ => rfl)
  exact ⟨_,_,_,_,hS,routeTyped_of_typedStep T R s _ typed shape.wellFormed typ,val,
    mul_ne_zero unit (Units.ne_zero _)⟩

/-- **The move of a white petal at the clear of a transparent interior** (for Lemma 14.13). -/
theorem tag4Next_clear [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) {d : ℕ} (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R)
    (typed : s.RouteTyped T R)
    (col' : M'.Coloured) (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {rf : ℕ → ℕ}
    (F : StemFaces T M s.1 old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName s.freshBase 2 0) (tag4Chain M legs root d s.freshBase) ds)
    (dsMem : ∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.rot d)) ∧ k ≠ M.face (M.rot d))
    (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (kindsOld : ∀ v ∈ old, X.FuseNode s.1.1 (macroWord s.1) v) (hb : ¬Tag4Bare M stem fringe d)
    (hf : T.tag4Factor X M hostIn legs root stem fringe d s.freshBase s.1 = none) :
    ∃ (hostIn' : ℕ → ℕ) (legs' : ℕ → List ℕ) (physical' old' : List MacroVertex),
      Shape T entrance M' (T.tag4State X M hostIn legs root stem fringe d s) hostIn' legs' [] physical' old' ∧
      (T.tag4State X M hostIn legs root stem fringe d s).RouteTyped T R ∧
      macroDenote T.alphabet s.1 = T.tag4Scale X M hostIn legs root stem fringe d s.freshBase s.1 *
        macroDenote T.alphabet (T.tag4State X M hostIn legs root stem fringe d s).1 ∧
      T.tag4Scale X M hostIn legs root stem fringe d s.freshBase s.1 ≠ 0 := by
  have col := W.coloured
  have sh := W.shored
  have hbase : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun e he => s.drawingName_lt_freshBase he
  have mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W := fun W h => T.matesOn_old W h
  have nb := nb_of_not_bare hb
  have gOld : ∀ v ∈ old, T.GatherNode s.1 v := fun v hv =>
    ⟨shape.oldNodes v hv,shape.oldNatural v hv,shape.normalForm v hv,shape.oldPorts v hv⟩
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  have typedAll := nodeTypedAt_of_routeTyped T R s typed
  obtain ⟨val,typ,plan,W',prog,basedF,oppF,gD⟩ := T.tag4Clear_facts R P X FR M M' s.1 hostIn legs physical old
    root stem fringe W d w hub mates s.freshBase hbase Ob₁ order nb col' sh' step F cB dsMem gOld shape.opposite
    shape.oldBased shape.plane.planar kindsOld typedAll hf
  obtain ⟨wfE,outE⟩ := T.tag4Events_wf R P M s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase
    hbase Ob₁ order
  have hst : T.tag4State X M hostIn legs root stem fringe d s =
      s.afterBorn (T.tag4WriteClear M hostIn legs root stem fringe d s.freshBase
          (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1)
          (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1) s.1)
        (T.tag4Events M hostIn legs root stem fringe d s.freshBase s.1) [] := by
    unfold tag4State
    rw [T.tag4Write_clear X M hostIn legs root stem fringe d s.freshBase s.1 hb hf,
      T.tag4Born_clear X M hostIn legs root stem fringe d s.freshBase s.1 hb hf]
  obtain ⟨-,-,-,-,-,vV⟩ := tag4Face_values col hostIn stem fringe rf cB
  obtain ⟨hOut,h₆Out⟩ := T.tag4OldOut_faces R P M M' s.1 hostIn legs physical old root stem fringe W d w hub mates
    s.freshBase hbase Ob₁ order nb step F cB dsMem oldNP shape.oldPorts
  have petal := T.tag4Interior_petal R P M M' s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase
    hbase Ob₁ order nb step F cB dsMem oldNP shape.oldPorts
  have rep : ∀ L : ℕ → LabelledWord, ReplaysOn T.oldLetters s.1 L →
      (∀ k j, L (sweepName s.freshBase k j) = entranceLabel (bornWb []) (sweepName s.freshBase k j)) →
      ReplaysOn T.oldLetters (T.tag4WriteClear M hostIn legs root stem fringe d s.freshBase
          (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1)
          (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1) s.1)
        (replayRecord L (T.tag4Events M hostIn legs root stem fringe d s.freshBase s.1)) := by
    intro L hL slots
    have h := T.tag4_replays R P X FR M M' s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase
      hbase Ob₁ order col' step F cB dsMem gOld shape.opposite shape.oldBased shape.plane.planar kindsOld typedAll
      (bornWb []) (fun e _ => by rw [T.tag4Born_clear X M hostIn legs root stem fringe d s.freshBase s.1 hb hf]) L hL
      slots
    rwa [T.tag4Write_clear X M hostIn legs root stem fringe d s.freshBase s.1 hb hf] at h
  rw [hst,T.tag4Scale_clear X M hostIn legs root stem fringe d s.freshBase s.1 hb hf,one_mul]
  have hS := Shape.afterBornAt T entrance M M' s hostIn legs physical old shape
    (T.tag4WriteClear M hostIn legs root stem fringe d s.freshBase
      (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1)
      (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1) s.1)
    (T.tag4Events M hostIn legs root stem fringe d s.freshBase s.1) [] (bornWb [])
    (tag4FaceAfter M hostIn legs root stem fringe d s.freshBase rf ds) W'
    (fun _ e _ _ => tag4FaceAfter_dart col sh w hub hostIn legs root stem fringe s.freshBase rf ds step e)
    ((tag4_faceOlds col sh w hostIn legs root stem fringe s.freshBase rf ds step hOut h₆Out).append
      (tag4_faceInterior col sh w hub hostIn legs root stem fringe s.freshBase rf ds
        (fun v hv p hp _ => petal v hv p hp) vV))
    (tag4_faceLeaves W w hbase F cB step [] fun f hf => absurd hf List.not_mem_nil)
    (tag4_faceStems W w hbase F cB dsMem step) plan gD prog basedF oppF wfE outE rep
    (fun p hp => absurd hp List.not_mem_nil) List.nodup_nil (fun e _ => rfl)
  exact ⟨_,_,_,_,hS,routeTyped_of_typedStep T R s _ typed shape.wellFormed typ,val,one_ne_zero⟩

/-- **The move of a bare white petal** (Lemma 14.11 with bare stems): the corner of the hub leaves the root. -/
theorem tag4Next_bare (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) {d : ℕ} (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) {R : RouteTyping} (P : T.PhysicalOne R)
    (typed : s.RouteTyped T R)
    (col' : M'.Coloured) (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {rf : ℕ → ℕ}
    (F : StemFaces T M s.1 old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName s.freshBase 2 0) (tag4Chain M legs root d s.freshBase) ds)
    (dsMem : ∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.rot d)) ∧ k ≠ M.face (M.rot d))
    (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (hb : Tag4Bare M stem fringe d) :
    ∃ (hostIn' : ℕ → ℕ) (legs' : ℕ → List ℕ) (physical' old' : List MacroVertex),
      Shape T entrance M' (T.tag4State X M hostIn legs root stem fringe d s) hostIn' legs' [] physical' old' ∧
      (T.tag4State X M hostIn legs root stem fringe d s).RouteTyped T R ∧
      macroDenote T.alphabet s.1 = T.tag4Scale X M hostIn legs root stem fringe d s.freshBase s.1 *
        macroDenote T.alphabet (T.tag4State X M hostIn legs root stem fringe d s).1 ∧
      T.tag4Scale X M hostIn legs root stem fringe d s.freshBase s.1 ≠ 0 := by
  have col := W.coloured
  have sh := W.shored
  have hbase : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun e he => s.drawingName_lt_freshBase he
  have mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W := fun W h => T.matesOn_old W h
  have gOld : ∀ v ∈ old, T.GatherNode s.1 v := fun v hv =>
    ⟨shape.oldNodes v hv,shape.oldNatural v hv,shape.normalForm v hv,shape.oldPorts v hv⟩
  obtain ⟨val,typ,plan,W',prog,basedF,oppF,gD⟩ := T.tag4Bare_facts R P M M' s.1 hostIn legs physical old root stem
    fringe W d w hub mates s.freshBase hbase Ob₁ order hb col' sh' step gOld shape.opposite shape.oldBased
    shape.plane.planar
  obtain ⟨wfE,outE⟩ := T.tag4Events_wf R P M s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase
    hbase Ob₁ order
  rw [T.tag4Events_bare M hostIn legs root stem fringe d s.freshBase s.1 hb] at wfE outE
  have hst : T.tag4State X M hostIn legs root stem fringe d s =
      s.afterBorn (T.tag4WriteSwept M hostIn legs root stem fringe d s.freshBase s.1) [] [] := by
    unfold tag4State
    rw [T.tag4Write_bare X M hostIn legs root stem fringe d s.freshBase s.1 hb,
      T.tag4Events_bare M hostIn legs root stem fringe d s.freshBase s.1 hb,
      T.tag4Born_bare X M hostIn legs root stem fringe d s.freshBase s.1 hb]
  have hL : PortsOnFaces M (tag4Face M hostIn legs root stem fringe d s.freshBase rf ds)
      (old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
        (stem (M.rot d)))))) := fun v hv =>
    tag4Face_olds W w hub hbase F cB dsMem Ob₁ order shape.oldPorts v (List.mem_append_left _ hv)
  have h₆ : ∀ v ∈ old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
      (stem (M.rot d))))), ∀ p ∈ v.2, p.1 ≠ sweepName s.freshBase 6 0 := by
    intro v hv p hp h
    have hn := W'.wf.ports v (W'.nodes.symm.subset (List.mem_append_right _ hv)) p hp
    have := hbase _ (T.tag4Bare_names M s.1 hostIn legs root stem fringe d s.freshBase hb _ hn)
    have := sweepName_ge s.freshBase 6 0
    omega
  rw [hst,T.tag4Scale_bare X M hostIn legs root stem fringe d s.freshBase s.1 hb,one_mul]
  have hS := Shape.afterBornAt T entrance M M' s hostIn legs physical old shape
    (T.tag4WriteSwept M hostIn legs root stem fringe d s.freshBase s.1) [] [] (bornWb [])
    (tag4FaceAfter M hostIn legs root stem fringe d s.freshBase rf ds) W'
    (fun _ e _ _ => tag4FaceAfter_dart col sh w hub hostIn legs root stem fringe s.freshBase rf ds step e)
    (tag4_faceOlds col sh w hostIn legs root stem fringe s.freshBase rf ds step hL h₆)
    (tag4_faceLeaves W w hbase F cB step [] fun f hf => absurd hf List.not_mem_nil)
    (tag4_faceStems W w hbase F cB dsMem step) plan gD prog basedF oppF wfE outE
    (fun L hL' _ => T.tag4Bare_replays M s.1 (NamesOK.of_wellFormed W.wf) hostIn legs root stem fringe d s.freshBase
      hb hL')
    (fun p hp => absurd hp List.not_mem_nil) List.nodup_nil (fun e _ => rfl)
  exact ⟨_,_,_,_,hS,routeTyped_of_typedStep T R s _ typed shape.wellFormed typ,val,one_ne_zero⟩

end ReplayTable

end SymPlGH.Record.Direct
