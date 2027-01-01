module

public import SymPlGH.Even.Direct.Bigon.BigonNextPaths
public import SymPlGH.Even.Direct.Bigon.BigonSlidEnd

/-!
# The words kept by the writer of the black bigon move

See Lemma 14.9. A port of a node among the other nodes of the state of the sweep
after the preparation keeps its name and its word to the written drawing when the renaming along the sweep fixes it
and it is none of the two auxiliary host ribbons of step `0` (`tag1Write_keepX`): the sweep carries the node, renamed
along the sweep, among its other nodes (`sweep_trackWord`); the closing keeps every name outside its side ribbons
(`tag1Close_keep`), and the two merges keep every name but the merged auxiliary ribbons (`removeHostCopy_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A ribbon away from the bigon keeps its name and its word through the preparation** of the black bigon move
(Lemma 14.9): it is none of the host ribbons of the passed path, nor a leg of the four stems. -/
theorem tag1Prepare_keepWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    ∀ x ∈ m.2.1.map Prod.fst, x ∉ hostName (M.name d) :: pathInternal (fringe d) →
      x ∉ linkLegs (root d) (stem d) → x ∉ linkLegs (root (M.rotBefore (M.pair (M.face d))))
        (stem (M.rotBefore (M.pair (M.face d)))) →
      x ∉ linkLegs (root (M.face d)) (stem (M.face d)) →
      x ∉ linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) →
      x ∈ (T.tag1Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Prepare M hostIn legs root stem fringe d b m) x = macroWord m x := by
  intro x hx nP nD nBx nE nAy
  have lt := hb x hx
  have notS : ∀ k j, x ≠ sweepName b k j := fun k j h => by have := sweepName_ge b k j; omega
  have P := T.tag1_passStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have Kf := T.tag1Prepare_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  dsimp only at P Kf
  obtain ⟨-,-,-,keep₄,-,-,-,-,-,-,-,-,-⟩ := P
  have k₄ := keep₄ x hx nP
  have k₈ := Kf x k₄.1 (fun h => by
      rcases List.mem_append.mp h with h | h
      · exact nD h
      · rcases List.mem_cons.mp h with h | h
        · exact notS 2 1 h
        · exact nBx h) (fun h => by
      rcases List.mem_append.mp h with h | h
      · exact nE h
      · rcases List.mem_cons.mp h with h | h
        · exact notS 5 _ h
        · exact nAy h)
  exact ⟨k₈.1,k₈.2.trans k₄.2⟩

/-- **The two merges carry every ribbon of the closed drawing with its word** (Section 14): a ribbon of the
closed drawing, renamed by the two merges, is a ribbon of the written drawing with the word it had; the two merged
ribbons read the host word, as the ribbons they are merged into. -/
theorem tag1Merge_word (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    let se := M.shore (M.face d)
    let U := tag1SideY M legs root stem d b
    let V := tag1SideX M legs root stem fringe d b
    let fs := tag1Interval M hostIn fringe d b
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    let n := fs.length
    let E := sweepEnd se b n 8 fs U V (hostName (M.name (M.face d))) vIn
    let mS := T.sweep se b m.1.length n 8 fs (T.tag1Prepare M hostIn legs root stem fringe d b m) U V
      (hostIn (M.face d)) vIn
    let mC := T.closeFace mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length
    ∀ x ∈ mC.2.1.map Prod.fst,
      tag1Merge M hostIn legs root stem fringe d b x ∈
          (T.tag1Write M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Write M hostIn legs root stem fringe d b m) (tag1Merge M hostIn legs root stem fringe d b x) =
          macroWord mC x := by
  intro se U V fs vIn n E mS mC x hx
  obtain ⟨-,wfC,-⟩ := T.tag1Close_value M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨c₁,c₂,wx,w₁,wy,w₂,a₁,a₂,a₃,a₄⟩ :=
    T.tag1Merge_data M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  set cx := sweepTrack se b n 8 fs U V (copyNode T.L [hostIn (M.rotBefore (M.pair (M.face d))),sweepName b 0 3])
    with hcx
  set ax := (cx.2.headD (0,false)).1
  set cy := sweepTrack se b n 8 fs U V (copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4])
    with hcy
  set ay := (cy.2.headD (0,false)).1
  set ay' := ((cy.2.drop 1).headD (0,false)).1
  obtain ⟨-,wf₁,n₁,keep₁⟩ := T.removeHostCopy_spec mC wfC ax (sweepName b 0 3) _ (List.perm_cons_erase c₁)
    wx w₁ a₁
  set m₁ := mC.mergeRegion [copyNode T.L [ax,sweepName b 0 3]] [] [(ax,sweepName b 0 3)]
  have ne : copyNode T.L [ay,ay'] ≠ copyNode T.L [ax,sweepName b 0 3] :=
    copyNode_two_ne T.L ay _ ax _ [] a₄.symm
  have c₂' : copyNode T.L [ay,ay'] ∈ m₁.2.2 := by
    refine n₁.symm.subset (List.mem_map.mpr ⟨copyNode T.L [ay,ay'],(List.mem_erase_of_ne ne).mpr c₂,?_⟩)
    exact renameNode_mergeRename_copy T.L ax _ ay _ a₃ a₄
  have axIn : ax ∈ mC.2.1.map Prod.fst := wfC.ports _ c₁ (ax,false) List.mem_cons_self
  have ayIn : ay ∈ mC.2.1.map Prod.fst := wfC.ports _ c₂ (ay,false) List.mem_cons_self
  have ay'In : ay' ∈ mC.2.1.map Prod.fst := wfC.ports _ c₂ (ay',false) (List.mem_cons_of_mem _ List.mem_cons_self)
  have wy₁ : macroWord m₁ ay = [(T.L.host,false)] := by rw [(keep₁ ay ayIn a₃).2]; exact wy
  have w₂₁ : macroWord m₁ ay' = [(T.L.host,false)] := by rw [(keep₁ _ ay'In a₄).2]; exact w₂
  obtain ⟨-,-,-,keep₂⟩ := T.removeHostCopy_spec m₁ wf₁ ay ay' _ (List.perm_cons_erase c₂') wy₁ w₂₁ a₂
  have hw : T.tag1Write M hostIn legs root stem fringe d b m = m₁.mergeRegion [copyNode T.L [ay,ay']] [] [(ay,ay')] :=
    rfl
  have hax : ax = tag1Track M hostIn legs root stem fringe d b (hostIn (M.rotBefore (M.pair (M.face d)))) := by
    show (cx.2.headD (0,false)).1 = _
    rw [hcx,sweepTrack_eq,renameNode_copyNode_two]; rfl
  have hay : ay = tag1Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))) := by
    show (cy.2.headD (0,false)).1 = _
    rw [hcy,sweepTrack_eq,renameNode_copyNode_two]; rfl
  have hay'τ : ay' = tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4) := by
    show ((cy.2.drop 1).headD (0,false)).1 = _
    rw [hcy,sweepTrack_eq,renameNode_copyNode_two]; rfl
  -- each merge carries every ribbon with its word: the merged ribbon reads the host word, as the one it joins
  have merge₁ : ∀ x ∈ mC.2.1.map Prod.fst, mergeRename [(ax,sweepName b 0 3)] x ∈ m₁.2.1.map Prod.fst ∧
      macroWord m₁ (mergeRename [(ax,sweepName b 0 3)] x) = macroWord mC x := by
    intro x hx
    by_cases h₃ : x = sweepName b 0 3
    · have e : mergeRename [(ax,sweepName b 0 3)] x = ax := by rw [h₃]; simp [mergeRename,List.find?]
      rw [e,h₃]
      exact ⟨(keep₁ ax axIn a₁).1,(keep₁ ax axIn a₁).2.trans (wx.trans w₁.symm)⟩
    · rw [mergeRename_single_ne _ _ x h₃]
      exact keep₁ x hx h₃
  have merge₂ : ∀ x ∈ m₁.2.1.map Prod.fst, mergeRename [(ay,ay')] x ∈
      (T.tag1Write M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
      macroWord (T.tag1Write M hostIn legs root stem fringe d b m) (mergeRename [(ay,ay')] x) = macroWord m₁ x := by
    intro x hx
    rw [hw]
    by_cases h₄ : x = ay'
    · have e : mergeRename [(ay,ay')] x = ay := by rw [h₄]; simp [mergeRename,List.find?]
      rw [e,h₄]
      have ay₁ : ay ∈ m₁.2.1.map Prod.fst := (keep₁ ay ayIn a₃).1
      exact ⟨(keep₂ ay ay₁ a₂).1,(keep₂ ay ay₁ a₂).2.trans (wy₁.trans w₂₁.symm)⟩
    · rw [mergeRename_single_ne _ _ x h₄]
      exact keep₂ x hx h₄
  have e : tag1Merge M hostIn legs root stem fringe d b x =
      mergeRename [(ay,ay')] (mergeRename [(ax,sweepName b 0 3)] x) := by
    unfold tag1Merge
    rw [Function.comp_apply,← hax,← hay,← hay'τ]
  obtain ⟨n₁',w₁'⟩ := merge₁ x hx
  obtain ⟨n₂',w₂'⟩ := merge₂ _ n₁'
  rw [e]
  exact ⟨n₂',w₂'.trans w₁'⟩

/-- **The two merges keep the other ribbons of the closed drawing** (Section 14): a ribbon of the closed drawing
other than the fresh host ribbon of `bx` and the host ribbon after the two-leg COPY node of `ay`, as renamed by the
sweep, keeps its name and its word to the written drawing. -/
theorem tag1Merge_keep (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    let se := M.shore (M.face d)
    let U := tag1SideY M legs root stem d b
    let V := tag1SideX M legs root stem fringe d b
    let fs := tag1Interval M hostIn fringe d b
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    let n := fs.length
    let E := sweepEnd se b n 8 fs U V (hostName (M.name (M.face d))) vIn
    let mS := T.sweep se b m.1.length n 8 fs (T.tag1Prepare M hostIn legs root stem fringe d b m) U V
      (hostIn (M.face d)) vIn
    let mC := T.closeFace mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length
    ∀ x ∈ mC.2.1.map Prod.fst, x ≠ sweepName b 0 3 →
      x ≠ tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4) →
      x ∈ (T.tag1Write M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Write M hostIn legs root stem fringe d b m) x = macroWord mC x := by
  intro se U V fs vIn n E mS mC x hx n03 nay
  have fix := tag1Merge_fix M hostIn legs root stem fringe d b x n03 nay
  have k := T.tag1Merge_word M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry x hx
  rw [fix] at k
  exact k

/-- **The ports of the other nodes of the sweep are carried to the written drawing with their words** (Lemma 14.9): a
port of a node among the other nodes of the state of the sweep after the preparation, renamed along the sweep and by the
two merges, is a ribbon of the written drawing with the word it had in the prepared drawing. -/
theorem tag1Write_trackWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (X : List MacroVertex)
    (St : T.SweepState (T.tag1Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostIn (M.face d))
      (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    ∀ v ∈ X, ∀ p ∈ v.2,
      tag1Merge M hostIn legs root stem fringe d b (tag1Track M hostIn legs root stem fringe d b p.1) ∈
          (T.tag1Write M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Write M hostIn legs root stem fringe d b m)
            (tag1Merge M hostIn legs root stem fringe d b (tag1Track M hostIn legs root stem fringe d b p.1)) =
          macroWord (T.tag1Prepare M hostIn legs root stem fringe d b m) p.1 := by
  intro v vX p hp
  set se := M.shore (M.face d)
  set U := tag1SideY M legs root stem d b
  set V := tag1SideX M legs root stem fringe d b
  set fs := tag1Interval M hostIn fringe d b
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
  set n := fs.length
  set m₈ := T.tag1Prepare M hostIn legs root stem fringe d b m
  set E := sweepEnd se b n 8 fs U V (hostName (M.name (M.face d))) vIn
  set mS := T.sweep se b m.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn
  set mC := T.closeFace mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length
  have K := T.tag1Close_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St
  obtain ⟨X',Sf₀,tr₀,-,keepC₀,-⟩ := K
  have Sf : T.SweepState mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 E.2.2 [] b m.1.length (8 + 2 * n) X' := Sf₀
  have tr : ∀ v ∈ X, sweepTrack se b n 8 fs U V v ∈ X' := tr₀
  have keepC : ∀ x ∈ mS.2.1.map Prod.fst, x ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] →
      x ∈ mC.2.1.map Prod.fst ∧ macroWord mC x = macroWord mS x := keepC₀
  have trW : ∀ v ∈ X, ∀ p ∈ v.2, macroWord mS (sweepTrackName se b n 8 fs U V p.1) = macroWord m₈ p.1 :=
    T.sweep_trackWord se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  -- the port of the tracked node
  have tv := tr v vX
  have pIn : (sweepTrackName se b n 8 fs U V p.1,p.2) ∈ (sweepTrack se b n 8 fs U V v).2 := by
    rw [sweepTrack_eq]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have outX : sweepTrackName se b n 8 fs U V p.1 ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] := by
    intro h
    refine Sf.xPorts T _ tv _ pIn ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h | h <;> rw [h] <;>
      simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
  have kC := keepC _ (Sf.xName T _ tv _ pIn) outX
  -- the two merges carry it
  have km := T.tag1Merge_word M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry _ kC.1
  exact ⟨km.1,km.2.trans (kC.2.trans (trW v vX p hp))⟩

/-- **The ports of the other nodes of the sweep keep their words to the written drawing** (Lemma 14.9): a port of a
node among the other nodes of the state of the sweep after the preparation, fixed by the renaming along the sweep and
none of the two auxiliary host ribbons of step `0`, keeps its name and its word through the sweep, the closing and the
two merges. -/
theorem tag1Write_keepX (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (X : List MacroVertex)
    (St : T.SweepState (T.tag1Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostIn (M.face d))
      (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    ∀ v ∈ X, ∀ p ∈ v.2, sweepTrackName (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
        p.1 = p.1 →
      p.1 ≠ sweepName b 0 3 → p.1 ≠ sweepName b 0 4 →
      p.1 ∈ (T.tag1Write M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Write M hostIn legs root stem fringe d b m) p.1 =
          macroWord (T.tag1Prepare M hostIn legs root stem fringe d b m) p.1 := by
  intro v vX p hp fixp n03 n04
  have fixp' : tag1Track M hostIn legs root stem fringe d b p.1 = p.1 := fixp
  have k := T.tag1Write_trackWord M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St v vX p hp
  rw [fixp',tag1Merge_fix M hostIn legs root stem fringe d b p.1 n03 (fun e => n04
    (sweepTrackName_injective _ b _ 8 _ _ _ (fixp.trans e)))] at k
  exact k

/-- **The stem of a dart away from the bigon keeps its words** (Lemma 14.9): for a black dart other than `d`, `e`, `bx`
and `ay`, every leg and every `Y` ribbon of its stem is a ribbon of the written drawing with the word it had in the
state. Its nodes are other nodes of the sweep (`tag1Prepare_restPhys`), the ribbons are none of the ribbons the
preparation rewrites (`shape_separation`) and the renaming along the sweep fixes them. -/
theorem tag1_restWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (oldNP : ∀ v ∈ old, T.physNode v = false) (o : ℕ) (oB : o ∈ M.blackDarts) (od : o ≠ d) (oe : o ≠ M.face d)
    (obx : o ≠ M.rotBefore (M.pair (M.face d))) (oay : o ≠ M.rot (M.rot (M.face d))) :
    ∀ x ∈ linkLegs (root o) (stem o) ++ chainYs (stem o),
      x ∈ (T.tag1Write M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag1Write M hostIn legs root stem fringe d b m) x = macroWord m x := by
  intro x hx
  obtain ⟨-,inB,-,-,-,-,-,-,-,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have xIn : x ∈ m.2.1.map Prod.fst := (W.stem_in oB).1 x hx
  have lt := hb x xIn
  -- the ribbons of the stem of `o` are in the slot `(0,o)` or old ribbons of `o`
  obtain ⟨ndG,sepG⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe W.coloured W.nodes W.phys
    W.ends W.copyLegs W.paths
  have slotIn : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ∈ shapeSlots M := fun k j hk hj => mem_shapeSlots M k j hk hj
  have apart : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ≠ (0,o) → x ∉ shapePiece M root stem fringe (k,j) := by
    intro k j hk hj ne hxk
    rcases List.mem_append.mp hx with h | h
    · exact slot_apart _ _ ndG (slotIn k j hk hj) (slotIn 0 o (by omega) oB) ne hxk h
    · exact sepG x (List.mem_flatMap.mpr ⟨(k,j),slotIn k j hk hj,hxk⟩)
        (List.mem_flatMap.mpr ⟨o,oB,List.mem_append_left _ h⟩)
  have legApart : ∀ j, j ∈ M.blackDarts → j ≠ o → x ∉ linkLegs (root j) (stem j) := fun j hj hjo h =>
    apart 0 j (by omega) hj (fun e => hjo (congrArg Prod.snd e)) h
  have hostApart : ∀ j, j ∈ M.blackDarts → x ≠ hostName (M.name j) := fun j hj e =>
    apart 1 j (by omega) hj (fun h => by simp at h) (by
      show x ∈ hostName (M.name j) :: (fringe j).map FringeLeaf.hostOut
      rw [e]; exact List.mem_cons_self)
  -- the preparation keeps it
  have nPath : x ∉ hostName (M.name d) :: pathInternal (fringe d) := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact hostApart d dB h
    · rcases pathInternal_mem (fringe d) h with h | h
      · exact apart 1 d (by omega) dB (fun e => by simp at e) (by
          show x ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut
          exact List.mem_cons_of_mem _ h)
      · exact apart 2 d (by omega) dB (fun e => by simp at e) h
  have k₈ := T.tag1Prepare_keepWord M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry x xIn
    nPath (legApart d dB (Ne.symm od)) (legApart _ bxB (Ne.symm obx)) (legApart _ eB (Ne.symm oe))
    (legApart _ ayB (Ne.symm oay))
  -- the node of the stem of `o` that reads `x` is among the other nodes of the sweep
  obtain ⟨-,X,St₀⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have rp := T.tag1Prepare_restPhys M m hostIn legs physical old root stem fringe W d bb b hrx hry oldNP X St₀
  have oNot : decide (o ∉ [d,M.face d,M.rotBefore (M.pair (M.face d)),M.rot (M.rot (M.face d))]) = true := by
    simp [od,oe,obx,oay]
  have inRest : ∀ v, v ∈ blackBigonRest T M hostIn legs [] root stem fringe d →
      v ∈ T.tag1PrepRest M hostIn legs root stem fringe d b := fun v hv => by
    unfold tag1PrepRest
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hv))))
  have inX : ∀ v, v ∈ blackBigonRest T M hostIn legs [] root stem fringe d → v ∈ X := fun v hv =>
    (List.mem_filter.mp ((rp.symm.subset (inRest v hv)))).1
  obtain ⟨v,vX,p,hp,px⟩ : ∃ v ∈ X, ∃ p ∈ v.2, p.1 = x := by
    by_cases hs : stem o = []
    · have hx' : x = root o := by
        rw [hs] at hx; simpa [linkLegs,chainYs] using hx
      have hend := W.ends o oB
      rw [hs] at hend
      have hv : M.cornerOf T.L hostIn o ∈ blackBigonRest T M hostIn legs [] root stem fringe d := by
        unfold blackBigonRest
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_filter.mpr ⟨oB,oNot⟩)))))
      refine ⟨_,inX _ hv,(legName (M.name o),false),by simp [LiveMap.cornerOf,cornerNode],?_⟩
      rw [hx']; exact hend.symm
    · have hp : x ∈ portList (linkNodes (T.strip (M.shore o)) (root o) (stem o)) := by
        rcases List.mem_append.mp hx with h | h
        · exact linkLegs_mem_portList _ _ _ hs x h
        · exact chainYs_mem_portList _ _ _ x h
      obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
      have hv' : v ∈ blackBigonRest T M hostIn legs [] root stem fringe d := by
        unfold blackBigonRest
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨o,List.mem_filter.mpr ⟨oB,oNot⟩,List.mem_append_left _ hv⟩))
      exact ⟨v,inX v hv',p,hp',rfl⟩
  -- the sweep, the closing and the merges keep it
  have fixp : sweepTrackName (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
      (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) p.1 =
      p.1 := by
    rw [px]
    refine sweepTrackName_fix _ b _ 8 _ _ _ x (fun k' _ h => by have := sweepName_ge b k' 1; omega) (fun h => ?_)
      (hostApart _ bxB)
    have h' : x = sweepName b 0 4 := h
    have := sweepName_ge b 0 4; omega
  have n03 : p.1 ≠ sweepName b 0 3 := by rw [px]; intro h; have := sweepName_ge b 0 3; omega
  have n04 : p.1 ≠ sweepName b 0 4 := by rw [px]; intro h; have := sweepName_ge b 0 4; omega
  have kX := T.tag1Write_keepX M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St₀ v vX p hp
    fixp n03 n04
  rw [px] at kX
  exact ⟨kX.1,kX.2.trans k₈.2⟩

end ReplayTable

end SymPlGH.Record.Direct
