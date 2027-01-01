module

public import SymPlGH.Even.Direct.Leaf.LeafStepReplay
public import SymPlGH.Even.Direct.Leaf.LeafStepReplayKeep
public import SymPlGH.Even.Direct.Bigon.BigonSideLeafReplay
public import SymPlGH.Even.Direct.Bigon.BigonPrepareState

/-!
# The leaf-labelled replay of the preparation of the black bigon move

Lemmas 14.9, 14.23, 14.34 and 14.37. Labelled words that reproduce the leaf-labelled ribbons of old
letters of a written drawing, and are
empty on the names above the base, reproduce those of the drawing after each stage of the preparation of the black
bigon move: the two host copies, the reordered COPY nodes and the pass (`leafTag1_passStage_replays`), the
preparation at `x` (`leafTag1_xStage_replays`) and at `y` (`leafTag1_yStage_replays`); so they reproduce those of the
prepared drawing after the events of the three stages (`leafTag1Prepare_replays`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The leaf-labelled replay of the pass stage of the black bigon move** (Lemmas 14.9, 14.23, 14.34 and 14.37): the
two host copies and the reordered COPY nodes keep the leaf-labelled words, and the events of the pass write its bundles
and renamed ribbons. -/
theorem leafTag1_passStage_replays (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    let e := M.face d
    let bx := M.rotBefore (M.pair e)
    let ay := M.rot (M.rot e)
    let sd := M.shore d
    let m₁ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner sd) (legName (M.name bx)) (hostIn bx)
      (hostName (M.name bx)) (sweepName b 0 3)
    let m₂ := T.insertHostCopy m₁ (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay) (hostName (M.name ay))
      (sweepName b 0 4)
    let m₃ := T.permCopy (T.permCopy m₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d))))
      (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
      (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length
    ∀ lab : ℕ → LabelledWord, LeafReplaysOn T.oldLetters m lab → (∀ k j, lab (sweepName b k j) = []) →
      LeafReplaysOn T.oldLetters m₄ (replayRecord lab (if fringe d = [] then [] else
        passEvents (fun x => (macroWord m₃ x).length) (fun j => sweepName b 1 (3 + j)) σ (fringe d)
          (sweepName b 0 1) (sweepName b 0 2))) ∧
      ∀ x, (∀ j, x ≠ sweepName b 0 j) → (∀ j, x ≠ sweepName b 1 (3 + j)) →
        replayRecord lab (if fringe d = [] then [] else
          passEvents (fun x => (macroWord m₃ x).length) (fun j => sweepName b 1 (3 + j)) σ (fringe d)
            (sweepName b 0 1) (sweepName b 0 2)) x = lab x := by
  have I := T.tag1_passInputs M m hostIn legs physical old root stem fringe W d bb b hb hrx hry
  obtain ⟨⟨_,hn₀⟩,wbx,ndBx,u₁m,-,wfh₁,⟨_,hnh₁⟩,way,ndBy,u₂m₁,-,-,-,-,-,-,-,wf₂,-,-,
    -,-,-,-,-,-,-,-,-,-,-,freshNew,-,ndFresh,cw₃,legsIn,intIn,oldsIn,
    -,-,oldsOld,names₃,-⟩ := I
  intro e bx ay sd m₁ m₂ m₃ σ m₄ lab rep emptyL
  have wf₀ : (m.extendWords [.empty]).WellFormed := m.wellFormed_extendWords W.wf _
  have ℓIn : linkEnd (root d) (stem d) ∈ m₃.2.1.map Prod.fst := legsIn _ (List.mem_append_left _ (linkEnd_mem _ _))
  have r₂ : LeafReplaysOn T.oldLetters m₂ lab := T.leafReplaysOn_insertHostCopy m₁ wfh₁ (T.L.corner (M.shore e))
    (legName (M.name ay)) (hostIn ay) (hostName (M.name ay)) (sweepName b 0 4) _ hnh₁ way ndBy u₂m₁
    (T.leafReplaysOn_insertHostCopy _ wf₀ (T.L.corner sd) (legName (M.name bx)) (hostIn bx) (hostName (M.name bx))
      (sweepName b 0 3) _ hn₀ (by rw [macroWord_extendEmpty m W.wf]; exact wbx) ndBx u₁m
      (rep.extendWords (NamesOK.of_wellFormed W.wf) _))
  have tmpNe : ∀ j j', sweepName b 1 (3 + j) ≠ sweepName b 0 j' := fun j j' h => by
    have := (sweepName_injective b h).1
    omega
  obtain ⟨r,off⟩ := T.leafReplaysOn_passOpt m₃ (NamesOK.of_wellFormed wf₂) sd σ (fringe d) (linkEnd (root d) (stem d))
    (hostIn d) (hostIn e) (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length
    freshNew ndFresh intIn oldsIn ℓIn
    ⟨_,by rw [cw₃.1 _ (linkEnd_mem _ _)]; exact List.mem_singleton_self _,T.strand_notOld sd⟩ oldsOld
    (fun j => sweepName b 1 (3 + j)) (fun j j' h => by have := (sweepName_injective b h).2; omega) lab
    (T.leafReplaysOn_permCopy _ _ _ (T.leafReplaysOn_permCopy m₂ _ _ r₂)) (fun _ => emptyL _ _) (emptyL _ _)
    (emptyL _ _) (fun _ _ => emptyL _ _) fun j => ⟨fun h => by
      rcases names₃ _ h with h | h | h
      · have := hb _ h
        have := sweepName_ge b 1 (3 + j)
        omega
      · exact tmpNe j 3 h
      · exact tmpNe j 4 h,tmpNe j 1,tmpNe j 2,fun _ _ => tmpNe j _⟩
  refine ⟨r,fun x h₀ h₁ => off x (h₀ 1) (h₀ 2) (fun hx => ?_) h₁⟩
  obtain ⟨y,-,rfl⟩ := List.mem_map.mp hx
  exact h₀ _ rfl

/-- **The leaf-labelled replay of the preparation at `x`** (Lemmas 14.7, 14.9, 14.23, 14.34 and 14.37): its two
clearings, on the drawing after the pass. -/
theorem leafTag1_xStage_replays (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    let e := M.face d
    let bx := M.rotBefore (M.pair e)
    let ay := M.rot (M.rot e)
    let sd := M.shore d
    let osx := tag1OthersX M legs root d
    let m₁ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner sd) (legName (M.name bx)) (hostIn bx)
      (hostName (M.name bx)) (sweepName b 0 3)
    let m₂ := T.insertHostCopy m₁ (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay) (hostName (M.name ay))
      (sweepName b 0 4)
    let m₃ := T.permCopy (T.permCopy m₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d))))
      (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
      (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    let m₅ := T.sideA m₄ sd (root d) (osx ++ [root bx]) La b 1 m.1.length
    let restx := ((clearChain b 2 osx.reverse 2).map (·.2.1)).reverse
    let m₆ := T.sideBX m₅ sd (linkEnd (root d) La) (sweepName b 2 1) restx
      ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx) b 3 m.1.length
    ∀ lab : ℕ → LabelledWord, LeafReplaysOn T.oldLetters m₄ lab → lab (sweepName b 1 1) = [] →
      lab (sweepName b 1 2) = [] → (∀ k' j, 1 < k' → lab (sweepName b k' j) = []) →
      LeafReplaysOn T.oldLetters m₆ (replayRecord lab (clearStepEventsRev (T.insertStrip m₄ sd (root d)
        (sweepName b 1 0) (sweepName b 1 1) (sweepName b 1 2) m.1.length (osx ++ [root bx])) b 2 (osx ++ [root bx])
          ((sweepName b 1 1,sweepName b 1 2,root d,false) :: La) ++
        clearStepEventsRev m₅ b 3 (linkEnd (root d) La :: restx)
          ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx))) ∧
      ∀ x, (∀ k' j, 2 ≤ k' → k' ≤ 3 → x ≠ sweepName b k' j) →
        replayRecord lab (clearStepEventsRev (T.insertStrip m₄ sd (root d) (sweepName b 1 0)
          (sweepName b 1 1) (sweepName b 1 2) m.1.length (osx ++ [root bx])) b 2 (osx ++ [root bx])
            ((sweepName b 1 1,sweepName b 1 2,root d,false) :: La) ++
          clearStepEventsRev m₅ b 3 (linkEnd (root d) La :: restx)
            ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx)) x = lab x := by
  have P := T.tag1_passStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have I := T.tag1_xInputs M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,wf₄,⟨_,n₄⟩,-,names₄,cw₄,-,-,emp₄,len₄,-⟩ := P
  obtain ⟨ndL₁,ndL₂,cwB,wO⟩ := I
  intro e bx ay sd osx m₁ m₂ m₃ σ m₄ La m₅ restx m₆
  have fresh₄ : ∀ x ∈ m₄.2.1.map Prod.fst, x < b ∨ ∃ k' j, k' < 1 ∧ x = sweepName b k' j := fun x hx =>
    (names₄ x hx).imp_right fun ⟨j,h⟩ => ⟨0,j,by omega,h⟩
  exact fun lab rep f₁ f₂ emptyL => T.leafSidesX_replays m₄ wf₄ sd (root d) (root bx) osx La (stem bx) _ b 1
    m.1.length n₄ ndL₁ ndL₂ cw₄ cwB wO fresh₄ emp₄ len₄ mates lab rep f₁ f₂ emptyL

/-- **The leaf-labelled replay of the preparation at `y`** (Lemmas 14.7, 14.9, 14.23, 14.34 and 14.37): its two
clearings, on the drawing after the preparation at `x`. -/
theorem leafTag1_yStage_replays (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    let e := M.face d
    let bx := M.rotBefore (M.pair e)
    let ay := M.rot (M.rot e)
    let sd := M.shore d
    let se := M.shore e
    let osx := tag1OthersX M legs root d
    let osy := tag1OthersY M legs root d
    let m₁ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner sd) (legName (M.name bx)) (hostIn bx)
      (hostName (M.name bx)) (sweepName b 0 3)
    let m₂ := T.insertHostCopy m₁ (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay) (hostName (M.name ay))
      (sweepName b 0 4)
    let m₃ := T.permCopy (T.permCopy m₂ (legs (M.vertex d)) (rotateAt (root d) (legs (M.vertex d))))
      (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
      (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    let m₅ := T.sideA m₄ sd (root d) (osx ++ [root bx]) La b 1 m.1.length
    let restx := ((clearChain b 2 osx.reverse 2).map (·.2.1)).reverse
    let m₆ := T.sideBX m₅ sd (linkEnd (root d) La) (sweepName b 2 1) restx
      ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx) b 3 m.1.length
    let m₇ := T.sideA m₆ se (root e) (root ay :: osy) (stem e) b 4 m.1.length
    let resty := ((clearChain b 5 osy.reverse 0).map (·.2.1)).reverse
    let fy := sweepName b 5 (2 * osy.length + 1)
    let m₈ := T.sideBY m₇ se (linkEnd (root e) (stem e)) fy resty
      ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay) b 6 m.1.length
    ∀ lab : ℕ → LabelledWord, LeafReplaysOn T.oldLetters m₆ lab → lab (sweepName b 4 1) = [] →
      lab (sweepName b 4 2) = [] → (∀ k' j, 4 < k' → lab (sweepName b k' j) = []) →
      LeafReplaysOn T.oldLetters m₈ (replayRecord lab (clearStepEventsRev (T.insertStrip m₆ se (root e)
        (sweepName b 4 0) (sweepName b 4 1) (sweepName b 4 2) m.1.length (root ay :: osy)) b 5 (root ay :: osy)
          ((sweepName b 4 1,sweepName b 4 2,root e,false) :: stem e) ++
        clearStepEventsRev m₇ b 6 (resty ++ [linkEnd (root e) (stem e)])
          ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay))) ∧
      ∀ x, (∀ k' j, 5 ≤ k' → k' ≤ 6 → x ≠ sweepName b k' j) →
        replayRecord lab (clearStepEventsRev (T.insertStrip m₆ se (root e) (sweepName b 4 0)
          (sweepName b 4 1) (sweepName b 4 2) m.1.length (root ay :: osy)) b 5 (root ay :: osy)
            ((sweepName b 4 1,sweepName b 4 2,root e,false) :: stem e) ++
          clearStepEventsRev m₇ b 6 (resty ++ [linkEnd (root e) (stem e)])
            ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay)) x =
          lab x := by
  have X := T.tag1_xStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have I := T.tag1_yInputs M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,wf₆,⟨Z₆,n₆⟩,-,fresh₆,-,-,-,-,-,-,emp₆,len₆,-⟩ := X
  obtain ⟨-,ndL₁,ndL₂,cwA,cwB,wO⟩ := I
  intro e bx ay sd se osx osy m₁ m₂ m₃ σ m₄ La m₅ restx m₆ m₇ resty fy m₈
  have hn₆ := perm_bringFront _ _ _ _ _ n₆
  exact fun lab rep f₁ f₂ emptyL => T.leafSidesY_replays m₆ wf₆ se (root e) (root ay) osy (stem e) (stem ay) _ b 4
    m.1.length hn₆ ndL₁ ndL₂ cwA cwB wO fresh₆ emp₆ len₆ mates lab rep f₁ f₂ emptyL

/-- **The leaf-labelled replay of the preparation of the black bigon move** (Lemmas 14.9, 14.23, 14.34 and 14.37):
labelled words that reproduce the leaf-labelled ribbons of old letters of the written drawing, and are empty on the
names above the base, reproduce those of the prepared drawing after the events of the pass and of the preparations of
both endpoints, and stay empty on the names of the steps from `7` on. -/
theorem leafTag1Prepare_replays (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (L : ℕ → LabelledWord) (rep : LeafReplaysOn T.oldLetters m L) (emptyL : ∀ k j, L (sweepName b k j) = []) :
    let e := M.face d
    let bx := M.rotBefore (M.pair e)
    let ay := M.rot (M.rot e)
    let sd := M.shore d
    let se := M.shore e
    let osx := tag1OthersX M legs root d
    let osy := tag1OthersY M legs root d
    let m₃ := T.permCopy (T.permCopy (T.insertHostCopy (T.insertHostCopy (m.extendWords [.empty]) (T.L.corner sd)
      (legName (M.name bx)) (hostIn bx) (hostName (M.name bx)) (sweepName b 0 3)) (T.L.corner se)
      (legName (M.name ay)) (hostIn ay) (hostName (M.name ay)) (sweepName b 0 4)) (legs (M.vertex d))
      (rotateAt (root d) (legs (M.vertex d)))) (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
      (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    let m₅ := T.sideA m₄ sd (root d) (osx ++ [root bx]) La b 1 m.1.length
    let restx := ((clearChain b 2 osx.reverse 2).map (·.2.1)).reverse
    let m₆ := T.sideBX m₅ sd (linkEnd (root d) La) (sweepName b 2 1) restx
      ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx) b 3 m.1.length
    let m₇ := T.sideA m₆ se (root e) (root ay :: osy) (stem e) b 4 m.1.length
    let resty := ((clearChain b 5 osy.reverse 0).map (·.2.1)).reverse
    let P := (if fringe d = [] then [] else passEvents (fun x => (macroWord m₃ x).length)
        (fun j => sweepName b 1 (3 + j)) σ (fringe d) (sweepName b 0 1) (sweepName b 0 2)) ++
      clearStepEventsRev (T.insertStrip m₄ sd (root d) (sweepName b 1 0) (sweepName b 1 1) (sweepName b 1 2)
        m.1.length (osx ++ [root bx])) b 2 (osx ++ [root bx]) ((sweepName b 1 1,sweepName b 1 2,root d,false) :: La) ++
      clearStepEventsRev m₅ b 3 (linkEnd (root d) La :: restx)
        ((sweepName b 2 0,sweepName b 2 2,root bx,false) :: stem bx) ++
      clearStepEventsRev (T.insertStrip m₆ se (root e) (sweepName b 4 0) (sweepName b 4 1) (sweepName b 4 2)
        m.1.length (root ay :: osy)) b 5 (root ay :: osy) ((sweepName b 4 1,sweepName b 4 2,root e,false) :: stem e) ++
      clearStepEventsRev m₇ b 6 (resty ++ [linkEnd (root e) (stem e)])
        ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay)
    LeafReplaysOn T.oldLetters (T.tag1Prepare M hostIn legs root stem fringe d b m) (replayRecord L P) ∧
      ∀ k j, 7 ≤ k → replayRecord L P (sweepName b k j) = [] := by
  have rp₄ := T.leafTag1_passStage_replays M m hostIn legs physical old root stem fringe W d bb b hb hrx hry
  have rp₆ := T.leafTag1_xStage_replays M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have rp₈ := T.leafTag1_yStage_replays M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  -- the names of a step other than those of the pass, of the preparation at `x` and of the preparation at `y`
  have n₄ : ∀ k j, 1 < k ∨ (k = 1 ∧ j < 3) → (∀ j', sweepName b k j ≠ sweepName b 0 j') ∧
      ∀ j', sweepName b k j ≠ sweepName b 1 (3 + j') := fun k j h =>
    ⟨fun j' e => by have := (sweepName_injective b e).1; omega,fun j' e => by
      have := sweepName_injective b e
      omega⟩
  have n₆ : ∀ k j, 3 < k → ∀ k' j', 2 ≤ k' → k' ≤ 3 → sweepName b k j ≠ sweepName b k' j' :=
    fun k j h k' j' _ h₂ e => by
      have := (sweepName_injective b e).1
      omega
  have n₈ : ∀ k j, 6 < k → ∀ k' j', 5 ≤ k' → k' ≤ 6 → sweepName b k j ≠ sweepName b k' j' :=
    fun k j h k' j' _ h₂ e => by
      have := (sweepName_injective b e).1
      omega
  obtain ⟨r₄,off₄⟩ := rp₄ L rep emptyL
  obtain ⟨r₆,off₆⟩ := rp₆ _ r₄
    (by rw [off₄ _ (n₄ 1 1 (Or.inr ⟨rfl,by omega⟩)).1 (n₄ 1 1 (Or.inr ⟨rfl,by omega⟩)).2]; exact emptyL _ _)
    (by rw [off₄ _ (n₄ 1 2 (Or.inr ⟨rfl,by omega⟩)).1 (n₄ 1 2 (Or.inr ⟨rfl,by omega⟩)).2]; exact emptyL _ _)
    fun k j h => by rw [off₄ _ (n₄ k j (Or.inl h)).1 (n₄ k j (Or.inl h)).2]; exact emptyL _ _
  obtain ⟨r₈,off₈⟩ := rp₈ _ r₆
    (by
      rw [off₆ _ (n₆ 4 1 (by omega)),off₄ _ (n₄ 4 1 (Or.inl (by omega))).1 (n₄ 4 1 (Or.inl (by omega))).2]
      exact emptyL _ _)
    (by
      rw [off₆ _ (n₆ 4 2 (by omega)),off₄ _ (n₄ 4 2 (Or.inl (by omega))).1 (n₄ 4 2 (Or.inl (by omega))).2]
      exact emptyL _ _)
    fun k j h => by
      rw [off₆ _ (n₆ k j (by omega)),off₄ _ (n₄ k j (Or.inl (by omega))).1 (n₄ k j (Or.inl (by omega))).2]
      exact emptyL _ _
  dsimp only
  refine ⟨?_,fun k j hk => ?_⟩
  · unfold tag1Prepare
    simp only [replayRecord_append] at r₈ ⊢
    exact r₈
  have h := off₈ (sweepName b k j) (n₈ k j (by omega))
  rw [off₆ _ (n₆ k j (by omega)),off₄ _ (n₄ k j (Or.inl (by omega))).1 (n₄ k j (Or.inl (by omega))).2,emptyL] at h
  simpa only [replayRecord_append] using h

end ReplayTable

end SymPlGH.Record.Direct
