module

public import SymPlGH.Even.Direct.Leaf.LeafTag1Stages
public import SymPlGH.Even.Direct.Leaf.LeafDegreeTwoHistoryA
public import SymPlGH.Even.Direct.SweepLeafRuns
public import SymPlGH.Even.Direct.Leaf.LeafRuns
public import SymPlGH.Even.Direct.Bigon.BigonTag1Replay
public import SymPlGH.Even.Direct.Degree.DegreeTwoStateA
public import SymPlGH.Even.Direct.Bigon.BigonCloseKeep
public import SymPlGH.Even.Direct.Degree.DegreeTwoNamesA

/-!
# The history of the leaves after the black bigon move and after the degree-two move of case A

Lemmas 14.8, 14.9, 14.23, 14.34 and 14.37. Labelled words that reproduce the leaf-labelled ribbons of old
letters of a written drawing, and are empty on the names above the base, reproduce those of the drawing of the black
bigon move after its events (`leafTag1Write_replays`): the preparation (`leafTag1Prepare_replays`), the sweep
(`leafSweep_replays`), the closing of the face, whose two clearings write their wires (`leafCloseFace_replays`,
`leafTag1Close_replays`), and the two merges, which keep every remaining ribbon with its leaf-labelled word. So the
state after the move keeps the history of the leaves of the state before it (`tag1State_leafHistory`), and so does the
state after the degree-two move of case A (`tag0StateA_leafHistory`), from the leaf-labelled history of its writer.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The leaf-labelled replay of the closing of the face** (Lemmas 14.7, 14.9, 14.23, 14.34 and 14.37): the clearings
of the stems of `V` and of `U` write their wires, and the deletion of the face keeps every remaining ribbon with its
leaf-labelled word. -/
theorem leafCloseFace_replays (m : Macro) (s : Bool) (U V : SlideSide) (uIn w base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ndOU : (U.r :: U.others).Nodup) (ndOV : (V.r :: V.others).Nodup)
    (wOU : ∀ o ∈ U.others, macroWord m o = [(T.L.strand s,false)])
    (wOV : ∀ o ∈ V.others, macroWord m o = [(T.L.strand (!s),false)]) :
    ∀ L : ℕ → LabelledWord, LeafReplaysOn T.oldLetters m L → (∀ k' j, k ≤ k' → L (sweepName base k' j) = []) →
      LeafReplaysOn T.oldLetters (T.closeFace m s U V uIn w base k e₀)
        (replayRecord L (clearStepEvents m base k (V.others ++ [V.r]) [(V.y₁,V.y₂,V.ℓ,false)] ++
          clearStepEvents (T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k (V.others ++ [V.r]) 0)
            (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀)
            base (k+1) (U.r :: U.others) [(U.y₁,U.y₂,U.ℓ,false)])) := by
  obtain ⟨vℓ,vn,-,vy,vold,vbased,-,-⟩ := St.wordsV
  obtain ⟨hnV,ndV,wOV',-,-,ndU,uℓ₁,un₁,-,uy₁,uold₁,ubased₁,-⟩ :=
    T.closeFace_steps m s U V uIn w base e₀ k X St mates ndOU ndOV wOU wOV
  -- the clearing of the stem of `V`
  obtain ⟨-,wf₁,⟨J₁,n₁⟩,-,fresh₁,-,-,-,-,-,-⟩ :=
    T.clearSide_spec m St.wf (!s) V (V.others ++ [V.r]) _ base k e₀ (by simp) hnV ndV vℓ vn wOV' vy vold vbased
      St.fresh St.empty.1 St.empty.2 mates
  obtain ⟨m₁,hm₁⟩ : ∃ m₁, m₁ = T.clearOpt m (!s) V.n [(V.y₁,V.y₂,V.ℓ,false)] (clearChain base k (V.others ++ [V.r]) 0)
      (sweepName base k 0) (chainOut (sweepName base k 0) (clearChain base k (V.others ++ [V.r]) 0)) e₀ := ⟨_,rfl⟩
  rw [← hm₁] at wf₁ n₁ fresh₁ uℓ₁ un₁ uy₁ uold₁ ubased₁
  obtain ⟨ox,hox⟩ : ∃ ox, ox = (clearChain base k (V.others ++ [V.r]) 0).map (·.2.1) := ⟨_,rfl⟩
  rw [← hox] at n₁
  -- the clearing of the stem of `U`
  have hnU : m₁.2.2.Perm ([copyNode T.L (U.n :: U.r :: U.others),stripNode (T.strip s) U.ℓ U.y₁ U.y₂ U.n] ++
      ([cornerNode (T.L.corner s) U.r U.bin U.bout,cornerNode (T.L.corner s) U.ℓ uIn w,
        cornerNode (T.L.corner (!s)) V.r V.bin V.bout,cornerNode (T.L.corner (!s)) V.ℓ w uIn] ++ X ++
        (J₁ ++ [copyNode T.L (V.ℓ :: ox)]))) := by
    refine n₁.trans ?_
    simp only [sideNodes,List.cons_append,List.nil_append,List.append_assoc]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]
  obtain ⟨m₂,hm₂⟩ : ∃ m₂, m₂ = T.clearOpt m₁ s U.n [(U.y₁,U.y₂,U.ℓ,false)] (clearChain base (k+1) (U.r :: U.others) 0)
      (sweepName base (k+1) 0) (chainOut (sweepName base (k+1) 0) (clearChain base (k+1) (U.r :: U.others) 0)) e₀ :=
    ⟨_,rfl⟩
  obtain ⟨oy,hoy⟩ : ∃ oy, oy = (clearChain base (k+1) (U.r :: U.others) 0).map (·.2.1) := ⟨_,rfl⟩
  -- the deletion of the face
  have e : T.closeFace m s U V uIn w base k e₀ = T.deleteFace m₂ (!s) V.ℓ U.ℓ uIn w ox oy := by
    rw [hm₂,hm₁,hox,hoy]; rfl
  rw [e]
  intro L rep emptyL
  obtain ⟨r₁,off₁⟩ := T.leafClearSide_replays m St.wf (!s) V (V.others ++ [V.r]) _ base k e₀ (by simp) hnV ndV vℓ vn
    vy vold vbased St.fresh L rep fun j => emptyL k j le_rfl
  rw [← hm₁] at r₁
  obtain ⟨r₂,-⟩ := T.leafClearSide_replays m₁ wf₁ s U (U.r :: U.others) _ base (k+1) e₀ (List.cons_ne_nil _ _) hnU ndU
    uℓ₁ un₁ uy₁ uold₁ ubased₁ fresh₁ _ r₁ fun j => by
      rw [off₁ _ fun j' h => by have := (sweepName_injective base h).1; omega]
      exact emptyL (k+1) j (by omega)
  rw [← hm₂] at r₂
  rw [← hm₁,replayRecord_append]
  exact LeafReplaysOn.replaceRegion_nil r₂ _ _ _

/-- **The leaf-labelled replay of the closing after the preparation and the sweep**
(Lemmas 14.9, 14.23, 14.34 and 14.37). -/
theorem leafTag1Close_replays (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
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
    ∀ L : ℕ → LabelledWord, LeafReplaysOn T.oldLetters mS L → (∀ k' j, 8 + 2 * n ≤ k' → L (sweepName b k' j) = []) →
      LeafReplaysOn T.oldLetters mC (replayRecord L
        (clearStepEvents mS b (8 + 2 * n) (E.2.1.others ++ [E.2.1.r]) [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)] ++
          clearStepEvents (T.clearOpt mS (!se) E.2.1.n [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)]
            (clearChain b (8 + 2 * n) (E.2.1.others ++ [E.2.1.r]) 0) (sweepName b (8 + 2 * n) 0)
            (chainOut (sweepName b (8 + 2 * n) 0) (clearChain b (8 + 2 * n) (E.2.1.others ++ [E.2.1.r]) 0))
            m.1.length) b (8 + 2 * n + 1) (E.1.r :: E.1.others) [(E.1.y₁,E.1.y₂,E.1.ℓ,false)])) := by
  have C := T.tag1Close_inputs M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St
  obtain ⟨X',Sf,-,ndOU,ndOV,wOU,wOV⟩ := C
  intro se U V fs vIn n E mS mC
  exact T.leafCloseFace_replays mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b m.1.length (8 + 2 * n) X' Sf mates ndOU
    ndOV wOU wOV

/-- **The leaf-labelled replay of the black bigon move** (for Lemma 14.13). -/
theorem leafTag1Write_replays (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (L : ℕ → LabelledWord) (rep : LeafReplaysOn T.oldLetters m L) (emptyL : ∀ k j, L (sweepName b k j) = []) :
    LeafReplaysOn T.oldLetters (T.tag1Write M hostIn legs root stem fringe d b m)
      (replayRecord L (T.tag1Events M hostIn legs root stem fringe d b m)) := by
  obtain ⟨r₈,e₈⟩ := T.leafTag1Prepare_replays M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry L
    rep emptyL
  obtain ⟨-,X,St⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨rS,offS⟩ := T.leafSweep_replays (M.shore (M.face d)) b m.1.length mates
    (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b) _ (tag1SideY M legs root stem d b)
    (tag1SideX M legs root stem fringe d b) (hostIn (M.face d)) (hostName (M.name (M.face d)))
    (passIn (fringe d) (hostIn d) (hostName (M.name d))) X le_rfl St _ r₈ fun k' j h => e₈ k' j (by omega)
  have rC' := T.leafTag1Close_replays M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St _ rS
    fun k' j h => by
      rw [offS _ fun k'' j' h₁ h₂ e => by have := (sweepName_injective b e).1; omega]
      exact e₈ k' j (by omega)
  unfold tag1Write tag1Events
  dsimp only at rC' ⊢
  simp only [replayRecord_append] at rC' ⊢
  exact (rC'.mergeRegion _ _ _).mergeRegion _ _ _

/-- **The black bigon move keeps the history of the leaves** (for Lemma 14.13): the state after the move
has the leaf-labelled history when the state before it has it and its starts are named below its base. -/
theorem tag1State_leafHistory (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (below : ∀ st ∈ s.strands, st.1 < s.freshBase) (hL : s.LeafHistory T.oldLetters) :
    (T.tag1State M hostIn legs root stem fringe d s).LeafHistory T.oldLetters := by
  unfold tag1State
  refine hL.afterMove below (A' := fun _ => False) (fun L rep fresh => ⟨?_,fun _ h => h.elim⟩)
    (T.progExtends_tag1Write M hostIn legs root stem fringe d s.freshBase s.1)
  exact T.leafTag1Write_replays M s.1 hostIn legs physical old root stem fringe W d bb s.freshBase
    (fun _ hx => s.drawingName_lt_freshBase hx) mates hrx hry L rep fun k j => fresh _ (sweepName_ge _ k j)

/-- **The degree-two move of case A keeps the history of the leaves** (for Lemma 14.13): the state after
the move has the leaf-labelled history when the state before it has it and its starts are named below its base. -/
theorem tag0StateA_leafHistory (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (below : ∀ st ∈ s.strands, st.1 < s.freshBase) (hL : s.LeafHistory T.oldLetters) :
    (T.tag0StateA M hostIn legs root stem fringe d s).LeafHistory T.oldLetters := by
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,-⟩ := D
  obtain ⟨more,hmore⟩ := tag0WriteASwept_words_prefix T M hostIn legs root stem fringe d s.freshBase s.1
  unfold tag0StateA
  refine hL.afterMove below (A' := fun _ => False) (fun L rep fresh => ⟨?_,fun _ h => h.elim⟩) ⟨more,hmore.symm⟩
  exact T.leafTag0WriteASwept_history M s.1 hostIn legs physical old root stem fringe W d z
    (W.rotateAt_tail_ne_nil dxB h₁) (W.rotateAt_tail_ne_nil dx'B h₂) s.freshBase
    (fun _ hx => s.drawingName_lt_freshBase hx) L rep fresh

end ReplayTable

end SymPlGH.Record.Direct
