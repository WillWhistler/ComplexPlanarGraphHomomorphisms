module

public import SymPlGH.Even.Direct.Leaf.LeafRuns
public import SymPlGH.Even.Direct.Leaf.LeafTag2Next

/-!
# The history of the leaves after the move of tag 2

Lemmas 14.9, 14.23 and 14.34. The writer of the
black leaf petal, on the digon and on a hub of degree at least three, has the facts of a writer step from the drawing
of the state with nothing prescribed on the names of its sweep (`ReplayTable.tag2WriteDigon_facts`,
`ReplayTable.tag2WriteHub_facts`); with the leaf-labelled replay of these facts the state after the move keeps the
history of the leaves (`ReplayTable.WriterFacts.leafHistory`, `ReplayTable.tag2StateDigon_leafHistory`,
`ReplayTable.tag2StateHub_leafHistory`, `ReplayTable.tag2State_leafHistory`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

variable {T} in
/-- **A writer with its facts from the drawing of a state keeps the history of the leaves** (Lemmas 14.23 and 14.34),
when
nothing is prescribed on the names of its sweep above the base of the state. -/
theorem WriterFacts.leafHistory {ws : WordProgram} {e₀ : ℕ} {A' : ℕ → Prop} {s : MacroState} {m' : Macro}
    {E : List WiringEvent} (F : T.WriterFacts ws e₀ (fun x => ∃ k j, x = sweepName s.freshBase k j) A' s.1 m' E)
    (h : s.LeafHistory T.oldLetters) (below : ∀ st ∈ s.strands, st.1 < s.freshBase) :
    (s.afterMove m' E).LeafHistory T.oldLetters := by
  obtain ⟨σ, o⟩ := F.old
  refine h.afterMove below (fun L rep hA => F.leafReplays L rep fun x ⟨k, j, e⟩ => ?_) o.ext
  rw [e]
  exact hA _ (sweepName_ge _ k j)

/-- **The history of the leaves after the digon** (Lemmas 14.9, 14.23 and 14.34). -/
theorem tag2StateDigon_leafHistory (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (h : s.LeafHistory T.oldLetters) :
    (T.tag2StateDigon M hostIn root stem fringe d s).LeafHistory T.oldLetters :=
  (T.tag2WriteDigon_facts M s.1 hostIn legs physical old root stem fringe W d bl rr s.freshBase
    (fun _ hx => s.drawingName_lt_freshBase hx) mates).leafHistory h (startsBelow_of_named shape.strands)

/-- **The history of the leaves after the black leaf petal on a hub** (Lemmas 14.9, 14.23 and 14.34). -/
theorem tag2StateHub_leafHistory (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (h : s.LeafHistory T.oldLetters) :
    (T.tag2StateHub M hostIn legs root stem fringe d s).LeafHistory T.oldLetters :=
  (T.tag2WriteHub_facts M s.1 hostIn legs physical old root stem fringe W d bl hub s.freshBase
    (fun _ hx => s.drawingName_lt_freshBase hx) mates).leafHistory h (startsBelow_of_named shape.strands)

/-- **The history of the leaves after the move of tag 2** (Lemmas 14.9, 14.23 and 14.34). -/
theorem tag2State_leafHistory (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (h : s.LeafHistory T.oldLetters) :
    (T.tag2State M hostIn legs root stem fringe d s).LeafHistory T.oldLetters := by
  by_cases rr : M.rot (M.rot (M.face d)) = M.face d
  · rw [T.tag2State_digon M hostIn legs root stem fringe d s rr]
    exact T.tag2StateDigon_leafHistory entrance M s hostIn legs physical old root stem fringe shape W d bl rr mates h
  · rw [T.tag2State_hub M hostIn legs root stem fringe d s rr]
    exact T.tag2StateHub_leafHistory entrance M s hostIn legs physical old root stem fringe shape W d bl rr mates h

end ReplayTable

end SymPlGH.Record.Direct
