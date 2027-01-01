module

public import SymPlGH.Even.Direct.Bigon.BigonOldNodes
public import SymPlGH.Even.Direct.Seed.SeedShape
public import SymPlGH.Even.Direct.Compile.CompileRecipes

/-!
# The old clauses of the shape after the black bigon move

See Section 14. The old nodes of
a shape pass the writer of tag 1 unchanged, with the same words at their ports (`tag1Write_oldWord`), and the word
program of the written drawing extends that of the state (the writer is a typed step). So every old node stays a node of
the record, an old coupon stays natural for both strands, an owner recipe stays in normal form, and the ports of the old
nodes read ribbons of old letters (`tag1Write_oldClauses`, `tag1State_oldClauses`): the clauses `oldNodes`,
`oldNatural`, `normalForm` and `oldPorts` of the shape after the move, on its old nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- An old coupon with the same words at its ports stays natural. -/
theorem naturalNode_of_portWords {m m' : Macro} {v : MacroVertex} {l : ℕ} (el : v.1 = .inl l)
    (pw : v.2.flatMap (portWord (macroWord m')) = v.2.flatMap (portWord (macroWord m))) (h : T.NaturalNode m v) :
    T.NaturalNode m' v := by
  intro s
  have := h s
  unfold nodeState at this ⊢
  rw [el] at this ⊢
  simp only at this ⊢
  rw [pw]
  exact this

/-- A node of the record stays a node of the record over an extended word program, when its recipe reads addresses of
the old program. -/
theorem recordNode_of_extends {m m' : Macro} {v : MacroVertex} (ext : ∃ more : WordProgram, m'.1 = m.1 ++ more)
    (within : ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length) (h : T.RecordNode m v) : T.RecordNode m' v := by
  obtain ⟨more,e⟩ := ext
  rcases h with ⟨l,hl,el⟩ | ⟨recipe,er,labels,words⟩
  · exact Or.inl ⟨l,hl,el⟩
  · refine Or.inr ⟨recipe,er,labels,fun w hw a ha => words w hw a ?_⟩
    rwa [e,WordProgram.word_append _ _ (addresses_lt _ recipe (within recipe er) w hw)] at ha

/-- **The old clauses after the black bigon move** (Section 14): every old node of a shape is a node of
the record of the written drawing, natural when it is an old coupon, its owner recipe stays in normal form, and its ports
read ribbons of old letters. -/
theorem tag1Write_oldClauses (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    ∀ v ∈ old, T.RecordNode (T.tag1Write M hostIn legs root stem fringe d b s.1) v ∧
      ((∃ l, v.1 = .inl l) → T.NaturalNode (T.tag1Write M hostIn legs root stem fringe d b s.1) v ∨ T.VacuumNode v) ∧
      (∀ recipe, v.1 = .inr recipe → T.OwnerForm (T.tag1Write M hostIn legs root stem fringe d b s.1).1 recipe) ∧
      ∀ p ∈ v.2, ∀ a ∈ macroWord (T.tag1Write M hostIn legs root stem fringe d b s.1) p.1, a.1 ∈ T.oldLetters := by
  intro v hv
  have oldNP : ∀ u ∈ old, T.physNode u = false := fun u hu => T.physNode_of_recordNode (shape.oldNodes u hu)
  have words := T.tag1Write_oldWord M s.1 hostIn legs physical old root stem fringe W d bb b hb mates hrx hry oldNP
    shape.oldPorts v hv
  have ext := ((T.tag1Write_value M s.1 hostIn legs physical old root stem fringe W d bb b hb mates hrx hry).2.2
    allOneRoute (T.allOneRoute_physicalOne)).1
  have vm : v ∈ s.1.2.2 := shape.nodes.symm.subset (List.mem_append_right _ hv)
  have within : ∀ recipe, v.1 = .inr recipe → recipe.Within s.1.1.length := fun recipe hr =>
    shape.wellFormed.recipes v vm recipe hr
  have pw : v.2.flatMap (portWord (macroWord (T.tag1Write M hostIn legs root stem fringe d b s.1))) =
      v.2.flatMap (portWord (macroWord s.1)) :=
    List.flatMap_congr fun p hp => by simp only [portWord,(words p hp).2]
  refine ⟨T.recordNode_of_extends ext within (shape.oldNodes v hv),fun ⟨l,el⟩ =>
    (shape.oldNatural v hv ⟨l,el⟩).imp (T.naturalNode_of_portWords el pw) id,fun recipe hr => ?_,fun p hp a ha => ?_⟩
  · obtain ⟨more,e⟩ := ext
    rw [e]
    exact ownerForm_append T _ _ recipe (within recipe hr) (shape.normalForm v hv recipe hr)
  · rw [(words p hp).2] at ha
    exact shape.oldPorts v hv p hp a ha

/-- **The old clauses after the black bigon move, on the replay state after the move** (Section 14). -/
theorem tag1State_oldClauses (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    ∀ v ∈ old, T.RecordNode (T.tag1State M hostIn legs root stem fringe d s).1 v ∧
      ((∃ l, v.1 = .inl l) → T.NaturalNode (T.tag1State M hostIn legs root stem fringe d s).1 v ∨ T.VacuumNode v) ∧
      (∀ recipe, v.1 = .inr recipe → T.OwnerForm (T.tag1State M hostIn legs root stem fringe d s).1.1 recipe) ∧
      ∀ p ∈ v.2, ∀ a ∈ macroWord (T.tag1State M hostIn legs root stem fringe d s).1 p.1, a.1 ∈ T.oldLetters :=
  T.tag1Write_oldClauses entrance M s hostIn legs physical old root stem fringe shape W d bb s.freshBase
    (fun _ hx => s.drawingName_lt_freshBase hx) mates hrx hry

end ReplayTable

end SymPlGH.Record.Direct
