module

public import SymPlGH.Even.Direct.Degree.DegreeTwoStateMove

/-!
# The letters of a drawing that writes the live map

See Section 14. In a drawing that writes the live map every port of a corner, of a COPY
node or of a physical node reads a ribbon of one physical letter (a leg of the strand of its shore, a host ribbon) or a
ribbon of old letters (a `Y` ribbon of a strip, a decoder input). Every ribbon is a port of a node, so when the old
nodes touch ribbons of old letters only, every letter of the drawing is old or physical (`WrittenData.letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

namespace ReplayTable

/-- The strand letters are physical. -/
theorem strand_isPhysical (s : Bool) : T.L.IsPhysicalLetter (T.L.strand s,false) := by
  cases s
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- The host letter is physical. -/
theorem host_isPhysical : T.L.IsPhysicalLetter (T.L.host,false) := Or.inr (Or.inr rfl)

/-- A word of one physical letter has old or physical letters. -/
theorem letters_single {l : Letter} (hl : T.L.IsPhysicalLetter l) {w : Word} (hw : w = [l]) :
    ∀ a ∈ w, a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a := by
  intro a ha
  rw [hw,List.mem_singleton] at ha
  subst ha
  exact Or.inr hl

end ReplayTable

/-- **Every letter of a drawing that writes the live map is old or physical** (Section 14) when its
old nodes touch ribbons
of old letters only: every ribbon is a port of a node; a corner reads its leg and two host ribbons, a COPY node the
roots of the stems at its vertex, a strip two legs and two `Y` ribbons, a fringe leaf its host ribbons, the legs of its
chain, its decoder input and the `Y` ribbons of its chain. -/
theorem WrittenData.letters {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    ∀ e ∈ m.ribbonNames, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a := by
  intro e he
  have hostIn' := hostInWord_of T M m hostIn fringe W.coloured W.paths W.hostWord W.hostOutWord
  -- the ribbon is a port of a node
  obtain ⟨v,hv,hev⟩ : ∃ v ∈ m.2.2, e ∈ v.2.map Prod.fst := by
    have two := W.wf.twice e he
    have : e ∈ m.2.2.flatMap fun v => v.2.map Prod.fst := List.count_pos_iff.mp (by omega)
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp this
    exact ⟨v,hv,h⟩
  have strandOK : ∀ (s : Bool) (x : ℕ), macroWord m x = [(T.L.strand s,false)] →
      ∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a := fun s _ hx =>
    T.letters_single (T.strand_isPhysical s) hx
  have hostOK : ∀ x, macroWord m x = [(T.L.host,false)] →
      ∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a := fun _ hx =>
    T.letters_single T.host_isPhysical hx
  have oldOK : ∀ x, (∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters) →
      ∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a := fun _ hx a ha => Or.inl (hx a ha)
  -- the `Y` ribbons of a chain of strips
  have ysOK : ∀ (s : Bool) (prev : ℕ) (links : List StripLink),
      ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) prev links →
      ∀ x ∈ links.flatMap (fun l => [l.1,l.2.1]), ∀ a ∈ macroWord m x,
        a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a := by
    intro s prev links cw x hx
    obtain ⟨l,hl,hxl⟩ := List.mem_flatMap.mp hx
    obtain ⟨w₁,w₂,-⟩ := cw.2 l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hxl
    rcases hxl with rfl | rfl
    · exact oldOK _ w₂
    · rw [w₁]; exact oldOK _ w₂
  -- the ports of a chain of strips
  have chainOK : ∀ (s : Bool) (prev : ℕ) (links : List StripLink),
      ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) prev links →
      ∀ x ∈ portList (linkNodes (T.strip s) prev links), ∀ a ∈ macroWord m x,
        a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a := by
    intro s prev links cw x hx
    have hx' := (linkNodes_portList (T.strip s) prev links).subset hx
    rcases List.mem_append.mp hx' with h | h
    · exact strandOK s x (cw.1 x ((List.dropLast_sublist _).subset h))
    rcases List.mem_append.mp h with h | h
    · exact strandOK s x (cw.1 x ((List.tail_sublist _).subset h))
    · exact ysOK s prev links cw x h
  -- the ports of a fringe leaf
  have leafOK : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, ∀ x ∈ portList (FringeLeaf.nodes T f), ∀ a ∈ macroWord m x,
      a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a := by
    intro i hi f hf x hx
    obtain ⟨-,-,cw,oldIn,-⟩ := W.leaves i hi f hf
    have hx' := (leafNodes_portList T f).subset hx
    simp only [List.mem_cons,List.mem_append] at hx'
    rcases hx' with rfl | rfl | h | h | h
    · exact hostOK _ (hostPath_hostIn_word (macroWord m) _ _ _ _ (W.paths i hi) (W.hostWord i hi)
        (W.hostOutWord i hi) f hf)
    · exact hostOK _ (W.hostOutWord i hi f hf)
    · exact strandOK _ x (cw.1 x h)
    · exact strandOK _ x (cw.1 x h)
    · simp only [leafOld,List.mem_cons] at h
      rcases h with rfl | h
      · exact oldOK _ oldIn
      · exact ysOK _ _ _ cw x h
  -- the node of the port
  have hv' := W.nodes.subset hv
  rcases List.mem_append.mp hv' with h | hOld
  · rcases List.mem_append.mp h with h | hPhys
    · rcases List.mem_append.mp h with h | hNil
      · rcases List.mem_append.mp h with hC | hCp
        · -- a corner
          simp only [LiveMap.corners] at hC
          obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hC
          simp only [cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hev
          rcases hev with rfl | rfl | rfl
          · exact strandOK _ _ (W.legWord T hi)
          · exact hostOK _ (hostIn' i hi)
          · exact hostOK _ (W.hostWord i hi)
        · -- a COPY node
          simp only [LiveMap.copies] at hCp
          obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hCp
          have hev' : e ∈ legs u := by
            simp only [copyNode] at hev
            obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hev
            obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
            exact hx
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((W.copyLegs u hu).subset hev')
          obtain ⟨jB,-⟩ := List.mem_filter.mp hj
          exact strandOK _ _ ((W.chains j jB).1 _ (head_mem_linkLegs _ _))
      · simp at hNil
    · -- a physical node
      obtain ⟨i,hi,hvi⟩ := List.mem_flatMap.mp (W.phys.subset hPhys)
      rcases List.mem_append.mp hvi with hl | hf
      · exact chainOK _ _ _ (W.chains i hi) e (List.mem_flatMap.mpr ⟨v,hl,hev⟩)
      · obtain ⟨f,hf,hvf⟩ := List.mem_flatMap.mp hf
        exact leafOK i hi f hf e (List.mem_flatMap.mpr ⟨v,hvf,hev⟩)
  · -- an old node
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hev
    exact fun a ha => Or.inl (oldPorts v hOld p hp a ha)

end SymPlGH.Record.Direct
