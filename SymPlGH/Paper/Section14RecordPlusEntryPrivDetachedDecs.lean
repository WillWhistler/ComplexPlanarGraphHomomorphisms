module

public import SymPlGH.Paper.Section14RecordDetachedRouteReady
public import SymPlGH.Paper.Section14RecordPlusEvalKit
public import SymPlGH.Paper.Section14RecordPlusEvalTreeProgramKit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxCovered

/-!
# The detached readouts of the run carry listed decoders (Lemma 14.22, proof of Lemma 14.23; Lemma 14.43)

A record has **listed decoders at its detached readouts** (`Record.DetachedDecs`) when for every node `detached t w`
of its expressions every readout leaf of `t` has a listed readout of the side of the bank wire `w`. A record without
detached trees has them (`Record.DetachedDecs.of_none`); a record whose detached trees fit the decoder has them
(`Record.DetReady.detachedDecs`), so every record of the run at the matrix of the datum has them
(`detachedDecs_records`). The listed readouts of the tree of the strand of a detached tree are those of its readout
leaves (`detachedP_decs_readoutLeaves`), so at the kit every listed readout of the tree of the strand of a detached
node, as the evaluation reads it, is a listed readout of its side (`Record.DetachedDecs.kit_evalDecs`), and so at the
closed record at the end of the run (`detachedDecs_outcome_evalDecs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-! ## The listed readouts of the tree of the strand -/

section Generic

variable {Pd : PlusData}

mutual
/-- **The listed readouts of the tree of the strand of a detached tree are those of its readout leaves.** -/
theorem detachedP_decs_readoutLeaves (Cat : PlusCatalogue Pd) (ws : WordProgram) :
    ∀ t : RTree, ∀ k ∈ (Cat.detachedP ws t).decs, ∃ o ∈ t.readoutLeaves, o.2.1 = k
  | .equality cs, k, hk => by
      rcases detachedPF_decs_readoutLeaves Cat ws cs .unit k hk with h | h
      · simpa [RTree.readoutLeaves] using h
      · simp [GPTree.decs] at h
  | .crossing _ p inv c, k, hk => by
      simp only [PlusCatalogue.detachedP, GPTree.decs] at hk
      simpa [RTree.readoutLeaves] using detachedP_decs_readoutLeaves Cat ws c k hk
  | .readout key k' p d, k, hk => by
      simp only [PlusCatalogue.detachedP, PlusCatalogue.readoutP, decs_foldr_strip, List.mem_singleton] at hk
      exact ⟨(key, k', p, d), by simp [RTree.readoutLeaves], hk.symm⟩
  | .corner _, k, hk => by simp [PlusCatalogue.detachedP, GPTree.decs] at hk

/-- The listed readouts of the trees of a forest in front of `acc` are those of their readout leaves and of `acc`. -/
theorem detachedPF_decs_readoutLeaves (Cat : PlusCatalogue Pd) (ws : WordProgram) :
    ∀ (cs : RForest) (acc : GPTree), ∀ k ∈ (Cat.detachedPF ws cs acc).decs,
      (∃ o ∈ cs.readoutLeaves, o.2.1 = k) ∨ k ∈ acc.decs
  | .nil, _, _, hk => .inr hk
  | .cons t rest, acc, k, hk => by
      rcases detachedPF_decs_readoutLeaves Cat ws rest _ k hk with ⟨o, ho, e⟩ | h
      · exact .inl ⟨o, by simp [RForest.readoutLeaves, ho], e⟩
      · simp only [GPTree.decs, List.mem_append] at h
        rcases h with h | h
        · obtain ⟨o, ho, e⟩ := detachedP_decs_readoutLeaves Cat ws t k h
          exact .inl ⟨o, by simp [RForest.readoutLeaves, ho], e⟩
        · exact .inr h
end

/-- **The detached readouts of a record carry listed decoders**: for every node `detached t w` of its expressions,
every readout leaf of `t` has a listed readout of the side of the bank wire `w`. -/
def Record.DetachedDecs (Cat : PlusCatalogue Pd) (K : RecordKit) (decs : Bool → List ℕ) (r : Record) : Prop :=
  ∀ (t : RTree) (w : ℕ), ENode.detached t w ∈ r.exprs → ∀ o ∈ t.readoutLeaves, o.2.1 ∈ decs (Cat.side (K.wire w))

/-- A record without detached trees carries listed decoders at its detached readouts. -/
theorem Record.DetachedDecs.of_none {Cat : PlusCatalogue Pd} {K : RecordKit} {decs : Bool → List ℕ} {r : Record}
    (h : ∀ e ∈ r.exprs, e.isDet = false) : r.DetachedDecs Cat K decs := by
  intro t w he
  have := h _ he
  cases this

end Generic

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **Detached trees that fit the decoder carry listed decoders at their readouts**, at every record kit of the
route. -/
theorem Record.DetReady.detachedDecs (rk : ℕ) {r : Record} (h : Record.DetReady X r) :
    r.DetachedDecs (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X rk) (routeBlocks X).decs := by
  intro t w he o ho
  obtain ⟨hfit, -⟩ := h _ he t w rfl
  exact RTree.readout_decsIn _ r.program nm0 t (ctreeFits_decsIn _ _ _ hfit) o ho

/-- **At the kit the evaluation reads listed decoders of the side at every detached node** (Lemma 14.43): at a
record carrying listed decoders at its detached readouts, every listed readout of the tree of the strand of a node
`detached t w` of its expressions, at the side that the evaluation reads from its bank wire, is a listed readout of
that side. -/
theorem Record.DetachedDecs.kit_evalDecs (rk : ℕ) {r : Record}
    (h : r.DetachedDecs (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X rk) (routeBlocks X).decs) :
    ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached (plusCatalogue X (routeBlocks X) (routeBanks X)) (kitEvalData X (routeBlocks X) (routeBanks X))
          (recordKit X rk) r.program t w = some sg →
        ∀ d ∈ sg.2.2.decs, d ∈ (routeBlocks X).decs sg.1 := by
  intro i t w sg hi he d hd
  have hsrc : ((recordKit X rk).detached t r.program w).src = [(w, false)] := detachedMapR_src t r.program w
  unfold evalDetached at he
  rw [hsrc] at he
  simp only [Option.some.injEq] at he
  subst he
  obtain ⟨o, ho, rfl⟩ := detachedP_decs_readoutLeaves (plusCatalogue X (routeBlocks X) (routeBanks X)) r.program t
    d hd
  exact h t w (List.mem_of_getElem? hi) o ho

variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **Every record of the run at the matrix of the datum carries listed decoders at its detached readouts**
(Lemma 14.22, proof of Lemma 14.23). -/
theorem detachedDecs_records {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D) :
    ∀ r ∈ (H.concrete.pieces.run x).records,
      r.DetachedDecs (concreteCat X) (recordKit X Cp.tagPeriod) (routeBlocks X).decs := by
  intro r hr t w he o ho
  obtain ⟨-, hd, -, -⟩ := detached_routeReady_records H x r hr _ he t w rfl
  exact RTree.readout_decsIn _ r.program nm0 t hd o ho

/-- **At the closed record at the end of the run the evaluation reads listed decoders of the side at every detached
node** (Lemma 14.43): the premise on the listed readouts of the detached nodes of the data of an entry of `D⁺` at a
tuple at the closed outcome (`plusTupKitEntries_outcome`, at the record kit `recordKit X Cp.tagPeriod`). -/
theorem detachedDecs_outcome_evalDecs {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D)
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached (plusCatalogue X (routeBlocks X) (routeBanks X)) (kitEvalData X (routeBlocks X) (routeBanks X))
          (recordKit X Cp.tagPeriod) r.program t w = some sg →
        ∀ d ∈ sg.2.2.decs, d ∈ (routeBlocks X).decs sg.1 :=
  (detachedDecs_records H x r (H.concrete.pieces.run_spec.2.2.1 x r root h).2.2.2.2.1).kit_evalDecs Cp.tagPeriod

end Route

end SymPlGH.Paper.Section14Record
