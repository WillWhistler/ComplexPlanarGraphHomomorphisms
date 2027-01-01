module

public import SymPlGH.Paper.Section14PlusWrapFamilyAt
public import SymPlGH.Paper.Section14PlusDiscFamilyEntSizeBoth

/-!
# Lemma 14.36 at the table of `D⁺`: the string of the key of a wrap at an entry

At an entry of the list of the disc of the root with seams whose disc is a wrap by a string `Y` that is not empty, the
key `(Y_n, o)` that the entry carries reads `Y`: the string `Y` is the port word of the node `Y_n`, read along the side
`rev` of the occurrence of `D⁺` of `o`; the occurrence is on the path of `Y_n`, and every parent on that path is a node
of `D⁺` with its slot (`plusWrap_keyWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit
open SymPlGH.Paper.Section14Composite
open SymPlGH.Paper.StepsDiscs

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option maxHeartbeats 8000000 in
/-- **The string of the key of a wrap at an entry** (Rule 2 of the proof of Lemma 14.36): at an entry `t` of a closed
record of the run whose disc is a wrap by a string `Y` that is not empty, with the key `(Y_n, o)`, the string `Y` is
the port word of the node `Y_n` read along the side of the occurrence `o`; `o` is an occurrence of `Y_n` on its path,
and every parent on the path of `o` is a node of `D⁺` with its slot. -/
theorem plusWrap_keyWord {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) {t : ℕ}
    (ht : t < (plusRunList' X H.concrete (plusSeamCands X) x).length)
    {p Y : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))}
    {d : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hk : ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1 = .wrap p Y chi d) (hne : Y ≠ [])
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete (plusSeamCands X) x
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 = some (Yn, o)) :
    Y = portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Yn, (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o).rev) ∧
      Yn < (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).nNodes ∧
      o ∈ (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).path Yn ∧
      ∀ e ∈ o.1, e.1 < (concreteCat X).n0 r.program ∧
        (Record.slotOf (concreteCat X) (recordKit X Cp.tagPeriod) r e.1 e.2).isSome := by
  obtain ⟨hc, -, -, -, hi, hp, -, hroot, -, -⟩ := H.concrete.pieces.outcome_spec h
  have hs := H.concrete.pieces.outcome_tgtShape h
  obtain ⟨c, he⟩ := Option.isSome_iff_exists.mp (plusRoot_outcome X Cp.tagPeriod hi hp hc)
  have hflat := flatTops_flatD (concreteCat X) (routeBlocks X).wl (fun _ => rfl) (fun _ => rfl) r.program
  have hn : WrapNodeAt (concreteCat X) (recordKit X Cp.tagPeriod) r r.rootNode 0 := WrapNodeAt.root (c := c) he
  rw [hroot] at hn
  have hΔ := plusRunDisc'_at_run X H h
  have hm : (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1,
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1) ∈
      discPrunedFamily (plusRunLeaf X) (plusRunDisc' X H.concrete (plusSeamCands X) x) :=
    (mem_plusDiscList.mp (List.getElem_mem ht)).1
  have hS : (((plusRunList' X H.concrete (plusSeamCands X) x)[t]).1).str = some Y := by rw [hk]; rfl
  obtain ⟨k, hkf, h1, h2, hw⟩ := Record.wrapKeys'_first_complete (concreteCat X) (recordKit X Cp.tagPeriod) r
    (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X) (routeBlocks X).wl rfl rfl
    hi.backward (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) hp.covered hc hp.runs hflat hi.typed
    hi.exprLinear hs hn hΔ (plusRunLeaf X) hm hS hne
  have hk' : discKeyAt (plusRunWrapKeys' X H.concrete (plusSeamCands X) x)
      ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 = some (k.1, k.2) := by
    simp only [plusRunWrapKeys', h, discKeyAt, hkf, Option.map_some]
  have hko : (Yn, o) = k := by
    have e1 : (plusRunEntry' X H.concrete (plusSeamCands X) x
        ((plusRunList' X H.concrete (plusSeamCands X) x)[t])).1.2.2.2.2 =
        discKeyAt (plusRunWrapKeys' X H.concrete (plusSeamCands X) x)
          ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.1 := rfl
    rw [e1, hk'] at hkey
    exact (Option.some.inj hkey).symm
  subst hko
  exact ⟨hw, h1, h2, path_slots (concreteCat X) (recordKit X Cp.tagPeriod) r
    (closed_pathsWF (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) hp.covered hc hp.runs hflat) h2⟩

end SymPlGH.Paper.Section14Record
