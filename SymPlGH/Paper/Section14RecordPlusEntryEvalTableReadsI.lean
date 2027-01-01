module

public import SymPlGH.Paper.Section14RecordPlusEntryEvalTableReads
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsForced

/-!
# The readers of the entries of the table of the island data of `D⁺` (Section 14.10)

Every entry of the island table of the probes at the kit (`kitIslandTableI`) has no readers or is an entry of the table
of the route read in `D⁺` (`kitIslandTableI_readCases`), so every entry of the table of the island data of `D⁺`
(`plusIslandTableI`) reads, at the lifted letters of `D⁺`, one run from the left lift of its output off the labels of
the enlarged leaves of the island cores and the lifts of a leaf at them (`plusIslandTableI_lifts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

/-- **A closure entry of the island table of the probes at the kit has no readers**: it is a coupon read between its
words. -/
theorem kitCloseTableI_readSlots {l : ℕ} {u v : Word}
    {e : OExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature (u.map (plusLo X (routeTyping X) (kitExtra X B V)))
      (v.map (plusLo X (routeTyping X) (kitExtra X B V)))}
    (hc : kitCloseTableI X B V l u v = some e) : readSlots e = [] := by
  obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some hc
  clear hc
  by_cases hpl : p.1 = l
  · rw [ite_eq_left_iff.mpr (fun h => absurd hpl h)] at hp
    obtain ⟨k', h, -, he⟩ := plusCouponAt_eq_some _ _ _ hp
    rw [he, readSlots_castTarget, readSlots_castSource]
    rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hpl)] at hp
    cases hp

/-- **Every entry of the island table of the probes at the kit has no readers or is an entry of the table of the route
read in `D⁺`.** -/
theorem kitIslandTableI_readCases (l : ℕ) (u v : Word)
    (e : OExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature (u.map (plusLo X (routeTyping X) (kitExtra X B V)))
      (v.map (plusLo X (routeTyping X) (kitExtra X B V))))
    (he : kitIslandTableI X B V l u v = some e) :
    readSlots e = [] ∨ ∃ e₀, (routeTableSide X).table l u v = some e₀ ∧
      e = castSource (congrArg (List.map · u) (routeLo_eq_plusLo X (routeTyping X) (kitExtra X B V)))
        (castTarget (congrArg (List.map · v) (routeLo_eq_plusLo X (routeTyping X) (kitExtra X B V)))
          (plusOldExpr X (routeTyping X) (kitExtra X B V) e₀)) := by
  cases hc : kitCloseTableI X B V l u v with
  | some e' =>
      have h' : kitIslandTableI X B V l u v = some e' := by simp [kitIslandTableI, hc]
      rw [h'] at he
      cases he
      exact Or.inl (kitCloseTableI_readSlots X B V hc)
  | none =>
      have h' : kitIslandTableI X B V l u v = plusIslandOf X (routeTyping X) (kitExtra X B V) (kitCoreTable X) l u v :=
        by simp [kitIslandTableI, hc]
      rw [h'] at he
      obtain ⟨e₀, he₀, rfl⟩ := plusIslandOf_eq_some X B V _ he
      exact Or.inr ⟨e₀, kitCoreTable_some X he₀, rfl⟩

/-- **Every entry of the table of the island data of `D⁺` reads, at the lifted letters of `D⁺`, one run from the left
lift of its output off the labels of the enlarged leaves of the island cores, and the lifts of a leaf at them**
(`plusEvalTable_lifts` at `kitIslandTableI`). -/
theorem plusIslandTableI_lifts (l : ℕ) (u v : Word)
    (e : OExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature (u.map (plusLo X (routeTyping X) (kitExtra X B V)))
      (v.map (plusLo X (routeTyping X) (kitExtra X B V))))
    (he : plusIslandTableI X B V l u v = some e) :
    (leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) l = false →
      ReadsInRunAt (routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))) e) ∧
    (leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) l = true →
      ∃ Z, LeafReads (routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V)))
        (plusLo X (routeTyping X) (kitExtra X B V)) e Z) :=
  plusEvalTable_lifts X (kitExtra X B V) (kitIslandTableI X B V) (kitIslandTableI_readCases X B V) l u v e he

end Kit

end SymPlGH.Paper.Section14Record
