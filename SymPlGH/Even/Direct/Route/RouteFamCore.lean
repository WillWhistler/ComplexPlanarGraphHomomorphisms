module

public import SymPlGH.Even.Direct.Route.RouteTablesOut
public import SymPlGH.Even.Direct.StripPositions
public import SymPlGH.Even.Direct.Route.RouteEnvIn
public import SymPlGH.Even.Direct.Route.RouteCutReps
public import SymPlGH.Even.Direct.Route.RouteReps
public import SymPlGH.Even.Direct.NodesLiveRoute

/-!
# The tables of the expression of an entry of the route outside its island cores

Lemmas 14.34 and 14.37: the tables of a label other than the transport lie inside the
island cores, the composites passing the island test.

Moving the addresses keeps the tables and the island test (`coreTablesIn_mapAddr`). At the respelled state of a
terminal state with the shapes of the route, the compressed expression of the decorated replay has its tables other
than the transport inside its island cores (`routeDeco_coreTablesIn`, from `coreTablesIn_compressReplayC_tr`: the nodes
of list `1` are identities, the compiled caps hold no table, and the closure labels are of list `1` and read no fresh
output), and so has the expression of an entry over it (`routeEntry_coreTablesIn`). The strip labels of the island
cores are not the transport (`routeStripL_ne_transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

section MapAddr

variable {n : ℕ} {S : CouponSignature n} {coreL closeL : ℕ → Bool}

/-- **Moving the addresses keeps the tables inside the island cores.** -/
theorem coreTablesIn_mapAddr (f : ℕ × Bool → ℕ × Bool) :
    ∀ c : CExpr S, c.CoreTablesIn coreL (isIslandC closeL) → (c.mapAddr f).CoreTablesIn coreL (isIslandC closeL)
  | .comp a b, h => by
      rcases h with h | ⟨ha, hb⟩
      · left
        cases a <;> simp_all [CExpr.mapAddr, isIslandC]
      · exact Or.inr ⟨coreTablesIn_mapAddr f a ha, coreTablesIn_mapAddr f b hb⟩
  | .tensor a b, h => ⟨coreTablesIn_mapAddr f a h.1, coreTablesIn_mapAddr f b h.2⟩
  | .table _ _ _, h => h
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .select _, _ => trivial

end MapAddr

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

local notation "TT" => routeTable X (routeTyping X)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "NTr" => (routeTableSide X).NT

/-- **The closure labels of the route are of list `1` and read no fresh output** (Lemma 14.37): they are labels of
island shapes, apart from the transport and the charts. -/
theorem routeCloseL_facts {l : ℕ} (hl : coreCloseL (routeIslandKinds X) l = true) :
    (routeTableSide X).NT.listOne l = true ∧ ∀ ns nt, ∀ b ∈ (routeTableSide X).NT.freshFlags l ns nt, b = false := by
  obtain ⟨s, ch, h⟩ := exists_cl_of_coreCloseL _ hl
  obtain ⟨h1, sh, rfl⟩ := routeCoreOf_some X h
  exact ⟨h1, routeFreshFlags_apart _ _ _ ((TT).islandLabel_ne_transportLabel sh)
    ((TT).islandLabel_not_mem_charts sh)⟩

/-- **The compressed expression of the decorated replay at the respelled state of a terminal state with the shapes of
the route has its tables other than the transport inside its island cores** (Lemma 14.37). -/
theorem routeDeco_coreTablesIn {K : Type} [Field K] [StarRing K] (Tr : ReplayTable K) {p : MacroState}
    (hT : TerminalState TT p) (hs : routeShapes X p) :
    CExpr.CoreTablesIn (fun l => decide (l ≠ TL)) (isIslandC (coreCloseL (routeIslandKinds X)))
      (compressReplayC (routeEx X) NTr Tr (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf
        (cutCapsOf NTr (routeDeco X p).progOf (routeDeco X p).addrOf (routeDeco X p).raOf (routeDeco X p).cutsAt)
        (respellState p)) :=
  coreTablesIn_compressReplayC_tr NTr TL (routeEx X) Tr _ _ _ _ (respellState p) (routeTableSide_listOneNode X)
    (fun _ => cTableFree_cutCap _ _ _) (fun _ hl => (routeCloseL_facts X hl).1)
    (fun _ hl => (routeCloseL_facts X hl).2) (routeTablesOutCoupons_respell X hs hT.wellFormed.recipes)

/-- **The expression of an entry of the route over the compressed program of a terminal state with the shapes of the
route has its tables other than the transport inside its island cores** (Lemmas 14.34 and 14.37): the
compiled expression of the decorated replay at the respelled state, its addresses moved by the table `tab`. -/
theorem routeEntry_coreTablesIn {p : MacroState} (hT : TerminalState TT p) (hs : routeShapes X p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a) (tab : List (ℕ × ℕ)) :
    CExpr.CoreTablesIn (fun l => decide (l ≠ TL)) (isIslandC (coreCloseL (routeIslandKinds X)))
      (routeExpr (decoFinalW (routeEx X) NTr TT (routeDeco X p) hpos TL (routeIslandKinds X) (routeRail X)
        (respellState p)).1 tab) := by
  have h : (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TL (routeIslandKinds X) (routeRail X)
      (respellState p)).1 =
      compressReplayC (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf (routeDeco X p).addrOf
        (routeDeco X p).raOf (cutCapsOf (routeTableSide X).NT (routeDeco X p).progOf (routeDeco X p).addrOf
          (routeDeco X p).raOf (routeDeco X p).cutsAt) (respellState p) :=
    finalW_fst _ _ _ _ _ _ _ _ _ _ _ _ _
  unfold routeExpr
  rw [h]
  exact coreTablesIn_mapAddr _ _ (routeDeco_coreTablesIn X TT hT hs)

/-- **The strip labels of the island cores of the route are not the transport** (Lemma 14.37). -/
theorem routeStripL_ne_transport {l : ℕ} (h : coreStripL (routeIslandKinds X) l = true) :
    decide (l ≠ TL) = true := by
  unfold coreStripL at h
  cases hk : routeIslandKinds X l with
  | none =>
      rw [hk] at h
      exact absurd h (by simp)
  | some k =>
      obtain ⟨-, sh, rfl⟩ := routeCoreOf_some X hk
      simpa using (TT).islandLabel_ne_transportLabel sh

end Route

end SymPlGH.Record.Direct
