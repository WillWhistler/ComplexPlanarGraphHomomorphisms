module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkConds
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkShapeFacts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkTransLine
public import SymPlGH.Paper.Section14RecordPlusRotLettersKit

/-!
# The transport tables of the private expression of `D⁺` at the kit read line letters (Section 14.10)

At the kit, over a word program agreeing with the program of `D⁺` at its ports and a table that is the table of `D⁺`
at the transport label, a transport table of the private expression read from a port of old letters and a bank current
has line letters at every lift (`privTransLine_transAddr`): its source is the port word followed by the current, and its
entry is the transport read of the port word from the current (`plusTableT_bank_lineL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)
  {Bm : Equiv.Perm (ClassVariant D DL DR C) → Matrix (plusTDatum X (routeTyping X) (kitExtra X B V)).Reg
    (plusTDatum X (routeTyping X) (kitExtra X B V)).Reg (routeLetters X).K.K}
  {rail : Letter → Bool}
  {table₀ : ℕ → (u v : Word) → Option (OExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature
    (u.map (plusLo X (routeTyping X) (kitExtra X B V))) (v.map (plusLo X (routeTyping X) (kitExtra X B V))))}
  {Tr : ReplayTable (routeLetters X).K.K} {NT : NodeTables (plusRD X (routeTyping X) (kitExtra X B V)).signature}
  {states : Set MacroState}
  (I : RouteIslandC (plusCore X (routeTyping X) (kitExtra X B V)) (plusTD X (routeTyping X) (kitExtra X B V))
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
    (plusTD_laws X (routeTyping X) (kitExtra X B V)) Bm (plusML X (routeTyping X) (kitExtra X B V)) rail table₀ Tr NT
    states)

/-- **A transport table of the private expression at the kit reads line letters at every lift**, over a word program
`ws'` agreeing with the program of `D⁺` of the record at its ports: read from a port of old letters (`PortOK`) and a
bank current `M`, its entry is the transport read of the port word from `M`. -/
theorem privTransLine_transAddr (htr : ∀ u v, table₀ (plusTrLabel X (routeTyping X)) u v =
      plusTableT X (routeTyping X) (kitExtra X B V) (plusTrLabel X (routeTyping X)) u v) (r : Record)
    (ws' : WordProgram)
    (hpre : ∀ p : ℕ × Bool, p.1 < ((plusCatalogue X B V).plusProgram r.program).length →
      portWordAt ws' p = portWordAt ((plusCatalogue X B V).plusProgram r.program) p)
    (a : ℕ × Bool) (M : ℕ) (N : Letter) (ha : (plusCatalogue X B V).PortOK r.program a)
    (hM : (plusCatalogue X B V).bank M) :
    privTransLine ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
        (conj := starRingEnd (routeLetters X).K.K)) ws' (plusTrLabel X (routeTyping X)) I
      (.table (plusCatalogue X B V).transLabel
        ((plusCatalogue X B V).transAddr r.program a.1 a.2 (M, false) true, false)
        ((plusCatalogue X B V).transAddr r.program a.1 a.2 N false, false)) := by
  intro l s t ht hl E ps hE
  injection ht with hl' hs ht'
  subst hl' hs ht'
  have hMl : (M, false) ∈ (plusCatalogue X B V).letters :=
    mem_nameLetters.mpr (bank_name X (routeTyping X) hM)
  have hsrc : portWordAt ws' ((plusCatalogue X B V).transAddr r.program a.1 a.2 (M, false) true, false) =
      portWordAt ((plusCatalogue X B V).plusProgram r.program) a ++ [(M, false)] := by
    rw [hpre _ (PlusCatalogue.transAddr_lt ha.1 a.2 hMl true)]
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
    rw [PlusCatalogue.word_transAddr _ _ a.1 ha.1 a.2 _ hMl true, if_pos rfl,
      word_portNode (q := a.1) (hq := ha.1) (b := a.2)]
    rfl
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, he, rfl, -⟩ := hE
  have key : ∀ (u : Word) (e : OExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature
      (u.map (plusLo X (routeTyping X) (kitExtra X B V)))
      ((portWordAt ws' ((plusCatalogue X B V).transAddr r.program a.1 a.2 N false, false)).map
        (plusLo X (routeTyping X) (kitExtra X B V)))),
      u = portWordAt ((plusCatalogue X B V).plusProgram r.program) a ++ [(M, false)] →
      plusTableT X (routeTyping X) (kitExtra X B V) (plusTrLabel X (routeTyping X)) u
        (portWordAt ws' ((plusCatalogue X B V).transAddr r.program a.1 a.2 N false, false)) = some e →
      LineL (plusML X (routeTyping X) (kitExtra X B V))
        (routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))) e := by
    intro u e hu he
    subst hu
    exact plusTableT_bank_lineL X (routeTyping X) (kitExtra X B V) _ (fun y hy => ha.2 y hy) M hM _ he
  exact key _ e hsrc ((htr _ _).symm.trans he)

end SymPlGH.Paper.Section14Record
