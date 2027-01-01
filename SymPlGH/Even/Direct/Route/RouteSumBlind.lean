module

public import SymPlGH.Even.Direct.NodesLiveRoute
public import SymPlGH.Even.Direct.Route.RouteDecoReads
public import SymPlGH.Even.Direct.Route.RouteDecoCaps
public import SymPlGH.Even.Direct.RouteCore.RouteCoreSummed
public import SymPlGH.Even.Direct.Compile.CompileCutCaps
public import SymPlGH.Even.Direct.CatalogueTables
public import SymPlGH.Even.Direct.NodesAvoid
public import SymPlGH.Even.Direct.Typed.TypedCoreSummed
public import SymPlGH.Even.Direct.Route.RouteOwnersCopyFree

/-!
# The owners of the route read no summed letter and have no table at COPY

Lemmas 14.35, 14.36 and 14.37: the rails are never selected at a block and have no starts of their own; in replay only
old letters are retained.

The readers, the selections and the caps reading slots of a compressed expression read no summed letter and the legs of
its decoders pass summed letters (`CExpr.ReadsUnsummed`) when its readers and selections read letters off the summed
ones (`CReadsIn`), its caps reading slots read none (`CExpr.CapsUnsummed`) and its decoders have summed legs
(`CExpr.LegsSummed`) (`readsUnsummed_of_parts`). At the respelled terminal state of the route, in the decorated replay
of the route, the expression of every owner recipe:

* reads no summed letter, with summed legs (`routeRecipe_readsUnsummed`): its readers read old letters and the cut
  letters, off the rails, its caps reading slots close pure words off the rails, and the leg of each of its decoders is
  the strand of the decoder, a rail;
* has no table at COPY (`routeRecipe_noCopy`): COPY is read by no writer of an owner, and a respelled owner has the
  labels of its owner (`Expr.labels_of_wordsRel`).

These are the hypotheses on the untyped recipe of the blindness of a compiled expression to the summed letters
(`sumBlindC_of_tables`, `sumBlindC_typedCExpr`).

The ports of the owners read old letters, which are not summed (`routeOwnerPorts_unsummed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (sm : Fin R.letters → Bool)

/-- **A compressed expression reads no summed letter, with summed legs** (Lemmas 14.36 and 14.37), when its readers and
selections read letters off the summed ones, its caps reading slots read none and its decoders have summed legs. -/
theorem readsUnsummed_of_parts : ∀ c : CExpr R.signature, CReadsIn (fun a => sm a = false) c →
    CExpr.CapsUnsummed X ws sm c → CExpr.LegsSummed X ws sm c → CExpr.ReadsUnsummed X ws sm c
  | .occ _, _, _, _ => trivial
  | .read _, h, _, _ => h
  | .table _ _ _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap _, _, h, _ => h
  | .select _, h, _, _ => h
  | .comp f g, h, hc, hl =>
      ⟨readsUnsummed_of_parts f h.1 hc.1 hl.1, readsUnsummed_of_parts g h.2 hc.2 hl.2.1, hl.2.2⟩
  | .tensor f g, h, hc, hl => ⟨readsUnsummed_of_parts f h.1 hc.1 hl.1, readsUnsummed_of_parts g h.2 hc.2 hl.2⟩

/-- A reader of a letter off the summed ones, with no cap or decoder, reads no summed letter. -/
example (a : Fin R.letters) (ha : sm a = false) : CExpr.ReadsUnsummed X ws sm (.read a) :=
  readsUnsummed_of_parts X ws sm (.read a) ha trivial trivial

end Generic

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The owners of the respelled state read no summed letter, with summed legs** (Lemmas 14.36 and 14.37): in the
decorated replay of the route, at a terminal state with the shapes of the route. -/
theorem routeRecipe_readsUnsummed {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) (hs : routeShapes X p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      CExpr.ReadsUnsummed (routeEx X) ((routeDeco X p).words (respellState p)) (routeSum X)
        (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p))
          ((routeDeco X p).cutsAt (respellState p)) r) := by
  intro v hv r hr
  have legs : DecoderLegTargets (routeTableSide X).NT.decoder p := fun v hv r hr => (hs v hv r hr).2.2.2.1
  refine readsUnsummed_of_parts (routeEx X) _ (routeSum X) _
    (routeDecoRecipe_readsIn X hT hprobes typed legs v hv r hr) ?_ (routeDeco_legsSummed X hT typed v hv r hr)
  refine capsUnsummed_recipeC (routeEx X) _ (routeSum X) _ _ _ r fun w hw e he hse => ?_
  obtain rfl := Option.some.inj he
  have hrw := (railWord_of_readSlots_wordCapAt (R := routeRd X) (lo := (routeDatumAt X (routeTyping X)).lo)
    (letterCap := letterCapOf (R := routeRd X) (routeDatumAt X (routeTyping X)).lo
      ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
        (conj := starRingEnd (routeLetters X).K.K))) (rail := routeRail X)
    (fun a => readSlots_letterCapOf _ _ a) hse).1
  exact routeDecoCap_unsummed X hT hs v hv r hr w hw hrw

end Route

end SymPlGH.Record.Direct
