module

public import SymPlGH.Even.Direct.Elim.ElimOwnerInv
public import SymPlGH.Even.Direct.Elim.ElimFrameTyping

/-!
# The owner nodes of a decorated replay in order for the typing at the twists of the frames

Lemmas 14.34, 14.35 and 14.37, at the typed datum (Lemmas 13.25 and 14.37).

The instrumented node of an owner vertex of a decorated replay, its frames placed after any base, is in order for the
typing at the twists of the frames (`elimInv_decoOwner`) when it is in order for the typing (`stOK_owner` at the
unfolded node) and the decorations of its leaving segments read only the variables of its recipe: the members of its
entering runs are frames or the unit, so the members of its runs read only the variables of its expression
(`memVarsIn_decoOwner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-- A shift of the frames keeps the variables of a term. -/
theorem AccTerm.varsBelow_shiftFrame {n : ℕ} (k : ℕ) :
    ∀ a : AccTerm, a.VarsBelow n → (AccTerm.shiftFrame k a).VarsBelow n
  | .var _, h => h
  | .frame _, _ => trivial
  | .one, _ => trivial
  | .mul a b, h => ⟨varsBelow_shiftFrame k a h.1, varsBelow_shiftFrame k b h.2⟩
  | .inv a, h => varsBelow_shiftFrame k a h

section DecoOwner

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (Tb : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R₀.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (rdF : MacroState → ℕ × Bool → List Bool)

/-- **The members of the runs of an owner read only the variables of its expression** when the decorations of its
leaving segments read only the variables of its recipe: its entering runs are frames or the unit. -/
theorem memVarsIn_decoOwner (p : MacroState) (v : MacroVertex) {r : Recipe} (b : ℕ)
    (hmemV : ∀ s ∈ v.2.flatMap (portSegsAt (Dd.segsAt p) (Dd.addrOf p)), s.2.2.1 = true →
      (Dd.memOf p v s).VarsBelow (nVars (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r))) :
    ∀ ms ∈ (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF p v).map (List.map (AccTerm.shiftFrame b)), ∀ m ∈ ms,
      m.VarsBelow (CExpr.varKinds (withReads (readLetterOf X Dd.progOf Dd.addrOf p) (readEnd (Dd.prog p))
        (Dd.progOf p).length (Dd.addrOf p) v.2 (startPieces Dd.progOf Dd.addrOf p)
        (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r))).length := by
  obtain ⟨t, ht⟩ := varKinds_withReads_prefix (readLetterOf X Dd.progOf Dd.addrOf p) (readEnd (Dd.prog p))
    (Dd.progOf p).length (Dd.addrOf p) v.2 (startPieces Dd.progOf Dd.addrOf p)
    (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r)
  have hle : nVars (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r) ≤
      (CExpr.varKinds (withReads (readLetterOf X Dd.progOf Dd.addrOf p) (readEnd (Dd.prog p))
        (Dd.progOf p).length (Dd.addrOf p) v.2 (startPieces Dd.progOf Dd.addrOf p)
        (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r))).length := by
    rw [ht, List.length_append]
    exact Nat.le_add_right _ _
  have hlen : List.Forall₂ (fun q m => m.length = (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q).length) v.2
      (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF p v) :=
    forall₂_enterFrames (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (rdF p) 0 v.2 _
      (forall₂_runsDeco (Dd.segsAt p) (Dd.addrOf p) (Dd.memOf p v) v.2)
  intro ms hms m hm
  obtain ⟨ms₀, hms₀, rfl⟩ := List.mem_map.mp hms
  obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
  refine AccTerm.varsBelow_shiftFrame b m₀ (AccTerm.VarsBelow.mono hle m₀ ?_)
  obtain ⟨k, hk, hkms⟩ := List.getElem_of_mem hms₀
  obtain ⟨i, hi, him⟩ := List.getElem_of_mem hm₀
  have hkr : k < v.2.length := by rw [hlen.length_eq]; exact hk
  have hl := hlen.get hkr hk
  simp only [List.get_eq_getElem] at hl
  have hi' : i < (portSegsAt (Dd.segsAt p) (Dd.addrOf p) v.2[k]).length := by rw [← hl, hkms]; exact hi
  have hg := enterFrames_getD (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (rdF p) 0 v.2
    (runsDeco (Dd.segsAt p) (Dd.addrOf p) (Dd.memOf p v) v.2) k v.2[k] i _
    (forall₂_runsDeco (Dd.segsAt p) (Dd.addrOf p) (Dd.memOf p v) v.2) (List.getElem?_eq_getElem hkr)
    (List.getElem?_eq_getElem hi')
  have hm₀' : m₀ = ((nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF p v).getD k []).getD i .one := by
    rw [List.getD_eq_getElem _ _ hk, hkms, List.getD_eq_getElem _ _ hi, him]
  rw [hm₀']
  unfold nodePortsDeco
  rw [hg]
  split_ifs with h1 h2
  · rw [runsDeco_getD (Dd.segsAt p) (Dd.addrOf p) (Dd.memOf p v) (List.getElem?_eq_getElem hkr)
      (List.getElem?_eq_getElem hi')]
    exact hmemV _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hkr, List.getElem_mem hi'⟩) h1
  · trivial
  · trivial

/-- **An owner node of a decorated replay is in order for the typing at the twists of the frames**
(Lemmas 13.25 and 14.37), its frames placed after any base `b`: in order for the typing
(`stOK_owner` at the unfolded node,
`substW_nodeW_owner`), its members reading only its variables (`memVarsIn_decoOwner`). -/
theorem elimInv_decoOwner {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H)
    (nodeMarks : MacroState → MacroVertex → StartMarks) (p : MacroState) (v : MacroVertex) {r : Recipe}
    (hr : v.1 = .inr r) (b : ℕ)
    (hst : StOK T X (Dd.words p) (turnCoords X letterCup (Dd.words p)) st tw (Dd.prog p) (Dd.segsOf p) (Dd.addrOf p)
      (Dd.entOf p) (Dd.rrOf p)
      (v.2, (shiftFramesNode b
        (withReads (readLetterOf X Dd.progOf Dd.addrOf p) (readEnd (Dd.prog p)) (Dd.progOf p).length (Dd.addrOf p) v.2
            (startPieces Dd.progOf Dd.addrOf p) (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r),
          nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF p v,
          passTurns NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
            (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
            (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
            (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt) p v)
            rail r 0 0 [],
          nodeCarriedOf X NT Tb Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
            (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
            (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT) p v),
        nodeMarks p v)))
    (hmemV : ∀ s ∈ v.2.flatMap (portSegsAt (Dd.segsAt p) (Dd.addrOf p)), s.2.2.1 = true →
      (Dd.memOf p v s).VarsBelow (nVars (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r))) :
    ElimInv T X (Dd.words p) (turnCoords X letterCup (Dd.words p)) st tw (Dd.prog p) (Dd.segsOf p) (Dd.addrOf p)
      (Dd.entOf p) (Dd.rrOf p)
      (v.2, (substW (AccTerm.shiftFrame b)
        (nodeW X NT Tb Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd)
          (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF)
          (nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
            (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
            (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
            (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt)) rail)
          (nodeCarriedOf X NT Tb Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
            (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
            (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT)) p v),
        nodeMarks p v)) := by
  rw [substW_nodeW_owner X NT Tb Dd hpos transportLabel coreOf rail rdF p v hr b]
  exact ⟨hst, memVarsIn_decoOwner X NT Dd rdF p v b hmemV⟩

end DecoOwner

end SymPlGH.Record.Direct
