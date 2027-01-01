module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootFitTurns
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTupRecordData
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoKitReads
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoInputs
public import SymPlGH.Paper.Section14RecordPlusEntryDecoAppend
public import SymPlGH.Paper.Section14RecordPlusEvalKitPortsBelow
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRecordRailOracles
public import SymPlGH.Paper.Section14RecordPlusEntryTurnFit
public import SymPlGH.Paper.Section14RecordPlusEntryValuesBendData

/-!
# One datum per turn slot at the word nodes of the evaluation expression (Section 14.10, Lemma 14.47;
Lemma 14.37)

The data of a selection at the lifts are as many as its letters (`length_selDataL_letters`), and a condition at every
word node of an expression read at the right lifts holds at each of its word nodes (`WordNodesFit.at_mem`). The oracle
table of the evaluation expression carries at every word node the letters read by its expansion (`hlet_privTurns`), so
at the kit its data, at any lifts and with any renamed members, are one per turn slot at every word node
(`privTurns_fit_kit`): the premise `hfR` of `hpub_of_data`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

/-- **The data of a selection at the lifts are as many as its letters.** -/
theorem length_selDataL_letters (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) :
    ∀ (σ : DecoSel R₀ ℕ) (ls : List H),
      (selDataL T lo tl hreaders₀ P σ ls).length = (decoSelLetters lo P σ).length
  | .lit s, ls => by simp [selDataL, decoSelLetters, LiftedLetters.length_selWordL]
  | .ref j m b, ls => by
      rw [length_selDataL_ref T lo tl hreaders₀ hmate hdual P j m b ls]
      simp [decoSelLetters]
  | .cat x y, ls => by
      simp only [selDataL, decoSelLetters, List.length_append]
      rw [length_selDataL_letters hmate hdual P x, length_selDataL_letters hmate hdual P y]
  | .dupRef _ _ _ _, _ => by simp [selDataL, decoSelLetters]

omit [Fintype H] in
/-- **A condition at every word node of an expression read at the right lifts holds at each of its word nodes**, at
some right lift. -/
theorem WordNodesFit.at_mem (X : CompressedExpansion R₀.signature) (ws : WordProgram)
    {Q : H → CExpr R₀.signature → ℕ → Prop} :
    ∀ (c : CExpr R₀.signature) (ρ : H) (off o : ℕ), WordNodesFit T X ws Q ρ c off →
      ∀ e ∈ wordNodesFrom c off o, ∃ ρ', Q ρ' e.2.2 e.1
  | .comp f g, ρ, off, o, h, e, he => by
      rcases List.mem_append.mp he with he | he
      · exact WordNodesFit.at_mem X ws f ρ off o h.1 e he
      · exact WordNodesFit.at_mem X ws g ρ _ _ h.2 e he
  | .tensor f g, ρ, off, o, h, e, he => by
      rcases List.mem_append.mp he with he | he
      · exact WordNodesFit.at_mem X ws f _ off o h.1 e he
      · exact WordNodesFit.at_mem X ws g ρ _ _ h.2 e he
  | .table _ _ _, ρ, off, o, h, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact ⟨ρ, h⟩
  | .identity _, ρ, off, o, h, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact ⟨ρ, h⟩
  | .cup _, ρ, off, o, h, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact ⟨ρ, h⟩
  | .cap _, ρ, off, o, h, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he; subst he; exact ⟨ρ, h⟩
  | .occ _, _, _, _, _, e, he => by simp [wordNodesFrom] at he
  | .read _, _, _, _, _, e, he => by simp [wordNodesFrom] at he
  | .select _, _, _, _, _, e, he => by simp [wordNodesFrom] at he

end Generic

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐂" => plusCatalogue X B V
set_option hygiene false in
local notation "𝐄" => kitEvalData X B V
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐬𝐥" => coreStripL (𝐤)
set_option hygiene false in
local notation "𝐝𝐥" => coreLeafL (𝐤)
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
  ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X B V)
set_option hygiene false in
local notation "𝐏𝐝" => privDecoPrefix (Record.privPlusDeco (𝐂) wl K varOf r) (Record.privIsl (𝐂) (𝐄) K r)
set_option hygiene false in
local notation "𝐭𝐮𝐫𝐧𝐬" => privTurns (Record.evalProgram (𝐂) (𝐄) K r) (routeRail X) (𝐂).transLabel (𝐬𝐥) (𝐝𝐥)
  (Record.privCopyBase (𝐂) (𝐄) wl K starts (𝐬𝐥) (𝐝𝐥) varOf r) (𝐏𝐝).length (Record.evalWith (𝐂) (𝐄) K starts r).2

/-- **One datum per turn slot at every word node of the evaluation expression at the kit** (the premise `hfR` of
`hpub_of_data`), at any lifts and with renamed members, over the decorated program of its walk, when the strip tables
off the transports have their strip sites (`hY`). -/
theorem privTurns_fit_kit {RT : RecordDatum (plusDataKit X B V).L} {G : Type} [Group G] [Fintype G]
    (TL : LiftedLetters RT (plusDataKit X B V).R.letters G) (tl : Letter → G → Letter)
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = (plusDataKit X B V).R.readerCount a)
    (hmate : ∀ x, TL.σ ((𝐗).letterOf (dualLetter x)) = (TL.σ ((𝐗).letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ ((𝐗).letterOf x) * l) = dualLetter (tl x l))
    (wl : ℕ → Word) (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (varOf : ℕ → ℕ) (r : Record)
    (hwt : r.WellTyped K) (hcov : r.Covered (𝐂) K) (hflat : (𝐂).flat r.program = flatD wl r.program)
    (hY : ∀ e ∈ wordNodesFrom (Record.evalWith (𝐂) (𝐄) K starts r).2 0 0, ∀ l s t, e.2.2 = .table l s t →
      l ≠ (𝐂).transLabel → (𝐬𝐥) l = true → ∃ hh o q, Record.privStripSite (𝐂) (𝐄) K starts (𝐬𝐥) r e.1 =
        some (hh, o, .cup q) ∧ q.1 < (Record.plusDecoProgram (𝐂) wl K r).length ∧
        portWordAt (eraseDecorated (Record.plusDecoProgram (𝐂) wl K r)) q =
          stripWord (portWordAt (Record.evalProgram (𝐂) (𝐄) K r) t))
    (hE : (CExpr.expandVars (𝐗) (Record.evalProgram (𝐂) (𝐄) K r) (Record.evalWith (𝐂) (𝐄) K starts r).2).isSome)
    (M : ℕ) (lifts : List (List G)) :
    ∀ e ∈ wordNodesFrom (Record.evalWith (𝐂) (𝐄) K starts r).2 0 0,
      (nodeData TL (𝐗).letterOf tl hreaders₀ (renameMembers (· + M) (𝐭𝐮𝐫𝐧𝐬)) lifts
        (Record.privP0I (𝐂) (𝐄) wl K starts (𝐬𝐥) (𝐝𝐥) varOf r) e).length =
        nTurns (𝐗) (Record.evalProgram (𝐂) (𝐄) K r) (𝐜𝐮) e.2.2 := by
  intro e he
  have hports := Record.evalWith_portsBelow_kit X B V K starts r hwt hcov
  have hpe := portsBelow_of_mem_wordNodes _ _ 0 0 hports e he
  obtain ⟨m, hm⟩ := eraseDecorated_privP0I (𝐂) (𝐄) wl K starts (𝐬𝐥) (𝐝𝐥) varOf r hflat
  have hsplit := privP0I_split (𝐂) (𝐄) wl K starts (𝐬𝐥) (𝐝𝐥) varOf r
  have hW := hlet_privTurns (L := (plusDataKit X B V).L) (R₀ := (plusDataKit X B V).R) (ws := Record.evalProgram (𝐂) (𝐄) K r)
    (letterCup := 𝐜𝐮) (routeRail X) (𝐂).transLabel (𝐬𝐥) (𝐝𝐥)
    (Record.privCopyBase (𝐂) (𝐄) wl K starts (𝐬𝐥) (𝐝𝐥) varOf r) (𝐗) TL (fun _ => rfl)
    (fun a => readSlots_letterCupOf _ _ a) (fun _ => rfl) (fun a => readSlots_letterCapOf _ _ a) (𝐏𝐝)
    (Record.privExtraLab (𝐂) (𝐄) K starts varOf r) (Record.evalWith (𝐂) (𝐄) K starts r).2
    (Record.privLeafCopies (𝐂) (𝐄) wl K starts (𝐬𝐥) (𝐝𝐥) varOf r ++
      stripsFrom (Record.privStripBase (𝐂) (𝐄) wl K starts (𝐬𝐥) (𝐝𝐥) varOf r)
        (Record.privStripCores (𝐂) (𝐄) K starts (𝐬𝐥) r) ++
      Record.privInNodes (𝐂) (𝐄) wl K starts (𝐬𝐥) (𝐝𝐥) varOf r)
    (eraseDecorated_privPd (𝐂) (𝐄) wl K varOf r hflat) hports
    (plusIslandX_htab X B V (routeRail X) (Record.evalProgram (𝐂) (𝐄) K r))
    (fun e he l s t hJ hl => by
      rw [← hsplit]
      exact islNodes_privP0I (𝐂) (𝐄) wl K starts (𝐬𝐥) (𝐝𝐥) varOf r hY he hJ hl) 1
  rw [← hsplit] at hW
  obtain ⟨ρ', hQ⟩ := WordNodesFit.at_mem TL _ _ _ 1 0 0 hW e he
  rw [hm] at hQ
  have hEe := expands_of_mem_wordNodes (𝐗) _ _ 0 0 hE e he
  obtain ⟨⟨E, ps⟩, hE'⟩ := Option.isSome_iff_exists.mp hEe
  have hE'' : CExpr.expandVars (𝐗) (Record.evalProgram (𝐂) (𝐄) K r ++ m) e.2.2 = some (E, ps) := by
    erw [expandVars_append _ _ _ e.2.2 hpe]; exact hE'
  have hF := (hQ E ps hE'').length_eq
  erw [turnCoords_append (𝐗) _ _ m e.2.2 hpe] at hF
  unfold nodeData
  rw [lookup_renameMembers]
  have hl : (selDataL TL (𝐗).letterOf tl hreaders₀ (Record.privP0I (𝐂) (𝐄) wl K starts (𝐬𝐥) (𝐝𝐥) varOf r)
      ((Option.map (DecoSel.map (· + M)) ((𝐭𝐮𝐫𝐧𝐬).lookup e.1)).getD (.lit [])) (lifts.getD e.1 [])).length =
      (decoSelLetters (𝐗).letterOf (Record.privP0I (𝐂) (𝐄) wl K starts (𝐬𝐥) (𝐝𝐥) varOf r)
        (((𝐭𝐮𝐫𝐧𝐬).lookup e.1).getD (.lit []))).length := by
    rw [length_selDataL_letters TL (𝐗).letterOf tl hreaders₀ hmate hdual]
    cases ((𝐭𝐮𝐫𝐧𝐬).lookup e.1) with
    | none => rfl
    | some σ =>
        simp only [Option.map_some, Option.getD_some]
        exact congrArg List.length (SymPlGH.Record.Direct.decoSelLetters_map _ _ σ)
  refine hl.trans (hF.symm.trans ?_)
  rcases isWord_of_mem_wordNodes _ 0 0 e he with ⟨l, s, t, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ | ⟨q, hJ⟩ <;>
    rw [hJ] <;> rfl

end Kit

end SymPlGH.Paper.Section14Record
