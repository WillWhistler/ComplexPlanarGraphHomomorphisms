module

public import SymPlGH.Paper.Section14RecordZstarGateLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigKitTables
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSStrips
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveLeavesKit

/-!
# The tests of the tables of the private expression on named inputs (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

At a table of the private expression of the kit, read by a labelling consistent at a right lift whose turn slots are
the turn tuple (a reached table), the clause of the table holds on every input named at its unsummed letters when its
turn slots are names of its letters and any two names of one letter agree (`privTable_leafHyps`):

* the slots of the entry name its labels, since the labels read from the slots are the consistent labels reading them
  (`liftSlotLabels_eq`, the typed images of the entries being forced up to their read layers);
* at a leaf, the four slots of the letter `j` of the target and the letter `j + 1` of the source, which the letter `j`
  continues, name one letter of the target;
* at a strip, the slots `i` and `2m - 1 - i` are both carried by the far letter `i`, `m` the length of its far word.

The letters of the target off the summed letters are passed from letters of the source off the summed letters (the
crossings mask the summed letters, `privCrossMask_kit`) or carry turn slots, where every such letter is passed or
carries a turn slot.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {B : KitBlocks X} {V : KitBanks B}

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (kitExtra X B V)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
  ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) rail (plusIslandTableI X B V)
set_option hygiene false in
local notation "𝐓𝐂" => privTabC X 𝐑 𝐱 rail (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws (d := d)
set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐈𝐏" => EvenProg.inPC (𝐓𝐋𝐔) (𝐗) ws
set_option hygiene false in
local notation "𝐎𝐏" => EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws

variable {rail : Letter → Bool} {ws : WordProgram} {d : ℕ} {code : (plusTDatum X 𝐑 𝐱).Perms ↪ Fin d}
  {hr : ∀ a, (plusRD X 𝐑 𝐱).readerCount a ≤ d}
  {c₀ : CExpr (plusRD X 𝐑 𝐱).signature} {ρ₀ : Equiv.Perm (ClassVariant D DL DR C)} {y t : List (Fin d)}

omit [Nonempty (Fin q)] in
theorem getElem_congr_idx {α : Type} (l : List α) {a b : ℕ} (hab : a = b) (ha : a < l.length) :
    l[a]'ha = l[b]'(hab ▸ ha) := by
  subst hab; rfl

theorem coreStrip_false_of_leaf {l : ℕ} (hl : coreLeafL (𝐤) l = true) : coreStripL (𝐤) l = false := by
  cases h : coreStripL (𝐤) l with
  | false => rfl
  | true => rw [coreStrip_leaf_false h] at hl; exact absurd hl Bool.false_ne_true

/-- **A leaf table of the private expression with an unsummed target has four turn slots per letter.** -/
theorem privLeaf_nTurns {l : ℕ} {s t' : ℕ × Bool} (hl : coreLeafL (𝐤) l = true)
    {e : OExpr (plusRD X (𝐑) (𝐱)).signature ((portWordAt ws s).map (plusLo X (𝐑) (𝐱)))
      ((portWordAt ws t').map (plusLo X (𝐑) (𝐱)))}
    (he : (𝐗).table l (portWordAt ws s) (portWordAt ws t') = some e)
    (hZ : ∀ y ∈ portWordAt ws t', plusSm X 𝐑 𝐱 (plusLo X 𝐑 𝐱 y) = false) :
    4 * (portWordAt ws t').length ≤ nTurns (𝐗) ws (𝐜𝐮) (.table l s t') := by
  rcases Nat.eq_zero_or_pos (portWordAt ws t').length with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨sh, hsh⟩ := exists_dl_of_coreLeafL hl
  have he' : plusIslandTableI X B V l (portWordAt ws s) (portWordAt ws t') = some e := he
  have hU := plusIslandI_untwisted X B V l _ _ e (coreLeafL_ne_trLabel l hl) he'
  have hLk := (plusIslandTableI_leaf_linksCompat X B V (fun _ => false) hsh he' 1 hU hZ).1
  set j := (portWordAt ws t').length - 1 with hjdef
  have hj : j < (portWordAt ws t').length := by omega
  have hsrc := (hLk.2.2.1 (PosSrc.turn (4 * j + 2), PosSrc.turn (4 * j + 3)) (by
    simp only [dlSteps, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨j, hj, Or.inr (Or.inr (Or.inl rfl))⟩)).2.1
  have h3 : 4 * j + 3 < (readSlots (LiftedLetters.typedImage (plusTypedImage X (𝐑) (𝐱)) 1 e hU)).length := hsrc
  have h4 := lt_of_lt_of_eq h3 (length_readSlots_typedImage (plusTypedImage X (𝐑) (𝐱)) 1 e hU)
  have h5 : 4 * j + 3 < nTurns (𝐗) ws (𝐜𝐮) (.table l s t') := by
    simp only [nTurns, wordCoords, turnCoords, he]
    exact lt_of_le_of_lt (le_refl _) h4
  omega

/-- **The tests of a reached table of the private expression hold on named inputs** (the table clause of
`LeafHypsC`): at a table read by a labelling consistent at the right lift `ρ` whose turn slots are the turn tuple, when
any two names of one letter agree, a leaf continues the letter `j` of its target from the letter `j + 1` of its source
and has four turn slots per letter, and every letter of the target off the summed letters is passed or carries a turn
slot. -/
theorem privTable_leafHyps
    (hU : NamesAgree (𝐓𝐋𝐔) (plusSm X 𝐑 𝐱) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) c₀ ρ₀ y)
    (l : ℕ) (s t' : ℕ × Bool)
    (hlc : coreLeafL (𝐤) l = true → ∀ j < (portWordAt ws t').length,
      tableCont ws s (portWordAt ws s).length j = j + 1)
    (hcov : ∀ j (hj : j < ((portWordAt ws t').map (𝐗).letterOf).length),
      plusSm X 𝐑 𝐱 (((portWordAt ws t').map (𝐗).letterOf)[j]) = false → (𝐏𝐒) l s t' j ∨ ∃ p ∈ (𝐓𝐓) l s t', p.1 = j)
    {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws (.table l s t') = some (E, ps)) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (ℓ : Expr.Labels (plusTDatum X 𝐑 𝐱).Perms (plusRD X 𝐑 𝐱).readerCount E.2.2) (tb o : ℕ)
    (hc : (plusTDatum X 𝐑 𝐱).LiftConsistentNode (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜) (plusTwist X 𝐑 𝐱) 𝐚𝐜𝐭
      (plusRD X 𝐑 𝐱).readerCount ρ E.2.2 ℓ)
    (hw : Agrees code hr E.2.2 ℓ (readSlots E.2.2) ((t.drop tb).take (nTurns (𝐗) ws (𝐜𝐮) (.table l s t')))) :
    LeafHypsC (𝐓𝐋𝐔) (plusSm X 𝐑 𝐱) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) (𝐓𝐂) c₀ ρ₀ y t (.table l s t')
      ρ tb o := by
  have hX := privCrossMask_kit (X := X) (B := B) (V := V) rail ws (.table l s t') hE
  have hE' := hE
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE'
  obtain ⟨e, he, rfl, rfl⟩ := hE'
  refine ⟨fun σ hσ hin hturn hcross => ⟨?_, ?_, ?_⟩, fun j hj hsm => ?_⟩
  · -- the slots of the entry name its labels
    simp only [he]
    split_ifs with hun
    · rw [(𝐓𝐋𝐔).liftSlotLabels_eq (plusTypedImage X 𝐑 𝐱) (plusTD_laws X 𝐑 𝐱) (𝐡𝐫𝐝) (plusTwist X 𝐑 𝐱)
        (plusTwist_unit X 𝐑 𝐱) 𝐚𝐜𝐭 (fun g => copySlotConj_one _ _ g) code hr (plusTD_readerCount_le X 𝐑 𝐱 hr) ρ e hun
        (privXF (plusIslandI_forced X B V) l _ _ e he ρ hun) ℓ _ hc hw]
      rfl
    · trivial
  · -- the diagonal of a leaf
    intro hl hZ j hj hj1 hsmj i hi
    have hp : (j, 4 * j + i) ∈ (𝐓𝐓) l s t' := by
      unfold privTabTurns
      rw [if_neg (coreLeafL_ne_trLabel l hl), if_neg (by rw [coreStrip_false_of_leaf hl]; exact Bool.false_ne_true),
        if_pos hl]
      simp only [privLeafTurns, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨j, hj, i, hi, rfl⟩
    have h1 := hturn _ hp
    have hcont := hlc hl j hj
    have hpass : (𝐏𝐒) l s t' j := Or.inr ⟨hl, hj, hcont⟩
    have hlt : tableCont ws s (portWordAt ws s).length j < ((portWordAt ws s).map (𝐗).letterOf).length := by
      rw [hcont]; simpa using hj1
    have hsmc : plusSm X 𝐑 𝐱 (((portWordAt ws s).map (𝐗).letterOf)[tableCont ws s (portWordAt ws s).length j]) =
        false := by
      rw [getElem_congr_idx _ hcont hlt]
      exact hsmj
    have h2 := hcross j hj hpass hlt hsmc
    rw [hcont] at h2
    have heq := hU _ _ _ h1 h2
    have hk : 4 * j + i < nTurns (𝐗) ws (𝐜𝐮) (.table l s t') := by
      have := privLeaf_nTurns hl he (by assumption); omega
    rw [slotVal_loc t tb _ hk]
    exact heq
  · -- the diagonal of a strip
    intro hst i hi
    obtain ⟨sl, hsl⟩ := plusStripL_label X hst
    have hlen := plusIslandTableI_stripLength X B V hsl (show plusIslandTableI X B V l _ _ = some e from he)
    obtain ⟨-, hn, -⟩ := privStrip_nTurns rail ws hst he
    rw [farWordOf_eq_stripWord] at hi ⊢
    set m := (stripWord (portWordAt ws t')).length with hm
    have hm' : ((portWordAt ws t').length - (portWordAt ws s).length) / 2 = m := by omega
    have hmem : ∀ p ∈ (List.range m).map (fun i => (i, i)) ++
        ((List.range m).map (fun j => (m + (portWordAt ws s).length + j, m + j)) ++
          ((List.range m).map (fun i => (i, 2 * m - 1 - i)) ++
            (List.range m).map (fun j => (m + (portWordAt ws s).length + j, m - 1 - j)))), p ∈ (𝐓𝐓) l s t' := by
      intro p hp
      unfold privTabTurns
      rw [if_neg (plusStripL_ne_trLabel X l hst), if_pos hst]
      unfold privStripTurns
      simp only [hm']
      exact hp
    have h1 := hturn _ (hmem (i, i) (by simp; omega))
    have h2 := hturn _ (hmem (i, 2 * m - 1 - i) (by simp; omega))
    have heq := hU _ _ _ h1 h2
    rw [slotVal_loc t tb _ (by rw [hn, hm']; omega), slotVal_loc t tb _ (by rw [hn, hm']; omega)]
    exact heq
  · -- the letters of the target off the summed letters are passed or carry a turn slot
    rcases hcov j hj hsm with hp | hp
    · refine Or.inl ⟨hp, fun h => ?_⟩
      have hj' : j < (portWordAt ws t').length := by simpa using hj
      have hm := hX j hj' hp
      have e1 : ((portWordAt ws t')[j]?).map (fun a => plusSm X 𝐑 𝐱 ((𝐗).letterOf a)) = some false := by
        rw [List.getElem?_eq_getElem hj']
        simpa using hsm
      rw [e1, List.getElem?_eq_getElem (by simpa using h)] at hm
      simpa using hm.symm
    · exact Or.inr hp

end SymPlGH.Paper.Section14Record
