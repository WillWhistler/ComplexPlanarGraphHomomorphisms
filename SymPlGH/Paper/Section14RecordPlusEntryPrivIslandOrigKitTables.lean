module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTabOrigKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveLeavesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigTree

/-!
# The origins of the tables of the private expression, leaves and strips first (Section 14.10; Lemma 14.37)

The origins of the tables of the private expression read at the leaves and the strips of the island cores
(`privIslandTabOrigL`): at a leaf every letter `k` of its target comes from the letter `k + 1` of its source
`[Aᵛ] Z [A]`; at a strip on a target `F Q Fᵛ` over a source `Q` the far letter `i` carries the slot `i` and the letter
`j` of `Fᵛ` the slot `m + j`, `m` the length of `F`; elsewhere the origins read off the passes and the turn slots
(`privIslandTabOrig`). A strip table with an entry has `2m` turn slots (`privStrip_nTurns`). No origin is a variable,
and where the tables of an expression pass their letters and carry their turn slots they have their values at these
origins (`privTablesValL_L`).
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

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (𝐑) (𝐱)) ((plusCore X (𝐑) (𝐱)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail (plusIslandTableI X B V)
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))

/-- The origins at a leaf table: the letter `k` of the target from the letter `k + 1` of the source. -/
def leafOrig (ws : WordProgram) (s t : ℕ × Bool) : List PosSrc :=
  (List.range (portWordAt ws t).length).map fun k =>
    if k + 1 < (portWordAt ws s).length then .inp (k + 1) else .occOut

/-- The origins at a strip table on a target `F Q Fᵛ` over a source `Q`: the far letter `i` the slot `i`, the letter
`j` of `Fᵛ` the slot `m + j`. -/
def stripOrig (ws : WordProgram) (s t : ℕ × Bool) : List PosSrc :=
  (List.range (portWordAt ws t).length).map fun k =>
    if k < ((portWordAt ws t).length - (portWordAt ws s).length) / 2 then .turn k
    else if ((portWordAt ws t).length - (portWordAt ws s).length) / 2 + (portWordAt ws s).length ≤ k then
      .turn (k - (portWordAt ws s).length)
    else .occOut

/-- **The origins of the tables of the private expression, leaves and strips first.** -/
def privIslandTabOrigL (rail : Letter → Bool) (ws : WordProgram) (l : ℕ) (s t : ℕ × Bool) : List PosSrc :=
  if coreLeafL (𝐤) l then leafOrig ws s t
  else if coreStripL (𝐤) l then stripOrig ws s t
  else privIslandTabOrig X B V rail ws l s t

theorem privIslandTabOrigL_not_var (rail : Letter → Bool) (ws : WordProgram) (l : ℕ) (s t : ℕ × Bool) :
    ∀ o ∈ privIslandTabOrigL X B V rail ws l s t, ∀ i, o ≠ .var i := by
  intro o ho i
  unfold privIslandTabOrigL at ho
  split_ifs at ho
  · simp only [leafOrig, List.mem_map, List.mem_range] at ho
    obtain ⟨k, -, rfl⟩ := ho
    split_ifs <;> exact PosSrc.noConfusion
  · simp only [stripOrig, List.mem_map, List.mem_range] at ho
    obtain ⟨k, -, rfl⟩ := ho
    split_ifs <;> exact PosSrc.noConfusion
  · simp only [privIslandTabOrig, origOfPass, List.mem_map, List.mem_range] at ho
    obtain ⟨k, -, rfl⟩ := ho
    unfold origAtPass
    split
    · split_ifs <;> exact PosSrc.noConfusion
    · split_ifs <;> exact PosSrc.noConfusion

variable {X B V}

/-- **A strip table of the private expression with an entry has twice as many turn slots as far letters.** -/
theorem privStrip_nTurns (rail : Letter → Bool) (ws : WordProgram) {l : ℕ} {s t : ℕ × Bool}
    (hl : coreStripL (𝐤) l = true)
    {e : OExpr (plusRD X (𝐑) (𝐱)).signature ((portWordAt ws s).map (plusLo X (𝐑) (𝐱)))
      ((portWordAt ws t).map (plusLo X (𝐑) (𝐱)))}
    (he : (𝐗).table l (portWordAt ws s) (portWordAt ws t) = some e) :
    (portWordAt ws s).length ≤ (portWordAt ws t).length ∧
    nTurns (𝐗) ws (𝐜𝐮) (.table l s t) =
      ((portWordAt ws t).length - (portWordAt ws s).length) / 2 +
        ((portWordAt ws t).length - (portWordAt ws s).length) / 2 ∧
    (portWordAt ws t).length = ((portWordAt ws t).length - (portWordAt ws s).length) / 2 +
      ((portWordAt ws s).length + ((portWordAt ws t).length - (portWordAt ws s).length) / 2) := by
  have he' : plusIslandTableI X B V l (portWordAt ws s) (portWordAt ws t) = some e := he
  obtain ⟨W, hW, -, hQ, hv, he0⟩ := plusIslandTableI_stripEntry X B V l _ _ e hl he'
  have gl := plusGateLaws X (𝐑) (𝐱)
  have hgR : ∀ a Q, readSlots (plusStripGate X (𝐑) (𝐱) a Q) = [] := fun a Q =>
    readSlots_of_forcedBy _ (plusStripGate_forced X (𝐑) (𝐱) a Q)
  have hinU := innerPort_of_leg (𝐓𝐋𝐔) gl W _ hQ
  have hlt : (portWordAt ws t).length = W.length + ((portWordAt ws s).length + W.length) := by
    have h := congrArg List.length hv
    rw [hinU, List.length_append, List.length_append, List.length_reverse] at h
    erw [List.length_map, List.length_map, List.length_map, List.length_map] at h
    exact h.symm
  have hm : ((portWordAt ws t).length - (portWordAt ws s).length) / 2 = W.length := by omega
  have hn : nTurns (𝐗) ws (𝐜𝐮) (.table l s t) = W.length + W.length := by
    have hs2 : (⟨_, _, e⟩ : Σ a b, OExpr (plusRD X (𝐑) (𝐱)).signature a b) =
        ⟨_, _, readFold (farOf (routeLine X (𝐑)) (plusGateL₀ X (𝐑)))
          (dualOf (plusRD X (𝐑) (𝐱)) (routeLine X (𝐑)) (plusGateL₀ X (𝐑)))
          (portNext (plusRD X (𝐑) (𝐱)) (routeLine X (𝐑)) (plusGateL₀ X (𝐑))
            (SymPlGH.Record.Direct.legPorts (plusCore X (𝐑) (𝐱)) 𝐟 𝐜 (𝕋)))
          (plusStripGate X (𝐑) (𝐱)) W ((portWordAt ws s).map (plusLo X (𝐑) (𝐱)))⟩ := by
      rw [he0]
      exact SymPlGH.Record.Direct.sigma_castTarget _ _
    have h := length_readSlots_of_readFold _ _ _ _ hgR hs2
    simp only [nTurns, wordCoords, turnCoords, he]
    exact h.trans (two_mul _)
  refine ⟨by omega, by rw [hn, hm], by rw [hm]; exact hlt⟩

theorem tableValL_congr {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]
    {X : CompressedExpansion R₀.signature} {ws : WordProgram}
    {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]} {d : ℕ}
    {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
    {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
    {tabOrig tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
    {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)} {l : ℕ} {s t : ℕ × Bool}
    (h : tabOrig' l s t = tabOrig l s t) (hV : TableValL X ws letterCup tabC tabF tabOrig tabSteps l s t) :
    TableValL X ws letterCup tabC tabF tabOrig' tabSteps l s t := by
  unfold TableValL TableShape at hV ⊢
  rw [h]
  exact hV

/-- **A table of the private expression with an entry, passing its letters and carrying its turn slots, has its values
at the origins read at the leaves and the strips first.** -/
theorem privTableValL_L (rail : Letter → Bool) (ws : WordProgram) {d : ℕ}
    (cr : Fin (plusRD X (𝐑) (𝐱)).signature.coupons → Bool) {l : ℕ} {s t : ℕ × Bool}
    {e : OExpr (plusRD X (𝐑) (𝐱)).signature ((portWordAt ws s).map (plusLo X (𝐑) (𝐱)))
      ((portWordAt ws t).map (plusLo X (𝐑) (𝐱)))}
    (he : (𝐗).table l (portWordAt ws s) (portWordAt ws t) = some e)
    (hP : TablePassL (𝐗) ws (𝐜𝐮)
      (privTabC X (𝐑) (𝐱) rail (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws (d := d))
      (privTabF X (𝐑) (𝐱) rail (plusIslandTableI X B V) ws) (privPasses X (𝐑) (coreLeafL (𝐤)) ws)
      (privTabTurns (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws) l s t)
    (hZ : coreLeafL (𝐤) l = true → ∀ y ∈ portWordAt ws t, plusSm X (𝐑) (𝐱) (plusLo X (𝐑) (𝐱) y) = false) :
    TableValL (𝐗) ws (𝐜𝐮)
      (privTabC X (𝐑) (𝐱) rail (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws (d := d))
      (privTabF X (𝐑) (𝐱) rail (plusIslandTableI X B V) ws) (privIslandTabOrigL X B V rail ws) (fun _ _ _ => [])
      l s t := by
  have he' : plusIslandTableI X B V l (portWordAt ws s) (portWordAt ws t) = some e := he
  have hU := plusIslandTableI_untwistedAll X B V l _ _ e he'
  by_cases hlf : coreLeafL (𝐤) l = true
  · -- a leaf
    obtain ⟨sh, hsh⟩ := exists_dl_of_coreLeafL hlf
    have hsrc := plusIslandTableI_leaf_source hsh he'
    have hZt := hZ hlf
    have hO : privIslandTabOrigL X B V rail ws l s t = leafOrig ws s t := by
      simp [privIslandTabOrigL, hlf]
    refine ⟨⟨by simp [hO, leafOrig], fun o ho => ?_, fun p hp => by simp at hp⟩, fun ρ τ σ hσ _ hC => ?_⟩
    · rw [hO] at ho
      simp only [leafOrig, List.mem_map, List.mem_range] at ho
      obtain ⟨k, -, rfl⟩ := ho
      split_ifs with h
      · exact h
      · trivial
    obtain ⟨hl, hpos⟩ := privTabF_leaf_posOf (coreLeafL (𝐤)) (coreStripL (𝐤)) ws
      (carriesT := plusCarriesT X (𝐑) (𝐱) cr (plusSmT X (𝐑) (𝐱))) he hU
      (fun ρ' => plusIslandTableI_leaf_linksCompat X B V cr hsh he' ρ' hU hZt) hlf hZt
      (fun j hj => by rw [hsrc]; simp [List.getElem?_append_right, List.getElem?_append_left, hj]) ρ τ σ hσ hC
    refine ⟨hl, fun k hk ho => ?_, fun p hp => by simp at hp⟩
    rw [hO] at ho ⊢
    simp only [leafOrig, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some,
      Option.getD_some] at ho ⊢
    split_ifs at ho ⊢ with h
    · exact hpos k hk
    · exact absurd rfl ho
  by_cases hsl : coreStripL (𝐤) l = true
  · -- a strip
    have htr := plusStripL_ne_trLabel X l hsl
    obtain ⟨hle, hn, hlt⟩ := privStrip_nTurns rail ws hsl he
    have hO : privIslandTabOrigL X B V rail ws l s t = stripOrig ws s t := by
      simp [privIslandTabOrigL, hlf, hsl]
    have hT : privTabTurns (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws l s t = privStripTurns ws s t := by
      simp [privTabTurns, htr, hsl]
    set m := ((portWordAt ws t).length - (portWordAt ws s).length) / 2 with hm
    refine ⟨⟨by simp [hO, stripOrig], fun o ho => ?_, fun p hp => by simp at hp⟩, fun ρ τ σ hσ hτ hC => ?_⟩
    · rw [hO] at ho
      simp only [stripOrig, ← hm, List.mem_map, List.mem_range] at ho
      obtain ⟨k, hk, rfl⟩ := ho
      split_ifs with h1 h2
      · show k < nTurns _ _ _ _; omega
      · show k - (portWordAt ws s).length < nTurns _ _ _ _; omega
      · trivial
    obtain ⟨-, hturn⟩ := hP ρ τ σ hσ hτ hC
    rw [hT] at hturn
    refine ⟨privTabF_letters (coreLeafL (𝐤)) (coreStripL (𝐤)) ws he hU ρ τ σ hσ hC, fun k hk ho => ?_,
      fun p hp => by simp at hp⟩
    rw [hO] at ho ⊢
    simp only [stripOrig, ← hm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some] at ho ⊢
    split_ifs at ho ⊢ with h1 h2
    · exact (hturn (k, k) (by simp [privStripTurns, ← hm, h1])).2.2
    · have := (hturn (m + (portWordAt ws s).length + (k - (m + (portWordAt ws s).length)),
          m + (k - (m + (portWordAt ws s).length))) (by
          simp only [privStripTurns, ← hm, List.mem_append, List.mem_map, List.mem_range]
          exact Or.inr (Or.inl ⟨k - (m + (portWordAt ws s).length), by omega, rfl⟩))).2.2
      rw [show m + (portWordAt ws s).length + (k - (m + (portWordAt ws s).length)) = k by omega,
        show m + (k - (m + (portWordAt ws s).length)) = k - (portWordAt ws s).length by omega] at this
      exact this
    · exact absurd rfl ho
  · -- elsewhere
    have hO : privIslandTabOrigL X B V rail ws l s t = privIslandTabOrig X B V rail ws l s t := by
      simp [privIslandTabOrigL, hlf, hsl]
    exact tableValL_congr hO (tableValL_of_tablePassL (𝐗) ws (𝐜𝐮) _ _ _ _ l s t hP
      (fun ρ τ σ hσ _ hC => privTabF_letters (coreLeafL (𝐤)) (coreStripL (𝐤)) ws he hU ρ τ σ hσ hC))

/-- **The tables of an expression of the private expression at the kit have their values at the origins read at the
leaves and the strips first**, where they pass their letters and carry their turn slots. -/
theorem privTablesValL_L (rail : Letter → Bool) (ws : WordProgram) {d : ℕ}
    (cr : Fin (plusRD X (𝐑) (𝐱)).signature.coupons → Bool) :
    ∀ (c : CExpr (plusRD X (𝐑) (𝐱)).signature) {E : Σ u v, OExpr (plusRD X (𝐑) (𝐱)).signature u v} {ps : List ℕ},
      CExpr.expandVars (𝐗) ws c = some (E, ps) →
      TablesPassL (𝐗) ws (𝐜𝐮)
        (privTabC X (𝐑) (𝐱) rail (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws (d := d))
        (privTabF X (𝐑) (𝐱) rail (plusIslandTableI X B V) ws) (privPasses X (𝐑) (coreLeafL (𝐤)) ws)
        (privTabTurns (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws) c →
      LeafNodesAt (coreLeafL (𝐤)) (plusIslandI_Zs X B) ws c →
      TablesValL (𝐗) ws (𝐜𝐮)
        (privTabC X (𝐑) (𝐱) rail (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws (d := d))
        (privTabF X (𝐑) (𝐱) rail (plusIslandTableI X B V) ws) (privIslandTabOrigL X B V rail ws) (fun _ _ _ => []) c
  | .occ _, _, _, _, _, _ => trivial
  | .read _, _, _, _, _, _ => trivial
  | .select _, _, _, _, _, _ => trivial
  | .identity _, _, _, _, _, _ => trivial
  | .cup _, _, _, _, _, _ => trivial
  | .cap _, _, _, _, _, _ => trivial
  | .table l s t, _, _, h, hP, hLN => by
      obtain ⟨e, he, -, -⟩ := LiftedLetters.expandVars_table_inv h
      exact privTableValL_L rail ws cr he hP fun hl => leafNodes_unsummed ws (.table l s t) hLN (l, s, t)
        (by simp [CExpr.tableNodesT]) hl
  | .comp f g, _, _, h, hP, hLN => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      exact ⟨privTablesValL_L rail ws cr f hf hP.1 hLN.1, privTablesValL_L rail ws cr g hg hP.2 hLN.2⟩
  | .tensor f g, _, _, h, hP, hLN => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      exact ⟨privTablesValL_L rail ws cr f hf hP.1 hLN.1, privTablesValL_L rail ws cr g hg hP.2 hLN.2⟩

end Kit

end SymPlGH.Paper.Section14Record
