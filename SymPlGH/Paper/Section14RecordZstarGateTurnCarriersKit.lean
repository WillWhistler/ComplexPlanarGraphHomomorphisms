module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootCarrierChains
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShareSorts

/-!
# The carriers of the turn coordinates of the private expression at the kit (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

At the kit every letter of the private expression carrying a turn coordinate and turn slots carries a coordinate below
the number of turn slots (`privCarrier_lt_nTurns`): the coordinates are numbered leaf by leaf at the carriers
(`privTurnsIn_carriers`), a cap on a rail word reading no slot. So the family of chains reaching every carrier of
`privRoot_hO_carriers` gives the turn tuple as the flow of chains reaching every carrier of every coordinate with one
move (`privRoot_turnCarriers`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Kit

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
set_option hygiene false in
local notation "𝐭𝐭" => privTabTurns (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws

variable (rail : Letter → Bool) (ws : WordProgram)

/-- **The turn coordinates of the private expression at the kit are numbered leaf by leaf at its carriers**: a cup
and a cap on a word that is no rail word read all their letters, a cap on a rail word reads no slot and carries no
coordinate, a table carries the slots its entry reads. -/
theorem privTurnsIn_carriers (c : CExpr (plusRD X (𝐑) (𝐱)).signature) :
    ∀ (c' : CExpr (plusRD X (𝐑) (𝐱)).signature) (tb o : ℕ) {E : Σ u v, OExpr (plusRD X (𝐑) (𝐱)).signature u v}
      {ps : List ℕ}, CExpr.expandVars (𝐗) ws c' = some (E, ps) → (∀ e ∈ leavesFrom c' o, e ∈ leavesFrom c 0) →
      TurnsIn (𝐗) ws (𝐜𝐮) (𝐭𝐭) (CarrierAt (𝐗) ws (𝐜𝐮) c) c' tb o
  | .comp f g, tb, o, _, _, h, hsub => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      exact ⟨privTurnsIn_carriers c f tb o hf fun e he => hsub e (List.mem_append_left _ he),
        privTurnsIn_carriers c g _ _ hg fun e he => hsub e (List.mem_append_right _ he)⟩
  | .tensor f g, tb, o, _, _, h, hsub => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      exact ⟨privTurnsIn_carriers c f tb o hf fun e he => hsub e (List.mem_append_left _ he),
        privTurnsIn_carriers c g _ _ hg fun e he => hsub e (List.mem_append_right _ he)⟩
  | .cup q, tb, o, _, _, _, _ => by
      intro x k hm _
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
      obtain ⟨i, hi, -, rfl⟩ := hm
      have h1 : (runTgt ws (CExpr.cup (S := (plusRD X (𝐑) (𝐱)).signature) q) o).length =
          (portWordAt ws q).length + (portWordAt ws q).length := by simp [runTgt, lettersAt]
      have h2 : nTurns (𝐗) ws (𝐜𝐮) (.cup q) = (portWordAt ws q).length + (portWordAt ws q).length := by
        simp [nTurns, wordCoords, turnCoords, length_readsSlots, length_dualWord]
      omega
  | .cap q, tb, o, _, _, _, hsub => by
      intro x k hm hu
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
      obtain ⟨i, hi, rfl, rfl⟩ := hm
      have h1 : (runSrc ws (CExpr.cap (S := (plusRD X (𝐑) (𝐱)).signature) q) o).length =
          (portWordAt ws q).length + (portWordAt ws q).length := by simp [runSrc, lettersAt]
      cases hw : railWord rail (portWordAt ws q) with
      | false =>
          have hcap : (𝐗).cap (portWordAt ws q) =
              some (readCap (plusLo X (𝐑) (𝐱)) (letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
                ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := 𝐟) (conj := 𝐜))) (portWordAt ws q)) := by
            show some (wordCapAt _ _ rail _) = _
            rw [wordCapAt_of_not_railWord hw]
          have hl : ∀ a, readSlots (letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
              ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a) = [] := fun a => by
            unfold letterCapOf
            simp [readSlots_castSource, readSlots_castTarget, readSlots]
          have h2 : nTurns (𝐗) ws (𝐜𝐮) (.cap q) = (portWordAt ws q).length + (portWordAt ws q).length := by
            simp only [nTurns, wordCoords]
            rw [turnCoords_cap_of (letterCup := 𝐜𝐮) hcap]
            refine (congrArg List.length (readSlots_readCap_of hl (portWordAt ws q))).trans ?_
            simp [length_readsSlots, length_dualWord]
          omega
      | true =>
          exfalso
          have hm : (runSrc ws (CExpr.cap (S := (plusRD X (𝐑) (𝐱)).signature) q) o).getD i letDflt ∈
              runSrc ws (CExpr.cap (S := (plusRD X (𝐑) (𝐱)).signature) q) o := by
            rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
          have hr := runSrc_range ws _ o _ hm
          simp only [leafCount] at hr
          have hx1 : ((runSrc ws (CExpr.cap (S := (plusRD X (𝐑) (𝐱)).signature) q) o).getD i letDflt).1.1 = o := by
            omega
          have hd : (((runSrc ws (CExpr.cap (S := (plusRD X (𝐑) (𝐱)).signature) q) o).getD i letDflt).1.1,
              CExpr.cap (S := (plusRD X (𝐑) (𝐱)).signature) q) ∈ leavesFrom c 0 := by
            rw [hx1]; exact hsub _ (by simp [leavesFrom])
          have hl : ∀ a, readSlots (letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
              ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a) = [] := fun a => by
            unfold letterCapOf
            simp [readSlots_castSource, readSlots_castTarget, readSlots]
          have hcap : (𝐗).cap (portWordAt ws q) =
              some (wordCap (plusLo X (𝐑) (𝐱)) (letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
                ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := 𝐟) (conj := 𝐜))) (portWordAt ws q)) := by
            show some (wordCapAt _ _ rail _) = _
            rw [wordCapAt_of_railWord hw]
          have h0 : turnCoords (𝐗) (𝐜𝐮) ws (CExpr.cap (S := (plusRD X (𝐑) (𝐱)).signature) q) = [] := by
            rw [turnCoords_cap_of (letterCup := 𝐜𝐮) hcap]
            exact readSlots_wordCap_of hl (portWordAt ws q)
          exact hu q hd h0
  | .table l s t, tb, o, _, _, h, _ => by
      obtain ⟨e, he, -, -⟩ := LiftedLetters.expandVars_table_inv h
      intro x k hm _
      simp only [turnLetters, List.mem_map, Prod.mk.injEq] at hm
      obtain ⟨p, hp, -, rfl⟩ := hm
      rw [privNTurns_table rail ws he]
      suffices p.2 < (islReads (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) (plusLo X (𝐑) (𝐱)) l
          (portWordAt ws t)).length by omega
      unfold privTabTurns at hp
      unfold islReads
      split_ifs at hp ⊢ with h1 h2 h3
      · simp only [List.mem_singleton] at hp
        subst hp
        simp
      · obtain ⟨W, -, -, hQ, -, -⟩ := plusIslandTableI_stripEntry X B V l _ _ e h2 he
        have h3 : ((portWordAt ws s).map (plusLo X (𝐑) (𝐱))).length = 3 := by
          simp only [SymPlGH.Record.Direct.legPorts, List.mem_cons, List.not_mem_nil, or_false] at hQ
          rcases hQ with h | h <;> rw [h] <;> simp [legW, enlargedLegWord]
        rw [List.length_map] at h3
        simp only [privStripTurns, h3, List.mem_append, List.mem_map, List.mem_range] at hp
        simp only [List.length_map, List.length_append, length_dualWord, stripWord, List.length_take]
        rcases hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> dsimp only <;> omega
      · simp only [privLeafTurns, List.mem_flatMap, List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, i, hi, rfl⟩ := hp
        rw [List.length_map, length_flatMap_four]
        dsimp only
        omega
      · simp at hp
  | .occ _, _, _, _, _, _, _ | .read _, _, _, _, _, _, _ | .select _, _, _, _, _, _, _
  | .identity _, _, _, _, _, _, _ => by
      intro x k hm
      simp [turnLetters] at hm

/-- **A carrier of a turn coordinate of the private expression at the kit carries a coordinate below the number of
turn slots.** -/
theorem privCarrier_lt_nTurns (c : CExpr (plusRD X (𝐑) (𝐱)).signature) {E : Σ u v, OExpr (plusRD X (𝐑) (𝐱)).signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars (𝐗) ws c = some (E, ps)) (x : ℕ × ℕ) (k : ℕ)
    (hx : (x, k) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐭𝐭) c 0 0) (hc : CarrierAt (𝐗) ws (𝐜𝐮) c x) :
    k < nTurns (𝐗) ws (𝐜𝐮) c := by
  have := lt_of_turnsIn c 0 0 (privTurnsIn_carriers rail ws c c 0 0 hE (fun e he => he)) x k hx hc
  omega

end Kit

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝐑" => routeTyping X


variable (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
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
local notation "𝐜𝐚" => letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
  ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X B V)

variable {d : ℕ} (code : (plusTDatum X 𝐑 𝐱).Perms ↪ Fin d) (hr : ∀ a, (plusRD X 𝐑 𝐱).readerCount a ≤ d)
  (ws : WordProgram)


set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws

open Classical in
/-- **The turn tuple of the oracle is the flow of chains reaching every carrier with one move** (Lemmas 14.46 and
14.47; the hypotheses `hCht`, `hk`, `hCh` of the gate): at the private expression of the
kit, from the coordinates of `privRoot_hO_carriers`, every carrier carrying a coordinate below the number of turn
slots (`privCarrier_lt_nTurns`). -/
theorem privRoot_turnCarriers [(plusTDatum X 𝐑 𝐱).PrincipalReaders] {A : Equiv.Perm 𝐕 → Matrix (plusTDatum X 𝐑 𝐱).Reg
      (plusTDatum X 𝐑 𝐱).Reg (routeLetters X).K.K} {act : Equiv.Perm 𝐕 → (plusTDatum X 𝐑 𝐱).Perms →
      (plusTDatum X 𝐑 𝐱).Perms}
    {τ : Equiv.Perm 𝐕 → Equiv.Perm (Σ s, Fin ((plusTDatum X 𝐑 𝐱).slots s))}
    (hτ : SlotTwist (𝐓𝐋𝐔) A act (plusRD X 𝐑 𝐱).readerCount (𝐡𝐫𝐝) τ)
    (hrT : ∀ a, (plusTDatum X 𝐑 𝐱).readerCount a ≤ d) (c : CExpr (plusRD X 𝐑 𝐱).signature)
    (htyp : LetTyped (𝐗) ws c) {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps' : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws c = some (E, ps'))
    (hcross : ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length →
      (𝐏𝐒) l s t j → tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        (portWordAt ws t)[j]? = (portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]?)
    (hshare : ∀ x x', ShareJoins (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐓𝐓) c x x' → ∀ a,
      LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 c 0 x a →
        ∃ a', LeafEntry (𝐓𝐋𝐔) (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 c 0 x' a' ∧
          (plusTDatum X 𝐑 𝐱).letterSort a' = (plusTDatum X 𝐑 𝐱).letterSort a)
    {kind : ℕ → LabShape (plusTDatum X 𝐑 𝐱).letters} {wc ps : List ℕ} {sv : ℕ → ℕ}
    {Vl : ℕ → Equiv.Perm (Σ s, Fin ((plusTDatum X 𝐑 𝐱).slots s))}
    {lit : ℕ → Option (Σ a : Fin (plusTDatum X 𝐑 𝐱).letters, Fin ((plusTDatum X 𝐑 𝐱).readerCount a))}
    (hlit : ∀ m, lit m = none) (hwc : wc.length = nTurns (𝐗) ws (𝐜𝐮) c) (y t : List (Fin d)) {refOK : ℕ → Prop}
    (href : ∀ m, refOK m) (ht : TurnValuesAt refOK kind wc ps sv Vl lit y t)
    (hcoord : ∀ m < wc.length, IslCoordCarriers (T := 𝐓𝐋𝐔) (code := code) (X := 𝐗) (ws := ws)
      (sm := plusSm X 𝐑 𝐱) (letterCup := 𝐜𝐮) (tabTurns := 𝐓𝐓) hτ (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐏𝐒) c kind ps
      sv Vl y m)
    (hread : ∀ o a, (o, CExpr.read a) ∈ leavesFrom c 0 → plusSm X 𝐑 𝐱 a = false)
    (hsel : ∀ o ls, (o, CExpr.select ls) ∈ leavesFrom c 0 → ∀ a ∈ ls, plusSm X 𝐑 𝐱 a = false) :
    ∃ Ch : ℕ → ℕ × List (Option FlowStep × Bool),
      t = flowTurnsS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (𝐜𝐮) 1 c Ch y ∧
      (∀ x k, (x, k) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) c 0 0 → CarrierAt (𝐗) ws (𝐜𝐮) c x →
        k < nTurns (𝐗) ws (𝐜𝐮) c) ∧
      ∀ x k, (x, k) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) c 0 0 → CarrierAt (𝐗) ws (𝐜𝐮) c x →
        ∃ x₀ s, (x₀, (Ch k).1) ∈ varLetters c 0 0 ∧ LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) c x₀ s x ∧
          chainTransportS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 c y s =
            chainTransportS (𝐓𝐋𝐔) code act (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws 1 c y (Ch k).2 := by
  have hk : ∀ x k, (x, k) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) c 0 0 → CarrierAt (𝐗) ws (𝐜𝐮) c x →
      k < nTurns (𝐗) ws (𝐜𝐮) c := privCarrier_lt_nTurns (routeRail X) ws c hE
  obtain ⟨Ch, -, -, ht', hCh⟩ := privRoot_hO_carriers X B V code ws hτ hrT c htyp hcross hshare hlit hwc y t href ht
    hcoord hread hsel
  exact ⟨Ch, ht', hk, fun x k hx hc => hCh x k (hwc ▸ hk x k hx hc) hx hc⟩

end Kit

end SymPlGH.Paper.Section14Record
