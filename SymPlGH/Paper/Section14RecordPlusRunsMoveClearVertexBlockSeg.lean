module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexBlockAtoms

/-!
# Every occurrence at an item of the cleared tree lies on a chain with the image of its occurrence back
(Theorem 14.10, Lemma 14.23)

An occurrence of an old node at an item of the chains of the clearing lies, on the cleared diagram, on one chain of
steps with the image forward (`Record.cvBlkFwd`) of the occurrence it goes back to (`Record.cvBlkBackS`): `cvBlk_seg`.
At an old atom the two are the same occurrence. At a second half of a cup the occurrence is chained through the placed
cup to the occurrence at the first half at the end of the item before the gap (the statement `ClearCupChains`); at a
first half, through the sides of its crossing or the bends of its readout leaf, to the occurrence at the near side or
the near part of the readout leaf; both go back to the same occurrence, and so on towards the front of the contour
(induction on the place of the token).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

section Hub

variable {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
  (hF : Cat.FlatCat) (hS' : StageInv K letters (r.clearVertex x))
include hs hS hd hF hS'

omit hF in
/-- **The letters of an occurrence at an item of the chains lie in the item.** -/
theorem chain_letter_lt {itN : RItem} {Ch : List PAtom} (htok : (CTok.item itN, Ch) ∈ r.hubTok x) {q : ℕ}
    (hq : q < r.program.length) {off : ℕ} {rev : Bool}
    (hB : Record.WBlockAt Cat K (r.clearVertex x) q (.side itN.key itN.sideCode off rev)) :
    ∀ p < Record.itemLen Cat (r.clearGrown x) q,
      occPos (Record.itemLen Cat (r.clearGrown x) q) (off, rev) p < patomsFlen Cat ws Ch := by
  intro p hp
  have hql : q < (r.clearVertex x).program.length := by
    rw [Record.clearVertex_program hd]; exact cv_ws_len K hS hd hq
  have hlet := block_letter Cat K hS'.keysNodup hS'.treesBelow hql hB (p := p) (by rw [cv_itemLen Cat hd]; exact hp)
  rw [wLetter_side, cv_itemLen Cat hd] at hlet
  have hm := hub_item_mem K hs hS hd htok
  have hown : (itN.key, itN.node) ∈ Record.crossingItems (r.clearVertex x) ∨
      ∃ d, (itN.key, itN.node, d) ∈ Record.readoutItems (r.clearVertex x) :=
    hm.elim (fun h1 => .inl h1.1) (fun ⟨d, h1, _⟩ => .inr ⟨d, h1⟩)
  rw [hubTok_flen Cat K hs hS hd htok]
  rcases hlet with ⟨p', hp', -, hk⟩ | ⟨p', d, hp', -, hk⟩
  · rw [side_block_node hS'.keysNodup (.inl hp') hown] at hk; exact hk
  · rw [side_block_node hS'.keysNodup (.inr ⟨d, hp'⟩) hown] at hk; exact hk

omit hF in
/-- **The letters of an occurrence at an item of the chains go back to old letters.** -/
theorem chain_letter_some {itN : RItem} {Ch : List PAtom} (htok : (CTok.item itN, Ch) ∈ r.hubTok x) {q : ℕ}
    (hq : q < r.program.length) {off : ℕ} {rev : Bool}
    (hB : Record.WBlockAt Cat K (r.clearVertex x) q (.side itN.key itN.sideCode off rev)) :
    ∀ p < Record.itemLen Cat (r.clearGrown x) q,
      ∃ v, backL Cat ws Ch (occPos (Record.itemLen Cat (r.clearGrown x) q) (off, rev) p) = some v := by
  intro p hp
  exact backL_some Cat ws Ch (hubTok_good K hs hS hd htok) _
    (chain_letter_lt Cat K hs hS hd hS' htok hq hB p hp)

/-- **Two occurrences at items of the chains whose letters have the same old letters go back to one occurrence.** -/
theorem chain_back_congr {itN₁ itN₂ : RItem} {Ch₁ Ch₂ : List PAtom} (htok₁ : (CTok.item itN₁, Ch₁) ∈ r.hubTok x)
    (htok₂ : (CTok.item itN₂, Ch₂) ∈ r.hubTok x) {q : ℕ} (hq : q < r.program.length)
    (hL : 0 < Record.itemLen Cat (r.clearGrown x) q) {off₁ off₂ : ℕ} {rev₁ rev₂ : Bool}
    (hB₁ : Record.WBlockAt Cat K (r.clearVertex x) q (.side itN₁.key itN₁.sideCode off₁ rev₁))
    (hB₂ : Record.WBlockAt Cat K (r.clearVertex x) q (.side itN₂.key itN₂.sideCode off₂ rev₂))
    (h : ∀ p < Record.itemLen Cat (r.clearGrown x) q,
      backL Cat ws Ch₁ (occPos (Record.itemLen Cat (r.clearGrown x) q) (off₁, rev₁) p) =
        backL Cat ws Ch₂ (occPos (Record.itemLen Cat (r.clearGrown x) q) (off₂, rev₂) p)) :
    r.cvBlkBackS Cat K x ws q (.side itN₂.key itN₂.sideCode off₂ rev₂) =
      r.cvBlkBackS Cat K x ws q (.side itN₁.key itN₁.sideCode off₁ rev₁) := by
  have hql : q < (r.clearVertex x).program.length := by
    rw [Record.clearVertex_program hd]; exact cv_ws_len K hS hd hq
  obtain ⟨it, inv, kd, hmem, hkd, hlet⟩ := chain_block_back Cat K hs hS hd hF hS' htok₁ hq hB₁
  refine cvBlkBackS_congr Cat K hS hd hq hL ⟨oldBlk r.freshKey it kd, trivial,
    grown_old_block Cat K hs hS hd hmem hkd, hlet⟩ (fun p hp => ?_)
  obtain ⟨v, hv⟩ := chain_letter_some Cat K hs hS hd hS' htok₁ hq hB₁ p hp
  have hr₁ := block_letter Cat K hS'.keysNodup hS'.treesBelow hql hB₁ (p := p) (by rw [cv_itemLen Cat hd]; exact hp)
  have hr₂ := block_letter Cat K hS'.keysNodup hS'.treesBelow hql hB₂ (p := p) (by rw [cv_itemLen Cat hd]; exact hp)
  rw [wLetter_side, cv_itemLen Cat hd] at hr₁ hr₂ ⊢
  rw [wLetter_side, cv_itemLen Cat hd]
  rw [cvBack_chain_letter Cat K hs hS hd hS' htok₁ hv (.inl hr₁),
    cvBack_chain_letter Cat K hs hS hd hS' htok₂ ((h p hp).symm.trans hv) (.inl hr₂)]

omit hF in
/-- **An occurrence at an old atom goes back to the occurrence in the old item.** -/
theorem chain_old_back {itN it : RItem} {A₁ A₂ : List PAtom} {inv : Bool}
    (htok : (CTok.item itN, A₁ ++ PAtom.old it inv :: A₂) ∈ r.hubTok x) {q : ℕ} (hq : q < r.program.length)
    (hL : 0 < Record.itemLen Cat (r.clearGrown x) q) {kd : ℕ × Bool}
    (hkd : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws it.node, itemFlag it inv))
    (hB : Record.WBlockAt Cat K (r.clearVertex x) q
      (.side itN.key itN.sideCode (patomsFlen Cat ws A₁ + kd.1) kd.2)) :
    r.cvBlkBackS Cat K x ws q (.side itN.key itN.sideCode (patomsFlen Cat ws A₁ + kd.1) kd.2) =
      oldBlk r.freshKey it kd := by
  have hql : q < (r.clearVertex x).program.length := by
    rw [Record.clearVertex_program hd]; exact cv_ws_len K hS hd hq
  have hmem := hub_old_mem K hs hS hd htok (it := it) (inv := inv) (by simp)
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  have hext : r.program.length ≤ ws.length := by
    obtain ⟨-, m, hm⟩ := clearData_program hd hS.backward hS.treesBelow hS.fit
    rw [hm, List.length_append]; omega
  have hfl : (PAtom.old it inv).flen Cat ws = plusLen Cat ws it.node :=
    (flen_old_any Cat ws it inv).trans (flatW_word_length Cat ws (lt_of_lt_of_le (RTree.oatoms_node_lt _ hn hmem) hext))
  have h1 : kd.1 + plusLen Cat ws q ≤ plusLen Cat ws it.node := plusOcc_bound Cat hkd
  have hL' : plusLen Cat ws q = Record.itemLen Cat (r.clearGrown x) q := grown_plusWord Cat K hS hd hq
  refine cvBlkBackS_eq Cat K hS hd hq hL trivial (grown_old_block Cat K hs hS hd hmem hkd) (fun p hp => ?_)
  have hr := block_letter Cat K hS'.keysNodup hS'.treesBelow hql hB (p := p) (by rw [cv_itemLen Cat hd]; exact hp)
  rw [wLetter_side, cv_itemLen Cat hd] at hr ⊢
  have hpos : occPos (Record.itemLen Cat (r.clearGrown x) q) (patomsFlen Cat ws A₁ + kd.1, kd.2) p =
      patomsFlen Cat ws A₁ + occPos (Record.itemLen Cat (r.clearGrown x) q) kd p := by
    unfold occPos; simp only; split <;> omega
  have hoo : occPos (Record.itemLen Cat (r.clearGrown x) q) kd p < (PAtom.old it inv).flen Cat ws := by
    rw [hfl]; unfold occPos; split <;> omega
  rw [hpos] at hr ⊢
  rw [cvBack_chain_letter Cat K hs hS hd hS' htok (by rw [backL_at Cat ws A₁ A₂ _ hoo]; rfl) (.inl hr)]
  rfl

omit hF hS' in
/-- The node of an item of the chains is a node of the program of the clearing. -/
theorem chain_node_lt {itN : RItem} {Ch : List PAtom} (htok : (CTok.item itN, Ch) ∈ r.hubTok x) :
    itN.node < ws.length := by
  have hit := (hubTok_item_iff K hs hS hd).mpr ⟨Ch, htok⟩
  obtain ⟨c, hc, hic⟩ := List.mem_flatMap.mp hit
  obtain ⟨-, hch, -, hws⟩ := Record.clearData_parts hs.hub_lt hd
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  have hbe := RTree.bare_ext (r.cvTree x) none r.cvState hS.backward hn (fun _ h => by cases h)
  rw [hch] at hc
  have hnb := (hbe.2.2 c hc).1
  rw [← hws] at hnb
  rw [RTree.ritems_oatoms] at hic
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp hic
  cases a with
  | old it inv =>
    simp only [oldItem, Option.some.injEq] at e
    subst e
    exact RTree.oatoms_node_lt c hnb ha
  | _ => simp [oldItem] at e

/-- **Every occurrence at an item of the chains lies on one chain with the image of its occurrence back.** -/
theorem cvBlk_seg (hCup : ClearCupChains Cat K r x ws) {q : ℕ} (hq : q < r.program.length)
    (hL : 0 < Record.itemLen Cat (r.clearGrown x) q) :
    ∀ (n : ℕ) (pre : List (CTok × List PAtom)) (itN : RItem) (Ch : List PAtom) (post : List (CTok × List PAtom)),
      r.hubTok x = pre ++ (CTok.item itN, Ch) :: post → pre.length = n → ∀ (off : ℕ) (rev : Bool),
      Record.WBlockAt Cat K (r.clearVertex x) q (.side itN.key itN.sideCode off rev) →
      Record.WChainLinked Cat K (r.clearVertex x) q (.side itN.key itN.sideCode off rev)
        (r.cvBlkFwd Cat x ws (r.cvBlkBackS Cat K x ws q (.side itN.key itN.sideCode off rev))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro pre itN Ch post e hn off rev hB
  have htok : (CTok.item itN, Ch) ∈ r.hubTok x := by rw [e]; simp
  set L := Record.itemLen Cat (r.clearGrown x) q with hLdef
  have hL0 : plusLen Cat ws q = L := grown_plusWord Cat K hS hd hq
  -- a block at an old atom is its own image
  have caseOld : ∀ (A₁ A₂ : List PAtom) (it : RItem) (inv : Bool) (kd : ℕ × Bool), Ch = A₁ ++ PAtom.old it inv :: A₂ →
      kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws it.node, itemFlag it inv) →
      Record.WBlockAt Cat K (r.clearVertex x) q (.side itN.key itN.sideCode (patomsFlen Cat ws A₁ + kd.1) kd.2) →
      Record.WChainLinked Cat K (r.clearVertex x) q (.side itN.key itN.sideCode (patomsFlen Cat ws A₁ + kd.1) kd.2)
        (r.cvBlkFwd Cat x ws (r.cvBlkBackS Cat K x ws q
          (.side itN.key itN.sideCode (patomsFlen Cat ws A₁ + kd.1) kd.2))) := by
    intro A₁ A₂ it inv kd hCh hkd hB'
    rw [hCh] at htok
    rw [chain_old_back Cat K hs hS hd hS' htok hq hL hkd hB', cvBlkFwd_atom Cat K hs hS hd htok kd]
    exact Relation.EqvGen.refl _
  -- a block at a second half of a cup: through the placed cup to the first half before the gap
  have caseB : ∀ (Bs : List PAtom) (P : ℕ) (S : List CAtom) (kd : ℕ × Bool), Ch = PAtom.cupB P S :: Bs →
      kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws P, true) →
      Record.WBlockAt Cat K (r.clearVertex x) q (.side itN.key itN.sideCode kd.1 kd.2) →
      Record.WChainLinked Cat K (r.clearVertex x) q (.side itN.key itN.sideCode kd.1 kd.2)
        (r.cvBlkFwd Cat x ws (r.cvBlkBackS Cat K x ws q (.side itN.key itN.sideCode kd.1 kd.2))) := by
    intro Bs P S kd hCh hkd hB'
    obtain ⟨-, -, pre', post', itA, A, e'⟩ := hubTok_cupB (P := P) (S := S) htok (by rw [hCh]; simp)
    have e'' : r.hubTok x = (pre' ++ [(CTok.item itA, A ++ [.cupA P S]), (CTok.gap (some P), [.gapM (some P)])]) ++
        (CTok.item itN, Ch) :: post' := by rw [e']; simp
    obtain ⟨hpre, -, -⟩ := hubTok_pos_unique hs hS hd e e''
    have hlen : pre'.length < n := by rw [← hn, hpre]; simp
    have htokA : (CTok.item itA, A ++ [PAtom.cupA P S]) ∈ r.hubTok x := by rw [e']; simp
    have hPl : P < ws.length := hubTok_cup_lt K hs hS hd _ htok (PAtom.cupB P S) (by rw [hCh]; simp) P S rfl
    have hnP : (Cat.flatW (ws.word P)).length = plusLen Cat ws P := flatW_word_length Cat ws hPl
    have hql : q < (r.clearVertex x).program.length := by
      rw [Record.clearVertex_program hd]; exact cv_ws_len K hS hd hq
    rw [portOccs_true_eq] at hkd
    obtain ⟨kd₀, hkd₀, hk0⟩ := List.mem_map.mp hkd
    subst hk0
    have hlq : ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length = L := hL0
    have hlP : ((Cat.plusProgram ws).word (Cat.flatAddr ws P)).length = plusLen Cat ws P := rfl
    dsimp only at hB' ⊢
    have h1 : kd₀.1 + plusLen Cat ws q ≤ plusLen Cat ws P := plusOcc_bound Cat hkd₀
    have hmA : (patomsFlen Cat ws A + kd₀.1, kd₀.2) ∈ atomOccs Cat ws q (A ++ [PAtom.cupA P S]) 0 := by
      have := mem_atomOccs_of (Cat := Cat) ws q (a := PAtom.cupA P S) (pb := (P, false)) rfl hkd₀ [] A 0
      simpa using this
    have hBA := chain_block_of Cat K hs hS hd hF hS' htokA hq hmA
    have hc := hCup pre' post' itA itN A Bs P S (by rw [e', hCh]) q hql kd₀ hkd₀ hBA hB'
    have l₁ := IH pre'.length hlen pre' itA (A ++ [.cupA P S]) _ e' rfl _ _ hBA
    have hfA : (PAtom.cupA P S).flen Cat ws = plusLen Cat ws P := flen_cupA Cat ws P S hPl
    have hfB : (PAtom.cupB P S).flen Cat ws = plusLen Cat ws P := flen_cupB Cat ws P S hPl
    rw [hlq, hlP] at hB' hc ⊢
    have hcong := chain_back_congr Cat K hs hS hd hF hS' htokA htok hq hL hBA hB' (fun p hp => by
      have hoA : occPos L kd₀ p < (PAtom.cupA P S).flen Cat ws := by
        rw [hfA]; unfold occPos; split <;> omega
      have hoB : occPos L (plusLen Cat ws P - kd₀.1 - L, !kd₀.2) p < (PAtom.cupB P S).flen Cat ws := by
        rw [hfB]; unfold occPos; cases kd₀.2 <;> simp <;> omega
      have eA : occPos L (patomsFlen Cat ws A + kd₀.1, kd₀.2) p = patomsFlen Cat ws A + occPos L kd₀ p := by
        unfold occPos; simp only; split <;> omega
      have bA := backL_at Cat ws A [] (PAtom.cupA P S) hoA
      have bB := backL_at Cat ws [] Bs (PAtom.cupB P S) hoB
      simp only [patomsFlen_nil, Nat.zero_add, List.nil_append] at bB
      rw [eA, bA, hCh, bB]
      simp only [PAtom.back, hnP]
      congr 1
      unfold occPos; cases kd₀.2 <;> simp <;> omega)
    rw [hcong]
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hc) l₁
  -- a block at this token whose atom is no first half of a cup
  have caseL : ∀ (off' : ℕ) (rev' : Bool),
      Record.WBlockAt Cat K (r.clearVertex x) q (.side itN.key itN.sideCode off' rev') →
      (∀ P S, PAtom.cupA P S ∈ Ch → ∃ A, Ch = A ++ [PAtom.cupA P S] ∧ off' + L ≤ patomsFlen Cat ws A) →
      Record.WChainLinked Cat K (r.clearVertex x) q (.side itN.key itN.sideCode off' rev')
        (r.cvBlkFwd Cat x ws (r.cvBlkBackS Cat K x ws q (.side itN.key itN.sideCode off' rev'))) := by
    intro off' rev' hB' hnoA
    have hk := chain_block_occ Cat K hs hS hd hF hS' htok hq hB'
    obtain ⟨A₁, a, A₂, pb, hCh, hpb, hle, hkd'⟩ := mem_atomOccs_split Cat ws q _ 0 _ hk
    simp only [Nat.zero_add] at hle hkd'
    obtain ⟨k, rfl⟩ : ∃ k, off' = patomsFlen Cat ws A₁ + k := ⟨off' - patomsFlen Cat ws A₁, by omega⟩
    simp only [Nat.add_sub_cancel_left] at hkd'
    cases a with
    | old it inv =>
      simp only [PAtom.port, Option.some.injEq] at hpb
      subst hpb
      exact caseOld A₁ A₂ it inv (k, rev') hCh hkd' hB'
    | cupB P S =>
      simp only [PAtom.port, Option.some.injEq] at hpb
      subst hpb
      obtain ⟨Bs, ⟨hBs, hBf⟩, -⟩ := hubTok_cupB (P := P) (S := S) htok (by rw [hCh]; simp)
      obtain ⟨h1, -, -⟩ := head_split (hCh.symm.trans hBs) (hBf P S)
      subst h1
      simp only [patomsFlen_nil, Nat.zero_add] at hB' ⊢
      exact caseB Bs P S (k, rev') hBs hkd' hB'
    | cupA P S =>
      exfalso
      obtain ⟨A, hA, hAL⟩ := hnoA P S (by rw [hCh]; simp)
      obtain ⟨A', ⟨hA', hA'f⟩, -⟩ := hubTok_cupA (P := P) (S := S) htok (by rw [hCh]; simp)
      obtain ⟨h1, -, -⟩ := last_split (hCh.symm.trans hA') (hA'f P S)
      have : A' = A := (List.append_inj' (hA'.symm.trans hA) rfl).1
      subst h1; subst this
      omega
    | gapM g => simp [PAtom.port] at hpb
    | corner c => simp [PAtom.port] at hpb
  have hk := chain_block_occ Cat K hs hS hd hF hS' htok hq hB
  obtain ⟨A₁, a, A₂, pb, hCh, hpb, hle, hkd'⟩ := mem_atomOccs_split Cat ws q _ 0 _ hk
  simp only [Nat.zero_add] at hle hkd'
  cases a with
  | old it inv =>
    simp only [PAtom.port, Option.some.injEq] at hpb
    subst hpb
    obtain ⟨k, rfl⟩ : ∃ k, off = patomsFlen Cat ws A₁ + k := ⟨off - patomsFlen Cat ws A₁, by omega⟩
    simp only [Nat.add_sub_cancel_left] at hkd'
    exact caseOld A₁ A₂ it inv (k, rev) hCh hkd' hB
  | cupB P S =>
    simp only [PAtom.port, Option.some.injEq] at hpb
    subst hpb
    obtain ⟨Bs, ⟨hBs, hBf⟩, -⟩ := hubTok_cupB (P := P) (S := S) htok (by rw [hCh]; simp)
    obtain ⟨h1, -, -⟩ := head_split (hCh.symm.trans hBs) (hBf P S)
    subst h1
    simp only [patomsFlen_nil, Nat.sub_zero] at hkd'
    exact caseB Bs P S (off, rev) hBs hkd' hB
  | gapM g => simp [PAtom.port] at hpb
  | corner c => simp [PAtom.port] at hpb
  | cupA P S =>
    simp only [PAtom.port, Option.some.injEq] at hpb
    subst hpb
    obtain ⟨A, ⟨hA, hAf⟩, -⟩ := hubTok_cupA (P := P) (S := S) htok (by rw [hCh]; simp)
    obtain ⟨h1, -, h3⟩ := last_split (hCh.symm.trans hA) (hAf P S)
    subst h1; subst h3
    have hPl : P < ws.length := hubTok_cup_lt K hs hS hd _ htok (PAtom.cupA P S) (by rw [hCh]; simp) P S rfl
    have hfA := flen_cupA Cat ws P S hPl
    have hb1 : off - patomsFlen Cat ws A₁ + plusLen Cat ws q ≤ plusLen Cat ws P := plusOcc_bound Cat hkd'
    -- the old letters of the letters of the block are near sides of the stack of the cup
    have hnearB : ∀ p < L, ∃ b, backL Cat ws Ch (occPos L (off, rev) p) = some b ∧ b.1.side = some false := by
      intro p hp
      have hoo : occPos L (off - patomsFlen Cat ws A₁, rev) p < (PAtom.cupA P S).flen Cat ws := by
        rw [hfA]; unfold occPos; split <;> omega
      have epos : occPos L (off, rev) p = patomsFlen Cat ws A₁ + occPos L (off - patomsFlen Cat ws A₁, rev) p := by
        unfold occPos; simp only; split <;> omega
      obtain ⟨v, hv⟩ := chain_letter_some Cat K hs hS hd hS' htok hq hB p hp
      refine ⟨v, hv, ?_⟩
      rw [epos, hCh, backL_at Cat ws A₁ [] _ hoo] at hv
      simp only [PAtom.back] at hv
      obtain ⟨it, inv, o⟩ := v
      have hm := (locateA_mem Cat ws S hv).1
      have := (hubTok_cup_stack hs hS hd htok (a := .cupA P S) (by rw [hCh]; simp) rfl _ hm).2
      simpa [CAtom.IsNear] using this
    obtain ⟨κ, sd, P'⟩ := itN
    rcases sd with _ | _ | _
    · -- a readout leaf: through the bends of its readout to its near part
      have hit : (⟨κ, none, P'⟩ : RItem) ∈ ch.flatMap RTree.ritems := (hubTok_item_iff K hs hS hd).mpr ⟨_, htok⟩
      obtain ⟨c₀, hc₀, hit'⟩ := List.mem_flatMap.mp hit
      obtain ⟨d, hdd⟩ := (RTree.readout_mem_ritems c₀ κ P').mp hit'
      have he : (κ, P', d) ∈ ch.flatMap RTree.readoutsKND := List.mem_flatMap.mpr ⟨c₀, hc₀, hdd⟩
      obtain ⟨Ch', htok', hold | ⟨S', Lc, Rc, key, z₀, Q, hCh', hctx, -, wS', h2, hn₁, hn₂, hn₃, hd1, -⟩⟩ :=
        hubTok_readouts Cat hs hS hd _ he
      · exfalso
        have := cvChunk_inj K hs hS hd htok' htok
        rw [hold.1, hCh] at this
        rcases A₁ with _ | ⟨b, A₁⟩ <;> simp at this
      have hChe : Ch = Lc ++ [PAtom.old ⟨key, none, z₀⟩ false] ++ Rc := by
        rw [← cvChunk_inj K hs hS hd htok' htok]; exact hCh'
      obtain ⟨Rc', hRc'⟩ : ∃ Rc', Rc = Rc' ++ [.cupA P S] := by
        rcases List.eq_nil_or_concat Rc with rfl | ⟨Rc', y, rfl⟩
        · rw [hCh, List.append_nil] at hChe
          have := (List.append_inj' hChe rfl).2
          simp at this
        · rw [hCh] at hChe
          have e3 : A₁ ++ [PAtom.cupA P S] = (Lc ++ [PAtom.old ⟨key, none, z₀⟩ false] ++ Rc') ++ [y] := by
            rw [hChe]; simp
          have := (List.append_inj' e3 rfl).2
          simp only [List.cons.injEq, and_true] at this
          exact ⟨Rc', by rw [this, List.concat_eq_append]⟩
      subst hRc'
      have hA : A₁ = Lc ++ [PAtom.old ⟨key, none, z₀⟩ false] ++ Rc' := by
        rw [hCh] at hChe
        have e3 : A₁ ++ [PAtom.cupA P S] = (Lc ++ [PAtom.old ⟨key, none, z₀⟩ false] ++ Rc') ++ [PAtom.cupA P S] := by
          rw [hChe]; simp
        exact (List.append_inj' e3 rfl).1
      obtain ⟨hLl, hRl, hLb, hRb⟩ := hctx
      set nR := atomsFlen Cat ws S' with hnR
      have hBw : Backward ws := (clearData_program hd hS.backward hS.treesBelow hS.fit).1
      simp only at hn₁ hn₂ hn₃ h2 hd1
      obtain ⟨hP'l, -, -⟩ := backward_cat hBw hn₁
      obtain ⟨-, -, hz₀l⟩ := backward_cat hBw hn₂
      obtain ⟨-, hQ2⟩ := backward_dual hBw hn₃
      have hnew : r.program.length + 2 ≤ P' := by
        rcases hubTok_readout_new htok with h | h
        · exfalso; rw [hCh] at h; rcases A₁ with _ | ⟨b, A₁⟩ <;> simp at h
        · exact h
      have hqP : q + 2 < P' := by omega
      have hQw : Q < ws.length := by omega
      have hz₀w : z₀ < ws.length := by omega
      have hnRQ : nR = plusLen Cat ws Q := by
        rw [hnR, atomsFlen, wS', flatW_dualWord_length, flatW_word_length Cat ws hQw]
      have hmz : (PAtom.old ⟨key, none, z₀⟩ false).flen Cat ws = plusLen Cat ws z₀ := flen_old_read Cat ws key z₀ hz₀w
      obtain ⟨l₁, l₂, l₃⟩ := readout_plusLens (Cat := Cat) hP'l hQ2 hz₀l hn₁ hn₂ hn₃
      have hfA₁ : patomsFlen Cat ws A₁ = nR + plusLen Cat ws z₀ + patomsFlen Cat ws Rc' := by
        rw [hA, patomsFlen_append, patomsFlen_append, patomsFlen_cons, patomsFlen_nil, hLl, hmz]; omega
      have hRl' : patomsFlen Cat ws Rc' + plusLen Cat ws P = nR := by
        rw [← hRl, patomsFlen_append, patomsFlen_cons, patomsFlen_nil, hfA, Nat.add_zero]
      have hkF : (off, rev) ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws P', false) :=
        (hubTok_occs Cat K hF hs hS hd htok hq _).mpr hk
      have hle' : plusLen Cat ws (P' - 1) ≤ (off, rev).1 := by simp only; omega
      have hLq : 0 < plusLen Cat ws q := by rw [hL0]; exact hL
      obtain ⟨hkN, hbN⟩ := readout_mirror_far hF hBw hqP hP'l hQ2 hz₀l hn₁ hn₂ hn₃ hLq hkF hle'
      simp only at hkN hbN
      set kdN : ℕ × Bool := (plusLen Cat ws (P' - 1) + plusLen Cat ws Q - off - plusLen Cat ws q, !rev) with hkdN
      have hBN := chain_block_of Cat K hs hS hd hF hS' htok hq ((hubTok_occs Cat K hF hs hS hd htok hq kdN).mp hkN)
      have hmem : (κ, P', d) ∈ Record.readoutItems (r.clearVertex x) := clearVertex_readout_mem hd hs.hub_lt he
      have hprog := Record.clearVertex_program hd
      have hIl : ∀ X, X < ws.length → Record.itemLen Cat (r.clearVertex x) X = plusLen Cat ws X := by
        intro X hX; rw [Record.itemLen, hprog, flatW_word_length Cat ws hX]
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have hn₁' : nodeAt (r.clearVertex x).program P' = .cat (P' - 1) Q := by rw [hprog]; exact hn₁
      have hn₂' : nodeAt (r.clearVertex x).program (P' - 1) = .cat (P' - 2) z₀ := by rw [hprog]; exact hn₂
      have hstep : Record.WStep Cat K (r.clearVertex x) q
          (.side (⟨κ, none, P'⟩ : RItem).key (⟨κ, none, P'⟩ : RItem).sideCode kdN.1 kdN.2)
          (.side (⟨κ, none, P'⟩ : RItem).key (⟨κ, none, P'⟩ : RItem).sideCode off rev) := by
        show ∀ p < Record.itemLen Cat (r.clearVertex x) q, Record.WJoin Cat K (r.clearVertex x)
          (Record.wLetter Cat (r.clearVertex x) q (.side κ 2 kdN.1 kdN.2) p)
          (Record.wLetter Cat (r.clearVertex x) q (.side κ 2 off rev) p)
        intro p hp
        rw [cv_itemLen Cat hd] at hp
        rw [wLetter_side, wLetter_side, cv_itemLen Cat hd]
        refine ⟨rfl, .inr ⟨P', d' + 1, hmem, rfl, rfl, ?_⟩⟩
        rw [readoutPairs_absorb Cat _ hn₁' hn₂', hIl Q hQw, hIl (P' - 2) (by omega), hIl z₀ hz₀w]
        refine List.mem_append_left _ (List.mem_map.mpr ⟨occPos L kdN p, List.mem_range.mpr ?_, ?_⟩)
        · rw [hkdN]; unfold occPos; cases rev <;> simp <;> omega
        · rw [hkdN, Prod.mk.injEq]; refine ⟨rfl, ?_⟩; unfold occPos; cases rev <;> simp <;> omega
      have hrel : Record.WChainLinked Cat K (r.clearVertex x) q
          (.side (⟨κ, none, P'⟩ : RItem).key (⟨κ, none, P'⟩ : RItem).sideCode kdN.1 kdN.2)
          (.side (⟨κ, none, P'⟩ : RItem).key (⟨κ, none, P'⟩ : RItem).sideCode off rev) :=
        Relation.EqvGen.rel _ _ ⟨hBN, hB, hstep⟩
      have l₁ := caseL kdN.1 kdN.2 hBN (fun P₂ S₂ hc => by
        obtain ⟨A'', ⟨hA'', -⟩, -⟩ := hubTok_cupA (P := P₂) (S := S₂) htok hc
        refine ⟨A'', hA'', ?_⟩
        have : A'' = A₁ := (List.append_inj' (hA''.symm.trans hCh) rfl).1
        rw [this, hkdN]; simp only; omega)
      have hcong := chain_back_congr Cat K hs hS hd hF hS' htok htok hq hL hBN hB (fun p hp => by
        have hm : occPos L kdN p < nR := by rw [hkdN]; unfold occPos; cases rev <;> simp <;> omega
        obtain ⟨a, b, ha, hb, hrel'⟩ := hRb (occPos L kdN p) hm
        obtain ⟨b', hb', hnb⟩ := hnearB p hp
        have hk1 : backL Cat ws Ch (occPos L kdN p) = backL Cat ws Lc (occPos L kdN p) := by
          have hlt1 : occPos L kdN p < patomsFlen Cat ws (Lc ++ [PAtom.old ⟨key, none, z₀⟩ false]) := by
            rw [patomsFlen_append, hLl]; omega
          rw [hChe, backL_append, if_pos hlt1, backL_append, hLl, if_pos hm]
        have hk2 : backL Cat ws Ch (occPos L (off, rev) p) =
            backL Cat ws (Rc' ++ [PAtom.cupA P S]) (nR - 1 - occPos L kdN p) := by
          rw [hChe, backL_append, patomsFlen_append, patomsFlen_cons, patomsFlen_nil, hLl, hmz,
            if_neg (by unfold occPos; cases rev <;> simp <;> omega)]
          congr 1
          rw [hkdN]; unfold occPos; cases rev <;> simp <;> omega
        rw [hk2, hb] at hb'
        have hbb : b = b' := Option.some.inj hb'
        subst hbb
        have hab := oldRel_near hrel' hnb
        rw [hk1, hLb _ hm, ha, hk2, hb, hab])
      rw [hcong]
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hrel) l₁
    · exfalso
      exact RTree.ptoks_near_noA [] [] [] none (r.cvTree x) r.cvState ⟨by simp, by simp⟩ κ P' _ htok P S
        (by rw [hCh]; simp)
    · -- a far item: through the sides of the crossing to its near side
      have hfar : (⟨κ, some true, P'⟩ : RItem) ∈ ch.flatMap RTree.ritems :=
        (hubTok_item_iff K hs hS hd).mpr ⟨_, htok⟩
      obtain ⟨Lc, hLtok⟩ := (hubTok_item_iff K hs hS hd).mp (chain_far_near K hs hS hd hfar)
      obtain ⟨pre₂, mid, post₂, Rc₂, e₂⟩ := hubTok_nearFar κ P' Lc hLtok
      have e₂' : r.hubTok x = (pre₂ ++ (CTok.item ⟨κ, some false, P'⟩, Lc) :: mid) ++
          (CTok.item ⟨κ, some true, P'⟩, Rc₂) :: post₂ := by simp [e₂]
      obtain ⟨hpre, -, -⟩ := hubTok_pos_unique hs hS hd e e₂'
      have hlt : pre₂.length < n := by rw [← hn, hpre]; simp
      obtain ⟨S', Rc, hR, hctx, wS', -⟩ := (hubTok_pairs Cat hs hS hd).1 κ P' Lc hLtok
      have hRc : Rc = Ch := cvChunk_inj K hs hS hd hR htok
      obtain ⟨hLl, hRl, hLb, hRb⟩ := hctx
      set nR := atomsFlen Cat ws S' with hnR
      have hP'l : P' < ws.length := chain_node_lt K hs hS hd htok
      have hIL : Record.itemLen Cat (r.clearVertex x) P' = nR := by
        rw [← hubTok_flen Cat K hs hS hd hLtok, hLl]
      have hpl : plusLen Cat ws P' = nR := by
        rw [← hIL, Record.itemLen, Record.clearVertex_program hd, flatW_word_length Cat ws hP'l]
      have hkF : (off, rev) ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws P', false) :=
        (hubTok_occs Cat K hF hs hS hd htok hq _).mpr hk
      have hb2 : off + plusLen Cat ws q ≤ plusLen Cat ws P' := plusOcc_bound Cat hkF
      set kdN : ℕ × Bool := (nR - off - L, !rev) with hkdN
      have hkN : kdN ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws P', true) := by
        rw [portOccs_true_eq]
        exact List.mem_map.mpr ⟨(off, rev), hkF, by rw [hkdN, ← hpl, ← hL0]⟩
      have hBN := chain_block_of Cat K hs hS hd hF hS' hLtok hq ((hubTok_occs Cat K hF hs hS hd hLtok hq kdN).mp hkN)
      have hstep : Record.WStep Cat K (r.clearVertex x) q
          (.side (⟨κ, some false, P'⟩ : RItem).key (⟨κ, some false, P'⟩ : RItem).sideCode kdN.1 kdN.2)
          (.side (⟨κ, some true, P'⟩ : RItem).key (⟨κ, some true, P'⟩ : RItem).sideCode off rev) := by
        show ∀ p < Record.itemLen Cat (r.clearVertex x) q, Record.WJoin Cat K (r.clearVertex x)
          (Record.wLetter Cat (r.clearVertex x) q (.side κ 0 kdN.1 kdN.2) p)
          (Record.wLetter Cat (r.clearVertex x) q (.side κ 1 off rev) p)
        intro p hp
        rw [cv_itemLen Cat hd] at hp
        rw [wLetter_side, wLetter_side, cv_itemLen Cat hd]
        have hk' : occPos L kdN p < Record.itemLen Cat (r.clearVertex x) P' := by
          rw [hIL, hkdN]; unfold occPos; cases rev <;> simp <;> omega
        have j := cvNew_cross_join Cat K hs hS hd hLtok hk'
        have ha : Record.itemLen Cat (r.clearVertex x) P' - 1 - occPos L kdN p = occPos L (off, rev) p := by
          rw [hIL, hkdN]; unfold occPos; cases rev <;> simp <;> omega
        rw [ha] at j
        exact j
      have hrel : Record.WChainLinked Cat K (r.clearVertex x) q
          (.side (⟨κ, some false, P'⟩ : RItem).key (⟨κ, some false, P'⟩ : RItem).sideCode kdN.1 kdN.2)
          (.side (⟨κ, some true, P'⟩ : RItem).key (⟨κ, some true, P'⟩ : RItem).sideCode off rev) :=
        Relation.EqvGen.rel _ _ ⟨hBN, hB, hstep⟩
      have l₁ := IH pre₂.length hlt pre₂ ⟨κ, some false, P'⟩ Lc (mid ++ (CTok.item ⟨κ, some true, P'⟩, Rc₂) :: post₂)
        (by rw [e₂]; simp) rfl kdN.1 kdN.2 hBN
      have hcong := chain_back_congr Cat K hs hS hd hF hS' hLtok htok hq hL hBN hB (fun p hp => by
        have hm : occPos L kdN p < nR := by rw [hkdN]; unfold occPos; cases rev <;> simp <;> omega
        obtain ⟨a, b, ha, hb, hrel'⟩ := hRb (occPos L kdN p) hm
        have hpos : nR - 1 - occPos L kdN p = occPos L (off, rev) p := by
          rw [hkdN]; unfold occPos; cases rev <;> simp <;> omega
        rw [hpos, hRc] at hb
        obtain ⟨b', hb', hnb⟩ := hnearB p hp
        have hbb : b = b' := Option.some.inj (hb.symm.trans hb')
        subst hbb
        have hab := oldRel_near hrel' hnb
        rw [hLb _ hm, ha, hb', hab])
      rw [hcong]
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hrel) l₁

end Hub


end SymPlGH.Paper.Section14Record
