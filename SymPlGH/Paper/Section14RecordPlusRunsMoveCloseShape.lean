module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseExpansion
public import SymPlGH.Paper.Section14RecordMoveM2InvCup
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceNodes
public import SymPlGH.Paper.Section14RecordPlusRunsLegLengths
public import SymPlGH.Paper.Section14RecordMoveM2RunCuts

/-!
# The shape of the closed content (proof of Lemma 14.8)

The content of the face of `ra` after the cups is the last cup of the chain, placed on the content before it
(`m2Core_getElem_first`): its expansion is the earlier expansion followed by the cup of the last piece between the
identities on the ports before and after it (`plusFrom_placeCup`). The closing cuts its target after the letters of
the old items and all the pieces (`m2CloseAt`), that is just after the first half of the last cup; the closed
letters are the second half of that cup and the items after it up to `2 |Y|` letters. So the old content has the
shape that the closing needs (`Record.CloseHyp.shape_of_core`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem ports_appendC (ws : WordProgram) (l₁ l₂ : List Item) :
    Cat.ports ws (l₁ ++ l₂) = Cat.ports ws l₁ ++ Cat.ports ws l₂ := by
  simp [PlusCatalogue.ports]

theorem pLen_portsC {ws : WordProgram} (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    Cat.pLen ws (Cat.ports ws l) = (Cat.flatW (itemsWord ws l)).length := by
  rw [← PlusCatalogue.length_pw, Cat.pw_ports ws l hl, List.length_map]

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ : ℕ} (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀)
  {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
  (hsome : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x)
include H U hsome

/-- **The closed content has the shape of a closing**: it is the last cup of the chain on the content of the face of
`ra`, cut by the closing just after the first half of that cup. -/
theorem shape_of_core_node {v : Record} {d : ℕ} (hcore : m2Core v d = some r₁) (hpn : v.m2Pn d ≠ [])
    (htop : top = v.m2CupTop d) (hc₀ : c₀ = v.m2CloseAt d) (hy : y = (v.m2Wy d).2)
    (hYn : nodesLetters r₁.program (v.m2Pn d) = (r₁.program.word y).length) :
    ∃ (x' : CExpr P.R.signature) (A' M : List (ℕ × Bool)) (q : ℕ), q < r₁.program.length ∧
      (∃ a n, r₁.exprs[top]? = some (.placeCup q a n)) ∧
      H.Xr = .comp x' (Cat.cupStepM H.r'.program A' (Cat.flatAddr H.r'.program q, false) (M ++ H.pB ee)) ∧
      H.pA cc = A' ++ [(Cat.flatAddr H.r'.program q, false)] ∧
      Cat.pLen H.r'.program M + Cat.plen H.r'.program (Cat.flatAddr H.r'.program q, false) =
        2 * Cat.plen H.r'.program H.pY := by
  have hLp : 0 < (v.m2Pn d).length := List.length_pos_iff.mpr hpn
  set k := (v.m2Pn d).length - 1 with hk_def
  have hk : k < (v.m2Pn d).length := by omega
  obtain ⟨hi, he⟩ := m2Core_getElem_first hcore k hk
  have htk : top = v.exprs.length + k := by
    rw [htop]; unfold Record.m2CupTop cupChainTop; rw [if_neg hpn]; omega
  set a := if k = 0 then (v.m2CupFace d).2.2 else v.exprs.length + k - 1 with ha_def
  set ck := v.m2Pos d + nodesLetters r₁.program ((v.m2Pn d).take k) with hck
  set pk := (v.m2Pn d)[k] with hpk
  have hlegs := U.legs
  rw [htk] at hlegs
  have ha : a < v.exprs.length + k := by
    by_contra hna
    have h0 := exprLegs_eq K r₁ _ hi
    rw [he] at h0
    simp only [ENode.legs, if_neg hna, Option.bind_none] at h0
    rw [hlegs] at h0; cases h0
  have hL := exprLegs_placeCup_at (K := K) hi he ha
  rw [hlegs] at hL
  obtain ⟨la, hla, hL⟩ := Option.bind_eq_some_iff.mp hL.symm
  obtain ⟨cP, hcP, hT⟩ := Option.map_eq_some_iff.mp hL
  simp only [Prod.mk.injEq] at hT
  obtain ⟨-, hT⟩ := hT
  -- the expansion of the closed content
  obtain ⟨x, hx⟩ := hsome
  rw [htk] at hx
  have key := PlusCatalogue.plusFrom_placeCup (Cat := Cat) (ws := r₁.program) (Cat.legTag r₁.program) K
    (r₁.exprLegs K) r₁.exprs hi he ha
  rw [key, hla] at hx
  obtain ⟨xp, hxp, hx⟩ := Option.bind_eq_some_iff.mp hx
  simp only [Option.bind_some, hcP, Option.map_some, Option.some.injEq] at hx
  have htag : Record.nodeTagged Cat K r₁ top = .comp xp
      (Cat.cupStepM r₁.program (Cat.ports r₁.program cP.1) (Cat.flatAddr r₁.program pk, false)
        (Cat.ports r₁.program cP.2)) := by
    unfold Record.nodeTagged; rw [htk, key, hxp, hla]; simp [hcP]
  -- the items of the target
  have hon : ∀ it ∈ T, it.InProgram r₁.program := H.itemsOn_T U
  have hne : ∀ it ∈ T, it.word r₁.program ≠ [] := items_word_ne H.core U.legs
  have hTe : T = cP.1 ++ [Item.node pk false] ++ (Item.node pk true :: cP.2) := by rw [← hT]; simp
  have hon₁ : ∀ it ∈ cP.1, it.InProgram r₁.program := fun it hit => hon it (by rw [hTe]; simp [hit])
  have hon₂ : ∀ it ∈ cP.2, it.InProgram r₁.program := fun it hit => hon it (by rw [hTe]; simp [hit])
  have hpkl : pk < r₁.program.length := hon (.node pk false) (by rw [hTe]; simp)
  -- the cut of the closing
  obtain ⟨-, hcl⟩ := splitItems_spec _ _ _ _ hcP
  have hprog : r₁.program = (v.m2Nf d).2.1.1 := m2Core_program_eq hcore
  have hc₀' : c₀ = (itemsWord r₁.program (cP.1 ++ [Item.node pk false])).length := by
    rw [hc₀]
    unfold Record.m2CloseAt
    have e1 : (itemsWord r₁.program (cP.1 ++ [Item.node pk false])).length =
        ck + (r₁.program.word pk).length := by
      simp [itemsWord, Item.word] at hcl ⊢; omega
    have e3 : nodesLetters r₁.program (v.m2Pn d) =
        nodesLetters r₁.program ((v.m2Pn d).take k) + (r₁.program.word pk).length := by
      conv_lhs => rw [← List.take_of_length_le (show (v.m2Pn d).length ≤ k + 1 by omega)]
      simp only [nodesLetters]
      rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hk]
      simp [hpk]
    rw [e1, hck, ← hprog, ← hy, ← hYn, e3]; omega
  have hcc : cc = (cP.1 ++ [Item.node pk false], Item.node pk true :: cP.2) := by
    have h1 := U.cut₁
    rw [hc₀', hTe] at h1
    rw [splitItems_of_append _ _ _ (fun it hit => hne it (by rw [hTe]; exact List.mem_append_left _ hit))] at h1
    exact (Option.some.inj h1).symm
  -- the closed letters
  obtain ⟨hee, hel⟩ := splitItems_spec' _ _ _ _ U.cut₂
  rw [hcc] at hee
  have hy₁ : y < r₁.program.length := H.hy
  have hYne : r₁.program.word y ≠ [] := H.core.wordsNonempty y hy₁
  have hYpos : 0 < (r₁.program.word y).length := List.length_pos_iff.mpr hYne
  obtain ⟨e1', he1, hcP2⟩ : ∃ e1', ee.1 = Item.node pk true :: e1' ∧ cP.2 = e1' ++ ee.2 := by
    rcases List.cons_eq_append_iff.mp hee with ⟨h0, -⟩ | ⟨a', h1, h2⟩
    · rw [h0] at hel; simp only [itemsWord, List.flatMap_nil, List.length_nil] at hel; omega
    · exact ⟨a', h1, h2⟩
  -- the renaming
  have hE := progExt_of_extends Cat H.cat H.core.backward H.extends'
  have hon₂' : ∀ it ∈ e1', it.InProgram r₁.program := fun it hit => hon₂ it (by rw [hcP2]; simp [hit])
  have hQ : renameP (extRen Cat r₁ H.r') (Cat.cupStepM r₁.program (Cat.ports r₁.program cP.1)
      (Cat.flatAddr r₁.program pk, false) (Cat.ports r₁.program cP.2)) =
      Cat.cupStepM H.r'.program (Cat.ports H.r'.program cP.1) (Cat.flatAddr H.r'.program pk, false)
        (Cat.ports H.r'.program cP.2) := by
    rw [PlusCatalogue.ports_ren hE _ hon₁, PlusCatalogue.ports_ren hE _ hon₂]
    unfold PlusCatalogue.cupStepM
    simp only [renameP]
    rw [← PlusCatalogue.idPorts_ren Cat hE.flat _ (PlusCatalogue.ports_low _ hon₁),
      ← PlusCatalogue.idPorts_ren Cat hE.flat _ (PlusCatalogue.ports_low _ hon₂)]
    simp [renamePort, extRen, PlusCatalogue.plusRen_flatAddr _ hE.flat pk hpkl]
  refine ⟨renameP (extRen Cat r₁ H.r') xp, Cat.ports H.r'.program cP.1, Cat.ports H.r'.program e1',
    pk, hpkl, ⟨a, ck, by rw [htk, List.getElem?_eq_getElem hi, he]⟩, ?_, ?_, ?_⟩
  · show renameP (extRen Cat r₁ H.r') (Record.nodeTagged Cat K r₀ top) = _
    rw [H.tagged0, htag]
    show CExpr.comp _ (renameP _ _) = _
    rw [hQ, hcP2, ports_appendC]
  · show Cat.ports H.r'.program cc.1 = _
    rw [hcc, ports_appendC]
    simp [PlusCatalogue.ports, PlusCatalogue.itemPorts]
  · -- the lengths
    have hw := U.word
    rw [he1] at hw
    have hl := congrArg (fun w => (Cat.flatW w).length) hw
    simp only [itemsWord, List.flatMap_cons, Item.word] at hl
    have hlen1 : ∀ w₁ w₂ : Word, (Cat.flatW (w₁ ++ w₂)).length = (Cat.flatW w₁).length + (Cat.flatW w₂).length := by
      intro w₁ w₂; simp [PlusCatalogue.flatW]
    rw [hlen1, hlen1, length_flatW_dualWord, length_flatW_dualWord] at hl
    have hon₂'' : ∀ it ∈ e1', it.InProgram H.r'.program := fun it hit => by
      have := hon₂' it hit
      rw [H.progC]
      cases it with
      | node i b => simp only [Item.InProgram, List.length_append] at this ⊢; omega
      | wire a => trivial
    have hw' : itemsWord H.r'.program e1' = itemsWord r₁.program e1' := by
      rw [H.progC]; exact itemsWord_append_prog _ _ _ hon₂'
    have g1 : Cat.pLen H.r'.program (Cat.ports H.r'.program e1') =
        (Cat.flatW (itemsWord r₁.program e1')).length := by rw [pLen_portsC _ hon₂'', hw']
    have g2 : Cat.plen H.r'.program (Cat.flatAddr H.r'.program pk, false) =
        (Cat.flatW (r₁.program.word pk)).length := by
      unfold PlusCatalogue.plen
      rw [portWordAt_length, Cat.word_flatAddr _ _ (by rw [H.progC]; simp; omega), H.progC,
        WordProgram.word_append _ _ hpkl]
      rfl
    have g3 : Cat.plen H.r'.program H.pY = (Cat.flatW (r₁.program.word y)).length := by
      rw [H.plen_pY]; unfold Record.itemLen; rw [← H.stub.program]
    rw [g1, g2, g3]
    simp only [itemsWord]
    omega

theorem shape_of_core {v : Record} {d : ℕ} (hcore : m2Core v d = some r₁) (hpn : v.m2Pn d ≠ [])
    (htop : top = v.m2CupTop d) (hc₀ : c₀ = v.m2CloseAt d) (hy : y = (v.m2Wy d).2)
    (hYn : nodesLetters r₁.program (v.m2Pn d) = (r₁.program.word y).length) : H.Shape cc ee := by
  obtain ⟨x', A', M, q, -, -, h1, h2, h3⟩ := H.shape_of_core_node U hsome hcore hpn htop hc₀ hy hYn
  exact ⟨x', A', M, _, h1, h2, h3⟩

end Record.CloseHyp

end SymPlGH.Paper.Section14Record
