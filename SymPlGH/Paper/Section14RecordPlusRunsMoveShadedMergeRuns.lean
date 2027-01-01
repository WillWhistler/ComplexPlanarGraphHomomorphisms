module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeBlocks

/-!
# Two faces merged by a juxtaposition and a row of steps keep the runs (Theorem 14.10, `The diagram`; Lemma 14.23)

An old occurrence moved forward has letters that go back to letters on the runs of its own letters: an occurrence
of one of the two contents goes back to itself (`sbmBack_inh`), an occurrence at a closed side moved to the bend of
its closing goes back, letter by letter, to the letters of the target before the closing at the near side, joined
across the crossing to the side (`Record.MergeRun.cap_letter_back`). So every occurrence of a leaf of the program in
the merged content lies on the run of an old occurrence (`Record.MergeRun.occ`), and the merged record keeps the runs
of the diagram (`Record.MergeRun.plusRunInvW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

set_option hygiene false in
local notation "XB" => Record.nodeTagged Cat K r (Record.faceContent r fB)
set_option hygiene false in
local notation "XD" => Record.nodeTagged Cat K r (Record.faceContent r fD)

/-- **The letters of an inherited occurrence go back to the old letters.** -/
theorem sbmBack_inh {ws : WordProgram} {fB fD : ℕ} {xB xD : CExpr P.R.signature} {ss : List MgStep} (hne : fB ≠ fD)
    {fx : ℕ} (hfx : fx = fB ∨ fx = fD) {Q : ℕ} {X : OccBlock}
    (hX : OccAt (Cat.plusProgram ws) (if fx = fB then xB else xD) Q X) (p : ℕ) :
    sbmBack Cat ws fB fD xB xD ss (blockLetter (Cat.plusProgram ws) Q (sbmInhB Cat ws fB xB ss fx X) p) =
      .content fx (blockLetter (Cat.plusProgram ws) Q X p) := by
  have hl := occAt_leaf_lt_count hX
  set u := blockLetter (Cat.plusProgram ws) Q X p with hu
  have hu1 : u.1 = X.leaf := rfl
  unfold sbmBack sbmInhB
  rw [blockLetter_shiftB]
  rcases hfx with rfl | rfl
  · simp only [if_true] at hX hl ⊢
    simp only [Function.comp_apply]
    rw [mgRunBack_shift ss _ (show u.1 < leafCount (.tensor xB xD) by
      rw [hu1]; simp only [leafCount]; omega)]
    unfold sbmBase
    rw [if_pos (by rw [hu1]; exact hl)]
  · simp only [Ne.symm hne, if_false] at hX hl ⊢
    simp only [Function.comp_apply]
    rw [blockLetter_shiftB, mgRunBack_shift ss _ (show (shiftL (leafCount xB) u).1 < leafCount (.tensor xB xD) by
      simp only [shiftL, leafCount]; rw [hu1]; omega)]
    unfold sbmBase
    rw [if_neg (by simp only [shiftL]; omega)]
    simp [unshiftL, shiftL]

section Back

variable {r R : Record} {fB fD mF n₀ : ℕ} {ss : List MgStep} {WB WD : List (ℕ × Bool)}
  (h : Record.MergeRun Cat K r R fB fD mF ss WB WD) (ho : Record.MergeRunOccs Cat K r R fB fD mF ss n₀ WB WD)
include h ho

/-- **The letters at a bend of a closed side go back to the side.** -/
theorem Record.MergeRun.cap_letter_back {q : ℕ} (hq : q < r.program.length) (hn : 0 < Record.itemLen Cat r q)
    {κ c off : ℕ} {rev : Bool} (hg : mgRunGone ss κ) (hS : Record.WBlockAt Cat K r q (.side κ c off rev)) {p : ℕ}
    (hp : p < Record.itemLen Cat r q) :
    Record.WLinked Cat K r (.side κ c (occPos (Record.itemLen Cat r q) (off, rev) p))
      (sbmBack Cat r.program fB fD XB XD ss (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Record.sbmCap Cat r ss (.tensor XB XD) q κ c off rev) p)) := by
  have hqn : ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length = Record.itemLen Cat r q := by
    rw [Cat.word_flatAddr _ _ hq]; rfl
  set Z₀ := Record.facePairs Cat K r fB ++ Record.facePairs Cat K r fD with hZ₀
  set E₀ : CExpr P.R.signature := .tensor XB XD with hE₀
  obtain ⟨ss₁, s, ss₂, hss, ⟨⟨t, ht⟩, hκ⟩, hfirst⟩ := mgRunGone_first hg
  have hsm : s ∈ ss := by rw [hss]; simp
  obtain ⟨hcr, -⟩ := ho.closes s hsm t ht
  rw [hκ] at hcr
  have hside : Record.SideOcc Cat r q κ c (off, rev) := (wBlockAt_side_iff Cat K r q κ c off rev).mp hS
  have hkey : ∀ p', ((κ, p') ∈ Record.crossingItems r ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r) → p' = s.node := by
    rintro p' (h1 | ⟨d, h1⟩)
    · exact ho.hcu _ _ _ h1 hcr
    · exact (ho.hdisj _ _ _ _ hcr h1).elim
  have hc : c = 0 ∨ c = 1 := by
    rcases hside.1 with ⟨p', hp', hc2⟩ | ⟨p', d, hp', -⟩
    · omega
    · exact (ho.hdisj _ _ _ _ hcr hp').elim
  obtain ⟨-, p', hp', hsd⟩ := hside
  rw [hkey p' hp'] at hsd
  have hp₀l := ho.hcl _ _ hcr
  have hle := occ_le Cat r.program hsd
  have hqq : Cat.qLen r.program (Cat.flatAddr r.program q) = Record.itemLen Cat r q := (itemLen_eq_qLen hq).symm
  rw [plen_flatAddr_itemLen hp₀l, hqq] at hle
  have hop : occPos (Record.itemLen Cat r q) (off, rev) p < Record.itemLen Cat r s.node := by
    unfold occPos; split <;> simp at hle ⊢ <;> omega
  -- the closing step
  have hfa := h.fits
  rw [hss] at hfa
  obtain ⟨hf₁, hf₂⟩ := mgRunFits_append hfa
  have hra := h.regions
  rw [hss] at hra
  obtain ⟨-, hr₂⟩ := mgRunRegions_append hra
  obtain ⟨X₁, X₂, -, hS₀, hA, hm⟩ := hr₂.1 t ht
  rw [hκ] at hS₀ hm
  set x₁ := mgRunE Cat r.program ss₁ E₀ with hx₁
  set Zr := (mgRunL Cat r.program ss₁ Z₀).rotate (Cat.rotOLen r.program s.rot) with hZr
  have hS₀' : Zr.map Prod.fst =
      Record.itemSlots Cat r (X₁ ++ ⟨κ, some false, s.node⟩ :: ⟨κ, some true, s.node⟩ :: X₂) := by
    rw [hZr, List.map_rotate, mgRunL_map]; exact hS₀
  obtain ⟨A, y, Bp⟩ := t
  simp only at hA hm
  have h2m : (Record.itemSlots Cat r [⟨κ, some false, s.node⟩, ⟨κ, some true, s.node⟩]).length =
      Record.itemLen Cat r s.node + Record.itemLen Cat r s.node := by simp [Record.itemSlots]
  have hyl : Cat.plen r.program y = Record.itemLen Cat r s.node := by omega
  -- the target before the closing, carried back
  set β₁ : ℕ × ℕ → WPos := sbmBase fB fD XB ∘ mgRunBack Cat r.program ss₁ E₀ ∘ Cat.rotOBack r.program s.rot x₁
    with hβ₁
  have hT₁ : (tgtL (Cat.plusProgram r.program) (Cat.rotO r.program s.rot x₁) 0).map β₁ = Zr.map Prod.snd := by
    have hs₁ := mgRun_stepState h.state0 hf₁
    have e0 := mgRun_tgt (β := sbmBase fB fD XB) h.state0 hf₁
    rw [h.tgt0] at e0
    have e1 := tgtL_rotO_back' (β := sbmBase fB fD XB ∘ mgRunBack Cat r.program ss₁ E₀) hs₁ hf₂.1.1
    rw [e0] at e1
    rw [hZr, List.map_rotate, mgRunL_map]
    exact e1
  have ecap : Record.sbmCap Cat r ss E₀ q κ c off rev = shiftB (mgRunShift Cat r.program ss₂)
      (capBlock (Cat := Cat) (ws := r.program) (Cat.rotO r.program s.rot x₁) A
        (capBend (Record.itemLen Cat r s.node) (Record.itemLen Cat r q) c nearSide (off, rev))) := by
    rw [hss, sbmCap_append hfirst, sbmCap_closes ht hκ]
  rw [ecap]
  set kd' := capBend (Record.itemLen Cat r s.node) (Record.itemLen Cat r q) c nearSide (off, rev) with hkd'
  set k := occPos (Record.itemLen Cat r q) kd' p with hkdef
  have hk : k < Record.itemLen Cat r s.node := by
    rw [hkdef, hkd']
    rcases hc with rfl | rfl
    · simp only [capBend, nearSide, if_true]
      unfold occPos at hop ⊢; cases rev <;> simp at hop ⊢ <;> omega
    · simp only [capBend, nearSide, show (1 : ℕ) ≠ 0 by omega, if_false]; exact hop
  set j := Cat.pLen r.program A + (Record.itemLen Cat r s.node - 1 - k) with hj
  have hjs : (Zr.map Prod.fst)[j]? = some (κ, nearSide, Record.itemLen Cat r s.node - 1 - k) := by
    rw [hS₀', hj, hA]
    exact itemSlots_getElem?_of_split Cat r X₁ ⟨κ, some false, s.node⟩ _ (by simp only; omega)
  have hjl : j < Zr.length := by
    have := (List.getElem?_eq_some_iff.mp hjs).1
    rwa [List.length_map] at this
  obtain ⟨z, hz⟩ : ∃ z, Zr[j]? = some z := ⟨_, List.getElem?_eq_getElem hjl⟩
  have hz1 : z.1 = (κ, nearSide, Record.itemLen Cat r s.node - 1 - k) := by
    rw [List.getElem?_map, hz] at hjs; exact Option.some.inj hjs
  have hz2 : (Zr.map Prod.snd)[j]? = some z.2 := by rw [List.getElem?_map, hz]; rfl
  have hback : sbmBack Cat r.program fB fD XB XD ss (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (shiftB (mgRunShift Cat r.program ss₂) (capBlock (Cat := Cat) (ws := r.program) (Cat.rotO r.program s.rot x₁) A kd')) p) =
      z.2 := by
    have hlc : leafCount (s.exp Cat r.program x₁) =
        leafCount (Cat.rotO r.program s.rot x₁) + leafCount (Cat.capStepM r.program A y Bp) := by
      unfold MgStep.exp; rw [ht]; rfl
    have hcap : leafCount (Cat.capStepM r.program A y Bp) = leafCount (Cat.idPorts r.program A) + 1 +
        leafCount (Cat.idPorts r.program Bp) := by
      simp [PlusCatalogue.capStepM, leafCount, PlusCatalogue.capPorts]; omega
    have hb : blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (shiftB (mgRunShift Cat r.program ss₂) (capBlock (Cat := Cat) (ws := r.program) (Cat.rotO r.program s.rot x₁) A kd')) p =
        shiftL (mgRunShift Cat r.program ss₂) (leafCount (Cat.rotO r.program s.rot x₁) +
          leafCount (Cat.idPorts r.program A), k) := by
      simp only [blockLetter, capBlock, shiftB, shiftL, hkdef, occPos, hqn, Nat.zero_add]
    rw [hb]
    have e0 : sbmBack Cat r.program fB fD XB XD ss = β₁ ∘ Cat.closeBack r.program (Cat.rotO r.program s.rot x₁) A y Bp ∘
        mgRunBack Cat r.program ss₂ (s.exp Cat r.program x₁) := by
      unfold sbmBack
      rw [hss, mgRunBack_append]
      show _ = _
      have : mgRunBack Cat r.program (s :: ss₂) x₁ = s.back Cat r.program x₁ ∘ mgRunBack Cat r.program ss₂ (s.exp Cat r.program x₁) := rfl
      rw [this]
      unfold MgStep.back
      rw [ht]
      rfl
    rw [e0]
    simp only [Function.comp_apply]
    rw [mgRunBack_shift ss₂ _ (by simp only; rw [hlc, hcap]; omega)]
    have c1 : ¬ (leafCount (Cat.rotO r.program s.rot x₁) + leafCount (Cat.idPorts r.program A) <
        leafCount (Cat.rotO r.program s.rot x₁)) := by omega
    have c2 : ¬ (leafCount (Cat.rotO r.program s.rot x₁) + leafCount (Cat.idPorts r.program A) <
        leafCount (Cat.rotO r.program s.rot x₁) + leafCount (Cat.idPorts r.program A)) := lt_irrefl _
    simp only [PlusCatalogue.closeBack, PlusCatalogue.closePos, c1, c2, ↓reduceIte, hyl]
    exact getD_map_of hT₁ _ hz2
  rw [hback]
  have hzm : z ∈ Z₀ := mem_mgRunL (List.mem_rotate.mp (List.mem_of_getElem? hz))
  have hl := h.pairs_linked hzm
  rw [hz1] at hl
  simp only at hl
  rcases hc with rfl | rfl
  · have hk1 : Record.itemLen Cat r s.node - 1 - k = occPos (Record.itemLen Cat r q) (off, rev) p := by
      rw [hkdef, hkd']
      simp only [capBend, nearSide, if_true]
      unfold occPos at hop ⊢; cases rev <;> simp at hop ⊢ <;> omega
    rw [← hk1]; exact hl
  · have hk0 : k = occPos (Record.itemLen Cat r q) (off, rev) p := by
      rw [hkdef, hkd']; simp [capBend, nearSide]
    have := cut_linked_sides hcr rfl (show Record.itemLen Cat r s.node - 1 - k < Record.itemLen Cat r s.node by omega) hl
      (show Record.WLinked Cat K r (.side κ 1 (Record.itemLen Cat r s.node - 1 - (Record.itemLen Cat r s.node - 1 - k)))
        (.side κ 1 (occPos (Record.itemLen Cat r q) (off, rev) p)) by
        rw [show Record.itemLen Cat r s.node - 1 - (Record.itemLen Cat r s.node - 1 - k) = k by omega, hk0]
        exact Relation.EqvGen.refl _)
    exact Relation.EqvGen.symm _ _ this

variable {φ : ℕ → ℕ} {δ : WPos → ℕ × ℕ} {Rel : WPos → WPos → Prop} {G : ℕ → ℕ → ℕ → WPos}
  (hf : Record.FaceMerge Cat K r R fB fD mF φ (mgRunGone ss) (sbmBack Cat r.program fB fD XB XD ss) δ Rel G)
include hf

/-- **The letters of an old occurrence moved forward go back to its letters.** -/
theorem Record.MergeRun.fwdB_letter_back {q : ℕ} (hq : q < r.program.length) (hn : 0 < Record.itemLen Cat r q)
    {B₀ : WBlock} (hB₀ : Record.WBlockAt Cat K r q B₀) {p : ℕ} (hp : p < Record.itemLen Cat r q) :
    Record.WLinked Cat K r (Record.mergeBackW mF φ (sbmBack Cat r.program fB fD XB XD ss)
      (Record.wLetter Cat R q ((Record.mergeFwdB R fB fD mF φ (mgRunGone ss) (sbmInhB Cat r.program fB XB ss)
        (Record.sbmCap Cat r ss (.tensor XB XD)) q) B₀) p))
      (Record.wLetter Cat r q B₀ p) := by
  cases B₀ with
  | content fx X =>
    by_cases hBD : fx = fB ∨ fx = fD
    · rw [hf.fwdB_merged hBD]
      simp only [Record.wLetter, h.prog]
      rw [hf.back_mF]
      have hX : OccAt (Cat.plusProgram r.program) (if fx = fB then XB else XD) (Cat.flatAddr r.program q) X := by
        rcases hBD with rfl | rfl
        · simpa using hB₀.2
        · simpa [Ne.symm h.fB_ne] using hB₀.2
      rw [sbmBack_inh h.fB_ne hBD hX p]
      exact Relation.EqvGen.refl _
    · rw [not_or] at hBD
      rw [hf.fwdB_other hBD.1 hBD.2]
      simp only [Record.wLetter, h.prog]
      rw [hf.back_other (hf.inv_ne hB₀.1 hBD.1 hBD.2), (hf.inv_spec hB₀.1 hBD.2).2]
      exact Relation.EqvGen.refl _
  | side κ c off rev =>
    by_cases hg : mgRunGone ss κ
    · rw [hf.fwdB_gone hg]
      simp only [Record.wLetter, h.prog]
      rw [hf.back_mF]
      exact Relation.EqvGen.symm _ _ (h.cap_letter_back ho hq hn hg hB₀ hp)
    · rw [hf.fwdB_kept hg]
      simp only [Record.wLetter, hf.itemLen_eq]
      exact Relation.EqvGen.refl _

/-- **Every occurrence of a leaf of the program in the merged content lies on the run of an old occurrence.** -/
theorem Record.MergeRun.occ (hc : Record.WRibbonsChain Cat K R) :
    ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → ∀ (p : ℕ) (u : ℕ × ℕ),
      OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R mF))
        (Cat.flatAddr r.program q) p u →
      ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y (sbmBack Cat r.program fB fD XB XD ss u) := by
  intro q ⟨c, o, hlet⟩ p u hu
  have hql : q < r.program.length := by
    by_contra hge
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hlet
    cases hlet
  obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff _ _ _ _ _).mp hu
  rw [Cat.word_flatAddr _ _ hql] at hp
  have hp' : p < Record.itemLen Cat r q := hp
  have hn : 0 < Record.itemLen Cat r q := by omega
  by_cases hq0 : q < n₀
  · obtain ⟨B₀, hB₀, hch⟩ := h.mergedBack ho φ hq0 hn hB
    have hqR : q < R.program.length := by rw [h.prog]; exact hql
    have hpR : p < Record.itemLen Cat R q := by rw [hf.itemLen_eq]; exact hp'
    have l1 := link_of_wChain Cat K hqR hpR hch
    have l2 := hf.linked_back l1
    have e : Record.mergeBackW mF φ (sbmBack Cat r.program fB fD XB XD ss) (Record.wLetter Cat R q (.content mF B) p) =
        sbmBack Cat r.program fB fD XB XD ss (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p) := by
      simp only [Record.wLetter, h.prog]; exact hf.back_mF _
    rw [e] at l2
    refine ⟨_, wOcc_of_wBlockAt Cat K hql hB₀ hp', ?_⟩
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h.fwdB_letter_back ho hf hql hn hB₀ hp'))
      (Relation.EqvGen.symm _ _ l2)
  · exfalso
    exact ho.newLetter q (by omega) hql c o hlet

/-- **Two faces merged into one by a juxtaposition and a row of steps keep the runs of the diagram.** -/
theorem Record.MergeRun.plusRunInvW
    (hnew : ∀ q, n₀ ≤ q → q < R.program.length → ¬ Record.SharedLeaf K R q → (∃ p x, Record.WOcc Cat K R q p x) →
      ∀ B B', Record.WBlockAt Cat K R q B → Record.WBlockAt Cat K R q B' → Record.WChainLinked Cat K R q B B')
    (hr : PlusRunInvW Cat K r) : PlusRunInvW Cat K R := by
  have hb := h.blocks ho φ hnew
  have hc := hf.chains hb hr
  exact hf.plusRunInvW hr hc (h.occ ho hf hc)

end Back

end SymPlGH.Paper.Section14Record
