module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseChains
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCover

/-!
# The closing against the crossing `K₀` keeps the cover of the faces (proof of Lemma 14.8)

Away from the face `f₀` the ports, the readings and the contents are the old ones, renamed (`slotOcc_old`). At the
face `f₀` the target items of the closed content are those of the old content but the closed ones: an occurrence in
a port before the closed letters stands at the same side of the reading, or at the identity of the closing at the
places of the old occurrence of the content (`block_XA`); after the closed letters, the same with the places moved
back by the closed letters (`block_XB`). So the closing keeps the cover of the faces (`Record.CloseHyp.face_cover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ : ℕ} (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀)
include H

theorem plen_ren₀ (p : ℕ × Bool) :
    Cat.plen H.r'.program (renamePort (extRen Cat r₁ H.r') p) = Cat.plen r₀.program p := by
  unfold PlusCatalogue.plen portWordAt renamePort
  simp only [word_progRename H.ren₀]

theorem pLen_ren₀ (ps : List (ℕ × Bool)) :
    Cat.pLen H.r'.program (ps.map (renamePort (extRen Cat r₁ H.r'))) = Cat.pLen r₀.program ps := by
  unfold PlusCatalogue.pLen
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => H.plen_ren₀ p

theorem portOccs_ren₀ {q : ℕ} (hq : q < r₀.program.length) (w : ℕ × Bool) :
    portOccs (Cat.plusProgram H.r'.program) (Cat.flatAddr H.r'.program q) (renamePort (extRen Cat r₁ H.r') w) =
      portOccs (Cat.plusProgram r₀.program) (Cat.flatAddr r₀.program q) w := by
  rw [H.flat_ren hq]; exact portOccs_progRename H.ren₀ _ w

theorem portOccs_new₀ (hNew : Cat.FlatNew) (w : ℕ × Bool) :
    portOccs (Cat.plusProgram H.r'.program) (Cat.flatAddr H.r'.program r₁.program.length)
      (renamePort (extRen Cat r₁ H.r') w) = [] :=
  portOccs_outside H.ren (H.sigma_new hNew) _ _

theorem ports_ren₀ {l : List Item} (hl : ∀ it ∈ l, it.InProgram r₁.program) :
    Cat.ports H.r'.program l = (Cat.ports r₀.program l).map (renamePort (extRen Cat r₁ H.r')) := by
  rw [← H.stub.program]
  exact PlusCatalogue.ports_ren (progExt_of_extends Cat H.cat H.core.backward H.extends') l hl

theorem q_cases {q : ℕ} (hq : q < H.r'.program.length) : q < r₀.program.length ∨ q = r₁.program.length := by
  rw [H.prog0, List.length_append, List.length_singleton] at hq
  rw [H.len0]; omega

end Record.CloseHyp

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
  {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
  (hsome : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x)
  (hRI : RunInv K H.r') {x' : CExpr P.R.signature} {A' M : List (ℕ × Bool)} {pk : ℕ}
  (hX : H.Xr = shX Cat H.r'.program x' A' M (H.pB ee) pk) (hA : H.pA cc = A' ++ [(pk, false)])
  (hM : Cat.pLen H.r'.program M + Cat.plen H.r'.program (pk, false) = 2 * Cat.plen H.r'.program H.pY)
  (hF : Cat.FlatCat) (hNew : Cat.FlatNew)
include H C U hsome hRI hX hA hM hF hNew

theorem sideOcc_close {q κ c : ℕ} {sd : ℕ × Bool} (hq : q < r₀.program.length) (hκ : κ ≠ K₀)
    (h : Record.SideOcc Cat r₀ q κ c sd) : Record.SideOcc Cat H.r' q κ c sd := by
  have := H.fb_block C U hsome hRI hX hA hM hF hq (q := q) (B := .side κ c sd.1 sd.2) h
  simp only [fB, closeFB, hκ, false_and, ite_false] at this
  exact this

omit U hsome hRI hX hA hM hF hNew in
/-- **A slot of a face away from `f₀` with a side occurrence has a key other than `K₀`.** -/
theorem key_old {f : ℕ} (hne : f ≠ f₀) {j κ c k : ℕ} {q : ℕ} {sd : ℕ × Bool}
    (hs : (Record.readingSlots Cat r₀ f)[j]? = some (κ, c, k)) (h : Record.SideOcc Cat r₀ q κ c sd) : κ ≠ K₀ := by
  rintro rfl
  rw [readingSlots_eq] at hs
  have hc := slot_fresh (fun it hit => C.other f hne it (by unfold Record.faceReading at hit; simpa [List.mem_flatten] using hit))
    (List.mem_of_getElem? hs) rfl
  simp only at hc
  rcases h.1 with ⟨p', -, hc'⟩ | ⟨p', d, hp', -⟩
  · omega
  · exact H.stub.noRead p' d hp'

/-- **The cover of a face away from `f₀` is kept**: its ports, reading and content are the old ones, renamed. -/
theorem slotOcc_old {f : ℕ} (hf : f < r₀.faces.length) (hne : f ≠ f₀) {W₀ : List (ℕ × Bool)}
    (h : Record.SlotOcc Cat K r₀ W₀ (Record.readingSlots Cat r₀ f)
      ((tgtL (Cat.plusProgram r₀.program) (Record.nodeTagged Cat K r₀ (Record.faceContent r₀ f)) 0).map (WPos.content f))) :
    Record.SlotOcc Cat K H.r' (W₀.map (renamePort (extRen Cat r₁ H.r'))) (Record.readingSlots Cat H.r' f)
      ((tgtL (Cat.plusProgram H.r'.program) (Record.nodeTagged Cat K H.r' (Record.faceContent H.r' f)) 0).map
        (WPos.content f)) := by
  have hT : tgtL (Cat.plusProgram H.r'.program) (Record.nodeTagged Cat K H.r' (Record.faceContent H.r' f)) 0 =
      tgtL (Cat.plusProgram r₀.program) (Record.nodeTagged Cat K r₀ (Record.faceContent r₀ f)) 0 := by
    rw [H.tagged_old C hf hne]; unfold tgtL; rw [runTgt_progRename H.ren₀]
  rw [hT, H.slots_old C hf hne]
  refine ⟨by rw [H.pLen_ren₀, h.1], h.2.1, fun q hq' hpos L w R hW kd hk => ?_⟩
  obtain ⟨L₀, R₁, rfl, hL, hR⟩ := List.map_eq_append_iff.mp hW
  obtain ⟨w₀, R₀, rfl, hw, hR'⟩ := List.map_eq_cons_iff.mp hR
  subst hL hw hR'
  rcases H.q_cases hq' with hq | rfl
  · rw [H.portOccs_ren₀ hq] at hk
    rw [H.itemLen_eq hq] at hpos ⊢
    rw [H.pLen_ren₀]
    rcases h.2.2 q hq hpos L₀ w₀ R₀ rfl kd hk with ⟨κ, c, sd, hs, hS⟩ | ⟨f', X, hX', hT'⟩
    · have hκ := H.key_old C hne (hS 0 hpos) hs
      exact .inl ⟨κ, c, sd, H.sideOcc_close C U hsome hRI hX hA hM hF hNew hq hκ hs, hS⟩
    · have hf' : f' = f := by
        have := hT' 0 hpos
        rw [List.getElem?_map] at this
        simp only [Record.wLetter] at this
        obtain ⟨z, -, hz⟩ := Option.map_eq_some_iff.mp this
        simp only [WPos.content.injEq] at hz
        exact hz.1.symm
      subst hf'
      have hb := H.fb_block C U hsome hRI hX hA hM hF hq hX'
      simp only [fB, closeFB] at hb
      exact .inr ⟨f', X, hb, fun p hp => by
        rw [H.wLetter_content' C U hsome hRI hX hA hM hF hq]; exact hT' p hp⟩
  · rw [H.portOccs_new₀ hNew] at hk; exact absurd hk List.not_mem_nil

omit U hsome hRI hX hA hM hF hNew in
theorem key_I {l : List RItem} (hl : ∀ it ∈ l, it ∈ I₁ ++ I₂) {j κ c k q : ℕ} {sd : ℕ × Bool}
    (hs : (slotsOf Cat r₀ l)[j]? = some (κ, c, k)) (h : Record.SideOcc Cat r₀ q κ c sd) : κ ≠ K₀ := by
  rintro rfl
  have hc := slot_fresh (fun it hit => C.fresh it (hl it hit)) (List.mem_of_getElem? hs) rfl
  simp only at hc
  rcases h.1 with ⟨p', -, hc'⟩ | ⟨p', d, hp', -⟩
  · omega
  · exact H.stub.noRead p' d hp'

omit H C U hsome hRI hX hA hM hF hNew in
theorem ports_appendCv (ws : WordProgram) (l₁ l₂ : List Item) :
    Cat.ports ws (l₁ ++ l₂) = Cat.ports ws l₁ ++ Cat.ports ws l₂ := by
  simp [PlusCatalogue.ports]

omit H C U hsome hRI hX hA hM hF hNew in
theorem pLen_appendCv (ws : WordProgram) (a b : List (ℕ × Bool)) :
    Cat.pLen ws (a ++ b) = Cat.pLen ws a + Cat.pLen ws b := by
  simp [PlusCatalogue.pLen]

/-- **The cover of the face `f₀` after the closing**: the occurrences in the ports before the closed letters stand
where they stood; those after the closed letters stand where they stood, moved back by the closed letters. -/
theorem slotOcc_f₀
    (h : Record.SlotOcc Cat K r₀ (Cat.ports r₀.program T) (Record.readingSlots Cat r₀ f₀)
      ((tgtL (Cat.plusProgram r₀.program) (Record.nodeTagged Cat K r₀ (Record.faceContent r₀ f₀)) 0).map
        (WPos.content f₀))) :
    Record.SlotOcc Cat K H.r' (Cat.ports H.r'.program (cc.1 ++ ee.2)) (Record.readingSlots Cat H.r' f₀)
      ((tgtL (Cat.plusProgram H.r'.program) (Record.nodeTagged Cat K H.r' (Record.faceContent H.r' f₀)) 0).map
        (WPos.content f₀)) := by
  set ws := H.r'.program with hws
  set ρ := renamePort (extRen Cat r₁ H.r') with hρ
  set A₀ := Cat.ports r₀.program cc.1
  set E₀ := Cat.ports r₀.program ee.1
  set B₀ := Cat.ports r₀.program ee.2
  obtain ⟨hT1, -⟩ := splitItems_spec' _ _ _ _ U.cut₁
  obtain ⟨hT2, -⟩ := splitItems_spec' _ _ _ _ U.cut₂
  have hW₀ : Cat.ports r₀.program T = A₀ ++ (E₀ ++ B₀) := by
    rw [hT1, hT2, ports_appendCv, ports_appendCv]
  have hpA : H.pA cc = A₀.map ρ := H.ports_ren₀ (H.itemsOn_cc U).1
  have hpB : H.pB ee = B₀.map ρ := H.ports_ren₀ (H.itemsOn_ee U).2
  have hports : Cat.ports ws (cc.1 ++ ee.2) = A₀.map ρ ++ B₀.map ρ := by
    rw [ports_appendCv]; rw [← hpA, ← hpB]
  have hla : Cat.pLen r₀.program A₀ = (slotsOf Cat r₀ I₁).length := by
    rw [← H.pLen_ren₀, ← hpA]; exact H.pLen_pA C U hRI
  have hlb : Cat.pLen r₀.program B₀ = (slotsOf Cat r₀ I₂).length := by
    rw [← H.pLen_ren₀, ← hpB]; exact H.pLen_pB C U hRI
  have hS₀ := H.slots₀ C
  have hm := H.plen_pY
  have hle : Cat.pLen r₀.program E₀ = 2 * Record.itemLen Cat r₀ y := by
    have h1 := h.1
    rw [hS₀, hW₀] at h1
    simp only [List.length_append, List.length_map, List.length_range, pLen_appendCv] at h1
    omega
  have htag := H.tagS C U hsome hRI hX hA hM
  have hpl : Cat.pLen ws (A' ++ [(pk, false)]) = (slotsOf Cat r₀ I₁).length := by
    rw [← hA, hpA, H.pLen_ren₀, hla]
  have hf₀ : f₀ < H.r'.faces.length := by rw [H.facesLenC]; exact C.ok
  have hT0 : tgtL (Cat.plusProgram r₀.program) (Record.nodeTagged Cat K r₀ (Record.faceContent r₀ f₀)) 0 =
      tgtL (Cat.plusProgram ws) (shX Cat ws x' A' M (H.pB ee) pk) 0 := by
    rw [H.tag₀ C, ← H.tgtL_Xr, hX]
  rw [hports, H.slots' C, htag]
  refine ⟨?_, ?_, fun q hq' hpos L w R hW kd hk => ?_⟩
  · rw [pLen_appendCv, H.pLen_ren₀, H.pLen_ren₀, hla, hlb]; simp
  · rw [List.length_map, tgtL_close, List.length_append, length_tgtL_idPorts'', length_tgtL_idPorts'', hpl, hpB,
      H.pLen_ren₀, hlb]
    simp
  rw [← List.map_append] at hW
  obtain ⟨L₀, R₁, hsplit, hL, hR⟩ := List.map_eq_append_iff.mp hW
  obtain ⟨w₀, R₀, rfl, hw, hR'⟩ := List.map_eq_cons_iff.mp hR
  subst hL hw hR'
  rcases H.q_cases hq' with hq | rfl
  swap
  · rw [H.portOccs_new₀ hNew] at hk; exact absurd hk List.not_mem_nil
  rw [H.portOccs_ren₀ hq] at hk
  rw [H.itemLen_eq hq] at hpos ⊢
  rw [H.pLen_ren₀]
  have hQ : 0 < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length := by rw [H.lenW hq]; exact hpos
  have hocc : ∀ p < Record.itemLen Cat r₀ q, occPos (Record.itemLen Cat r₀ q) kd p < Cat.plen r₀.program w₀ :=
    fun p hp => occPos_lt_plen hq hk hp
  have hblk : ∀ {X : OccBlock}, Record.WBlockAt Cat K r₀ q (.content f₀ X) →
      OccAt (Cat.plusProgram ws) (shX Cat ws x' A' M (H.pB ee) pk) (Cat.flatAddr ws q) X := by
    intro X hX'
    have := hX'.2; rw [H.tag₀ C, ← H.occAt_Xr hq, hX] at this; exact this
  have hface : ∀ {f' : ℕ} {X : OccBlock} {j : ℕ},
      ((tgtL (Cat.plusProgram r₀.program) (Record.nodeTagged Cat K r₀ (Record.faceContent r₀ f₀)) 0).map
        (WPos.content f₀))[j]? = some (Record.wLetter Cat r₀ q (.content f' X) 0) → f' = f₀ := by
    intro f' X j h'
    rw [List.getElem?_map] at h'
    simp only [Record.wLetter] at h'
    obtain ⟨z, -, hz⟩ := Option.map_eq_some_iff.mp h'
    simp only [WPos.content.injEq] at hz
    exact hz.1.symm
  have hletter : ∀ {X : OccBlock} {j p : ℕ},
      ((tgtL (Cat.plusProgram r₀.program) (Record.nodeTagged Cat K r₀ (Record.faceContent r₀ f₀)) 0).map
        (WPos.content f₀))[j]? = some (Record.wLetter Cat r₀ q (.content f₀ X) p) →
      (tgtL (Cat.plusProgram ws) (shX Cat ws x' A' M (H.pB ee) pk) 0)[j]? =
        some (blockLetter (Cat.plusProgram ws) (Cat.flatAddr ws q) X p) := by
    intro X j p h'
    rw [List.getElem?_map, hT0] at h'
    simp only [Record.wLetter] at h'
    obtain ⟨z, hz1, hz⟩ := Option.map_eq_some_iff.mp h'
    simp only [WPos.content.injEq, true_and] at hz
    rw [hz1, hz, H.blockLetter_ren hq]
  rcases List.append_eq_append_iff.mp hsplit with ⟨a₀, hL₀, hB₀⟩ | ⟨bs, hA₀, hR₀⟩
  · have hW0' : Cat.ports r₀.program T = (A₀ ++ E₀ ++ a₀) ++ w₀ :: R₀ := by rw [hW₀, hB₀]; simp
    have hpb : Cat.pLen r₀.program a₀ + Cat.plen r₀.program w₀ ≤ (slotsOf Cat r₀ I₂).length := by
      rw [← hlb, hB₀, pLen_appendCv]; simp [PlusCatalogue.pLen]
    rw [hL₀, pLen_appendCv, hla]
    rcases h.2.2 q hq hpos (A₀ ++ E₀ ++ a₀) w₀ R₀ hW0' kd hk with ⟨κ, c, sd, hs, hS⟩ | ⟨f', X, hX', hT'⟩
    · have hS2 : ∀ p < Record.itemLen Cat r₀ q, (slotsOf Cat r₀ I₂)[Cat.pLen r₀.program a₀ +
          occPos (Record.itemLen Cat r₀ q) kd p]? = some (κ, c, occPos (Record.itemLen Cat r₀ q) sd p) := by
        intro p hp
        have := hS p hp
        rw [hS₀, pLen_appendCv, pLen_appendCv, hla, hle] at this
        rw [List.getElem?_append_right (by simp; omega)] at this
        simp only [List.length_append, List.length_map, List.length_range] at this
        rw [← this]; congr 1; omega
      have hκ := H.key_I C (l := I₂) (fun it hit => List.mem_append_right _ hit) (hS2 0 hpos) hs
      refine .inl ⟨κ, c, sd, H.sideOcc_close C U hsome hRI hX hA hM hF hNew hq hκ hs, fun p hp => ?_⟩
      rw [List.getElem?_append_right (by have := hocc p hp; omega)]
      rw [← hS2 p hp]; congr 1; omega
    · have hf' := hface (hT' 0 hpos); subst f'
      have hD := hblk hX'
      obtain ⟨E, hE, hEs⟩ := block_XB Cat ws x' A' M pk H.pY hM hD
        (fun p => Cat.pLen r₀.program (A₀ ++ E₀ ++ a₀) + occPos (Record.itemLen Cat r₀ q) kd p) hQ
        (fun p hp => by
          rw [H.lenW hq] at hp
          have hp2 := hocc p hp
          refine ⟨?_, ?_, hletter (hT' p hp)⟩
          · rw [hpl, hm, pLen_appendCv, pLen_appendCv, hla, hle]; omega
          · rw [hpl, hm, pLen_appendCv, pLen_appendCv, hla, hle, hpB, H.pLen_ren₀, hlb]; omega)
      refine .inr ⟨f₀, E, ⟨hf₀, by rw [htag]; exact hE⟩, fun p hp => ?_⟩
      have hp' : p < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length := by rw [H.lenW hq]; exact hp
      rw [List.getElem?_map]
      have h3 := tgt_close_B Cat ws x' A' M pk H.pY (H.pB ee) (Cat.pLen r₀.program a₀ + occPos (Record.itemLen Cat r₀ q) kd p)
      rw [hpl] at h3
      rw [Nat.add_assoc, h3, show (slotsOf Cat r₀ I₁).length + 2 * Cat.plen ws H.pY +
          (Cat.pLen r₀.program a₀ + occPos (Record.itemLen Cat r₀ q) kd p) =
          Cat.pLen r₀.program (A₀ ++ E₀ ++ a₀) + occPos (Record.itemLen Cat r₀ q) kd p by
        rw [hm, pLen_appendCv, pLen_appendCv, hla, hle]; omega, hEs p hp']
      simp only [Option.map_some, Record.wLetter]; rfl
  · rcases bs with _ | ⟨b₀, bs'⟩
    · simp only [List.append_nil, List.nil_append] at hA₀ hR₀
      rw [← hA₀]
      have hW0' : Cat.ports r₀.program T = (A₀ ++ E₀ ++ []) ++ w₀ :: R₀ := by rw [hW₀, ← hR₀]; simp
      have hpb : Cat.plen r₀.program w₀ ≤ (slotsOf Cat r₀ I₂).length := by
        rw [← hlb, ← hR₀]; simp [PlusCatalogue.pLen]
      rcases h.2.2 q hq hpos (A₀ ++ E₀ ++ []) w₀ R₀ hW0' kd hk with ⟨κ, c, sd, hs, hS⟩ | ⟨f', X, hX', hT'⟩
      · have hS2 : ∀ p < Record.itemLen Cat r₀ q, (slotsOf Cat r₀ I₂)[
            occPos (Record.itemLen Cat r₀ q) kd p]? = some (κ, c, occPos (Record.itemLen Cat r₀ q) sd p) := by
          intro p hp
          have := hS p hp
          rw [hS₀, List.append_nil, pLen_appendCv, hla, hle] at this
          rw [List.getElem?_append_right (by simp; omega)] at this
          simp only [List.length_append, List.length_map, List.length_range] at this
          rw [← this]; congr 1; omega
        have hκ := H.key_I C (l := I₂) (fun it hit => List.mem_append_right _ hit) (hS2 0 hpos) hs
        refine .inl ⟨κ, c, sd, H.sideOcc_close C U hsome hRI hX hA hM hF hNew hq hκ hs, fun p hp => ?_⟩
        rw [hla, List.getElem?_append_right (by omega)]
        rw [← hS2 p hp]; congr 1; omega
      · have hf' := hface (hT' 0 hpos); subst f'
        have hD := hblk hX'
        obtain ⟨E, hE, hEs⟩ := block_XB Cat ws x' A' M pk H.pY hM hD
          (fun p => Cat.pLen r₀.program (A₀ ++ E₀ ++ []) + occPos (Record.itemLen Cat r₀ q) kd p) hQ
          (fun p hp => by
            rw [H.lenW hq] at hp
            have hp2 := hocc p hp
            refine ⟨?_, ?_, hletter (hT' p hp)⟩
            · rw [hpl, hm, List.append_nil, pLen_appendCv, hla, hle]; omega
            · rw [hpl, hm, List.append_nil, pLen_appendCv, hla, hle, hpB, H.pLen_ren₀, hlb]; omega)
        refine .inr ⟨f₀, E, ⟨hf₀, by rw [htag]; exact hE⟩, fun p hp => ?_⟩
        have hp' : p < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length := by rw [H.lenW hq]; exact hp
        rw [List.getElem?_map]
        have h3 := tgt_close_B Cat ws x' A' M pk H.pY (H.pB ee) (occPos (Record.itemLen Cat r₀ q) kd p)
        rw [hpl, ← hla] at h3
        rw [h3, show Cat.pLen r₀.program A₀ + 2 * Cat.plen ws H.pY + occPos (Record.itemLen Cat r₀ q) kd p =
            Cat.pLen r₀.program (A₀ ++ E₀ ++ []) + occPos (Record.itemLen Cat r₀ q) kd p by
          rw [hm, List.append_nil, pLen_appendCv, hle], hEs p hp']
        simp only [Option.map_some, Record.wLetter]; rfl
    · simp only [List.cons_append] at hR₀
      obtain ⟨hbw, -⟩ := List.cons.inj hR₀
      subst hbw
      have hW0' : Cat.ports r₀.program T = L₀ ++ w₀ :: (bs' ++ (E₀ ++ B₀)) := by rw [hW₀, hA₀]; simp
      have hpa : Cat.pLen r₀.program L₀ + Cat.plen r₀.program w₀ ≤ (slotsOf Cat r₀ I₁).length := by
        rw [← hla, hA₀, pLen_appendCv]; simp [PlusCatalogue.pLen]
      rcases h.2.2 q hq hpos L₀ w₀ _ hW0' kd hk with ⟨κ, c, sd, hs, hS⟩ | ⟨f', X, hX', hT'⟩
      · have hS1 : ∀ p < Record.itemLen Cat r₀ q, (slotsOf Cat r₀ I₁)[Cat.pLen r₀.program L₀ +
            occPos (Record.itemLen Cat r₀ q) kd p]? = some (κ, c, occPos (Record.itemLen Cat r₀ q) sd p) := by
          intro p hp
          have := hS p hp
          rw [hS₀, List.append_assoc, List.append_assoc, List.getElem?_append_left (by have := hocc p hp; omega)]
            at this
          exact this
        have hκ := H.key_I C (l := I₁) (fun it hit => List.mem_append_left _ hit) (hS1 0 hpos) hs
        refine .inl ⟨κ, c, sd, H.sideOcc_close C U hsome hRI hX hA hM hF hNew hq hκ hs, fun p hp => ?_⟩
        rw [List.getElem?_append_left (by have := hocc p hp; omega)]
        exact hS1 p hp
      · have hf' := hface (hT' 0 hpos); subst f'
        have hD := hblk hX'
        obtain ⟨E, hE, hEs⟩ := block_XA Cat ws x' A' M pk H.pY hD
          (fun p => Cat.pLen r₀.program L₀ + occPos (Record.itemLen Cat r₀ q) kd p) hQ
          (fun p hp => by
            rw [H.lenW hq] at hp
            have hp2 := hocc p hp
            exact ⟨by rw [hpl]; omega, hletter (hT' p hp)⟩)
        refine .inr ⟨f₀, E, ⟨hf₀, by rw [htag]; exact hE⟩, fun p hp => ?_⟩
        have hp' : p < ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length := by rw [H.lenW hq]; exact hp
        rw [List.getElem?_map, tgt_close_A Cat ws x' A' M pk H.pY _ (by have := hocc p hp; rw [hpl]; omega),
          hEs p hp']
        simp only [Option.map_some, Record.wLetter]; rfl

omit hsome hRI hX hA hM hF hNew in
/-- **The items of the closed content**: those of the old content but the closed ones. -/
theorem legs_closed : H.r'.exprLegs K (r₁.exprs.length + 1) = some ([], cc.1 ++ ee.2) := by
  have hi : r₁.exprs.length + 1 < H.r'.exprs.length := by rw [H.exprs']; simp
  have htop := H.top_lt C
  rw [exprLegs_eq K H.r' _ hi]
  have hget : H.r'.exprs[r₁.exprs.length + 1] = .close top c₀ r₁.program.length := by simp [H.exprs']
  rw [hget]
  have hl : H.r'.exprLegs K top = some ([], T) := by
    rw [exprLegs_extend H.kit H.extends' H.core.backward H.core.exprsBelow (itemsOn_of_wellTyped H.core.typed) _ htop]
    exact U.legs
  simp only [ENode.legs, show top < r₁.exprs.length + 1 by omega, if_true, hl, Option.bind_some, H.cut₁' U,
    H.cut₂' U, H.word' U, if_true]

omit C U hsome hRI hX hA hM hF hNew in
theorem exprLegs₀ : r₀.exprLegs K = r₁.exprLegs K := by
  funext i; unfold Record.exprLegs; rw [H.stub.program, H.stub.exprs]

/-- **The closing keeps the cover of the faces.** -/
theorem face_cover (hc : FaceCover Cat K r₀) : FaceCover Cat K H.r' := by
  intro f hf t ht
  rw [H.facesLenC] at hf
  by_cases hf0 : f = f₀
  · subst f
    rw [H.content_f₀ C, H.legs_closed C U] at ht
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at ht
    subst ht
    have hT : r₀.exprLegs K (Record.faceContent r₀ f₀) = some ([], T) := by
      rw [C.isTop, H.exprLegs₀]; exact U.legs
    exact H.slotOcc_f₀ C U hsome hRI hX hA hM hF hNew (hc f₀ hf T hT)
  · rw [H.content_old C hf hf0] at ht
    have hlt : Record.faceContent r₀ f < r₁.exprs.length := by
      rw [← H.stub.content f]; exact content_lt_core H.core (by rw [H.stub.facesLen]; exact hf)
    rw [exprLegs_extend H.kit H.extends' H.core.backward H.core.exprsBelow (itemsOn_of_wellTyped H.core.typed) _ hlt]
      at ht
    have hin : ∀ it ∈ [] ++ t, it.InProgram r₁.program := fun it hit =>
      itemsOn_of_wellTyped H.core.typed _ _ ht it hit
    have ht₀ : r₀.exprLegs K (Record.faceContent r₀ f) = some ([], t) := by rw [H.exprLegs₀]; exact ht
    rw [H.ports_ren₀ (fun it hit => hin it (List.mem_append_right _ hit))]
    have := H.slotOcc_old C U hsome hRI hX hA hM hF hNew hf hf0 (hc f hf t ht₀)
    rw [H.content_old C hf hf0] at this ⊢
    exact this

end Record.CloseHyp

end SymPlGH.Paper.Section14Record
