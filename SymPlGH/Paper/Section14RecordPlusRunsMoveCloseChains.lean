module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseChainSteps

/-!
# The chains of the diagram after the closing against the crossing `K₀` (proof of Lemma 14.8)

The new node of the closing, the dual of `Y`, occurs once in the new diagram: in the port of the pairing, reversed
from its first letter (`new_block`); every other port of the new diagram is a renamed port of the old program. The
chains of the old nodes go over through `closeBB` and `closeFB` (`wChainLinked_of_maps`), so the new diagram has its
chains (`Record.CloseHyp.chains`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **A node whose address is no renamed address occurs nowhere in a renamed expression.** -/
theorem occAt_renameP_absent {n : ℕ} {S : CouponSignature n} {A A' : WordProgram} {σ : ℕ → ℕ}
    (hR : ProgRename A A' σ) {Q : ℕ} (hQ : ∀ a, σ a ≠ Q) (c : CExpr S) (B : OccBlock) :
    ¬ OccAt A' (renameP σ c) Q B := by
  rintro ⟨e, he, -, bp, hbp, -, hkd⟩
  rw [leavesFrom_renameP] at he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  rw [leafPorts_renameP (wordsKept_of_leaf (wordsKept_of_progRename hR c) he₀)] at hbp
  obtain ⟨bp₀, -, rfl⟩ := List.mem_map.mp hbp
  have h0 : portOccs A' Q (renamePort σ bp₀.2) = [] := portOccs_outside hR hQ _ _
  rw [h0] at hkd
  exact List.not_mem_nil hkd

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀)
include H

/-- **The address of the new node is no renamed address.** -/
theorem sigma_new (hNew : Cat.FlatNew) (a : ℕ) :
    extRen Cat r₁ H.r' a ≠ Cat.flatAddr H.r'.program r₁.program.length := by
  have hE := progExt_of_extends Cat H.cat H.core.backward H.extends'
  have hlow : (Cat.flat r₁.program).length ≤ Cat.flatAddr H.r'.program r₁.program.length :=
    hNew r₁.program [.dual y] H.core.backward _ le_rfl (by simp)
  exact plusRen_ne_new Cat hE.flat hlow (Cat.flatAddr_lt H.r'.program _ (by rw [H.progC]; simp))

/-- **The new node occurs in the port of the pairing only once**, reversed from its first letter. -/
theorem portOccs_new_pair (hF : Cat.FlatCat) :
    portOccs (Cat.plusProgram H.r'.program) (Cat.flatAddr H.r'.program r₁.program.length) H.pY = [(0, true)] := by
  have hB' : Backward H.r'.program := backward_snoc_dual H.core.backward H.hy
  have hl : r₁.program.length < H.r'.program.length := by rw [H.progC]; simp
  have hyl : y < H.r'.program.length := by have := H.hy; rw [H.progC]; simp; omega
  have hg : H.r'.program.getD r₁.program.length .empty = .dual y := by
    rw [H.progC, List.getD_eq_getElem _ _ (by simp)]; simp
  have hd := (hF H.r'.program hB' _ hl _ hl).2.1 y hg
  rw [if_pos rfl] at hd
  have hlt : Cat.flatAddr H.r'.program y < Cat.flatAddr H.r'.program r₁.program.length :=
    (hF H.r'.program hB' y hyl _ hl).2.2 H.hy
  rw [portOccs_of_lt (p := (Cat.flatAddr H.r'.program y, true)) _ hlt, List.append_nil] at hd
  show portOccs _ _ (Cat.flatAddr H.r'.program r₁.program.length, true) = _
  rw [portOccs_true_eq, hd]
  simp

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

/-- A port of the items of `r₁` is a renamed port. -/
theorem port_renamed {l : List Item} (hl : ∀ it ∈ l, it.InProgram r₁.program) {w : ℕ × Bool}
    (hw : w ∈ Cat.ports H.r'.program l) :
    portOccs (Cat.plusProgram H.r'.program) (Cat.flatAddr H.r'.program r₁.program.length) w = [] := by
  have hE := progExt_of_extends Cat H.cat H.core.backward H.extends'
  rw [PlusCatalogue.ports_ren hE l hl] at hw
  obtain ⟨w₀, -, rfl⟩ := List.mem_map.mp hw
  exact portOccs_outside H.ren (H.sigma_new hNew) _ _

/-- **The new node occurs only in the port of the pairing.** -/
theorem new_block {B : WBlock} (hB : Record.WBlockAt Cat K H.r' r₁.program.length B) :
    B = .content f₀ ⟨leafCount (shX Cat H.r'.program x' A' M (H.pB ee) pk) + (A' ++ [(pk, false)]).length, 0, 0,
      true⟩ := by
  have hσ := H.sigma_new hNew
  cases B with
  | content f D =>
    obtain ⟨hf, hD⟩ := hB
    rw [H.facesLenC] at hf
    by_cases hf0 : f = f₀
    · subst hf0
      rw [H.tagS C U hsome hRI hX hA hM] at hD
      obtain ⟨e, he, he1, bp, hbp, hb2, hkd⟩ := hD
      rw [leaves_close Cat H.r'.program H.pY _ _ _ (by simp)] at he
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · exfalso
          have hO : OccAt (Cat.plusProgram H.r'.program) H.Xr (Cat.flatAddr H.r'.program r₁.program.length)
              ⟨e.1, bp.1, D.off, D.rev⟩ := by
            rw [hX]; exact ⟨e, he, rfl, bp, hbp, rfl, hkd⟩
          exact occAt_renameP_absent H.ren hσ _ _ hO
        · exfalso
          obtain ⟨i, hi, hie⟩ := List.mem_mapIdx.mp he
          rw [← hie] at hbp
          simp only [leafPorts, List.mem_singleton] at hbp
          rw [hbp] at hkd
          have hw : (A' ++ [(pk, false)])[i] ∈ Cat.ports H.r'.program cc.1 := by
            show _ ∈ H.pA cc; rw [hA]; exact List.getElem_mem _
          rw [H.port_renamed C U hsome hRI hX hA hM hF hNew (H.itemsOn_cc U).1 hw] at hkd
          exact List.not_mem_nil hkd
      · rcases List.mem_cons.mp he with he | he
        · subst he
          simp only [leafPorts, List.mem_singleton] at hbp
          subst hbp
          rw [H.portOccs_new_pair hF] at hkd
          simp only [List.mem_singleton, Prod.mk.injEq] at hkd
          obtain ⟨l, pt, o, rv⟩ := D
          simp only at he1 hb2 hkd ⊢
          rw [← he1, ← hb2, hkd.1, hkd.2]
        · exfalso
          by_cases hB0 : H.pB ee = []
          · rw [hB0] at he
            simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_singleton] at he
            rw [he] at hbp
            simp only [leafPorts, List.mem_singleton] at hbp
            rw [hbp] at hkd
            have hE := progExt_of_extends Cat H.cat H.core.backward H.extends'
            rw [← PlusCatalogue.plusRen_emptyAddr _ hE.flat] at hkd
            rw [portOccs_outside H.ren hσ] at hkd
            exact List.not_mem_nil hkd
          · rw [leavesFrom_idPorts Cat H.r'.program _ hB0] at he
            obtain ⟨i, hi, hie⟩ := List.mem_mapIdx.mp he
            rw [← hie] at hbp
            simp only [leafPorts, List.mem_singleton] at hbp
            rw [hbp] at hkd
            rw [H.port_renamed C U hsome hRI hX hA hM hF hNew (H.itemsOn_ee U).2 (List.getElem_mem _)] at hkd
            exact List.not_mem_nil hkd
    · exfalso
      rw [H.tagged_old C hf hf0] at hD
      exact occAt_renameP_absent H.ren hσ _ _ hD
  | side κ c off rev =>
    exfalso
    obtain ⟨-, p', hp', hkd⟩ := hB
    have hp'' : p' < r₀.program.length := by
      rcases hp' with h | ⟨d, h⟩
      · rw [H.crossings'] at h; exact H.crossNode_lt (List.mem_filter.mp h).1
      · rw [H.readouts'] at h; exact H.readNode_lt h
    rw [H.flat_ren hp'', portOccs_outside H.ren hσ] at hkd
    exact List.not_mem_nil hkd

end Record.CloseHyp

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ : ℕ} (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀)
include H

theorem itemNodes_lt : ∀ p ∈ Record.itemNodes r₀, p < r₀.program.length := by
  intro p hp
  rcases mem_itemNodes.mp hp with h' | ⟨κ, h'⟩ | ⟨κ, d, h'⟩
  · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h'
    cases hs : stubTest K₀ it
    · exact H.itemNode_lt hit hs
    · unfold Record.allItems at hit
      obtain ⟨F, hF, hin⟩ := List.mem_flatMap.mp hit
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hF
      have := H.stub.sideNodes i it (by rw [List.getD_eq_getElem _ _ hi]; exact hin) hs
      rw [this, ← H.len0]; exact H.hy
  · exact H.crossNode_lt h'
  · exact H.readNode_lt h'

theorem portRoots_lt₀ : ∀ p ∈ r₀.exprs.flatMap ENode.portRoots, p < r₀.program.length := by
  intro p hp
  rw [← H.stub.exprs] at hp
  obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
  rw [← H.len0]
  exact portRoots_lt (H.core.exprsBelow e he) p hpe

/-- **The closing keeps the shared leaves.** -/
theorem shared_iff (q : ℕ) : Record.SharedLeaf K H.r' q ↔ Record.SharedLeaf K r₀ q :=
  sharedLeaf_closeStub H.stub top c₀ (by rw [← H.stub.program]; exact H.core.backward)
    (by rw [← H.len0]; exact H.hy) H.itemNodes_lt H.portRoots_lt₀ q

theorem itemLen_pos_of_occ {q : ℕ} (hq : q < r₀.program.length) {p : ℕ} {z : WPos}
    (hz : Record.WOcc Cat K r₀ q p z) : p < Record.itemLen Cat r₀ q := by
  cases z with
  | content f x => rw [H.itemLen_word hq]; exact hz.2.1
  | side κ c k => exact hz.1

end Record.CloseHyp

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
  {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
  (hsome : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x)
  (hRI : RunInv K H.r') (hS : H.Shape cc ee) (hF : Cat.FlatCat) (hNew : Cat.FlatNew)
include H C U hsome hRI hS hF hNew

/-- **The chains of the diagram after the closing** ((R3) as printed): the chains of the old nodes go over from the
old diagram, and the new node occurs once. -/
theorem chains (hr : PlusRunInvW Cat K r₀) : Record.WRibbonsChain Cat K H.r' := by
  obtain ⟨x', A', M, pk, hX, hA, hM⟩ := hS
  intro q hq hsh hex B₁ B₂ h₁ h₂
  rw [H.prog0, List.length_append, List.length_singleton] at hq
  by_cases hq₀ : q < r₀.program.length
  · obtain ⟨p, x, hx⟩ := hex
    obtain ⟨z, hz, -⟩ := H.leafOcc C U hsome hRI ⟨x', A', M, pk, hX, hA, hM⟩ hF hq₀ p x hx
    have hL : 0 < Record.itemLen Cat r₀ q := by have := H.itemLen_pos_of_occ hq₀ hz; omega
    have hsh₀ : ¬ Record.SharedLeaf K r₀ q := fun h => hsh ((H.shared_iff q).mpr h)
    exact wChainLinked_of_maps Cat K (H.bB f₀ ee x' A' M pk) (H.fB f₀ ee x' A' M pk q)
      (H.step_close C U hsome hRI hX hA hM hF hq₀ hL)
      (fun B hB => H.chain_fb_bb C U hsome hRI hX hA hM hq₀ hL hB) h₁ h₂
      (hr.chains q hq₀ hsh₀ ⟨p, z, hz⟩ _ _ (H.bb_block C U hsome hRI hX hA hM hF hq₀ hL h₁)
        (H.bb_block C U hsome hRI hX hA hM hF hq₀ hL h₂))
  · have hqe : q = r₁.program.length := by rw [H.len0]; omega
    subst hqe
    rw [H.new_block C U hsome hRI hX hA hM hF hNew h₁, H.new_block C U hsome hRI hX hA hM hF hNew h₂]
    exact Relation.EqvGen.refl _

end Record.CloseHyp

end SymPlGH.Paper.Section14Record
