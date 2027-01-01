module

public import SymPlGH.Paper.Section14RecordMoveWBClearWrapGhost

/-!
# The form set aside survives the pass (proof of Theorem 14.10, `Clearing`)

The pass of a deleted corner at a face other than that of the rotated content `n` (`Record.passRec`) keeps the facts
of the form set aside (`passRec_ghost`): the new nodes are the cups on the content of the face of `k` and on the map
of its form, neither of which is the map of the form set aside, and the nodes below them are new or below that
content and that map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-- **The pass keeps the facts of the form set aside.** -/
theorem passRec_ghost {fm : BVForm} {n kk : ℕ} {T₁ T₂ : List Item} (hS : StageInv K letters r) (hs : PassSpot r k)
    (hF : r.FormsSoundOff K Kt n) (hc : (r.passCupFace k).2.2 ≠ n) (hK : K.DetachedLocal)
    (hG : WrapGhost K Kt r fm n kk T₁ T₂) : WrapGhost K Kt (r.passRec k) fm n kk T₁ T₂ := by
  have hform := pass_hform_off hF hs hc
  have hE := passRec_extends hS hs
  have hO : OldExprs K r := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  obtain ⟨new, hn⟩ := hE.exprs
  obtain ⟨more, hmore⟩ := hE.program
  have hBk' := passRec_exprsBackward hS hs hform
  have hlen := length_passRec_exprs hs
  have hpn := passPn_ne hs
  obtain ⟨hc0, hk0⟩ := passCupFace_mem hs.face_k
  obtain ⟨hfm0, hfn0⟩ := passForm_mem hform
  obtain ⟨hcl, hcf⟩ := pass_content_facts hS hs
  obtain ⟨hm, hmf, hmc⟩ := pass_map_facts hS hform
  obtain ⟨hnl, hml⟩ := (show fm.node < r.exprs.length ∧ fm.map < r.exprs.length from ⟨hG.sound.1, hG.sound.2.1⟩)
  have hnlt : n < r.exprs.length := (List.getElem?_eq_some_iff.mp hG.node).1
  set n₀ := r.exprs.length
  set L := (r.passPn k).length
  set F₀ := (r.passRec k).exprs.length + 1
  set B : ℕ → List ℕ := fun u => r.below (n₀ + 1) u
  have hold : ∀ u, u < n₀ → (r.passRec k).below F₀ u = B u := by
    intro u hu
    rw [below_fuel_eq hBk' u F₀ (n₀ + 1) (by omega) (by omega)]
    exact below_append_eq hn hS.exprBackward _ u hu
  have hBlt : ∀ u, u < n₀ → ∀ x ∈ B u, x < n₀ := fun u hu => below_lt hS.exprBackward _ u hu
  have hch₁ := below_chain_eq (r.passRec k) (r.passPn k) (r.passCupFace k).2.2 n₀ (r.passPos k)
    (fun j hj => by obtain ⟨hi, he⟩ := passRec_getElem_first hs j hj; exact ⟨hi, by rw [he]; rfl⟩) L le_rfl
    (F₀ - L)
  have hch₂ := below_chain_eq (r.passRec k) (r.passPn k) (r.passForm k).map (n₀ + L) (r.passPos k)
    (fun j hj => by obtain ⟨hi, he⟩ := passRec_getElem_second hs j hj; exact ⟨hi, by rw [he]; rfl⟩) L le_rfl
    (F₀ - L)
  rw [show F₀ - L + L = F₀ by omega, ← cupChainTop_eq_chainBase] at hch₁ hch₂
  have hc₁ : (r.passRec k).below (F₀ - L) (r.passCupFace k).2.2 = B (r.passCupFace k).2.2 := by
    rw [below_fuel_eq hBk' _ (F₀ - L) (n₀ + 1) (by omega) (by omega)]
    exact below_append_eq hn hS.exprBackward _ _ hcl
  have hc₂ : (r.passRec k).below (F₀ - L) (r.passForm k).map = B (r.passForm k).map := by
    rw [below_fuel_eq hBk' _ (F₀ - L) (n₀ + 1) (by omega) (by omega)]
    exact below_append_eq hn hS.exprBackward _ _ hm
  rw [hc₁] at hch₁
  rw [hc₂] at hch₂
  have hC : ∀ x ∈ (List.range L).reverse.map (n₀ + ·), n₀ ≤ x := by
    intro x hx; simp only [List.mem_map, List.mem_reverse, List.mem_range] at hx
    obtain ⟨i, -, rfl⟩ := hx; omega
  have hC' : ∀ x ∈ (List.range L).reverse.map (n₀ + L + ·), n₀ ≤ x := by
    intro x hx; simp only [List.mem_map, List.mem_reverse, List.mem_range] at hx
    obtain ⟨i, -, rfl⟩ := hx; omega
  have hmB : (r.passRec k).below F₀ fm.map = B fm.map := hold _ hml
  have hcont : ∀ f ∈ r.faces, f.2.2 < n₀ := fun f hf => by
    obtain ⟨its, hl, -⟩ := hS.contentItems f hf
    exact lt_of_exprLegs_some hl
  have hpw : (r.passRec k).program = r.program ++ more := hmore
  refine ⟨hG.sound.extend' hO hE, ?_, by rw [hmB]; exact hG.belowNodup, fun g hg => ?_, fun f hf => ?_, ?_, ?_, ?_, ?_, ?_, ?_, hG.banks, ?_⟩
  · -- free
    rw [passRec_exprs hs.fz_ne, List.flatMap_append, List.flatMap_append, cupChain_argRefs', cupChain_argRefs']
    intro h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hG.free h
      · rcases mem_refs_cupChain _ _ _ _ _ _ h with h1 | h1
        · exact (hG.faces _ hc0).1 h1
        · omega
    · rcases mem_refs_cupChain _ _ _ _ _ _ h with h1 | h1
      · exact (hG.forms _ hfm0).1 h1.symm
      · omega
  · -- forms
    rcases passRec_mem_forms hs g hg with ⟨hg', -⟩ | rfl
    · obtain ⟨a1, a2, a3⟩ := hG.forms g hg'
      refine ⟨a1, a2, fun x hx hx' => ?_⟩
      rw [hold _ (form_lt' hS hg').2] at hx
      rw [hmB] at hx'
      exact a3 x hx hx'
    · refine ⟨by dsimp only; omega, by dsimp only; omega, fun x hx hx' => ?_⟩
      have e : r.exprs.length + (r.passPn k).length + ((r.passPn k).length - 1) =
          cupChainTop (r.passPn k) (r.passForm k).map (n₀ + L) := by
        rw [cupChainTop_of_ne hpn]
      dsimp only at hx
      rw [e, hch₂] at hx
      rw [hmB] at hx'
      rcases List.mem_append.mp hx with hx | hx
      · have := hC' x hx; have := hBlt _ hml x hx'; omega
      · exact (hG.forms _ hfm0).2.2 x hx hx'
  · -- faces
    rw [passRec_faces hs.fz_ne] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
    dsimp only
    by_cases hk : k ∈ f₀.1
    · have hfc : f₀ = r.passCupFace k := face_unique hS hf₀ hc0 hk hk0
      subst hfc
      simp only [hk, ite_true]
      refine ⟨by rw [cupChainTop_of_ne hpn]; omega, fun _ x hx hx' => ?_⟩
      rw [hch₁] at hx
      rw [hmB] at hx'
      rcases List.mem_append.mp hx with hx | hx
      · have := hC x hx; have := hBlt _ hml x hx'; omega
      · exact (hG.faces _ hc0).2 hc x hx hx'
    · simp only [hk, ite_false]
      refine ⟨(hG.faces _ hf₀).1, fun hne x hx hx' => ?_⟩
      rw [hold _ (hcont _ hf₀)] at hx
      rw [hmB] at hx'
      exact (hG.faces _ hf₀).2 hne x hx hx'
  · -- node
    rw [hn, List.getElem?_append_left hnlt]; exact hG.node
  · -- letters
    rw [hpw, itemsWord_append_prog _ _ _ fun it hit => hG.inProgram it (List.mem_append_left _ hit)]
    exact hG.letters
  · rw [exprLegs_extend hK hE hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hnl]; exact hG.nodeLegs
  · obtain ⟨S, hS'⟩ := hG.mapLegs
    exact ⟨S, by rw [exprLegs_extend hK hE hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hml]; exact hS'⟩
  · intro it hit
    rw [hpw, Item.word_append _ _ _ (hG.inProgram it (List.mem_append_left _ hit))]
    exact hG.ne it hit
  · intro it hit
    rw [hpw]; exact (hG.inProgram it hit).append more
  · rw [nodeValue_extend hK hE hS.backward hS.exprsBelow _ hml]; exact hG.gen

end SymPlGH.Paper.Section14Record
