module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivNewPorts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivRelab
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivOld
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivTop

/-!
# The ports of the faces of the subdivision of the contraction (Lemma 14.8, Lemma 14.40)

At the subdivision of the view of the contraction with pieces, a face away from the face of `ra` keeps its content:
its target items lie on the old program, their ports are the old ports renamed, and the cover of its ports by the old
reading and target, read in the new program, is the old cover renamed (`m2Subdiv_coverOld`); the new nodes do not
occur in them. The content of the face of `ra` is the top of the chain of cups, whose target items are those of the old
content with the pieces and their duals inserted at the cut, so its ports are those of the chain of cups
(`m2Subdiv_portsTop`). With the chain data of the subdivision (`m2RotView_cupChain`) the subdivision with pieces is a
subdivision by cups and a crossing with these ports (`m2CupCover_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Old

variable {v rs : Record} {d : ℕ} (hs : m2Subdiv v d = some rs)
include hs

/-- **A face away from the face of `ra` covers its ports by the old reading and target**, read in the new program, and
the new nodes do not occur in them. -/
theorem m2Subdiv_coverOld (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hIv : RunInvCore K v)
    (hB' : Backward rs.program) (Fv : M2RelabFacts v d) (hfc : FaceCover Cat K v) {fa : ℕ}
    (hra : ∀ g (hg : g < v.faces.length), g ≠ fa → v.m2Ra d ∉ (v.faces[g]).1) :
    ∀ f < (v.m2Relab d).faces.length, f ≠ fa → ∀ t, rs.exprLegs K (Record.faceContent rs f) = some ([], t) →
      Cat.pLen rs.program (Cat.ports rs.program t) = (Record.readingSlots Cat (v.m2Relab d) f).length ∧
      (∀ q < (v.m2Relab d).program.length, Record.PortCoverB Cat K (v.m2Relab d) rs.program q
        (Cat.ports rs.program t) (Record.readingSlots Cat (v.m2Relab d) f)
        ((Record.tgtF Cat K (v.m2Relab d) f).map (WPos.content f))) ∧
      ∀ q, (v.m2Relab d).program.length ≤ q → q < rs.program.length → ∀ w ∈ Cat.ports rs.program t,
        portOccs (Cat.plusProgram rs.program) (Cat.flatAddr rs.program q) w = [] := by
  intro f hf hne t ht
  have hf' : f < v.faces.length := by rwa [m2Relab_faces_length] at hf
  have hcont : Record.faceContent rs f = Record.faceContent v f := by
    rw [m2Subdiv_faceContent hs hf', if_neg (hra f hf' hne), faceContent_getElem hf']
  have hlt := content_lt_core hIv hf'
  have hE := m2Subdiv_extends hs
  have hleq : (Record.m2SubGrow v rs).exprLegs K (Record.faceContent v f) = v.exprLegs K (Record.faceContent v f) :=
    exprLegs_extend hK hE hIv.backward hIv.exprsBelow (itemsOn_of_wellTyped hIv.typed) _ hlt
  have hv : v.exprLegs K (Record.faceContent v f) = some ([], t) := by
    rw [← hleq]; rw [hcont] at ht; exact ht
  have hon : ∀ it ∈ t, it.InProgram v.program := fun it hit =>
    itemsOn_of_wellTyped hIv.typed _ _ hv it (by simp only [List.nil_append]; exact hit)
  have hPE := progExt_of_extends Cat hCat hIv.backward hE
  have hports : Cat.ports rs.program t = (Cat.ports v.program t).map (renamePort (extRen Cat v rs)) :=
    PlusCatalogue.ports_ren hPE t hon
  have hR0 := m2Subdiv_ren (Cat := Cat) hs hCat hIv.backward
  have hR : ProgRename (Cat.plusProgram (v.m2Relab d).program) (Cat.plusProgram rs.program) (extRen Cat v rs) := hR0
  have hFE := m2Subdiv_flatExt (Cat := Cat) hs hCat hIv.backward
  have hsl := faceCover_m2Relab Fv hfc f hf t (by rw [m2Relab_faceContent]; exact hv)
  refine ⟨?_, fun q hq => ?_, fun q hq₁ hq₂ => ?_⟩
  · rw [hports, pLen_ren hR]; exact hsl.1.symm
  · rw [hports]
    exact slotOcc_portCoverB hR hq (extRen_flat hFE hq) hsl
  · exact portOccs_ports_new hF hB' hq₂ hq₁ rfl hon

omit hs in
theorem ports_nodes_map (ws : WordProgram) (b : Bool) : ∀ l : List ℕ,
    Cat.ports ws (l.map (Item.node · b)) = l.map fun p => (Cat.flatAddr ws p, b)
  | [] => rfl
  | p :: l => by
    rw [List.map_cons, List.map_cons, ← ports_nodes_map ws b l]
    simp [PlusCatalogue.ports, PlusCatalogue.itemPorts]

omit hs in
theorem ports_app (ws : WordProgram) (a b : List Item) : Cat.ports ws (a ++ b) = Cat.ports ws a ++ Cat.ports ws b := by
  simp [PlusCatalogue.ports]

omit hs in
theorem ports_dualRevItems (ws : WordProgram) (pn : List ℕ) :
    Cat.ports ws (dualRevItems pn) = dualPorts (Cat.ports ws (fwdItems pn)) := by
  unfold dualRevItems fwdItems
  rw [ports_nodes_map, ports_nodes_map]
  unfold dualPorts
  simp [List.map_reverse]

/-- **The ports of the top of the chain of cups**: those of the old content with the pieces and their duals inserted
at the cut. -/
theorem m2Subdiv_portsTop (hIv : RunInvCore K v) {r₁ : Record} (hcore : m2Core v d = some r₁)
    (hC₁ : RunInvCore K r₁) (hK : K.DetachedLocal) (hps : intervalPieces (v.m2Fz d) ≠ []) {fa : ℕ}
    (hfa : fa < v.faces.length) (hraIn : v.m2Ra d ∈ (v.faces[fa]).1) {tgt : List Item} {s : List Item × List Item}
    (hlegs : v.exprLegs K (v.faces[fa]).2.2 = some ([], tgt))
    (hsplit : splitItems v.program (v.m2Pos d) tgt = some s) :
    ∀ t, rs.exprLegs K (Record.faceContent rs fa) = some ([], t) →
      Cat.ports rs.program t = seqPorts (Cat.ports rs.program s.1) (Cat.ports rs.program (fwdItems (v.m2Pn d)))
        (Cat.ports rs.program s.2) (Cat.ports rs.program (fwdItems (v.m2Pn d))).length := by
  intro t ht
  have hmem : v.faces[fa] ∈ v.faces := List.getElem_mem hfa
  have hcf : v.m2CupFace d = v.faces[fa] := m2CupFace_eq hIv hmem hraIn
  have hpn : v.m2Pn d ≠ [] := by unfold Record.m2Pn; exact pieceNodes_ne_nil _ hps
  obtain ⟨tgt', s', hl', hs', hk⟩ := m2_content_chain_typed hIv hcore ⟨_, hmem, hraIn⟩
    (fun tgt₀ h₀ => ⟨s, by rw [hcf] at h₀; rw [hlegs] at h₀; cases h₀; exact hsplit⟩) hK hC₁.wordsNonempty
  rw [hcf, hlegs] at hl'
  cases hl'
  rw [hsplit] at hs'
  cases hs'
  have hlen : 0 < (v.m2Pn d).length := List.length_pos_of_ne_nil hpn
  obtain ⟨hk₁, -⟩ := hk ((v.m2Pn d).length - 1) (by omega)
  rw [m2Subdiv_faceContent hs hfa, if_pos hraIn] at ht
  unfold cupChainTop at ht
  rw [if_neg hpn, m2Subdiv_exprLegs hs hcore] at ht
  rw [show v.exprs.length + (v.m2Pn d).length - 1 = v.exprs.length + ((v.m2Pn d).length - 1) by omega, hk₁] at ht
  cases ht
  unfold m2ChainTgt seqPorts
  rw [show (v.m2Pn d).length - 1 + 1 = (v.m2Pn d).length by omega, List.take_length, List.take_length]
  rw [ports_app, ports_app, ports_app, ports_dualRevItems]

end Old

end SymPlGH.Paper.Section14Record
