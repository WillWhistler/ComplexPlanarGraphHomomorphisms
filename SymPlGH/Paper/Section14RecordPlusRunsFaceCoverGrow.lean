module

public import SymPlGH.Paper.Section14RecordPlusRunsFaceCover
public import SymPlGH.Paper.Section14RecordPlusRunsFaceSlots
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameExpand

/-!
# Appending nodes to the program keeps the cover of the faces

When a record only writes new nodes of the program (`Record.ProgGrow`), the ports of the items are the old ports
renamed, an old node occurs in a renamed port where it occurred in the port and at the same sides of the readings, and
a new node occurs in no renamed port. So the occurrences in the ports stand at the sides as before
(`Record.ExtOK.slotOcc`), and the cover of the faces is kept (`faceCover_extend`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

section Equiv

variable {r r' : Record} (E : Record.ExtOK Cat K r r')
include E

theorem Record.ExtOK.plen (p : ℕ × Bool) :
    Cat.plen r'.program (renamePort (extRen Cat r r') p) = Cat.plen r.program p := by
  unfold PlusCatalogue.plen portWordAt renamePort
  simp only [word_progRename E.ren]

theorem Record.ExtOK.pLen (ps : List (ℕ × Bool)) :
    Cat.pLen r'.program (ps.map (renamePort (extRen Cat r r'))) = Cat.pLen r.program ps := by
  unfold PlusCatalogue.pLen
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => E.plen p

/-- **The occurrences in renamed ports stand at the sides, or at the occurrences of the diagram, as before.** -/
theorem Record.ExtOK.slotOcc {W : List (ℕ × Bool)} {S : List (ℕ × ℕ × ℕ)} {T : List WPos}
    (h : Record.SlotOcc Cat K r W S T) :
    Record.SlotOcc Cat K r' (W.map (renamePort (extRen Cat r r'))) S T := by
  refine ⟨by rw [E.pLen, h.1], h.2.1, fun q hq' hpos L w R hW kd hk => ?_⟩
  obtain ⟨L₀, R₁, rfl, hL, hR⟩ := List.map_eq_append_iff.mp hW
  obtain ⟨w₀, R₀, rfl, hw, hR'⟩ := List.map_eq_cons_iff.mp hR
  subst hL hw hR'
  by_cases hq : q < r.program.length
  · rw [E.addr hq, portOccs_progRename E.ren] at hk
    rw [Record.ProgGrow.itemLen E.grow hq] at hpos ⊢
    rw [E.pLen]
    rcases h.2.2 q hq hpos L₀ w₀ R₀ rfl kd hk with ⟨κ, c, sd, hs, hS⟩ | ⟨f, X, hX, hT⟩
    · exact .inl ⟨κ, c, sd, (E.sideOcc hq κ c sd).mpr hs, hS⟩
    · exact .inr ⟨f, X, (E.block hq _).mpr hX, fun p hp => by rw [E.wLetter hq]; exact hT p hp⟩
  · exfalso
    rw [show renamePort (extRen Cat r r') w₀ = (extRen Cat r r' w₀.1, w₀.2) from rfl,
      portOccs_outside E.ren (E.newAddr (Nat.le_of_not_gt hq) hq')] at hk
    exact absurd hk List.not_mem_nil

/-- **The grown record covers its faces.** -/
theorem Record.ExtOK.face_cover (hc : FaceCover Cat K r) : FaceCover Cat K r' := by
  intro f hf t h'
  rw [E.faces] at hf
  have hcf : Record.faceContent r' f = Record.faceContent r f := by
    unfold Record.faceContent; rw [E.grow.faces]
  rw [hcf] at h'
  have hlt : Record.faceContent r f < r.exprs.length := by
    have := Record.exprLegs_lt h'; rwa [E.grow.exprs] at this
  have hleq := exprLegs_extend E.kit (Record.ProgGrow.extends E.grow) E.inv.backward E.inv.exprsBelow
    (itemsOn_of_wellTyped E.inv.typed) _ hlt
  rw [hleq] at h'
  have hin := Record.exprLegs_inProgram K r E.inv.typed _ _ h'
  rw [PlusCatalogue.ports_ren (Record.ProgGrow.prog_ext E.cat E.inv E.grow) t
      (fun it hit => hin it (List.mem_append_right _ hit)),
    Record.ProgGrow.readingSlots E.inv E.grow f]
  have hT : (tgtL (Cat.plusProgram r'.program) (Record.nodeTagged Cat K r' (Record.faceContent r' f)) 0).map
      (WPos.content f) =
      (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).map
        (WPos.content f) := by
    rw [E.tagged hf]; unfold tgtL; rw [runTgt_progRename E.ren]
  rw [hT]
  exact E.slotOcc (hc f hf t h')

end Equiv

/-- **Appending nodes to the program keeps the cover of the faces.** -/
theorem faceCover_extend {r r' : Record} (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hI : Record.GrowInv K r) (h : Record.ProgGrow r r') (hr : PlusInv Cat K r) (hc : FaceCover Cat K r) :
    FaceCover Cat K r' :=
  (⟨hCat, hNew, hK, hI, hr.covered, h⟩ : Record.ExtOK Cat K r r').face_cover hc

/-- **Appending nodes to the program keeps the invariant of the expansion and the cover of the faces.** -/
theorem plusInvCover_extend {r r' : Record} (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hI : Record.GrowInv K r) (h : Record.ProgGrow r r') (hr : PlusInv Cat K r ∧ FaceCover Cat K r) :
    PlusInv Cat K r' ∧ FaceCover Cat K r' :=
  ⟨plusInv_extend Cat K hCat hNew hK hI h hr.1, faceCover_extend hCat hNew hK hI h hr.1 hr.2⟩

end SymPlGH.Paper.Section14Record
