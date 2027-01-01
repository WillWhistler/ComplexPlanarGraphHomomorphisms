module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBClearReadouts
public import SymPlGH.Paper.Section14RecordMoveWBClearReadoutDepths
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexNodeShape

/-!
# The clearing of a white bigon keeps the node shape of the readout leaves (Theorem 14.10, Lemma 14.23)

The passes, the change of listing of a face and the reading of the crossing on a stem keep the readout leaves of the
trees and append nodes to the program (`Record.passRec_readoutsNodeShape`, `Record.relistAuto_readoutsNodeShape`,
`Record.flipStem_readoutsNodeShape`); the two clearings of the vertices keep the node shape at records keeping the
invariants between the stages (`Record.readoutsNodeShape_clearVertex`). So the clearing on records keeps the node
shape (`wbClearNodeShape_rec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The passes -/

/-- **The plain pass keeps the node shape of the readout leaves.** -/
theorem Record.passRec_readoutsNodeShape {r : Record} (k : ℕ) (h : r.ReadoutsNodeShape) :
    (r.passRec k).ReadoutsNodeShape := by
  by_cases hz : r.passFz k = []
  · rw [passRec_of_eq r k hz]; exact h
  obtain ⟨m₁, h₁⟩ := writePieces_grow r.program (intervalPieces (r.passFz k))
  obtain ⟨m₂, h₂⟩ := passCrossing_grow_depths (r.passWy k).1 (r.passWy k).2 r.keyBound (r.passFound k)
  refine Record.readoutsNodeShape_of_leaves h ⟨m₁ ++ m₂, ?_⟩ ?_
  · rw [passRec_program hz]
    show (passCrossing (r.passWy k).1 (r.passWy k).2 r.keyBound (r.passFound k)).1 = _
    rw [h₂]
    show (writePieces r.program (intervalPieces (r.passFz k))).1 ++ m₂ = _
    rw [h₁, List.append_assoc]
  · intro t ht o ho
    unfold Record.trees at ht
    rw [passRec_vertexTrees hz, passRec_stretches hz] at ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      refine ⟨w.2, List.mem_append_left _ (List.mem_map_of_mem hw), ?_⟩
      simp only [Record.passTree] at ho
      split at ho
      · rwa [RTree.substCorner_readoutLeaves] at ho
      · rwa [RTree.setNode_readoutLeaves] at ho
    · obtain ⟨s, hs, hts⟩ := List.mem_flatMap.mp ht
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hts
      obtain ⟨s₀, hs₀, hg₀⟩ := moveStretch_mem s hs g hg
      exact ⟨g.2, List.mem_append_right _ (List.mem_flatMap.mpr ⟨s₀, hs₀, List.mem_map_of_mem hg₀⟩), ho⟩

/-- Nodes appended to the program keep the node shape. -/
theorem Record.pushWords_readoutsNodeShape {s : Record} (more : WordProgram) (h : s.ReadoutsNodeShape) :
    (s.pushWords more).ReadoutsNodeShape :=
  Record.readoutsNodeShape_append h rfl ⟨more, rfl⟩

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- The fix of a relisted content keeps the trees and the program. -/
theorem Record.wrapFix_readoutsNodeShape {s : Record} (fm : BVForm) (n p : ℕ) (h : s.ReadoutsNodeShape) :
    (s.wrapFix ops fm n p).ReadoutsNodeShape := h

/-- The change of listing of a face keeps the trees and the program. -/
theorem Record.relistPlain_readoutsNodeShape {r : Record} (fi j : ℕ) (h : r.ReadoutsNodeShape) :
    (r.relistPlain fi j).ReadoutsNodeShape := h

/-- **The change of listing of a face keeps the node shape.** -/
theorem Record.relistAuto_readoutsNodeShape {r : Record} (fi j : ℕ) (h : r.ReadoutsNodeShape) :
    (r.relistAuto ops fi j).ReadoutsNodeShape := by
  unfold Record.relistAuto
  split
  · exact h
  · unfold Record.relistFix
    exact Record.wrapFix_readoutsNodeShape ops _ _ _
      (Record.pushWords_readoutsNodeShape _ (Record.relistPlain_readoutsNodeShape fi j h))

/-- **The wrapped pass keeps the node shape.** -/
theorem Record.wrapPassRec_readoutsNodeShape {r : Record} (k fi : ℕ) (h : r.ReadoutsNodeShape) :
    (r.wrapPassRec k fi ops).ReadoutsNodeShape := by
  unfold Record.wrapPassRec Record.wrapMid
  exact Record.wrapFix_readoutsNodeShape ops _ _ _
    (Record.pushWords_readoutsNodeShape _ (Record.passRec_readoutsNodeShape k
      (Record.relistPlain_readoutsNodeShape fi _ h)))

/-- **The pass at the face of a dart keeps the node shape.** -/
theorem Record.passAuto_readoutsNodeShape {r : Record} (k i : ℕ) (h : r.ReadoutsNodeShape) :
    (r.passAuto ops k i).ReadoutsNodeShape := by
  unfold Record.passAuto
  split
  · exact Record.passRec_readoutsNodeShape k h
  · exact Record.wrapPassRec_readoutsNodeShape ops k _ h

theorem Record.wbPassFirst_readoutsNodeShape {r : Record} (k i : ℕ) (h : r.ReadoutsNodeShape) :
    (r.wbPassFirst ops k i).ReadoutsNodeShape := by
  unfold Record.wbPassFirst
  split
  · exact h
  · exact Record.passAuto_readoutsNodeShape ops k i h

theorem Record.wbPassLast_readoutsNodeShape {r : Record} (k i : ℕ) (h : r.ReadoutsNodeShape) :
    (r.wbPassLast ops k i).ReadoutsNodeShape := by
  unfold Record.wbPassLast
  split
  · split
    · exact h
    · exact Record.relistAuto_readoutsNodeShape ops _ _ h
  · exact Record.passAuto_readoutsNodeShape ops k i h

/-! ## The crossing on the stem -/

/-- **The crossing on a stem read by the passage keeps the node shape.** -/
theorem Record.flipStem_readoutsNodeShape {r : Record} (j : ℕ) (h : r.ReadoutsNodeShape) :
    (r.flipStem j).ReadoutsNodeShape := by
  unfold Record.flipStem
  split
  · rename_i x _
    unfold Record.flipCrossing Record.renameKey
    refine Record.readoutsNodeShape_of_leaves h ⟨[.dual x.2], rfl⟩ fun t ht o ho => ?_
    unfold Record.trees at ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      refine ⟨w.2, List.mem_append_left _ (List.mem_map_of_mem hw), ?_⟩
      simpa only [RTree.readoutLeaves_flipKey] using ho
    · obtain ⟨s, hs, hts⟩ := List.mem_flatMap.mp ht
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hts
      obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
      obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
      refine ⟨g₀.2, List.mem_append_right _ (List.mem_flatMap.mpr ⟨s₀, hs₀, List.mem_map_of_mem hg₀⟩), ?_⟩
      simpa only [RTree.readoutLeaves_flipKey] using ho
  · exact h

/-! ## The clearing -/

/-- **The clearing of a white bigon on records keeps the node shape**, when the two clearings of the vertices start
at records keeping the invariants between the stages. -/
theorem Record.wbClearRec_readoutsNodeShape {r : Record} (i : ℕ) (hS : StageInv K letters r)
    (hS₁ : StageInv K letters (r.clearVertex i)) (h : r.ReadoutsNodeShape) :
    (Record.wbClearRec ops r i).ReadoutsNodeShape := by
  unfold Record.wbClearRec
  exact Record.flipStem_readoutsNodeShape _ (Record.wbPassLast_readoutsNodeShape ops _ _
    (Record.wbPassFirst_readoutsNodeShape ops _ _
      (Record.readoutsNodeShape_clearVertex _ hS₁ (Record.readoutsNodeShape_clearVertex _ hS h))))

section Stage

variable (Kt) (K) (letters) (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The clearing keeps the node shape of the readout leaves**, under the hypotheses of `WBClearSpec`. -/
def WBClearNodeShape (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (clear : Record → ℕ → Record) : Prop :=
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c d : Dt),
    KitLaws Kt letters decs → (∀ c ∈ letters, 0 < Kt.dim c) →
    ops.rotInv = true → PassLaws Kt letters → MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f) →
    (∀ fm ∈ r.forms, OptBank (fun s b => K.bank s (K.wire b)) true fm.right ∧
      OptBank (fun s b => K.bank s (K.wire b)) false fm.left) →
    DenotesE Kt K r nm e st → UInv Kt letters decs PM st → st.Clean → StageInv K letters r → r.TreesNormal →
    r.FormsSound K Kt →
    st.pieces = [.face ds] → LiftSpot st ds c → OpenInv Kt letters decs PM (st.liftAt c) →
    WBAt (st.liftAt c) d →
    r.ReadoutsSplit → r.ReadoutsNodeShape → (clear r (e d).val).ReadoutsNodeShape

end Stage

variable {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The clearing of a white bigon on records keeps the node shape of the readout leaves.** -/
theorem wbClearNodeShape_rec (hK : K.DetachedLocal) :
    WBClearNodeShape K Kt letters decs PM ops (Record.wbClearRec ops) := by
  intro Dt _ _ st r nm e ds c d laws _ hrot PL M _ hD hu hcl hS hN hF hp spot hoi h _ hn
  have hpX : (st.liftAt c).pieces = [.face ds] := hp
  have hdim : K.A.dim = Kt.dim := hD.1
  have hD₀ := denotesE_canon_liftAt hu hcl hp spot hD
  have hu₀ := uinv_canon_of_stateInv hoi.inv hoi.supply hpX
  obtain ⟨v, hv, hdv⟩ := uinv_vert_of_dart hu₀ d
  have hs₁ : ClearSpot r (e d).val := clearSpot_of_denotesE hu₀ hD₀ hS hv hdv h.black_d
    (fun hi => hN.1 _ (List.getElem_mem hi))
  have hS₁ := (Record.clearVertex_stageInv hK hdim PL M hS hF hs₁).1
  exact Record.wbClearRec_readoutsNodeShape ops _ hS hS₁ hn

end SymPlGH.Paper.Section14Record
