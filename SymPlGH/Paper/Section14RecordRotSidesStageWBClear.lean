module

public import SymPlGH.Paper.Section14RecordMoveWBClearCore
public import SymPlGH.Paper.Section14RecordRotSidesStageWBClearSteps
public import SymPlGH.Paper.Section14RecordRotSidesMoveWB

/-!
# The clearing of the unshaded bigon keeps the sides of the maps of the rotations (Theorem 14.10, `Clearing`)

The clearing (`Record.wbClearRec`) clears the two vertices, passes the two deleted corners and reads the crossing on
the stem of `φ d` by the passage. Each step grows the program and keeps the sides of the maps of the rotations, the
second pass reading the items of a face of the record after the first pass, which keeps the invariants between the
stages (`wbPasses_next`). So the clearing keeps the sides of the maps of the rotations (`wbClearRotSpec_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

theorem wbPassFirst_rotGrow (hinv : ops.rotInv = true) (s : Record) (k i : ℕ) :
    s.RotGrow (s.wbPassFirst ops k i) := by
  unfold Record.wbPassFirst
  split
  · exact RotGrow.refl s
  · exact passAuto_rotGrow ops hinv s k i

theorem wbPassLast_rotGrow (hinv : ops.rotInv = true) {s : Record} (hS : StageInv K letters s) (k i : ℕ) :
    s.RotGrow (s.wbPassLast ops k i) := by
  unfold Record.wbPassLast
  split
  · split
    · exact RotGrow.refl s
    · refine relistAuto_rotGrow ops hinv s _ _ hS.backward fun it hit => hS.item_node_lt ?_
      exact Record.mem_allItems_getD (mem_flatten_of_drop (mem_flatten_of_reverse hit))
  · exact passAuto_rotGrow ops hinv s k i

/-- **The passes and the reading of the stem by the passage keep the sides of the maps of the rotations**, when the
record after the first pass keeps the invariants between the stages. -/
theorem passes_flip_rotSides (hinv : ops.rotInv = true) (s : Record) (a b i j : ℕ)
    (hS : StageInv K letters (s.wbPassFirst ops a i)) (h : s.RotSides) :
    (((s.wbPassFirst ops a i).wbPassLast ops b i).flipStem j).RotSides :=
  (((wbPassFirst_rotGrow ops hinv s a i).trans (wbPassLast_rotGrow ops hinv hS b i)).trans
    (flipStem_rotGrow _ j)).2 h

end Record

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The clearing on records keeps the sides of the maps of the rotations**, with the operations of the kit on
forms, for a kit whose maps `φ_ψ` read only the program below their trees and whose bank letters are listed. -/
theorem wbClearRotSpec_holds
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hK : K.DetachedLocal) (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) :
    WBClearRotSpec Kt K letters decs PM ops (Record.wbClearRec ops) := by
  intro Dt _ _ st r nm e ds c d laws _ hrot PL M _ hD hu hcl hS hN hF hp spot hoi h hRS
  set X := st.liftAt c with hX
  have hpX : X.pieces = [.face ds] := hp
  have hdim : K.A.dim = Kt.dim := hD.1
  have hD₀ := denotesE_canon_liftAt hu hcl hp spot hD
  have hL : ∀ x, (e (X.S.left x)).val = r.graph.L (e x).val := fun x => hD₀.2.1.1 x
  have hR : ∀ x, (e (X.S.right x)).val = r.graph.R (e x).val := fun x => hD₀.2.1.2.1 x
  set φd := SymPlGH.Decision.Even.Open.facePerm X.S d with hφ
  have hFd : r.graph.F (e d).val = (e φd).val := by
    show r.graph.L (r.graph.R (e d).val) = _
    rw [← hR, ← hL, hφ]; rfl
  -- the first clearing
  have hu₀ := uinv_canon_of_stateInv hoi.inv hoi.supply hpX
  obtain ⟨v, hv, hdv⟩ := uinv_vert_of_dart hu₀ d
  have hs₁ : ClearSpot r (e d).val := clearSpot_of_denotesE hu₀ hD₀ hS hv hdv h.black_d
    (fun hi => hN.1 _ (List.getElem_mem hi))
  obtain ⟨hS₁, hF₁⟩ := Record.clearVertex_stageInv hK hdim PL M hS hF hs₁
  -- the two clearings on the state
  obtain ⟨nm₂, e₂, he₂, hD₂, hS₂, hF₂, hP₂⟩ := wbClears_canon hK PL M laws hu hcl hp spot hoi h hD₀ hS hF hN
  -- the two passes
  obtain ⟨G₅, G₆⟩ := wbStages_ghostFree hu hp spot hoi h hcl
  obtain ⟨nm₄, e₄, he₄, hD₄, hS₄, hF₄, hP₄, hg₄, hd₄, hl₄, hS₃, hc₃, hc₄, -⟩ :=
    wbPasses_next ops hrot PL M hbank hK laws hoi h hpX G₅ G₆ hD₂ hS₂ hF₂ hP₂
  have hgr₂ : ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph = r.graph := by
    rw [Record.clearVertex_graph, Record.clearVertex_graph]
  have hi₂ : (e₂ d).val = (e d).val := he₂ d
  have hk1 : ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv
      (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.R (e₂ d).val) =
        r.graph.Linv (r.graph.R (e d).val) := by rw [hi₂, hgr₂]
  have hk2 : ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv
      (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv (e₂ d).val) =
        r.graph.Linv (r.graph.Linv (e d).val) := by rw [hi₂, hgr₂]
  have hrec : Record.wbClearRec ops r (e d).val =
      ((((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).wbPassFirst ops
        (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv
          (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.R (e₂ d).val)) (e₂ d).val).wbPassLast
        ops (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv
          (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv (e₂ d).val)) (e₂ d).val).flipStem
        (r.graph.F (e d).val) := by
    rw [hk1, hk2, hi₂]; rfl
  rw [hrec]
  have hc₁ : (r.clearVertex (e d).val).RotSides := (Record.clearVertex_rotGrow hS (e d).val).2 hRS
  have hc₂ := (Record.clearVertex_rotGrow hS₁ (r.graph.F (e d).val)).2 hc₁
  exact Record.passes_flip_rotSides ops hrot _ _ _ _ _ hS₃ hc₂

end SymPlGH.Paper.Section14Record
