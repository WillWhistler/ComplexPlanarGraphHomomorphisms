module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalStage
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsFacts
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWDigon
public import SymPlGH.Paper.Section14RecordMoveShadedLeafRunInvFinal

/-!
# The final digon: the white corner of the hub (proof of Lemma 14.23)

In the final digon, read at its tip on the shore `R`, the face `W` has no rest and its white corner `S_h` at the hub
reads the items of the tree of the hub, a tree of the record (`sl_final_segR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The white corner of the hub in the final digon** reads the items of the tree of the hub, a tree of the record,
and `W` has no rest. -/
theorem sl_final_segR {x : Input D} {r : Record} {d : ℕ} (hH : Holds D K Kt letters decs PM x r)
    (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true) :
    r.slRho d = [] ∧ (r.slParts d).vx.1.2 ∈ r.rtrees ∧ r.slSegR d = (r.slParts d).vx.1.2.ritems := by
  obtain ⟨nm, Dt, _, _, e, st, ds, c, y, k, h, -⟩ := slAt_of_holds D hH ha (.inr hside)
  have hrun := h.run
  have hs := h.stageInv
  obtain ⟨dat, hWd⟩ := h.digon_case hfin hside
  have hd0 := h.dart
  subst hd0
  obtain ⟨-, -, p3, hrho, -, -, -, hmem, -⟩ :=
    sl_W_core_digon h.den h.uinv hrun hs h.pieces h.spot h.black h.move h.away h.valid dat hWd
  obtain ⟨hT, hseg⟩ := sl_segR_items h.den h.uinv hrun hs h.black h.applies h.valid hfin p3
    (fun it hit => hmem it (by simp [hit]))
  rw [if_pos hside] at hT hseg
  exact ⟨hrho, hT, hseg⟩

end SymPlGH.Paper.Section14Record
