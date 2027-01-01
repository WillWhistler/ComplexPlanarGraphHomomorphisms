module

public import SymPlGH.Paper.Section14RecordMoveWBClearSpots

/-!
# The two clearings of the vertices of a white bigon on records (proof of Theorem 14.10, `Clearing`)

The clearing of the vertex of `d` and then of the vertex of `φ d` are clearings at one vertex (`wbClearAt_x`,
`wbClearAt_y`), so the record cleared at `i = e d` and then at `F i` describes the canonical cleaned state before the
passes (`clearVertex_canon`, `wbClears_next`): `wbClears_canon`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The two clearings of the vertices of a white bigon on records**, from the record of the canonical cleaned lift. -/
theorem wbClears_canon (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (laws : KitLaws Kt letters decs) {st : OState Dt} {ds : List Dt} {c d : Dt}
    (hu : UInv Kt letters decs PM st) (hcl : st.Clean) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hoi : OpenInv Kt letters decs PM (st.liftAt c)) (h : WBAt (st.liftAt c) d)
    {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e ((st.liftAt c).canon Kt)) (hS : StageInv K letters r) (hF : r.FormsSound K Kt)
    (hN : r.TreesNormal) :
    ∃ (nm₂ : Naming) (e₂ : Dt ≃ Fin ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.count),
      (∀ x, (e₂ x).val = (e x).val) ∧
      DenotesE Kt K ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)) nm₂ e₂
        (((st.liftAt c).wbStage₅ d).canon Kt) ∧
      StageInv K letters ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)) ∧
      ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).FormsSound K Kt ∧
      ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).StretchPieces := by
  set X := st.liftAt c with hX
  have hpX : X.pieces = [.face ds] := hp
  have hdim : K.A.dim = Kt.dim := hD.1
  -- the first clearing
  have hu₀ := uinv_canon_of_stateInv hoi.inv hoi.supply hpX
  obtain ⟨v, hv, hdv⟩ := uinv_vert_of_dart hu₀ d
  have hs₁ : ClearSpot r (e d).val := clearSpot_of_denotesE hu₀ hD hS hv hdv h.black_d
    (fun hi => hN.1 _ (List.getElem_mem hi))
  obtain ⟨hS₁, -⟩ := Record.clearVertex_stageInv hK hdim PL M hS hF hs₁
  have C₁ : ∃ nm₁, DenotesE Kt K (r.clearVertex (e d).val) nm₁ (clearEnum r (e d).val e)
      ((wbClearX X d).canon Kt) :=
    clearVertex_canon (wbClearAt_x laws hu hcl spot hoi h) hoi.inv hpX hoi.supply hD hS hK hS.itemsOfTrees
  -- the second clearing
  have hX₁ := WBAt.openInv_wbClearX laws hoi h
  have hpX₁ : (wbClearX X d).pieces = [.face ds] := hpX
  have C₂ : ∀ nm₁, DenotesE Kt K (r.clearVertex (e d).val) nm₁ (clearEnum r (e d).val e)
      ((wbClearX X d).canon Kt) →
      ∃ nm₂, DenotesE Kt K ((r.clearVertex (e d).val).clearVertex
          (clearEnum r (e d).val e (SymPlGH.Decision.Even.Open.facePerm X.S d)).val) nm₂
        (clearEnum _ _ (clearEnum r (e d).val e)) ((wbClearXY X d).canon Kt) := fun nm₁ hD₁ =>
    clearVertex_canon (wbClearAt_y laws hu hcl spot hoi h) hX₁.inv hpX₁ hX₁.supply hD₁ hS₁ hK hS₁.itemsOfTrees
  exact wbClears_next hK PL M laws hoi h hpX hD hS hF hN C₁ C₂

end SymPlGH.Paper.Section14Record
