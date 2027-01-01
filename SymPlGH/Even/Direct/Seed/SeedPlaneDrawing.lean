module

public import SymPlGH.Even.Direct.Seed.SeedBoardPlanar
public import SymPlGH.Even.Direct.LabelConnect
public import SymPlGH.Even.Direct.ContractPlanar

/-!
# The seed drawing is a plane drawing with one component

Lemmas 14.23 and 14.13: the row steps from the seed drawing to the public map end at
rows with no empty row (every site has a black dart), so they reflect connectivity; the public map
of an input is connected, hence so is the seed drawing (`seed_connected`). With planarity
(`seed_isPlanar`) the seed drawing is a plane drawing with the nesting record `[(0,none)]`
(`seed_isPlaneDrawing`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.Rows SymPlGH.Source.MapCode SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct.SeedMap

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field)

/-- Every board row is nonempty. -/
theorem boardRow_ne_nil (x : Input D) (u : PublicExteriorSite (seedGraph x)) : boardRow x u ≠ [] := by
  intro h
  have := seed_live x u
  rw [siteBlacks_eq,h] at this
  exact this rfl

/-- **The seed drawing of an input is connected.** -/
theorem seed_connected (x : Input D) (well : (board D x).WellFormed) (state : PublicExteriorSite (seedGraph x) → ℕ) :
    ((seedPlanOf x well seedName state).macro T E seedName).toMap.Connected := by
  set S := seedPlanOf x well seedName state
  have live := seed_live x
  have darts := seedPlanOf_darts_nodup x well seedName state live
  have labels := S.portLabels seedName T E seedName_inj darts (faceNext (board D x))
    (seedPlanOf_cycles x well seedName state live) (seedPlanOf_pairing x well seedName state live)
  obtain ⟨ℓ,inj,pair,rows⟩ := (S.macro T E seedName).portLabels_read labels
  have ends := seed_ends x well seedName state
  have fin := LabelSteps.rotate_all (p := flipEnd) _ _ (seed_final_rotated x well seedName state) []
  rw [List.append_nil,List.append_nil] at fin
  have steps := (S.seed_steps seedName darts (seed_edgeAt x well seedName state) ends.1 ends.2).trans fin
  have plane := x.val.property.1
  have connF := labelConn_of_connected (p := flipEnd) (board D x) plane.1 plane.2.2.1 (boardRead x well seedName state)
    (boardRead_pairing x well seedName state) (board_vertexRows x well)
  have ne : [] ∉ (boardRows x).map (List.map (boardRead x well seedName state)) := by
    intro h
    obtain ⟨row,hrow,hnil⟩ := List.mem_map.mp h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hrow
    exact boardRow_ne_nil x u (List.map_eq_nil_iff.mp hnil)
  have conn := steps.label_conn ne connF
  rw [← rows] at conn
  exact connected_of_labelConn _ ((S.macro T E seedName).toMap_wellFormed labels) ℓ inj pair
    (fun l => by simp [flipEnd]) (Macro.toMap_vertexRows _) conn

/-- **The seed drawing of an input is a plane drawing with one component** (Lemmas 14.23 and 14.13). -/
theorem seed_isPlaneDrawing (x : Input D) (well : (board D x).WellFormed) (state : PublicExteriorSite (seedGraph x) → ℕ) :
    ((seedPlanOf x well seedName state).macro T E seedName).IsPlaneDrawing [(0,none)] := by
  set S := seedPlanOf x well seedName state
  refine Macro.isPlaneDrawing_of_connected _ (seed_isPlanar T E x well state) (seed_connected T E x well state) ?_
  have live := seed_live x
  have darts := seedPlanOf_darts_nodup x well seedName state live
  have labels := S.portLabels seedName T E seedName_inj darts (faceNext (board D x))
    (seedPlanOf_cycles x well seedName state live) (seedPlanOf_pairing x well seedName state live)
  obtain ⟨ℓ,_,_,rows⟩ := (S.macro T E seedName).portLabels_read labels
  -- a site, its seed vertex and the leg of its first corner
  obtain ⟨d0⟩ : Nonempty (Fin (board D x).dartCount) := ⟨⟨0,x.val.property.1.2.1⟩⟩
  set v := seedVertexOf x state (publicBlockFaceHost (seedGraph x) d0)
  have hv : v ∈ S.verts := List.mem_map_of_mem (mem_seedSites x _)
  have mem : (seedName 4 v.first,false) ∈ (S.labels seedName).flatten := by
    refine List.mem_flatten.mpr ⟨_,List.mem_append_left _ (List.mem_flatMap.mpr ⟨v,hv,List.mem_cons_self⟩),?_⟩
    exact List.mem_cons_self
  rw [← rows,← List.map_flatten] at mem
  obtain ⟨d,_,_⟩ := List.mem_map.mp mem
  exact Fin.pos d

end SymPlGH.Record.Direct
