module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitDenParts
public import SymPlGH.Paper.Section14RecordMoveM2DenotesFields

/-!
# The unshaded bigon on records: the record after the visit is the diagram of the state (Theorem 14.10, `The diagram`)

The readout leaves of the record after the visit spell the strings of their nodes (`VisitCtx.visit_readouts`), its
legs are those of the state after the visit (`VisitCtx.visit_legs`), and so are its corners
(`VisitCtx.visit_corners`); with the faces, darts, trees and letters, the record after the visit is the diagram of
the state after the visit (`VisitCtx.visit_denotesE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

mutual
theorem RTree.readoutLeaf_key_mem_keys : ∀ (t : RTree) (o : ℕ × ℕ × ℕ × ℕ), o ∈ t.readoutLeaves → o.1 ∈ t.keys
  | .equality cs, o, h => RForest.readoutLeaf_key_mem_keys cs o h
  | .crossing _ _ _ c, o, h => by
    simp only [RTree.readoutLeaves] at h
    simp only [RTree.keys, List.mem_cons]
    exact Or.inr (RTree.readoutLeaf_key_mem_keys c o h)
  | .readout _ _ _ _, o, h => by
    simp only [RTree.readoutLeaves, List.mem_singleton] at h
    subst h; simp [RTree.keys]
  | .corner _, o, h => by simp [RTree.readoutLeaves] at h
theorem RForest.readoutLeaf_key_mem_keys : ∀ (cs : RForest) (o : ℕ × ℕ × ℕ × ℕ), o ∈ cs.readoutLeaves →
    o.1 ∈ cs.keys
  | .nil, o, h => by simp [RForest.readoutLeaves] at h
  | .cons t rest, o, h => by
    simp only [RForest.readoutLeaves, RForest.keys, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (RTree.readoutLeaf_key_mem_keys t o h)
    · exact Or.inr (RForest.readoutLeaf_key_mem_keys rest o h)
end

mutual
theorem RTree.readoutLeaf_node_lt {b : ℕ} : ∀ (t : RTree), t.NodesBelow b → ∀ o ∈ t.readoutLeaves, o.2.2.1 < b
  | .equality cs, h, o, ho => RForest.readoutLeaf_node_lt cs h o ho
  | .crossing _ _ _ c, h, o, ho => RTree.readoutLeaf_node_lt c h.2 o ho
  | .readout _ _ _ _, h, o, ho => by simp [RTree.readoutLeaves] at ho; subst ho; exact h
  | .corner _, _, o, ho => by simp [RTree.readoutLeaves] at ho
theorem RForest.readoutLeaf_node_lt {b : ℕ} : ∀ (cs : RForest), cs.NodesBelow b → ∀ o ∈ cs.readoutLeaves,
    o.2.2.1 < b
  | .nil, _, o, ho => by simp [RForest.readoutLeaves] at ho
  | .cons t rest, h, o, ho => by
    simp only [RForest.readoutLeaves, List.mem_append] at ho
    rcases ho with ho | ho
    · exact RTree.readoutLeaf_node_lt t h.1 o ho
    · exact RForest.readoutLeaf_node_lt rest h.2 o ho
end

theorem replayFringes_nil (W : Word) : ∀ fs : List (Bool × CTree), replayFringes W fs [] = fs
  | [] => rfl
  | _ :: _ => rfl

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

section Parts

variable {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
  {e' : Dt ≃ Fin (V.visitRecord r ops).graph.count} (he' : ∀ x, (e' x).val = (e x).val)

/-- **The readout leaves after the visit spell the strings of their nodes.** -/
theorem visit_readouts : ∀ u ∈ (V.visitRecord r ops).rtrees, ∀ o ∈ u.readoutLeaves,
    (names (visitNm r e nm pl V) o.1 readSide 0 ((V.visitRecord r ops).program.word o.2.2.1).length).map t'.ltr =
      (V.visitRecord r ops).program.word o.2.2.1 := by
  intro u hu o ho
  rw [V.visitRecord_rtrees r ops] at hu
  have hmap := V.visitBase_trees_map r RTree.readoutLeaves (fun _ _ _ _ => rfl) (V.innerTree_readoutLeaves r)
  have hm : u.readoutLeaves ∈ r.trees.map RTree.readoutLeaves := by
    rw [← hmap]; exact List.mem_map_of_mem hu
  obtain ⟨u₀, hu₀, hue⟩ := List.mem_map.mp hm
  rw [← hue] at ho
  have hu₀' : u₀ ∈ r.rtrees := hu₀
  have hlt : o.2.2.1 < r.program.length := RTree.readoutLeaf_node_lt u₀ (c.si.treesBelow u₀ hu₀) o ho
  obtain ⟨more, hprog⟩ := (V.shapeKept_visitRecord r ops).program
  have hw : (V.visitRecord r ops).program.word o.2.2.1 = r.program.word o.2.2.1 := by
    rw [hprog]; exact WordProgram.word_append _ _ hlt
  have hk : o.1 < V.b :=
    c.hb o.1 (List.mem_flatMap.mpr ⟨u₀, hu₀', RTree.readoutLeaf_key_mem_keys u₀ o ho⟩)
  rw [hw, c.vf.ltr, names_congr nm _ o.1 readSide 0 _ (fun j => by rw [visitNm_old nm pl V hk])]
  exact c.den.2.2.2.1 u₀ hu₀' o ho

include he'

/-- **The legs after the visit are those of the trees of the record after the visit.** -/
theorem visit_legs : t'.legs.Perm (((V.visitRecord r ops).ctrees (visitNm r e nm pl V)).flatMap CTree.legs) := by
  have hkeyed := WBVisitKeys.visitRecord_stretchesKeyed (V := V) ops c.si.stretchesKeyed
  have hWold := white_fringeLegs c.hu e c.den_verts c.den_fringes c.si.stretchesKeyed c.den.2.2.2.2.1
  refine legs_of_darts c.hu' e' (c.visit_verts ops he') (c.visit_fringes ops he') hkeyed ?_
  intro x hx
  rw [OState.faceColour_of_base c.vf.base] at hx
  have hxL : x ∉ pl.L := fun h => by rw [c.vf.hostBlack x h] at hx; exact absurd hx (by decide)
  show (t'.fringes x).flatMap _ = []
  rw [c.vf.fringes x, c.vf.fsd_off x hxL, replayFringes_nil]
  exact hWold x hx

/-- **The corners after the visit** are the corner leaves of the trees of the record after the visit and the root
corners of the vertices. -/
theorem visit_corners : t'.corners.Perm (((V.visitRecord r ops).ctrees (visitNm r e nm pl V)).flatMap CTree.leaves ++
    t'.verts.map fun v => t'.cname v.root) :=
  corners_of_darts c.hu' e' (c.visit_verts ops he') (c.visit_fringes ops he')
    (WBVisitKeys.visitRecord_stretchesKeyed (V := V) ops c.si.stretchesKeyed)

end Parts

section Rec

variable (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
  (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
  (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (hrot : ops.rotInv = true)
include hF hK PL M hbl hrot

/-- **The record after the visit is the diagram of the state after the visit**, with the naming `visitNm` and the
same darts. -/
theorem visit_denotesE {e' : Dt ≃ Fin (V.visitRecord r ops).graph.count} (he' : ∀ x, (e' x).val = (e x).val) :
    DenotesE Kt K (V.visitRecord r ops) (visitNm r e nm pl V) e' t' :=
  ⟨c.den.1, ⟨(c.visit_darts ops he').1, (c.visit_darts ops he').2.1, (c.visit_darts ops he').2.2.1,
      (c.visit_darts ops he').2.2.2.1, (c.visit_darts ops he').2.2.2.2, c.visit_verts ops he',
      c.visit_fringes ops he', c.visit_faces hF hK PL M hbl ops hrot he'⟩,
    c.visit_letters ops he', c.visit_readouts ops, c.visit_legs ops he', c.visit_corners ops he'⟩

end Rec

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
