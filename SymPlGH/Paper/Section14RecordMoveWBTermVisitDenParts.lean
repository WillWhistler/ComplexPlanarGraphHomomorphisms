module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitFacesAll
public import SymPlGH.Paper.Section14RecordMoveWBTermVacVerts
public import SymPlGH.Paper.Section14RecordMoveWBTermVacRest

/-!
# The unshaded bigon on records: the darts, trees and letters after the visit (Theorem 14.10, `The diagram`)

The record after the visit describes the state after the visit dart by dart (`VisitCtx.visit_darts`), its vertex
trees and hanging trees match those of the state (`VisitCtx.visit_verts`, `VisitCtx.visit_fringes`), and the legs of
its trees carry the letters of their words (`VisitCtx.visit_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

variable {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
  {e' : Dt ≃ Fin (V.visitRecord r ops).graph.count} (he' : ∀ x, (e' x).val = (e x).val)
include he'

/-- **The record after the visit describes the state after the visit dart by dart.** -/
theorem visit_darts :
    (∀ x, (e' (t'.S.left x)).val = (V.visitRecord r ops).graph.left.getD (e' x) 0) ∧
    (∀ x, (e' (t'.S.right x)).val = (V.visitRecord r ops).graph.right.getD (e' x) 0) ∧
    (∀ x, t'.C.shore x = (V.visitRecord r ops).graph.shore.getD (e' x) false) ∧
    (∀ x, t'.C.faceColour x = (V.visitRecord r ops).graph.shaded.getD (e' x) false) ∧
    (∀ x, t'.black x = true → t'.cname x = (V.visitRecord r ops).graph.cornerNames.getD (e' x) 0) := by
  have hS : t'.S = t.S := OState.S_of_base c.vf.base
  have hg := V.visitRecord_graph r ops
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · rw [he', he', hS, hg]; exact c.den_L x
  · rw [he', he', hS, hg]; exact c.den_R x
  · rw [he', OState.shore_of_base c.vf.base, hg]; exact c.den_shore x
  · rw [he', OState.faceColour_of_base c.vf.base, hg]; exact c.den_colour x
  · rw [he', c.vf.cname, hg]
    rw [OState.black_of_base c.vf.base] at hx
    exact c.den_cname x hx

theorem visit_toCTree (hP : V.PQ < r.program.length) (nm' : Naming) :
    ∀ u ∈ (V.visitBase r).rtrees, u.toCTree (V.visitRecord r ops).program nm' = u.toCTree r.program nm' :=
  fun u hu => by
    obtain ⟨more, hm⟩ := (V.shapeKept_visitRecord r ops).program
    rw [hm]
    exact RTree.toCTree_append r.program more c.si.backward nm' nm' u
      (V.visitBase_treesBelow r hP c.si.treesBelow u hu) (fun _ _ _ _ => rfl)

/-- **The vertex trees after the visit match.** -/
theorem visit_verts : ∃ vs : List (VRec Dt), vs.Perm t'.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
    (e' v.root).val = w.1 ∧ CTree.Matches Kt (t'.C.shore v.root) v.tree
      (w.2.toCTree (V.visitRecord r ops).program (visitNm r e nm pl V))) vs (V.visitRecord r ops).vertexTrees := by
  obtain ⟨vs, hp, hf⟩ := c.verts_match
  refine ⟨vs, hp, ?_⟩
  rw [V.visitRecord_vertexTrees r ops]
  refine forall₂_imp_mem_both hf fun v _ w hw ⟨h₁, h₂⟩ => ⟨by rw [he']; exact h₁, ?_⟩
  rw [c.visit_toCTree ops he' c.hP _ w.2 (List.mem_append_left _ (List.mem_map_of_mem hw))]
  exact h₂

/-- **The hanging trees after the visit match.** -/
theorem visit_fringes : ∀ x, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
    CTree.Matches Kt f.1 f.2 (g.2.toCTree (V.visitRecord r ops).program (visitNm r e nm pl V))) (t'.fringes x)
      (((V.visitRecord r ops).stretches.lookup (e' x).val).getD []) := by
  intro x
  have h0 := c.fringes_match x
  rw [he', V.visitRecord_stretches r ops]
  refine forall₂_imp_mem_both h0 fun f _ g hg ⟨h₁, h₂⟩ => ⟨h₁, ?_⟩
  have hgr : g.2 ∈ (V.visitBase r).rtrees := by
    cases hl : (r.stretches.map (V.stretchAfter r)).lookup (e x).val with
    | none => rw [hl] at hg; simp at hg
    | some l =>
      rw [hl, Option.getD_some] at hg
      obtain ⟨l₁, l₂, e₀, -⟩ := List.lookup_eq_some_iff.mp hl
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨((e x).val, l), ?_, List.mem_map_of_mem hg⟩)
      show _ ∈ r.stretches.map (V.stretchAfter r)
      rw [e₀]; exact List.mem_append_right _ List.mem_cons_self
  rw [c.visit_toCTree ops he' c.hP _ g.2 hgr]
  exact h₂

/-- **The legs of the trees after the visit carry the letters of their words.** -/
theorem visit_letters : ∀ u ∈ (V.visitRecord r ops).strandTrees (visitNm r e nm pl V),
    ∀ a ∈ u.2.legs.zip (u.2.word (Kt.strand u.1)), t'.ltr a.1 = a.2 :=
  letters_of_conjuncts (e := e') (fun x => (c.visit_darts ops he').2.2.1 x) (c.visit_verts ops he')
    (c.visit_fringes ops he') (fun v hv => SymPlGH.Decision.Even.Open.UInv.nodesRead_verts c.hu' v hv)
    (fun x f hf => SymPlGH.Decision.Even.Open.UInv.nodesRead_fringes c.hu' x f hf)
    (WBVisitKeys.visitRecord_stretchesKeyed ops c.si.stretchesKeyed)

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
