module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafHub
public import SymPlGH.Paper.Section14RecordMoveShadedLeafFringes
public import SymPlGH.Paper.Section14RecordMoveM2DenotesFields

/-!
# The diagram after the shaded doubled leaf, but for its faces (Lemma 14.9(b), proof of Lemma 14.23)

Away from the final digon the state after the shaded doubled leaf is, but for its faces and the strings of its
readout leaves, the diagram of every record with the dart code `ubCode`, the vertex trees and stretches of the
operation and a program extending the program of the normal forms, under the naming after the move: its darts are
enumerated by the code, its vertex records and fringes match, and the letters, legs and corners are those of the
trees (`SLCase.Valid.denotes_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- The program of the normal forms extends the program of the record. -/
theorem Record.slProgram_extends {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) :
    ∃ more, r.slProgram d = r.program ++ more := by
  obtain ⟨a, ea⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
  obtain ⟨b, eb⟩ := (Record.sl_norm_x hI d shadedKit₀ false).grow
  obtain ⟨c, ec⟩ := (Record.sb_sLL_spec hI d).1
  refine ⟨c ++ b ++ a, ?_⟩
  show (r.slParts d).ny.2.1.1 = _
  rw [ea, eb]
  show (r.sbParts d).sLL.2 ++ b ++ a = _
  rw [ec]; simp

/-- The stretches kept and renumbered are keyed by distinct darts of the code. -/
theorem sl_stretches_keyed {K : RecordKit} {r : Record} (hrun : RunInv K r) (d : ℕ) :
    (((r.stretches.filter fun s => ubKeep r.graph d s.1).map
        fun s => (rankBelow (ubKeep r.graph d) s.1, s.2)).map Prod.fst).Nodup ∧
      ∀ s ∈ (r.stretches.filter fun s => ubKeep r.graph d s.1).map
        (fun s => (rankBelow (ubKeep r.graph d) s.1, s.2)), s.1 < (ubCode r.graph d).count := by
  obtain ⟨hnd, hlt⟩ := hrun.stretchesKeyed
  constructor
  · rw [List.map_map]
    have h₁ : ((r.stretches.filter fun s => ubKeep r.graph d s.1).map Prod.fst).Nodup := by
      exact hnd.sublist (List.Sublist.map _ List.filter_sublist)
    have : ((r.stretches.filter fun s => ubKeep r.graph d s.1).map
        (Prod.fst ∘ fun s => (rankBelow (ubKeep r.graph d) s.1, s.2))) =
        ((r.stretches.filter fun s => ubKeep r.graph d s.1).map Prod.fst).map (rankBelow (ubKeep r.graph d)) := by
      rw [List.map_map]; rfl
    rw [this]
    refine h₁.map_on fun a ha b hb hab => rankBelow_injective _ ?_ ?_ hab
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha; exact (List.mem_filter.mp hs).2
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb; exact (List.mem_filter.mp hs).2
  · intro s hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hm, hk⟩ := List.mem_filter.mp hs₀
    exact rankBelow_lt _ (hlt s₀ hm) hk

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]
  {st : OState D} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}

/-- **The state after the shaded doubled leaf is the diagram of the record after the move, but for its faces and the
strings of its readout leaves**, away from the final digon. -/
theorem SLCase.Valid.denotes_parts (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) (hcl : st.Clean)
    {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y)
    (ha : Applies r .shadedLeaf (e y).val) (hf : r.graph.slFinal (e y).val = false) {r' : Record}
    (hg : r'.graph = ubCode r.graph (e y))
    (hvt : r'.vertexTrees = ((r.vertexTrees.set (if r.graph.slSide (e y).val then (r.sbParts (e y).val).ix else
        (r.sbParts (e y).val).iy) ((if r.graph.slSide (e y).val then (r.sbParts (e y).val).vx else
          (r.sbParts (e y).val).vy).1.1, r.slHubTree (e y).val)).eraseIdx
            (if r.graph.slSide (e y).val then (r.sbParts (e y).val).iy else (r.sbParts (e y).val).ix)).map
              fun v => (rankBelow (ubKeep r.graph (e y)) v.1, v.2))
    (hst : r'.stretches = (r.stretches.filter fun s => ubKeep r.graph (e y) s.1).map
      fun s => (rankBelow (ubKeep r.graph (e y)) s.1, s.2))
    (hprog : ∃ m, r'.program = r.slProgram (e y).val ++ m) :
    UInv Kt letters decs PM (k.final Kt) ∧ ∃ e' : k.Dart ≃ Fin r'.graph.count,
      (∀ z, (e' z).val = rankBelow (ubKeep r.graph (e y)) (e ((k.move₁.cut k.S₀.C).flag z))) ∧
      ((∀ z, (e' ((k.final Kt).S.left z)).val = r'.graph.left.getD (e' z) 0) ∧
        (∀ z, (e' ((k.final Kt).S.right z)).val = r'.graph.right.getD (e' z) 0) ∧
        (∀ z, (k.final Kt).C.shore z = r'.graph.shore.getD (e' z) false) ∧
        (∀ z, (k.final Kt).C.faceColour z = r'.graph.shaded.getD (e' z) false) ∧
        (∀ z, (k.final Kt).black z = true → (k.final Kt).cname z = r'.graph.cornerNames.getD (e' z) 0)) ∧
      (∃ vs : List (VRec k.Dart), vs.Perm (k.final Kt).verts ∧ List.Forall₂ (fun (v : VRec k.Dart) (w : ℕ × RTree) =>
        (e' v.root).val = w.1 ∧ CTree.Matches Kt ((k.final Kt).C.shore v.root) v.tree
          (w.2.toCTree r'.program (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy))) vs r'.vertexTrees) ∧
      (∀ z, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
        CTree.Matches Kt f.1 f.2 (g.2.toCTree r'.program (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)))
        ((k.final Kt).fringes z) ((r'.stretches.lookup (e' z).val).getD [])) ∧
      (r'.stretches.map Prod.fst).Nodup ∧ (∀ s ∈ r'.stretches, s.1 < r'.graph.count) := by
  have hdeg := sl_deg_of_final hd hf
  have inv := SLCase.Valid.stateInv hu hp spot hb move hcd h
  obtain ⟨a, -, -, -, -⟩ := SLCase.Valid.next_verts h inv hdeg
  obtain ⟨-, hdisj⟩ := SLCase.Valid.final_spec laws hcp hu hp spot hb move hcd h
  have hU : UInv Kt letters decs PM (k.final Kt) := by
    rcases hdisj with ⟨-, hU, -⟩ | ⟨hE, -⟩
    · exact hU
    · exact (hE.false a.root).elim
  obtain ⟨e₀, he₀, hL', hR', hS', hC', hN'⟩ := SLCase.Valid.darts h hd
  have hcount : (ubCode r.graph (e y)).count = r'.graph.count := by rw [hg]
  let e' : k.Dart ≃ Fin r'.graph.count := e₀.trans (finCongr hcount)
  have hv : ∀ z, (e' z).val = (e₀ z).val := fun z => rfl
  obtain ⟨m₂, hm₂⟩ := hprog
  obtain ⟨m₁, hm₁⟩ := Record.slProgram_extends hrun (e y).val
  have hws₁ : ∃ m, r'.program = r.program ++ m := ⟨m₁ ++ m₂, by rw [hm₂, hm₁, List.append_assoc]⟩
  obtain ⟨vs, hvs, hF⟩ := SLCase.Valid.verts_match h hd hu hrun hcl hp spot hb move hcd ha hdeg r'.program
    hws₁ ⟨m₂, hm₂⟩ e₀ he₀
  obtain ⟨mm, hmm⟩ := hws₁
  have hkey := sl_stretches_keyed hrun (e y)
  refine ⟨hU, e', fun z => by rw [hv]; exact he₀ z, ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_,
    fun z hz => ?_⟩, ⟨vs, hvs, ?_⟩, fun z => ?_, ?_, ?_⟩
  · rw [hv, hv, hg]; exact hL' z
  · rw [hv, hv, hg]; exact hR' z
  · rw [hv, hg]; exact hS' z
  · rw [hv, hg]; exact hC' z
  · rw [hv, hg]; exact hN' z hz
  · rw [hvt]
    exact hF.imp fun v w hvw => ⟨by rw [hv]; exact hvw.1, hvw.2⟩
  · have := SLCase.Valid.fringes_match h hd hrun hu hcl ha k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy mm e₀ he₀ z
    rw [hst, hv, hmm]
    exact this
  · rw [hst]; exact hkey.1
  · rw [hst, hg]; exact hkey.2

/-- **The letters, legs and corners of the state after the shaded doubled leaf are those of the trees of the record
after the move**, away from the final digon. -/
theorem SLCase.Valid.denotes_fields (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) (hcl : st.Clean)
    {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y)
    (ha : Applies r .shadedLeaf (e y).val) (hf : r.graph.slFinal (e y).val = false) {r' : Record}
    (hg : r'.graph = ubCode r.graph (e y))
    (hvt : r'.vertexTrees = ((r.vertexTrees.set (if r.graph.slSide (e y).val then (r.sbParts (e y).val).ix else
        (r.sbParts (e y).val).iy) ((if r.graph.slSide (e y).val then (r.sbParts (e y).val).vx else
          (r.sbParts (e y).val).vy).1.1, r.slHubTree (e y).val)).eraseIdx
            (if r.graph.slSide (e y).val then (r.sbParts (e y).val).iy else (r.sbParts (e y).val).ix)).map
              fun v => (rankBelow (ubKeep r.graph (e y)) v.1, v.2))
    (hst : r'.stretches = (r.stretches.filter fun s => ubKeep r.graph (e y) s.1).map
      fun s => (rankBelow (ubKeep r.graph (e y)) s.1, s.2))
    (hprog : ∃ m, r'.program = r.slProgram (e y).val ++ m) :
    (∀ t ∈ r'.strandTrees (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy),
      ∀ a ∈ t.2.legs.zip (t.2.word (Kt.strand t.1)), (k.final Kt).ltr a.1 = a.2) ∧
    (k.final Kt).legs.Perm ((r'.ctrees (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)).flatMap
      CTree.legs) ∧
    (k.final Kt).corners.Perm ((r'.ctrees (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)).flatMap
      CTree.leaves ++ (k.final Kt).verts.map fun v => (k.final Kt).cname v.root) := by
  obtain ⟨hU, e', -, ⟨-, -, hS, hC, -⟩, hV, hFr, hk₁, hk₂⟩ :=
    SLCase.Valid.denotes_parts laws hcp h hd hu hrun hcl hp spot hb move hcd ha hf hg hvt hst hprog
  have hW : ∀ z, (k.final Kt).C.faceColour z = false → (k.final Kt).deco.fringeLegs z = [] := by
    intro z hz
    have hfr := SLCase.Valid.final_fringes h hd hrun hu hcl z
    have hcol : st.C.faceColour ((k.move₁.cut k.S₀.C).flag z) = false := by
      rw [← hz, (SLCase.final_kept (Kt := Kt) k).2.2.1]
      show _ = (k.move₁.cut k.S₀.C).colouring.faceColour z
      rw [(k.move₁.cut k.S₀.C).faceColour z, (SLCase.Valid.base h).2.2.1]
    rw [deco_fringeLegs_m2d, hfr, fringes_nil_of_white hd hrun hcol]
    rfl
  exact ⟨letters_of_darts hU e' hV hFr ⟨hk₁, hk₂⟩ hS, legs_of_darts hU e' hV hFr ⟨hk₁, hk₂⟩ hW,
    corners_of_darts hU e' hV hFr ⟨hk₁, hk₂⟩⟩

end SymPlGH.Paper.Section14Record
