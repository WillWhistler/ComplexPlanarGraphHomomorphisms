module

public import SymPlGH.Paper.Section14RecordMoveM2DenotesAll

/-!
# The description of the cleaned state by the record after the contraction (Lemma 14.8, proof of Lemma 14.23)

The contraction ends with the closing of the cups of a dead neighbour (`m2CloseStage`), which writes to the program,
the expressions and the forms and gives the face of `ra` a new content only. A record that agrees with another in
this sense (`M2RotAgree`), whose trees refer to the program of the first, stands for the same trees of the diagram
(`strandTrees_agree`, `ctrees_agree`). So the record after the contraction describes the cleaned state after the move
as the record after its core does, given the faces (`M2Run.denotes_close`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Records that agree stand for the same trees -/

section Agree

variable {r₂ r₃ : Record} (hC : M2RotAgree r₂ r₃) (hB : Backward r₂.program)
  (hb : ∀ t ∈ r₂.rtrees, t.NodesBelow r₂.program.length)
include hC hB hb

theorem toCTree_agree (nm : Naming) {t : RTree} (ht : t ∈ r₂.rtrees) :
    t.toCTree r₃.program nm = t.toCTree r₂.program nm := by
  obtain ⟨more, hm⟩ := hC.program
  rw [hm]
  exact RTree.toCTree_append r₂.program more hB nm nm t (hb t ht) fun _ _ _ _ => rfl

theorem strandTrees_agree (nm : Naming) : r₃.strandTrees nm = r₂.strandTrees nm := by
  unfold Record.strandTrees
  rw [hC.vertexTrees, hC.stretches, hC.graph]
  congr 1
  · refine List.map_congr_left fun v hv => ?_
    rw [toCTree_agree hC hB hb nm (List.mem_append_left _ (List.mem_map_of_mem hv))]
  · refine List.flatMap_congr fun s hs => List.map_congr_left fun g hg => ?_
    rw [toCTree_agree hC hB hb nm (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem hg⟩))]

theorem ctrees_agree (nm : Naming) : r₃.ctrees nm = r₂.ctrees nm := by
  rw [Record.ctrees_eq, Record.ctrees_eq, strandTrees_agree hC hB hb nm]

end Agree

/-- **The closing stage agrees with the record it closes**: it writes to the program, the expressions and the forms
and changes one content. -/
theorem m2CloseStage_agree (dead : Bool) (top pos y : ℕ) (r₂ : Record) :
    M2RotAgree r₂ (m2CloseStage dead top pos y r₂) := by
  unfold m2CloseStage
  split
  · refine ⟨rfl, rfl, rfl, ?_, ⟨[.dual y], rfl⟩, rfl⟩
    simp only [List.map_map]
    refine List.map_congr_left fun f _ => ?_
    simp only [Function.comp_apply]
    split <;> rfl
  · exact M2RotAgree.refl r₂


/-! ## The record after the contraction -/

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r r' : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **A record that agrees with the record after the core of the contraction describes the cleaned state after the
move**, given the faces: the darts, trees, fringes, letters, readout leaves, legs and corners carry over. -/
theorem M2Run.denotes_close (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (hI : RunInv K r) (laws : KitLaws Kt letters decs) (R : M2Run Kt K letters decs PM r nm d st)
    {r₁ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁) (h : m2Core r₁ d = some r')
    (hu'' : UInv Kt letters decs PM (R.next.clean₃ Kt)) {r₃ : Record} (hC : M2RotAgree r' r₃)
    (hFaces : ∀ e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin r₃.graph.count,
      (∀ y, (e₃ y).val = rankBelow (r.graph.m2Keep (r.m2z d))
        (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y))) →
      ∃ outer inner, r₃.faces = outer :: inner ∧
        (∃ ds₀, (R.next.clean₃ Kt).pieces = [.face ds₀] ∧
          FaceMatch K r₃ (r₁.m2Naming nm d R.yf R.ys) e₃ (R.next.clean₃ Kt).frame.dc.entry
            (R.next.clean₃ Kt).ltr outer ds₀ (R.next.clean₃ Kt).outerMap (R.next.clean₃ Kt).frame.outerReading) ∧
        ∃ ws : List (WRec _), ws.Perm (R.next.clean₃ Kt).whites ∧
          List.Forall₂ (fun f (w : WRec _) =>
            FaceMatch K r₃ (r₁.m2Naming nm d R.yf R.ys) e₃ (R.next.clean₃ Kt).frame.dc.entry
              (R.next.clean₃ Kt).ltr f w.ds w.R ((R.next.clean₃ Kt).frame.dc.reading w.ds)) inner ws) :
    Denotes Kt K r₃ (r₁.m2Naming nm d R.yf R.ys) (R.next.clean₃ Kt) := by
  obtain ⟨hx₀, hx₀', hz₀⟩ := R.record_facts hu
  obtain ⟨hx, hx', -⟩ := hA.vertex_facts d hx₀ hx₀' hz₀
  have hB' : Backward r'.program := m2Core_backward hI₁ h hx hx' Kt
  have hb' : ∀ t ∈ r'.rtrees, t.NodesBelow r'.program.length := m2Core_treesBelow hI₁ h hx hx' Kt
  obtain ⟨e', he', hL', hR', hS', hC', hN'⟩ := R.clean_darts hA h
  have hV := R.clean_verts hD hc hu hI hA hI₁ h e' he'
  have hFr := R.clean_fringes hc hu hI laws hA hI₁ h e' he'
  have hltr : (R.next.clean₃ Kt).ltr = st.ltr := (clean₃_kept Kt R.next).2.2.2.2.2.1
  have hcnt : r'.graph.count = r₃.graph.count := by rw [hC.graph]
  set e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin r₃.graph.count := e'.trans (finCongr hcnt)
  have he₃ : ∀ y, (e₃ y).val = (e' y).val := fun y => rfl
  obtain ⟨vs, hvs, hVF⟩ := hV
  refine ⟨hD.dim, ⟨e₃, fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y hy => ?_, ⟨vs, hvs, ?_⟩,
    fun y => ?_, Denotes.faces_of_piece (hFaces e₃ fun y => by rw [he₃]; exact he' y)⟩, ?_, ?_, ?_, ?_⟩
  · rw [he₃, he₃, hC.graph]; exact hL' y
  · rw [he₃, he₃, hC.graph]; exact hR' y
  · rw [he₃, hC.graph]; exact hS' y
  · rw [he₃, hC.graph]; exact hC' y
  · rw [he₃, hC.graph]; exact hN' y hy
  · rw [hC.vertexTrees]
    refine forall₂_imp_mem_m2d hVF fun v _ w hw hvw => ⟨by rw [he₃]; exact hvw.1, ?_⟩
    rw [toCTree_agree hC hB' hb' _ (List.mem_append_left _ (List.mem_map_of_mem hw))]
    exact hvw.2
  · rw [he₃, hC.stretches]
    refine forall₂_imp_mem_m2d (hFr y) fun f _ g hg hfg => ⟨hfg.1, ?_⟩
    have hgs : g.2 ∈ r'.rtrees := by
      cases hl : r'.stretches.lookup (e' y).val with
      | none => rw [hl] at hg; simp at hg
      | some l =>
        rw [hl, Option.getD_some] at hg
        obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨((e' y).val, l), by rw [e]; simp,
          List.mem_map_of_mem hg⟩)
    rw [toCTree_agree hC hB' hb' _ hgs]
    exact hfg.2
  · rw [strandTrees_agree hC hB' hb']
    exact R.clean_letters hc hu hI laws hA hI₁ h e' he' hu'' ⟨vs, hvs, hVF⟩ hS'
  · intro t ht o ho
    rw [hC.rtrees] at ht
    obtain ⟨-, hlt⟩ := RTree.readoutLeaves_spec_m2d t (hb' t ht) o ho
    obtain ⟨more, hm⟩ := hC.program
    rw [hm, WordProgram.word_append _ _ hlt, hltr]
    exact R.next_readoutWords hD hu hI hA hI₁ h t ht o ho
  · rw [ctrees_agree hC hB' hb']
    exact R.clean_legs hc hu hI laws hA hI₁ h e' he' hu'' ⟨vs, hvs, hVF⟩ hD
  · rw [ctrees_agree hC hB' hb']
    exact R.clean_corners hc hu hI laws hA hI₁ h e' he' hu'' ⟨vs, hvs, hVF⟩

end SymPlGH.Paper.Section14Record
