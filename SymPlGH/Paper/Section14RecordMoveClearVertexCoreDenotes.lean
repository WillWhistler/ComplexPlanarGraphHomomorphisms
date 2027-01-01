module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreFaceAll
public import SymPlGH.Paper.Section14RecordMoveM2DenotesFields

/-!
# The cleared record describes the cleared state (proof of Theorem 14.10, `Clearing`)

When the record `r` describes the unmarked state `S` and `S₃` is the state cleared at the vertex of the black corner
`x` as the record reads it (`VertexClearedAt`), the record `r.clearVertex (e x)` describes `S₃` with the naming of
the clearing (`VertexClearedAt.denotesE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem map_fst_modify_cv {β : Type} (f : ℕ × β → ℕ × β) (hf : ∀ s, (f s).1 = s.1) :
    ∀ (ss : List (ℕ × β)) (n : ℕ), (ss.modify n f).map Prod.fst = ss.map Prod.fst
  | [], _ => by simp
  | s :: ss, 0 => by simp [hf]
  | s :: ss, n + 1 => by simp [map_fst_modify_cv f hf ss n]

/-- **The stretches stay keyed** when more hanging trees end the stretch on the edge of a dart. -/
theorem appendStretch_keyed (ss : List (ℕ × List (Bool × RTree))) (i : ℕ) (more : List (Bool × RTree)) {m : ℕ}
    (h : (ss.map Prod.fst).Nodup ∧ ∀ s ∈ ss, s.1 < m) (hi : i < m) :
    ((appendStretch ss i more).map Prod.fst).Nodup ∧ ∀ s ∈ appendStretch ss i more, s.1 < m := by
  unfold appendStretch
  by_cases h₁ : ss.findIdx (fun s => s.1 == i) < ss.length
  · rw [if_pos h₁]
    have hk := map_fst_modify_cv (fun s : ℕ × List (Bool × RTree) => (s.1, s.2 ++ more)) (fun _ => rfl) ss
      (ss.findIdx fun s => s.1 == i)
    refine ⟨by rw [hk]; exact h.1, fun s hs => ?_⟩
    have : s.1 ∈ ss.map Prod.fst := by rw [← hk]; exact List.mem_map_of_mem hs
    obtain ⟨s', hs', he⟩ := List.mem_map.mp this
    rw [← he]; exact h.2 s' hs'
  · rw [if_neg h₁]
    by_cases h₂ : more = []
    · rw [if_pos h₂]; exact h
    · rw [if_neg h₂]
      have hni : i ∉ ss.map Prod.fst := by
        intro hm
        obtain ⟨s, hs, he⟩ := List.mem_map.mp hm
        have := List.findIdx_lt_length_of_exists (p := fun s : ℕ × List (Bool × RTree) => s.1 == i) ⟨s, hs, by simp [he]⟩
        exact h₁ this
      refine ⟨?_, fun s hs => ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨h.1, by simp, ?_⟩
        intro a ha b hb
        simp at hb
        rintro rfl
        exact hni (hb ▸ ha)
      · rcases List.mem_append.mp hs with hs | hs
        · exact h.2 s hs
        · simp at hs; rw [hs]; exact hi


section Denotes

variable {Kt : OpenKit} {K : RecordKit} {r : Record} {nm g : Naming}
    {e : Dt ≃ Fin r.graph.count} {S S₃ : OState Dt} {x : Dt} {u : VRec Dt} {dsx : List Dt} {chR : List RTree}
    {gpR : List (Option ℕ)} {ws : WordProgram} {chS : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    {ms : List (List Decision.Even.Open.Item)} {σ : ℕ → ℕ}

/-- **The cleared record describes the cleared state**, given that its readout leaves read the strings of their
nodes. -/
theorem VertexClearedAt.denotesE_of {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
    (h : VertexClearedAt Kt K r nm g e S S₃ x u dsx chR gpR ws chS cu ms σ)
    (hD : DenotesE Kt K r nm e S) (hu : UInv Kt letters decs PM S) (hu₃ : UInv Kt letters decs PM S₃)
    (hI : StageInv K letters r) (hK : K.DetachedLocal) (hitm : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems)
    (hro : ∀ t ∈ (r.clearVertex (e x).val).rtrees, ∀ o ∈ t.readoutLeaves,
      (names g o.1 readSide 0 ((r.clearVertex (e x).val).program.word o.2.2.1).length).map S₃.ltr =
        (r.clearVertex (e x).val).program.word o.2.2.1) :
    DenotesE Kt K (r.clearVertex (e x).val) g (clearEnum r (e x).val e) S₃ := by
  have hfaces := h.faces_new hu hu₃ hI hK hitm hD
  obtain ⟨hdim, ⟨hL, hR, hSh, hCol, hCn, ⟨vs, hvp, hvF⟩, hFr, -⟩, -, -, hlegs, -⟩ := hD
  have hS₃ : S₃.S = S.S := OState.S_of_base h.base
  have hsh₃ : S₃.C.shore = S.C.shore := OState.shore_of_base h.base
  have hc₃ : S₃.C.faceColour = S.C.faceColour := OState.faceColour_of_base h.base
  have hb₃ : S₃.black = S.black := OState.black_of_base h.base
  have hg : (r.clearVertex (e x).val).graph = r.graph := r.clearVertex_graph _
  obtain ⟨-, hst, -, hprog, -, -⟩ := Record.clearVertex_some h.data
  have hV' := h.verts_match hu hI.backward hI.treesBelow hI.fit hL hvp hvF
  have hFr' := h.fringes_match hI.backward hI.treesBelow hI.fit hR hSh hFr
  set e' := clearEnum r (e x).val e with he'
  have hV'' : ∃ vs : List (VRec Dt), vs.Perm S₃.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e' v.root).val = w.1 ∧ CTree.Matches Kt (S₃.C.shore v.root) v.tree
        (w.2.toCTree (r.clearVertex (e x).val).program g)) vs (r.clearVertex (e x).val).vertexTrees := by
    rw [hprog]; exact hV'
  have hFr'' : ∀ d, List.Forall₂ (fun (f : Bool × CTree) (t : Bool × RTree) => f.1 = t.1 ∧
      CTree.Matches Kt f.1 f.2 (t.2.toCTree (r.clearVertex (e x).val).program g)) (S₃.fringes d)
        (((r.clearVertex (e x).val).stretches.lookup (e' d).val).getD []) := by
    rw [hprog]; exact hFr'
  have hkeyed : ((r.clearVertex (e x).val).stretches.map Prod.fst).Nodup ∧
      ∀ s ∈ (r.clearVertex (e x).val).stretches, s.1 < (r.clearVertex (e x).val).graph.count := by
    rw [hst, hg]
    refine appendStretch_keyed _ _ _ hI.stretchesKeyed ?_
    show r.graph.right.getD (e x).val 0 < r.graph.count
    rw [← hR x]
    exact (e (S.S.right x)).isLt
  have hS'' : ∀ y, S₃.C.shore y = (r.clearVertex (e x).val).graph.shore.getD (e' y) false := by
    intro y; rw [hsh₃]; show _ = (r.clearVertex (e x).val).graph.shore.getD (e y).val false; rw [hg]; exact hSh y
  have hW : ∀ y, S.C.faceColour y = false → S.deco.fringeLegs y = [] :=
    white_fringeLegs hu e ⟨vs, hvp, hvF⟩ hFr hI.stretchesKeyed hlegs
  have hW₃ : ∀ y, S₃.C.faceColour y = false → S₃.deco.fringeLegs y = [] := by
    intro y hy
    rw [hc₃] at hy
    have hne : y ≠ S.S.right x := by
      rintro rfl
      have := S.C.colourAcrossEdge x
      rw [hy, faceColour_of_black h.black] at this
      exact absurd this (by decide)
    show (S₃.fringes y).flatMap _ = []
    rw [h.fringes, Function.update_of_ne hne]
    exact hW y hy
  refine ⟨hdim, ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, fun d hd => ?_, hV'', hFr'', hfaces⟩,
    letters_of_darts hu₃ e' hV'' hFr'' hkeyed hS'', hro, legs_of_darts hu₃ e' hV'' hFr'' hkeyed hW₃,
    corners_of_darts hu₃ e' hV'' hFr'' hkeyed⟩
  · show (e (S₃.S.left d)).val = (r.clearVertex (e x).val).graph.left.getD (e d).val 0
    rw [hg, hS₃]; exact hL d
  · show (e (S₃.S.right d)).val = (r.clearVertex (e x).val).graph.right.getD (e d).val 0
    rw [hg, hS₃]; exact hR d
  · exact hS'' d
  · show S₃.C.faceColour d = (r.clearVertex (e x).val).graph.shaded.getD (e d).val false
    rw [hg, hc₃]; exact hCol d
  · rw [hb₃] at hd
    show S₃.cname d = (r.clearVertex (e x).val).graph.cornerNames.getD (e d).val 0
    rw [hg, h.cname]; exact hCn d hd

end Denotes

end SymPlGH.Paper.Section14Record
