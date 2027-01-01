module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreMatch

/-!
# All faces of the record after the clearing match the cleared state (proof of Theorem 14.10, `Clearing`)

The first face of the cleared record matches the outer face of the cleared state, and the others match its white
faces in some order (`VertexClearedAt.faces_new`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem forall₂_three {α β γ δ : Type} {A : α → β → Prop} {B : α → γ → Prop} {C : β → δ → Prop}
    {E : γ → δ → Prop} : ∀ {xs : List α} {ys : List β} {zs : List γ} {us : List δ},
    List.Forall₂ A xs ys → List.Forall₂ B xs zs → List.Forall₂ C ys us →
    (∀ x y z u, A x y → B x z → C y u → x ∈ xs → y ∈ ys → u ∈ us → E z u) → List.Forall₂ E zs us
  | [], [], [], [], .nil, .nil, .nil, _ => .nil
  | _ :: _, _ :: _, _ :: _, _ :: _, .cons a ha, .cons b hb, .cons c hc, hE =>
    .cons (hE _ _ _ _ a b c List.mem_cons_self List.mem_cons_self List.mem_cons_self)
      (forall₂_three ha hb hc fun x y z u h₁ h₂ h₃ hx hy hu =>
        hE x y z u h₁ h₂ h₃ (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy) (List.mem_cons_of_mem _ hu))

theorem outerReading_of_face (st : OState Dt) {ds : List Dt} (hp : st.pieces = [.face ds]) :
    st.frame.outerReading = afterMark (st.deco.reading ds) markOne := by
  unfold Frame.outerReading
  show (match st.pieces with
    | [P] => afterMark (st.deco.pieceReading P) markOne
    | [P₁, P₂] => afterMark (st.deco.pieceReading P₁) markOne ++ afterMark (st.deco.pieceReading P₂) markTwo
    | _ => []) = _
  rw [hp]
  rfl

theorem itemLegs_perm {l l' : List Decision.Even.Open.Item} (h : l.Perm l') : (itemLegs l).Perm (itemLegs l') :=
  h.filterMap _

section Faces

variable {Kt : OpenKit} {K : RecordKit} {r : Record} {nm g : Naming}
    {e : Dt ≃ Fin r.graph.count} {S S₃ : OState Dt} {x : Dt} {u : VRec Dt} {dsx : List Dt} {chR : List RTree}
    {gpR : List (Option ℕ)} {ws : WordProgram} {chS : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    {ms : List (List Decision.Even.Open.Item)} {σ : ℕ → ℕ}

/-- **The faces of the record after the clearing match the cleared state.** -/
theorem VertexClearedAt.faces_new {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
    (h : VertexClearedAt Kt K r nm g e S S₃ x u dsx chR gpR ws chS cu ms σ)
    (hu : UInv Kt letters decs PM S) (hu₃ : UInv Kt letters decs PM S₃) (hI : StageInv K letters r)
    (hK : K.DetachedLocal) (hitm : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems)
    (hD : DenotesE Kt K r nm e S) :
    ∃ outer inner, (r.clearVertex (e x).val).faces = outer :: inner ∧
      (∃ ds₀, S₃.pieces = [.face ds₀] ∧ FaceMatch K (r.clearVertex (e x).val) g (clearEnum r (e x).val e)
        S₃.frame.dc.entry S₃.ltr outer ds₀ S₃.outerMap S₃.frame.outerReading) ∧
      ∃ wl : List (WRec Dt), wl.Perm S₃.whites ∧
        List.Forall₂ (fun f (w : WRec Dt) => FaceMatch K (r.clearVertex (e x).val) g (clearEnum r (e x).val e)
          S₃.frame.dc.entry S₃.ltr f w.ds w.R (S₃.frame.dc.reading w.ds)) inner wl := by
  obtain ⟨hdimK, ⟨hL, hR, -, -, -, -, hFr, outer₀, inner₀, hfaces, ⟨ds₀, hp₀, hmo⟩, wl, hwp, hwF⟩, -⟩ := hD
  obtain ⟨-, -, hfc, hprog, hexprs, -⟩ := Record.clearVertex_some h.data
  have hcont : ∀ f ∈ r.faces, f.2.2 < r.exprs.length := fun f hf => by
    obtain ⟨its, hl₁⟩ := hI.contentItems f hf
    exact lt_of_exprLegs_some hl₁.1
  obtain ⟨⟨more, hE⟩, hF2⟩ := clearFaces_spec K r ws (e x).val (splitCorners (chainToks chR gpR)) r.faces
    r.exprs r.forms hcont
  have hpre : r.exprs <+: (r.clearVertex (e x).val).exprs := ⟨more, by rw [hexprs, hE]⟩
  have hrel : ∀ f f' : List ℕ × List (List RItem) × ℕ, f'.1 = f.1 ∧ f'.2.1 = clearEntries r (e x).val (splitCorners (chainToks chR gpR)) f ∧
      (∀ ρ : Record, (clearFaces r ws (e x).val (splitCorners (chainToks chR gpR)) r.faces (r.exprs, r.forms)).2.1
        <+: ρ.exprs → nodeValue K ρ f'.2.2 = insCups ρ.program
          (clearFaceCups r ws (e x).val (splitCorners (chainToks chR gpR)) f) (nodeValue K ρ f.2.2)) →
      f'.1 = f.1 ∧ f'.2.1 = clearEntries r (e x).val (splitCorners (chainToks chR gpR)) f ∧
        nodeValue K (r.clearVertex (e x).val) f'.2.2 = insCups ws
          (clearFaceCups r ws (e x).val (splitCorners (chainToks chR gpR)) f)
          (nodeValue K (r.clearVertex (e x).val) f.2.2) := by
    intro f f' hff
    refine ⟨hff.1, hff.2.1, ?_⟩
    rw [hff.2.2 _ (by rw [hexprs]), hprog]
  have hF3 := hF2.imp fun {f f'} hff => hrel f f' hff
  rw [← hfc] at hF3
  generalize hcf : (r.clearVertex (e x).val).faces = cf at hF3
  rw [hfaces] at hF3
  cases hF3 with
  | cons hout hin =>
    rename_i outer' inner'
    refine ⟨outer', inner', rfl, ⟨ds₀, by rw [h.pieces, hp₀], ?_⟩, ?_⟩
    · have hp₃ : S₃.pieces = [.face ds₀] := by rw [h.pieces, hp₀]
      have hmem₀ : ds₀ ∈ facePieces S.pieces := by rw [hp₀]; simp [facePieces]
      have hmem₃ : ds₀ ∈ S₃.whites.map (·.ds) ++ facePieces S₃.pieces := by
        rw [hp₃]; simp [facePieces]
      refine h.face_match hu hu₃ hI hK hpre hitm hL hR hFr (hfaces ▸ List.mem_cons_self) hout hmo
        (hu.records.outerCycle ds₀ hmem₀).1 (hu.records.outerCycle ds₀ hmem₀).2 (fun t₃ L hL₃ => ?_)
        hdimK h.outer ?_
      · rw [outerReading_of_face S₃ hp₃]
        show ∃ t₄, (S₃.deco.reading ds₀).rotate _ = _
        rw [show S₃.deco.reading ds₀ = (L.map Sum.inl).rotate t₃ from hL₃, List.rotate_rotate]
        exact ⟨_, rfl⟩
      · rw [outerReading_of_face S₃ hp₃]
        exact (itemLegs_perm (List.rotate_perm _ _)).nodup_iff.mpr (uinv_reading_legs_nodup hu₃ hmem₃)
    · obtain ⟨wl₃, hW₃, hp₃⟩ := SymPlGH.Decision.Even.Open.perm_forall₂ hwp h.whites
      refine ⟨wl₃, hp₃, forall₂_three hwF hin hW₃ fun f w f' w₃ hfw hff hww hf hw hwu => ?_⟩
      have hwS : w ∈ S.whites := hwp.mem_iff.mp hw
      obtain ⟨hds, hR3⟩ := hww
      rw [hds]
      have hmem : w.ds ∈ S.whites.map (·.ds) := List.mem_map_of_mem hwS
      have hw₃ : w₃ ∈ S₃.whites := hp₃.mem_iff.mp hwu
      have hmem₃ : w.ds ∈ S₃.whites.map (·.ds) ++ facePieces S₃.pieces :=
        List.mem_append_left _ (by rw [← hds]; exact List.mem_map_of_mem hw₃)
      exact h.face_match hu hu₃ hI hK hpre hitm hL hR hFr (hfaces ▸ List.mem_cons_of_mem _ hf) hff hfw
        (hu.records.whiteCycle w.ds hmem).1 (hu.records.whiteCycle w.ds hmem).2 (fun t₃ L hL₃ => ⟨t₃, hL₃⟩)
        hdimK hR3 (uinv_reading_legs_nodup hu₃ hmem₃)

end Faces

end SymPlGH.Paper.Section14Record
