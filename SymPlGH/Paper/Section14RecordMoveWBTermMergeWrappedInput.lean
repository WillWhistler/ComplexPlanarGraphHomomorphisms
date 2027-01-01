module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeWrapped
public import SymPlGH.Paper.Section14RecordMoveWBTermMergePre
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeState

/-!
# The unshaded bigon on records: the record after the visit describes the wrapped state before the merge
(Theorem 14.10)

A record describing the cleaning after the host visit (`OState.clean₃` of its strip) describes the state listed for
the merge (`OState.mgPre`) with the roots that become ghost strips wrapped, stripped of its marks and with every ghost
removed at once (`denotesE_mgPre_wrapped`): the cleaning is similar to the wrapped state with every ghost removed at
once (`clean₃_similar_canonU_wrapIf`), and the state listed for the merge is that state relisted.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

theorem flatten_rotate_perm (l : List (List D)) (k : List D → ℕ) :
    (l.map fun L => L.rotate (k L)).flatten.Perm l.flatten := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons L l ih =>
      simp only [List.map_cons, List.flatten_cons]
      exact (List.rotate_perm L (k L)).append ih

theorem itemLegs_stripSeg_reading (dc : Deco D) (L : List D) :
    itemLegs (dc.stripSeg.reading L) = itemLegs (dc.reading L) := by
  rw [Deco.stripSeg_reading, itemLegs_filter_notMark]

/-- **A record describing a wrapped state, stripped and with every ghost removed at once, describes it relisted**:
the records of the vertices and the black faces up to order (each black face rotated), the inner white faces up to
order, each listed from another dart. -/
theorem DenotesE.wrapIf_relist {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    {s s' : OState D} (h : DenotesE Kt K r nm e ((s.wrapIf deadStrip).strip.canonU Kt))
    (hu : UInv Kt letters decs PM (s.wrapIf deadStrip).strip) {ds₀ : List D} (hp : s.pieces = [.face ds₀])
    (hb : s'.base = s.base) (hdeco : s'.deco = s.deco) (hpieces : s'.pieces = s.pieces)
    (houter : s'.outerMap = s.outerMap) (hltr : s'.ltr = s.ltr) (hlegs : s'.legs = s.legs)
    (hcorners : s'.corners = s.corners) (hv : s'.verts.Perm s.verts)
    (hbl : s'.blacks.flatten.Perm s.blacks.flatten) (kw : WRec D → ℕ)
    (hw : s'.whites.Perm (s.whites.map fun w => w.rotate s.deco (kw w))) :
    DenotesE Kt K r nm e ((s'.wrapIf deadStrip).strip.canonU Kt) := by
  set u := (s.wrapIf deadStrip).strip with hudef
  have hpu : u.pieces = [.face ds₀] := hp
  have hdeco' : (s'.wrapIf deadStrip).deco = (s.wrapIf deadStrip).deco := hdeco
  have hpieces' : (s'.wrapIf deadStrip).pieces = (s.wrapIf deadStrip).pieces := hpieces
  have houter' : (s'.wrapIf deadStrip).outerMap = (s.wrapIf deadStrip).outerMap := houter
  have hstrip : (s'.wrapIf deadStrip).stripMap = (s.wrapIf deadStrip).stripMap := by
    unfold OState.stripMap
    rw [hdeco', hpieces', houter']
  refine h.canonU_relist (u' := (s'.wrapIf deadStrip).strip) ?_ ?_ hpieces hstrip hltr hlegs hcorners ?_ hbl s.deco
    ?_ kw hw (uinv_ghostLegs_nodup hu) ?_
  · exact hb
  · show (s'.wrapIf deadStrip).deco.stripSeg = (s.wrapIf deadStrip).deco.stripSeg
    rw [hdeco']
  · show (s'.verts.map _).map _ |>.Perm ((s.verts.map _).map _)
    exact (hv.map _).map _
  · intro L
    show itemLegs (s.deco.reading L) = itemLegs ((s.wrapIf deadStrip).deco.stripSeg.reading L)
    rw [itemLegs_stripSeg_reading]
    rfl
  · intro w hw'
    have hcu := uinv_canonU hu hpu
    have hm : w.ds ∈ (u.canonU Kt).whites.map (·.ds) ++ facePieces (u.canonU Kt).pieces := by
      refine List.mem_append_left _ ?_
      have e : (u.canonU Kt).whites.map (·.ds) = u.whites.map (·.ds) := by
        simp only [OState.canonU, List.map_map, Function.comp_def]
      rw [e]
      exact List.mem_map_of_mem hw'
    exact uinv_reading_legs_nodup hcu hm

/-- **The record after the visit describes the wrapped state before the merge**: a record describing the cleaning of
the state after the host visit describes the state listed for the merge with the roots that become ghost strips
wrapped, stripped and with every ghost removed at once. -/
theorem denotesE_mgPre_wrapped {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    {st₀ s : OState D} {d : D} (h₀ : WBAt st₀ d)
    (hb : s.base = st₀.base) (hs : OpenInv Kt letters decs PM s) {dsx dsy : List D} {psx psQ : SymPlGH.Decision.Even.Open.StripStack}
    {ys : List ℕ} {Tr Ty : CForest} {Fx F₂ : List D} {D₆ : List ℕ → ℂ}
    (hx : (⟨d, st₀.S.left⁻¹ d :: st₀.S.left⁻¹ (st₀.S.left⁻¹ d) :: dsx, .strip (SymPlGH.Decision.Even.Open.stackWord psQ) (stackFirst psQ) ys
      (.copy (.cons (SymPlGH.Decision.Even.Open.stackOn psx (.leaf (s.cname (st₀.S.left⁻¹ (st₀.S.left⁻¹ d))))) Tr))⟩ :
        VRec D) ∈ s.verts)
    (hy : (⟨facePerm st₀.S d, st₀.S.right d :: st₀.S.left⁻¹ (st₀.S.right d) :: dsy,
      .copy (.cons (.leaf (s.cname (st₀.S.left⁻¹ (st₀.S.right d)))) Ty)⟩ : VRec D) ∈ s.verts)
    (hF₁ : (st₀.S.right d :: Fx) ∈ s.blacks) (hF₂ : F₂ ∈ s.blacks) (heF₂ : st₀.S.right (facePerm st₀.S d) ∈ F₂)
    (fr₁ : s.fringes (st₀.S.right d) = []) (fr₂ : s.fringes (st₀.S.left⁻¹ d) = [])
    (hw : (⟨[facePerm st₀.S d, d], D₆⟩ : WRec D) ∈ s.whites) (hsegB : s.seg (st₀.S.right d) = [])
    {ds₀ : List D} (hp : s.pieces = [.face ds₀]) (hD : DenotesE Kt K r nm e (s.strip.clean₃ Kt)) :
    DenotesE Kt K r nm e
      (((OState.mgPre st₀ s d dsx dsy psx psQ ys Tr Ty Fx F₂ D₆).wrapIf deadStrip).strip.canonU Kt) := by
  obtain ⟨-, -, hv, ⟨kb, hbl⟩, hwp, hdeco, hbase⟩ :=
    h₀.mgPre_spec hb hs hx hy hF₁ hF₂ heF₂ fr₁ fr₂ hw hsegB
  have hus : UInv Kt letters decs PM s.strip := OState.uinv_strip hs.inv hs.supply hp
  have hps : s.strip.pieces = [.face ds₀] := hp
  have hsw : (s.wrapIf deadStrip).strip = s.strip.wrapIf CTree.ghostStripRoot := strip_wrapIf CTree.ghostStripRoot s
  have huw : UInv Kt letters decs PM (s.wrapIf deadStrip).strip := by
    rw [hsw]; exact uinv_wrapIf _ hus
  have h₁ : DenotesE Kt K r nm e ((s.wrapIf deadStrip).strip.canonU Kt) := by
    rw [hsw]; exact hD.of_similar (clean₃_similar_canonU_wrapIf hus hps)
  exact h₁.wrapIf_relist huw hp (hbase.trans hb.symm) hdeco rfl rfl rfl rfl rfl hv
    ((hbl.flatten).trans (flatten_rotate_perm _ kb)) _ hwp

end SymPlGH.Paper.Section14Record
