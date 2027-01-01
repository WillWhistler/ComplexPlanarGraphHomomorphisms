module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacHead
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacCovered

/-!
# The vacuum step on the runs: the head and the first rotation (Theorem 14.10, Lemma 14.40)

The row of the runs of the vacuum step (`Record.vacFull`) is followed on records with the program and the expressions
of the record after the step. It starts with the growth of the program and of the expressions
(`Record.stageHead_links`), and the content of the face beyond the stem of the deleted `Q` is then rotated by the
letters of the items `Y₁` read before the place of `β_N` (`Record.vacTrackY₁`): a content rotated in its face. The
record after the rotation keeps the runs of the diagram and has the facts of the row (`Record.vacTrackY₁_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- The record of the disk step of the vacuum step at the dart `i`, for the form `fm` of the disk with left wire `N`. -/
def Record.vacDiskRec (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (r : Record) (i N : ℕ) (fm : BVForm) : Record :=
  vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm (r.vacTrees i (K.wire N))

/-- **The record of the row after the first rotation**: the program and the expressions of the record after the
vacuum step, the trees and faces of `r`, the content of the face beyond rotated by the letters of `Y₁` (when `Y₁` is
not empty), reading `Y₂ Y₁`. -/
def Record.vacTrackY₁ (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (r : Record) (i N : ℕ) (fm fm₂ : BVForm) : Record :=
  if (r.vacSplit i (K.wire N)).1 = [] then r.withPEOf (r.vacFull ops i)
  else (r.withPEOf (r.vacFull ops i)).rotWrap (r.vacFaceIdx (r.graph.vacKb i))
    ((r.vacSplit i (K.wire N)).2 ++ (r.vacSplit i (K.wire N)).1)
    (vacRotStep ops r (r.vacSplit i (K.wire N)).1 (r.vacDiskRec ops i N fm, fm₂)).2.node

variable {r : Record} {i kb kz : ℕ} {ps : StripStack}

/-- **The head of the row and the first rotation keep the runs of the diagram**, and the record after them has the
facts of the row. -/
theorem Record.vacTrackY₁_facts (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (htr : Cat.TransColour) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops) (hFC : Cat.FormsCovered K ops)
    {fm fm₂ : BVForm} {N : ℕ} (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm)
    (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (hP : PlusInv Cat K r) (hFCr : FaceCover Cat K r) :
    PlusRunInvW Cat K (r.vacTrackY₁ ops i N fm fm₂) ∧ Record.WrapFacts Cat K (r.vacTrackY₁ ops i N fm fm₂) := by
  have hS := C.stage
  set F := r.vacFull ops i with hFdef
  have hSF := vacFull_stageInv C hF hK hdim PL ops hrot M hbl hvac
  have hcovF : Record.Covered Cat K F := vacFull_covered C hF hK hdim PL ops hrot M hbl hvac hCat hrc hFC hP.covered
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hEF, -⟩ := vac_beyond_stage C hF hK hdim PL ops hrot M hbl hvac hfm hL hfm₂
  have hne : r.faces ≠ [] := fun h => by have := C.site.fi_lt; rw [h] at this; simp at this
  obtain ⟨hch, F₁⟩ := Record.stageHead_links hS hEF hSF hcovF hCat hNew hK htr hP hFCr hne
  have hR₁ : PlusRunInvW Cat K (r.withPEOf F) := by
    have := plusRunInvW_of_links (Cat := Cat) (K := K) (rs := [r.withProgOf F, r.withPEOf F]) hP.runs hch
    simpa using this
  unfold Record.vacTrackY₁
  split_ifs with hY
  · exact ⟨hR₁, F₁⟩
  set Y₁ := (r.vacSplit i (K.wire N)).1 with hY₁
  set Y₂ := (r.vacSplit i (K.wire N)).2 with hY₂
  set fB := r.vacFaceIdx (r.graph.vacKb i) with hfB
  set r₂ := r.vacDiskRec ops i N fm with hr₂
  obtain ⟨hmem₂, hnode₂⟩ := vac_formOfNode_mem hfm₂
  obtain ⟨hYn, -, -, -, -⟩ := vac_split_inputs C hF (K.wire N) hmem₂ hnode₂
  obtain ⟨-, -, -, -, ⟨B, hB₂, hrd, -, -⟩⟩ := vac_readings C (K.wire N)
  -- the rotation node in the expressions after the step
  set ch := dualChain r r₂.program.length Y₁ with hch'
  set s₁ := r₂.vacPushWords ch.1 with hs₁
  have heq := vacRotStep_eq ops r hY (r₂, fm₂)
  have hrotE : (vacRotStep ops r Y₁ (r₂, fm₂)).1.exprs[r₂.exprs.length + 4]? =
      some (.rotate fm₂.node (itemsLetters' r Y₁)) := by
    rw [heq]
    exact pushExprs_getElem? s₁ _ 4 _ rfl
  have hnodeE : (vacRotStep ops r Y₁ (r₂, fm₂)).2.node = r₂.exprs.length + 4 := by
    rw [heq]; rfl
  have hfr : r.vacFull ops i = vacBeyondStep ops r N r.program.length fB fm₂ Y₁ Y₂ r₂ := vacFull_eq ops hfm hL hfm₂
  have hext : (vacRotStep ops r Y₁ (r₂, fm₂)).1.Extends F := by
    rw [hFdef, hfr]
    unfold vacBeyondStep
    exact (((vacExt_juxtStep ops N r.program.length _).vacTrans (vacExt_rotStep ops r Y₂ _)).vacTrans
      (vacExt_setContent _ _ _)).vacTrans (vacExt_setForm _ _ _)
  obtain ⟨new, hnew⟩ := hext.exprs
  have hFrot : (r.withPEOf F).exprs[r₂.exprs.length + 4]? = some (.rotate fm₂.node (itemsLetters' r Y₁)) := by
    show F.exprs[_]? = _
    rw [hnew, List.getElem?_append_left (by
      have := (List.getElem?_eq_some_iff.mp hrotE).1; exact this)]
    exact hrotE
  have hcB : Record.faceContent (r.withPEOf F) fB = fm₂.node := by
    rw [Record.withPEOf_faceContent, hnode₂]; rfl
  have hr₂e : r.exprs.length ≤ r₂.exprs.length := by
    obtain ⟨-, he, -⟩ := vacDiskStep_parts ops ops.unitTag r.program.length (r.vacFaceIdx i) fm
      (r.vacTrees i (K.wire N))
    show r.exprs.length ≤ (vacDiskStep _ _ _ _ _ _).exprs.length
    rw [he, List.length_append]; show r.exprs.length ≤ (r.vacTrees i (K.wire N)).exprs.length + _
    have : (r.vacTrees i (K.wire N)).exprs = r.exprs := rfl
    rw [this]; omega
  have hlt₂ : fm₂.node < r.exprs.length := by
    rw [hnode₂]
    have hmB : r.faces.getD fB ([], [], 0) ∈ r.faces := by
      rw [List.getD_eq_getElem _ _ C.site.fj_lt]; exact List.getElem_mem _
    obtain ⟨its, hl, -⟩ := hS.contentItems _ hmB
    exact Record.exprLegs_lt hl
  have hiw : ∀ it ∈ Y₁ ++ Y₂, (r.withPEOf F).itemWord it = r.itemWord it := by
    intro it hit
    obtain ⟨more, hmore⟩ := hEF.program
    exact WBVisitKeys.itemWord_extend (s := r) (s' := r.withPEOf F) rfl hmore (hYn it hit)
  have hn : itemsLetters' r Y₁ = (Y₁.flatMap (r.withPEOf F).itemWord).length := by
    unfold itemsLetters'
    rw [List.flatMap_congr fun it hit => hiw it (List.mem_append_left _ hit)]
  have hfiB : fB < (r.withPEOf F).faces.length := C.site.fj_lt
  have hrB : Record.faceReading ((r.withPEOf F).faces.getD fB ([], [], 0)) = Y₁ ++ Y₂ := by
    show Record.faceReading (r.faces.getD fB ([], [], 0)) = _
    rw [hrd, show Y₂ = r.vacOldFar i ++ B from hB₂, List.append_assoc]
  obtain ⟨hlink, F₂, -⟩ := Record.rotWrap_link (c'' := (vacRotStep ops r Y₁ (r₂, fm₂)).2.node) F₁ (hWL _) (hOW _) hfiB hrB (by rw [hnodeE, hcB]; exact hFrot)
    (by rw [hcB, hnodeE]; omega) hn
  exact ⟨hlink.plusRunInvW hR₁, F₂⟩

end SymPlGH.Paper.Section14Record
