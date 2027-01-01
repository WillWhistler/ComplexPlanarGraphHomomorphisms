module

public import SymPlGH.Paper.Section14RecordEntranceFormsSoundRefs
public import SymPlGH.Paper.Section14RecordEntranceFormsValues

/-!
# The maps of the stored forms of `D₀` are free (Lemma 14.21, proof of Lemma 14.23, `Boxes`)

Every sector, pair of sectors, face and fixed scalar of the record `entranceWithForms` keeps the live nodes of the
record and adds the map and the node of its form (`sectorStep_live`, `pairStep_live`, `faceStep_live`). So at the
record of `D₀` with forms, the maps and the nodes of the stored forms are distinct and referred to by no node
(`entranceWithForms_live`): the map of a form is referred to by no node and is no content of a face, and no two
forms share a node or a map (`entranceWithForms_mapsFree`, `entranceWithForms_formsNodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

theorem sectorStep_live (s : Bool) (key m o k : ℕ) (r : Record) {old : List ℕ} (h : r.Live old) :
    (sectorStep C x wt ops B banks s key m o k r).1.Live
      (old ++ [(sectorStep C x wt ops B banks s key m o k r).2.map,
        (sectorStep C x wt ops B banks s key m o k r).2.node]) := by
  unfold sectorStep
  split_ifs
  · exact boxStep_live banks _ _ _ _ r h
  · exact cupStep_live _ r h
  · exact rotStep_live ops _ _ (boxStep_live banks _ _ _ _ r h)
  · exact closeStep_live _ _ (juxtStep_live ops banks (bankBase C x wt) _
      (boxStep_live banks _ _ _ _ _ (rotStep_live ops _ _ (boxStep_live banks _ _ _ _ r h))))

theorem dartStep_live (d : Fin (board D x).dartCount) (r : Record) {old : List ℕ} (h : r.Live old) :
    (dartStep C x wt ops B banks d r).1.Live
      (old ++ [(dartStep C x wt ops B banks d r).2.map, (dartStep C x wt ops B banks d r).2.node]) :=
  sectorStep_live C x wt ops B banks (shoreSide (dartSite x d)) (wt (dartSite x d)) (halfDegree x (dartSite x d))
    (siteOffset x (dartSite x d)) (sectorIndex x d) r h

theorem pairStep_live (dR dL : Fin (board D x).dartCount) (r : Record) {old : List ℕ} (h : r.Live old) :
    (pairStep C x wt ops B banks dR dL r).1.Live
      (old ++ [(pairStep C x wt ops B banks dR dL r).2.map, (pairStep C x wt ops B banks dR dL r).2.node]) := by
  have he := rotStep_live ops (dartKeepDual x dR) 1 (boxStep_live banks (bankBase C x wt) B.eTag C.edgeBox
    [dartKeep x dR, dartKeep x dL] r h (R := B.eR) (L := B.eL))
  have hsR := dartStep_live C x wt ops B banks dR _ he
  have hc₁ := closeStep_live 1 (dartKeep x dR) (juxtStep_live ops banks (bankBase C x wt) _ hsR)
  have hr₁ := rotStep_live ops (dartKeepDual x dL) 1 hc₁
  have hsL := dartStep_live C x wt ops B banks dL _ hr₁
  exact closeStep_live _ _ (juxtStep_live ops banks (bankBase C x wt) _ hsL)

theorem pairsRest_live : ∀ (l : List (Fin (board D x).dartCount)) (rf : Record × BVForm) {old : List ℕ},
    rf.1.Live (old ++ [rf.2.map, rf.2.node]) →
    (pairsRest C x wt ops B banks l rf).1.Live
      (old ++ [(pairsRest C x wt ops B banks l rf).2.map, (pairsRest C x wt ops B banks l rf).2.node])
  | [], _, _, h => h
  | [_], _, _, h => h
  | dR :: dL :: l, rf, old, h => by
    rw [pairsRest]
    exact pairsRest_live l _ (juxtStep_live ops banks (bankBase C x wt) _ (pairStep_live C x wt ops B banks dR dL rf.1 h))

theorem faceStep_live (d : Fin (board D x).dartCount) (r : Record) {old : List ℕ} (h : r.Live old) :
    (faceStep C x wt ops B banks d r).1.Live
      (old ++ [(faceStep C x wt ops B banks d r).2.map, (faceStep C x wt ops B banks d r).2.node]) := by
  unfold faceStep
  split
  · exact pairsRest_live C x wt ops B banks _ _ (pairStep_live C x wt ops B banks _ _ r h)
  · exact boxStep_live banks _ _ _ _ r h

theorem scalarsStep_live : ∀ (cs : List ℕ) (rf : Record × BVForm) {old : List ℕ},
    rf.1.Live (old ++ [rf.2.map, rf.2.node]) →
    (scalarsStep cs rf).1.Live (old ++ [(scalarsStep cs rf).2.map, (scalarsStep cs rf).2.node])
  | [], _, _, h => h
  | c :: cs, rf, _, h => scalarsStep_live cs (scalarStep c rf) (scalarStep_live c h)

theorem facesStep_live : ∀ (first : Bool) (ds : List (Fin (board D x).dartCount)) (r : Record) {old : List ℕ},
    r.Live old → (facesStep C x wt ops B banks first ds r).1.Live
      (old ++ (facesStep C x wt ops B banks first ds r).2.2.flatMap fun f => [f.map, f.node])
  | _, [], r, old, h => by simpa [facesStep] using h
  | first, d :: ds, r, old, h => by
    simp only [facesStep]
    have hrf : (if first = true then scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
        else faceStep C x wt ops B banks d r).1.Live (old ++
          [(if first = true then scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
            else faceStep C x wt ops B banks d r).2.map,
           (if first = true then scalarsStep (entranceScalars C x wt) (faceStep C x wt ops B banks d r)
            else faceStep C x wt ops B banks d r).2.node]) := by
      split
      · exact scalarsStep_live _ _ (faceStep_live C x wt ops B banks d r h)
      · exact faceStep_live C x wt ops B banks d r h
    have := facesStep_live false ds _ hrf
    simpa [List.flatMap_cons, List.append_assoc] using this

theorem perm_flatMap_mapNode : ∀ l : List BVForm,
    (l.flatMap fun f => [f.map, f.node]).Perm (l.map BVForm.map ++ l.map BVForm.node)
  | [] => .nil
  | f :: l => by
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
    exact ((perm_flatMap_mapNode l).cons f.node |>.trans List.perm_middle.symm).cons f.map

/-- **The live nodes of the record of `D₀` with forms**: the maps and the nodes of the stored forms. -/
theorem entranceWithForms_live :
    (entranceWithForms C x wt ops B banks).Live ((entranceWithForms C x wt ops B banks).forms.map BVForm.map ++
      (entranceWithForms C x wt ops B banks).forms.map BVForm.node) := by
  have h0 : (entranceBase C x wt K banks).Live [] := ⟨Record.refsFree_nil _ rfl, List.nodup_nil⟩
  have h := facesStep_live C x wt ops B banks true (faceStarts x) _ h0
  rw [List.nil_append] at h
  have hp := perm_flatMap_mapNode (facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)).2.2
  exact ⟨h.1.mono fun c hc => hp.symm.subset hc, hp.nodup_iff.mp h.2⟩

/-- **The maps of the forms are free** (`RunInv.mapsFree` at the record of `D₀` with forms). -/
theorem entranceWithForms_mapsFree :
    ∀ fm ∈ (entranceWithForms C x wt ops B banks).forms,
      fm.map ∉ (entranceWithForms C x wt ops B banks).exprs.flatMap ENode.refs ∧
        ∀ f ∈ (entranceWithForms C x wt ops B banks).faces, fm.map ≠ f.2.2 := by
  intro fm hfm
  have hl := entranceWithForms_live C x wt ops B banks
  have hm : fm.map ∈ (entranceWithForms C x wt ops B banks).forms.map BVForm.map := List.mem_map_of_mem hfm
  refine ⟨(hl.1.2.2 _ (List.mem_append_left _ hm)).2, fun f hf => ?_⟩
  have e := facesStep_forms C x wt K ops B banks true (faceStarts x) (entranceBase C x wt K banks)
  have hn : f.2.2 ∈ (entranceWithForms C x wt ops B banks).forms.map BVForm.node := by
    show f.2.2 ∈ (facesStep C x wt ops B banks true (faceStarts x) (entranceBase C x wt K banks)).2.2.map BVForm.node
    rw [e]; exact List.mem_map_of_mem hf
  have hnd := hl.2
  rw [List.nodup_append] at hnd
  exact hnd.2.2 _ hm _ hn

/-- **The forms stand at distinct nodes with distinct maps** (`RunInv.formsNodup` at the record of `D₀` with
forms). -/
theorem entranceWithForms_formsNodup :
    ((entranceWithForms C x wt ops B banks).forms.map BVForm.node).Nodup ∧
      ((entranceWithForms C x wt ops B banks).forms.map BVForm.map).Nodup := by
  have hnd := (entranceWithForms_live C x wt ops B banks).2
  rw [List.nodup_append] at hnd
  exact ⟨hnd.2.1, hnd.1⟩

end Instance

end SymPlGH.Paper.Section14Record
