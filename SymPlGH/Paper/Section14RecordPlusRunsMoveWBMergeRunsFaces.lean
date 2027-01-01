module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeGoneKeys
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv

/-!
# The faces of the merge against the record before it (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

Against the record `r` before the merge with the program after it, the merge with the dead root closed
(`Record.mergeCloseRoot`):

* keeps the expansions and the legs of the old expressions (`Record.mergeCloseRoot_old_expr`);
* sends its face `j` to the face `φ j` of `r`: the merged face to the face beyond, every other face `j` to
  `skipIdx fD j`, one to one onto the faces other than the disk (`mergeFaceMap`, `mergeFaceMap_facts`);
* every face other than the merged one keeps the expansion of its content and its reading
  (`Record.mergeCloseRoot_other_face`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## The map of the faces -/

/-- The face of the record before the merge of a face after it: the merged face goes to the face beyond `fB`, the
others skip the disk `fD`. -/
def mergeFaceMap (fB fD : ℕ) (j : ℕ) : ℕ := if j = shiftIdx fD fB then fB else skipIdx fD j

theorem skipIdx_shiftIdx {fD g : ℕ} (h : g ≠ fD) : skipIdx fD (shiftIdx fD g) = g := by
  unfold skipIdx shiftIdx; split <;> split <;> omega

/-- **The map of the faces**: the merged face is a face, and the faces after the merge go one to one onto the faces
before it other than the disk. -/
theorem mergeFaceMap_facts {n fB fD : ℕ} (hB : fB < n + 1) (hD : fD < n + 1) (hne : fB ≠ fD) :
    shiftIdx fD fB < n ∧
    (∀ f < n, mergeFaceMap fB fD f < n + 1) ∧ mergeFaceMap fB fD (shiftIdx fD fB) = fB ∧
    (∀ f < n, ∀ f' < n, mergeFaceMap fB fD f = mergeFaceMap fB fD f' → f = f') ∧
    (∀ f < n, mergeFaceMap fB fD f ≠ fD) ∧
    (∀ g < n + 1, g ≠ fD → ∃ f < n, mergeFaceMap fB fD f = g) := by
  have hm : shiftIdx fD fB < n := by unfold shiftIdx; split <;> omega
  have key : ∀ f, mergeFaceMap fB fD f = skipIdx fD f := by
    intro f
    unfold mergeFaceMap
    split
    · rename_i h; rw [h, skipIdx_shiftIdx hne]
    · rfl
  refine ⟨hm, fun f hf => ?_, by unfold mergeFaceMap; split <;> first | rfl | exact absurd rfl ‹_›, fun f _ f' _ h => ?_, fun f _ => ?_,
    fun g hg hgD => ⟨shiftIdx fD g, ?_, ?_⟩⟩
  · rw [key]; exact skipIdx_lt hf
  · rw [key, key] at h; exact skipIdx_injective fD h
  · rw [key]; exact skipIdx_ne fD f
  · unfold shiftIdx; split <;> omega
  · rw [key]; exact skipIdx_shiftIdx hgD

/-! ## The old expressions and the other faces -/

section Faces

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The old expressions keep their expansions and legs** after the merge with the dead root closed, against the
record before it with the program after it. -/
theorem Record.mergeCloseRoot_old_expr (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b))
      (fun v => K.gen v.src v.tgt v.f)) {r₀ : Record} {i : ℕ} {vis : Bool}
    (hl : Cat.WordsListed r₀.program) (hold : Cat.OldWords r₀.program) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hS : StageInv K letters r₀) (hFs : r₀.FormsSound K Kt) (hcov : r₀.Covered Cat K)
    (hsh : MergeContentShape r₀ i vis) (hT : (r₀.mergeCloseRoot ops i vis).WellTyped K) {c : ℕ}
    (hc : c < r₀.exprs.length) :
    Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis) c =
        Record.nodeTagged Cat K ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record) c ∧
      (r₀.mergeCloseRoot ops i vis).exprLegs K c =
        ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record).exprLegs K c := by
  have hext : r₀.Extends (r₀.mergeCloseRoot ops i vis) :=
    (Record.nodeTagged_mergeCloseRoot_close Cat K ops hl hold hCat hK hS hFs hcov hsh hT).1
  set R := r₀.mergeCloseRoot ops i vis with hR
  set r : Record := { r₀ with program := R.program } with hr
  have grow : Record.ProgGrow r₀ r := ⟨hext.program, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r₀ r := ⟨hCat, hNew, hK, hS.growInv, hcov, grow⟩
  have hon := itemsOn_of_wellTyped hS.typed
  refine ⟨?_, ?_⟩
  · rw [nodeTagged_extend_stage hCat hK hS hcov hext hc]
    exact (E.taggedAll _).symm
  · rw [exprLegs_extend hK hext hS.backward hS.exprsBelow hon _ hc,
      exprLegs_extend hK (Record.ProgGrow.extends grow) hS.backward hS.exprsBelow hon _ hc]

/-- **Every face other than the merged one keeps the expansion of its content and its reading**: the face `j` after
the merge is the face `skipIdx fD j` before it. -/
theorem Record.mergeCloseRoot_other_face (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r₀ : Record} {i : ℕ} {vis : Bool}
    (hl : Cat.WordsListed r₀.program) (hold : Cat.OldWords r₀.program) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hS : StageInv K letters r₀) (hFs : r₀.FormsSound K Kt) (hcov : r₀.Covered Cat K)
    (hsh : MergeContentShape r₀ i vis) (ht : MergeTreeShape r₀ i vis)
    (hT : (r₀.mergeCloseRoot ops i vis).WellTyped K) {f : ℕ}
    (hf : f < (r₀.mergeCloseRoot ops i vis).faces.length) (hjj : f ≠ r₀.mgFaceIdx i) :
    skipIdx (r₀.faceIdx i) f < r₀.faces.length ∧
    Record.nodeTagged Cat K (r₀.mergeCloseRoot ops i vis)
        (Record.faceContent (r₀.mergeCloseRoot ops i vis) f) =
      Record.nodeTagged Cat K ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record)
        (Record.faceContent ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record)
          (skipIdx (r₀.faceIdx i) f)) ∧
    Record.readingSlots Cat (r₀.mergeCloseRoot ops i vis) f =
      Record.readingSlots Cat ({ r₀ with program := (r₀.mergeCloseRoot ops i vis).program } : Record)
        (skipIdx (r₀.faceIdx i) f) := by
  set R := r₀.mergeCloseRoot ops i vis with hR
  set r : Record := { r₀ with program := R.program } with hr
  obtain ⟨-, hA2⟩ := Record.mergeCloseRoot_face_at hK hdim PL ops M hbl hS hFs hsh ht hf
  obtain ⟨hj', -, e1, e2⟩ := hA2 hjj
  set j' := skipIdx (r₀.faceIdx i) f with hj'd
  have hj'r : j' < r.faces.length := hj'
  have hcf : Record.faceContent R f = Record.faceContent r j' := by
    unfold Record.faceContent
    rw [List.getD_eq_getElem _ _ hf, List.getD_eq_getElem _ _ hj'r, e2]
  have hread : Record.faceReading (R.faces.getD f ([], [], 0)) =
      Record.faceReading (r.faces.getD j' ([], [], 0)) := by
    rw [List.getD_eq_getElem _ _ hf, List.getD_eq_getElem _ _ hj'r]
    unfold Record.faceReading; rw [e1]
  have hmem : r₀.faces[j']'hj' ∈ r₀.faces := List.getElem_mem _
  obtain ⟨its, hits, -⟩ := hS.contentItems _ hmem
  have hlt : Record.faceContent r j' < r₀.exprs.length := by
    have h := Record.exprLegs_lt hits
    have e : Record.faceContent r j' = (r₀.faces[j']'hj').2.2 := by
      unfold Record.faceContent; exact congrArg (fun x => x.2.2) (List.getD_eq_getElem _ _ hj'r)
    rw [e]; exact h
  refine ⟨hj', ?_, ?_⟩
  · rw [hcf]
    exact (Record.mergeCloseRoot_old_expr ops hl hold hCat hNew hK hS hFs hcov hsh hT hlt).1
  · rw [readingSlots_eq_itemSlots, readingSlots_eq_itemSlots, hread]; rfl

end Faces

end SymPlGH.Paper.Section14Record
