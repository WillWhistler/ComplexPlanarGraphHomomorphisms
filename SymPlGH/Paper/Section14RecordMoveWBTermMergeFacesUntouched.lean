module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeNames
public import SymPlGH.Paper.Section14RecordMoveWLPFaces
public import SymPlGH.Paper.Section14RecordMoveWLPBeyondOuter

/-!
# The unshaded bigon on records: the faces the merge does not touch (Theorem 14.10)

A face of the state before the merge that does not read the white corner beyond the stem of the deleted `P` reads,
stripped of the marks and cleaned of the ghosts, as before the merge on the surviving darts, with the same entries
(`merge_strip_reading`, `merge_canon_entry`); the face of the record that matches it in the cleaned state before the
merge, its darts numbered by rank, matches it in the cleaned state after the merge (`merge_face_untouched`).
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

/-- The darts of a list of dart numbers through an enumeration. -/
theorem mem_dartsOf_enum {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) (l : List ℕ) (x : Dt) :
    x ∈ dartsOf e l ↔ (e x).val ∈ l := by
  simp only [dartsOf, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · next hlt =>
      simp only [Option.some.injEq] at h
      subst h
      simpa using hi
    · simp at h
  · intro h
    exact ⟨(e x).val, h, by simp⟩

section Untouched

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

/-- The decorations of the merge read a face that does not read the corner beyond the stem as before. -/
theorem mgDeco_reading_same {L : List D} (hL : ∀ w ∈ L, st.S.right w ≠ st.mgBeyond pl) :
    (st.mgDeco pl).reading L = st.deco.reading L := by
  apply Deco.reading_congr_seg
  · rfl
  · rfl
  intro w hw
  show st.mgSeg pl (st.S.right w) = st.seg (st.S.right w)
  simp only [OState.mgSeg, Function.update_of_ne (hL w hw)]

/-- **The reading after the merge, marks stripped**, at the original addresses. -/
theorem merge_strip_reading (L : List (move.cut st.C).Dart) :
    (st.mgNext Kt move).strip.deco.reading L = ((st.mgDeco pl).reading (L.map (move.cut st.C).flag)).filter notMark := by
  show (((st.mgNext Kt move).deco).stripSeg).reading L = _
  rw [Deco.stripSeg_reading]
  congr 1
  exact st.onCut_reading (move.cut st.C) (st.mgData Kt move) rfl L

/-- **A face off the corner beyond the stem reads, marks stripped, as before the merge.** -/
theorem merge_strip_reading_same {L : List D} (hsurv : ∀ x ∈ L, ∃ y, (move.cut st.C).flag y = x)
    (hL : ∀ w ∈ L, st.S.right w ≠ st.mgBeyond pl) :
    (st.mgNext Kt move).strip.deco.reading (pullList (move.cut st.C).flag L) = st.strip.deco.reading L := by
  rw [merge_strip_reading move, pullList_map_of_surv _ hsurv, mgDeco_reading_same hL, OState.strip_deco,
    Deco.stripSeg_reading]

include inv dat in
/-- **A face off the corner beyond the stem reads, cleaned, as before the merge.** -/
theorem merge_canon_reading_same {L : List D} (hsurv : ∀ x ∈ L, ∃ y, (move.cut st.C).flag y = x)
    (hL : ∀ w ∈ L, st.S.right w ≠ st.mgBeyond pl) :
    (st.mgNext Kt move).strip.canonBase.deco.reading (pullList (move.cut st.C).flag L) =
      st.strip.canonBase.deco.reading L := by
  rw [merge_canon_reading_eq inv dat move, pullList_map_of_surv _ hsurv, merge_canon_reading hL]

include inv dat in
/-- **The cleaned entries after the merge** at darts off the corner beyond the stem are those before it. -/
theorem merge_canon_entry (y y' : (move.cut st.C).Dart)
    (hy' : st.S.right ((move.cut st.C).flag y') ≠ st.mgBeyond pl) :
    (st.mgNext Kt move).strip.canonBase.deco.entry y y' =
      st.strip.canonBase.deco.entry ((move.cut st.C).flag y) ((move.cut st.C).flag y') := by
  rw [merge_canon_deco inv dat move, Deco.comap_entry _ _ (fun e => (move.cut st.C).mate e)]
  show (mgCanonDeco st pl st.strip.ghostLegsAll).entry _ _ = _
  rw [canonBase_deco_eq]
  simp only [Deco.entry, Deco.fringeLegs, mgCanonDeco]
  congr 1
  simp only [OState.mgSeg, Function.update_of_ne hy']

include inv dat in
/-- **A face that the merge does not touch**: the face of the record matching a face of the cleaned state before
the merge that does not read the corner beyond the stem, its darts numbered by rank, matches the face of the cleaned
state after the merge, when its items read as before and its content keeps its value. -/
theorem merge_face_untouched {K : RecordKit} {r r' : Record} {nm nm' : Naming} {m m' : ℕ} (e : D ≃ Fin m)
    (e' : (move.cut st.C).Dart ≃ Fin m') (rank : ℕ → ℕ)
    (hrank : ∀ y, (e' y).val = rank (e ((move.cut st.C).flag y))) (keep : ℕ → Bool)
    (hkeep : ∀ x, (∃ y, (move.cut st.C).flag y = x) ↔ keep (e x) = true)
    {f : List ℕ × List (List RItem) × ℕ} {w : WRec D}
    (hL : ∀ x ∈ w.ds, st.S.right x ≠ st.mgBeyond pl)
    (hf : FaceMatch K r nm e st.strip.canonBase.deco.entry st.ltr f w.ds
      (ghostCapMap (fun n => Kt.dim (st.ltr n).1) st.strip.ghostList (itemLegs (st.strip.deco.reading w.ds))
        (itemLegs (st.strip.canonBase.deco.reading w.ds)) w.R) (st.strip.canonBase.deco.reading w.ds))
    (hdarts : ∀ i ∈ f.1, i < m ∧ keep i = true)
    (hlegs : ∀ its ∈ f.2.1, readingLegs r'.program nm' its = readingLegs r.program nm its)
    (hcont : contentMap K r' f.2.2 = contentMap K r f.2.2) :
    FaceMatch K r' nm' e' (st.mgNext Kt move).strip.canonBase.deco.entry (st.mgNext Kt move).ltr
      (f.1.map rank, f.2.1, f.2.2) (pullList (move.cut st.C).flag w.ds)
      (ghostCapMap (fun n => Kt.dim ((st.mgNext Kt move).ltr n).1) (st.mgNext Kt move).strip.ghostList
        (itemLegs ((st.mgNext Kt move).strip.deco.reading (pullList (move.cut st.C).flag w.ds)))
        (itemLegs ((st.mgNext Kt move).strip.canonBase.deco.reading (pullList (move.cut st.C).flag w.ds))) w.R)
      ((st.mgNext Kt move).strip.canonBase.deco.reading (pullList (move.cut st.C).flag w.ds)) := by
  have hsurv : ∀ x ∈ w.ds, ∃ y, (move.cut st.C).flag y = x := fun x hx => by
    obtain ⟨-, j, t, hds, -⟩ := hf
    have : x ∈ dartsOf e f.1 := by rw [hds, List.mem_rotate] at hx; exact hx
    rw [mem_dartsOf_enum] at this
    exact (hkeep x).2 (hdarts _ this).2
  rw [merge_strip_reading_same move hsurv hL, merge_canon_reading_same inv dat move hsurv hL,
    merge_ghostList inv dat move]
  exact faceMatch_untouched e e' (move.cut st.C).flag rank hrank keep hkeep hf hdarts
    (fun y y' _ hy' => merge_canon_entry inv dat move y y' (hL _ hy')) hlegs hcont

include inv dat in
/-- **The outer face, when the merge does not touch it**: the face of the record matching the cleaned outer face before
the merge, its darts numbered by rank, matches the cleaned outer face after the merge. -/
theorem merge_outer_untouched {K : RecordKit} {r r' : Record} {nm nm' : Naming} {m m' : ℕ} (e : D ≃ Fin m)
    (e' : (move.cut st.C).Dart ≃ Fin m') (rank : ℕ → ℕ)
    (hrank : ∀ y, (e' y).val = rank (e ((move.cut st.C).flag y))) (keep : ℕ → Bool)
    (hkeep : ∀ x, (∃ y, (move.cut st.C).flag y = x) ↔ keep (e x) = true)
    {f : List ℕ × List (List RItem) × ℕ} {ds₀ : List D} (hp : st.pieces = [.face ds₀])
    (hk : st.mgKz pl ∉ ds₀) (hL : ∀ x ∈ ds₀, st.S.right x ≠ st.mgBeyond pl)
    (hf : FaceMatch K r nm e st.strip.canonBase.deco.entry st.ltr f ds₀ (st.strip.canonU Kt).outerMap
      (st.strip.canonU Kt).frame.outerReading)
    (hdarts : ∀ i ∈ f.1, i < m ∧ keep i = true)
    (hlegs : ∀ its ∈ f.2.1, readingLegs r'.program nm' its = readingLegs r.program nm its)
    (hcont : contentMap K r' f.2.2 = contentMap K r f.2.2) :
    FaceMatch K r' nm' e' (st.mgNext Kt move).strip.canonBase.deco.entry (st.mgNext Kt move).ltr
      (f.1.map rank, f.2.1, f.2.2) (pullList (move.cut st.C).flag ds₀)
      ((st.mgNext Kt move).strip.canonU Kt).outerMap ((st.mgNext Kt move).strip.canonU Kt).frame.outerReading := by
  have hsurv : ∀ x ∈ ds₀, ∃ y, (move.cut st.C).flag y = x := fun x hx => by
    obtain ⟨-, j, t, hds, -⟩ := hf
    have : x ∈ dartsOf e f.1 := by rw [hds, List.mem_rotate] at hx; exact hx
    rw [mem_dartsOf_enum] at this
    exact (hkeep x).2 (hdarts _ this).2
  have hpX : (st.mgNext Kt move).pieces = [.face (pullList (move.cut st.C).flag ds₀)] := by
    show st.pieces.map (Piece.pullTo (move.cut st.C).flag) = _
    rw [hp]; rfl
  have hXread : (st.mgNext Kt move).deco.reading (pullList (move.cut st.C).flag ds₀) = st.deco.reading ds₀ := by
    have := st.onCut_reading (move.cut st.C) (st.mgData Kt move) rfl (pullList (move.cut st.C).flag ds₀)
    rw [pullList_map_of_surv _ hsurv] at this
    rw [← mgDeco_reading_same hL]
    exact this
  have hro : ((st.mgNext Kt move).strip.canonU Kt).frame.outerReading = (st.strip.canonU Kt).frame.outerReading := by
    show (st.mgNext Kt move).strip.canonBase.frame.outerReading = st.strip.canonBase.frame.outerReading
    rw [outerReading_face (st.mgNext Kt move).strip.canonBase hpX, outerReading_face st.strip.canonBase hp,
      merge_canon_reading_same inv dat move hsurv hL]
  have hom : ((st.mgNext Kt move).strip.canonU Kt).outerMap = (st.strip.canonU Kt).outerMap := by
    show ghostCapMap _ (st.mgNext Kt move).strip.ghostList (itemLegs (st.mgNext Kt move).strip.frame.outerReading)
      (itemLegs (st.mgNext Kt move).strip.canonBase.frame.outerReading) (st.mgNext Kt move).strip.outerMap =
      ghostCapMap _ st.strip.ghostList (itemLegs st.strip.frame.outerReading)
      (itemLegs st.strip.canonBase.frame.outerReading) st.strip.outerMap
    have h₁ : (st.mgNext Kt move).strip.frame.outerReading = st.strip.frame.outerReading := by
      rw [strip_outerReading _ hpX, strip_outerReading _ hp, hXread]
    have h₂ : (st.mgNext Kt move).strip.canonBase.frame.outerReading = st.strip.canonBase.frame.outerReading := hro
    have h₃ : (st.mgNext Kt move).strip.outerMap = st.strip.outerMap := by
      show (st.mgNext Kt move).stripMap = st.stripMap
      unfold OState.stripMap
      rw [hpX, hp]
      have hmo : (st.mgNext Kt move).outerMap = st.outerMap := by
        show st.mgOuterMap pl Kt = _
        unfold OState.mgOuterMap
        rw [if_neg (by rw [hp]; simpa [facePieces] using hk)]
      simp only [hmo, hXread]
    rw [h₁, h₂, h₃, merge_ghostList inv dat move]
    rfl
  rw [hro, hom]
  exact faceMatch_untouched e e' (move.cut st.C).flag rank hrank keep hkeep hf hdarts
    (fun y y' _ hy' => merge_canon_entry inv dat move y y' (hL _ hy')) hlegs hcont

end Untouched

end SymPlGH.Paper.Section14Record
