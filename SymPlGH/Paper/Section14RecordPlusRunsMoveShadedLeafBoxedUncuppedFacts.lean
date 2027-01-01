module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupHolds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedLeafWidth
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxRowHolds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeSb
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvRotTyped

/-!
# The runs of the shaded doubled leaf: facts of the record with the cups of `W` absorbed (proof of Lemma 14.23)

The record with the cups of `W` absorbed (`Record.slUncupped`) has the program of the record after the move and the
expressions of the record before the box, so it is well typed and covered as that record is
(`slUncuppedTyped_of`, `Record.slUncupped_covered`), and every node of its expressions with its legs has an expansion
(`Record.slUncupped_plusAt`). No key from the first fresh key past the fresh crossings of `V` on is a key of its
crossings, readout leaves or readings (`slUncuppedFreshKey_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The record with the cups absorbed is covered** when the record after the move is. -/
theorem slUncupped_covered {r R : Record} {d N : ℕ} (hI : RunInv K r) (hcov : Record.Covered Cat K R)
    (hRL : ∃ more, R.program = (r.sbParts d).sL.2 ++ more) :
    Record.Covered Cat K (r.slUncupped ops scale R d N) :=
  slCupExprs_covered ops hI hcov hRL

/-- **A node of the record with the cups absorbed with its legs has an expansion.** -/
theorem slUncupped_plusAt {r R : Record} {d N : ℕ} (hWL : Cat.WordsListed R.program) (hOW : Cat.OldWords R.program)
    (hT : (r.slUncupped ops scale R d N).WellTyped K) (hcov : Record.Covered Cat K (r.slUncupped ops scale R d N)) :
    ∀ j, j < (r.slUncupped ops scale R d N).exprs.length → ∃ x,
      Record.plusAt Cat (Cat.legTag (r.slUncupped ops scale R d N).program) K (r.slUncupped ops scale R d N) j =
        some x := by
  intro j hj
  obtain ⟨src, tgt, hl, -⟩ := hT j hj
  exact Record.plusAt_some (r := r.slUncupped ops scale R d N) hWL hOW hT hcov hl

/-- **The keys of the record with the cups absorbed lie below the first fresh key past the fresh crossings of `V`.** -/
theorem slUncupped_keys_lt {r R : Record} {d N : ℕ}
    (hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) :
    (∀ p κ, (κ, p) ∈ Record.crossingItems (r.slUncupped ops scale R d N) →
      κ < r.slFreshKey ops R d + r.slNV₀ d) ∧
    (∀ x ∈ Record.readoutItems (r.slUncupped ops scale R d N), x.1 < r.slFreshKey ops R d + r.slNV₀ d) ∧
    ∀ f < (r.slUncupped ops scale R d N).faces.length,
      ∀ t ∈ Record.readingSlots Cat (r.slUncupped ops scale R d N) f, t.1 < r.slFreshKey ops R d + r.slNV₀ d := by
  have hb : (r.slPreBox ops R d).sbKeyBound ≤ r.slFreshKey ops R d := by unfold slFreshKey; omega
  have hpre : ∀ it ∈ (r.slPreBox ops R d).allItems, it.key < r.slFreshKey ops R d + r.slNV₀ d := fun it hit => by
    have := slPreBox_item_lt ops r R d hit; omega
  refine ⟨fun p κ h => ?_, fun x hx => ?_, fun f hf t ht => ?_⟩
  · rw [slUncupped_eq_stage, boxStage_cross] at h
    rcases h with h | ⟨j, hj, rfl, -⟩
    · have := slBase_cross_lt ops r R d h; simp only at this; omega
    · simp only [slBoxKf]; have := List.mem_range.mp hj; omega
  · rw [slUncupped_eq_stage, boxStage_read] at hx
    have := slBase_read_lt ops r R d hx; omega
  · rw [readingSlots_eq_itemSlots] at ht
    unfold Record.itemSlots at ht
    obtain ⟨it, hit, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
    show it.key < _
    have hfl : (r.slPreBox ops R d).faces.length = r.faces.length := slPreBox_faces_length ops r R d
    have hUf : (r.slUncupped ops scale R d N).faces = ((r.slPreBox ops R d).faces.set
        (Section14Record.faceOf r (r.graph.L d))
        ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1,
          [r.slVNear ops R d ++ (r.slBoxSg d ++ r.slBoxM d)], (r.slRf₂ ops d).2.node)) ++
        [([], [r.slBoxCr d ++ r.slVFar ops R d], (r.slCoarse ops scale d N).2.node)] := rfl
    have hfresh : ∀ j, j < r.slNV₀ d → r.slBoxKf ops R d j < r.slFreshKey ops R d + r.slNV₀ d := fun j hj => by
      simp only [slBoxKf]; omega
    have hW' : Section14Record.faceOf r (r.graph.L d) < (r.slPreBox ops R d).faces.length := by rw [hfl]; exact hW
    have hrd : ∀ y ∈ r.slBoxSg d ++ r.slBoxM d ++ r.slBoxCr d, y.key < r.slFreshKey ops R d + r.slNV₀ d := by
      intro y hy
      apply hpre
      refine mem_allItems_of_faceReading (g := Section14Record.faceOf r (r.graph.L d)) ?_
      rw [slPreBox_reading_W ops r R d hW]
      obtain ⟨l, hp, hs⟩ := slBox_rest_subperm r d
      exact hs.subset (hp.mem_iff.mpr hy)
    rw [hUf, List.getD_eq_getElem?_getD] at hit
    by_cases hfb : f < r.faces.length
    · rw [List.getElem?_append_left (by simp [hfl, hfb])] at hit
      by_cases hfW : f = Section14Record.faceOf r (r.graph.L d)
      · subst hfW
        rw [List.getElem?_set_self hW'] at hit
        simp only [Option.getD_some, faceReading_single, List.mem_append] at hit
        rcases hit with hit | hit | hit
        · rw [slVNear_eq] at hit
          obtain ⟨j, hj, rfl⟩ := mem_slNK ops r R d hit
          exact hfresh _ (by omega)
        · exact hrd it (List.mem_append_left _ (List.mem_append_left _ hit))
        · exact hrd it (List.mem_append_left _ (List.mem_append_right _ hit))
      · rw [List.getElem?_set_ne (Ne.symm hfW), ← List.getD_eq_getElem?_getD] at hit
        exact hpre it (mem_allItems_of_faceReading hit)
    · have hfe : f = r.faces.length := by
        have := hf; rw [hUf] at this; simp [hfl] at this; omega
      subst hfe
      rw [List.getElem?_append_right (by simp [hfl])] at hit
      simp only [List.length_set, hfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
        faceReading_single, List.mem_append] at hit
      rcases hit with hit | hit
      · exact hrd it (List.mem_append_right _ hit)
      · rw [slVFar_eq] at hit
        obtain ⟨j, hj, rfl⟩ := mem_slFK ops r R d hit
        exact hfresh _ (by omega)

end Record

section Holds

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The record with the cups absorbed is well typed**, as the record before the box. -/
theorem slUncuppedTyped_of (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) :
    SLUncuppedTyped D Cat K Kt letters decs PM ops test scale := by
  rintro x r r' d N ⟨hH, hA, -, hPG, -, -, hFCG, hop, hH', hcov', -, -⟩
  obtain ⟨-, -, -, hWF⟩ := slPreBox_row_holds D Cat K Kt letters decs PM ops test scale hCat hNew hK htr hF hWL hOW
    x r r' d hH hA hPG hFCG hop hH' hcov'
  exact vac_wellTyped_congr_pe rfl rfl hWF.typed

/-- **A key absent from the record with the cups absorbed**: the first fresh key past the fresh crossings of `V`. -/
theorem slUncuppedFreshKey_of : SLUncuppedFreshKey D Cat K Kt letters decs PM ops test scale := by
  rintro x r r' d N ⟨hH, hA, -, -, -, -, -, -, -, -, -, -⟩
  have hI := hH.1
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  have hWE := slWEnds_of_denotes hde hu hI hA
  obtain ⟨h1, h2, h3⟩ := Record.slUncupped_keys_lt (Cat := Cat) ops scale (R := r') (N := N) hWE.W_lt
  refine ⟨r.slFreshKey ops r' d + r.slNV₀ d, fun p h => ?_, fun p d' h => ?_, fun f hf t ht he => ?_⟩
  · have := h1 p _ h; omega
  · have := h2 _ h; simp at this
  · have := h3 f hf t ht; omega

end Holds

end SymPlGH.Paper.Section14Record
