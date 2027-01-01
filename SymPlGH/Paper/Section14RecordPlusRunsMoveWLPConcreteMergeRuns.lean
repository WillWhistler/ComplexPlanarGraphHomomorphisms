module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeSbNew
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeMarkLetters
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotContent
public import SymPlGH.Paper.Section14RecordPlusRunsTgtCoverNodes
public import SymPlGH.Paper.Section14RecordPlusRunsLegLengths
public import SymPlGH.Paper.Section14RecordPlusRunsExpansionTotal

/-!
# Two faces merged by a row of rotations past several items and closings keep the runs (proof of Lemma 14.23)

From a record `s` to a record `R` with its program and expressions, whose merged face `mF` holds the content reached
from the juxtaposition of the contents of the faces `fB` and `fD` of `s` by a row of steps that rotate past several
items at once and close crossings (`MgItemsRunL`), reading the reading the row reaches, the other faces kept and the
closed keys removed: the two faces merge into one (`Record.mergeRun_of_itemsL`, `Record.MergeRun.faceMerge`), and `R`
keeps the runs of the diagram of `s` (`Record.mergeL_plusRunInvW`), the nodes written past `n₀` being duals and
concatenations that occur only at the bends of the closings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **Two faces merged by a row of rotations past several items and closings keep the runs of the diagram** (see
the head of the file). -/
theorem Record.mergeL_plusRunInvW {s R : Record} {fB fD mF n₀ : ℕ} {φ : ℕ → ℕ} {ss : List MgStep}
    {tB tD t' : List Item} {X' : List RItem}
    (htr : Cat.TransColour) (hF : Cat.FlatCat)
    (hWL : Cat.WordsListed s.program) (hOW : Cat.OldWords s.program) (hwt : s.WellTyped K) (hcov : s.Covered Cat K)
    (hRp : R.program = s.program) (hRe : R.exprs = s.exprs)
    (hfB : fB < s.faces.length) (hfD : fD < s.faces.length) (hne : fB ≠ fD) (hmF : mF < R.faces.length)
    (hlB : s.exprLegs K (Record.faceContent s fB) = some ([], tB))
    (hlD : s.exprLegs K (Record.faceContent s fD) = some ([], tD))
    (hwB : itemsWord s.program tB = (Record.faceReading (s.faces.getD fB ([], [], 0))).flatMap s.itemWord)
    (hwD : itemsWord s.program tD = (Record.faceReading (s.faces.getD fD ([], [], 0))).flatMap s.itemWord)
    (hrun : MgItemsRunL Cat s (.tensor (Record.nodeTagged Cat K s (Record.faceContent s fB))
        (Record.nodeTagged Cat K s (Record.faceContent s fD))) (tB ++ tD)
      (Record.faceReading (s.faces.getD fB ([], [], 0)) ++ Record.faceReading (s.faces.getD fD ([], [], 0))) ss
      (Record.nodeTagged Cat K R (Record.faceContent R mF)) t' X')
    (hread : Record.faceReading (R.faces.getD mF ([], [], 0)) = X')
    (kept : ∀ κ, ¬ mgRunGone ss κ → Record.SideAgree s R κ)
    (hnd : ((Record.faceReading (s.faces.getD fB ([], [], 0)) ++
      Record.faceReading (s.faces.getD fD ([], [], 0))).map RItem.vacPair).Nodup)
    (hnd' : ((Record.faceReading (s.faces.getD fB ([], [], 0)) ++
      Record.faceReading (s.faces.getD fD ([], [], 0))).map fun it => (it.key, it.side)).Nodup)
    (hfc : FaceCover Cat K s)
    (n₀_le : n₀ ≤ s.program.length)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems s → (κ, p') ∈ Record.crossingItems s → p = p')
    (hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems s → ∃ v, (Record.crossingInvs s).lookup κ = some v)
    (hcl : ∀ κ p, (κ, p) ∈ Record.crossingItems s → p < s.program.length)
    (hdisj : ∀ κ p p' d, (κ, p) ∈ Record.crossingItems s → (κ, p', d) ∈ Record.readoutItems s → False)
    (closes : ∀ st ∈ ss, ∀ t, st.close = some t →
      (∀ q < s.program.length, ∀ kd, kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q)
        (Cat.flatAddr s.program st.node, Record.sideDual s st.key farSide) →
        kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) t.2.1) ∧
      ∀ q < n₀, ∀ kd, kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) t.2.1 →
        kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q)
          (Cat.flatAddr s.program st.node, Record.sideDual s st.key farSide))
    (keys : ((ss.filter fun st => st.close.isSome).map MgStep.key).Nodup)
    (slotKept : ∀ j κ c k : ℕ, (Record.readingSlots Cat R mF)[j]? = some (κ, c, k) → ¬ mgRunGone ss κ)
    (newLetter : ∀ q, n₀ ≤ q → q < s.program.length → ∀ c o, s.program.getD q .empty ≠ .letter c o)
    (face_lt : ∀ f < R.faces.length, φ f < s.faces.length) (face_mF : φ mF = fB)
    (face_inj : ∀ f < R.faces.length, ∀ f' < R.faces.length, φ f = φ f' → f = f')
    (face_ne : ∀ f < R.faces.length, φ f ≠ fD)
    (face_onto : ∀ g < s.faces.length, g ≠ fD → ∃ f < R.faces.length, φ f = g)
    (tag : ∀ f < R.faces.length, f ≠ mF → Record.nodeTagged Cat K R (Record.faceContent R f) =
      Record.nodeTagged Cat K s (Record.faceContent s (φ f)))
    (slots : ∀ f < R.faces.length, f ≠ mF → Record.readingSlots Cat R f = Record.readingSlots Cat s (φ f))
    (goneNew : ∀ κ, mgRunGone ss κ →
      (∀ p, (κ, p) ∉ Record.crossingItems R) ∧ ∀ p d, (κ, p, d) ∉ Record.readoutItems R)
    (goneRead : ∀ κ, mgRunGone ss κ → ∀ p d, (κ, p, d) ∉ Record.readoutItems s)
    (goneFace : ∀ f < s.faces.length, ∀ j κ c k : ℕ, mgRunGone ss κ →
      (Record.readingSlots Cat s f)[j]? = some (κ, c, k) → f = fB ∨ f = fD)
    (hcodes : ∀ fx fx', (fx = fB ∨ fx = fD) → (fx' = fB ∨ fx' = fD) →
      ∀ e ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s fx')), e.2.1 = e'.2.1 → fx = fx' ∧ e = e')
    (legs : ∀ f < s.faces.length, ∀ e ∈ markers (Record.nodeTagged Cat K s (Record.faceContent s f)),
      Record.markerLeaf Cat R e = Record.markerLeaf Cat s e ∧ Record.markerAux Cat K R e = Record.markerAux Cat K s e ∧
      Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K s (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2)
    (shared : ∀ q, (∃ c o, s.program.getD q .empty = .letter c o) → (∃ p x, Record.WOcc Cat K R q p x) →
      (Record.SharedLeaf K R q ↔ Record.SharedLeaf K s q))
    (habs : ∀ q, n₀ ≤ q → q < s.program.length → ∀ f < s.faces.length, ∀ X,
      ¬ OccAt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s f))
        (Cat.flatAddr s.program q) X)
    (hW : ∀ q, n₀ ≤ q → q < s.program.length →
      ∀ w ∈ Cat.ports s.program tB ++ Cat.ports s.program tD,
        portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) w = [])
    (hRn : ∀ κ p, ((κ, p) ∈ Record.crossingItems R ∨ ∃ d', (κ, p, d') ∈ Record.readoutItems R) → p < n₀)
    (hB : Backward s.program)
    (hcapU : ∀ q, n₀ ≤ q → q < s.program.length →
      ∀ (ss₁ ss₂ ss₁' ss₂' : List MgStep) (st st' : MgStep) tt tt' kd kd', ss = ss₁ ++ st :: ss₂ →
      ss = ss₁' ++ st' :: ss₂' → st.close = some tt → st'.close = some tt' →
      kd ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) tt.2.1 →
      kd' ∈ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) tt'.2.1 → ss₁ = ss₁' ∧ kd = kd')
    (hr : PlusRunInvW Cat K s) : PlusRunInvW Cat K R := by
  have sB := Record.runSrc_nodeTagged_nil hWL hOW hwt hcov hlB
  have sD := Record.runSrc_nodeTagged_nil hWL hOW hwt hcov hlD
  have wB : SlotTrack s tB (Record.faceReading (s.faces.getD fB ([], [], 0))) :=
    ⟨hwB, fun it hit => Record.exprLegs_inProgram K s hwt _ _ hlB it (List.mem_append_right _ hit)⟩
  have wD : SlotTrack s tD (Record.faceReading (s.faces.getD fD ([], [], 0))) :=
    ⟨hwD, fun it hit => Record.exprLegs_inProgram K s hwt _ _ hlD it (List.mem_append_right _ hit)⟩
  have hreadS : Record.readingSlots Cat R mF = Record.itemSlots Cat s X' := by
    rw [readingSlots_eq_itemSlots, hread]
    exact itemSlots_congr (Cat := Cat) fun it _ => by rw [itemLen_of_program Cat hRp]
  have hkeyed : ∀ fx, (fx = fB ∨ fx = fD) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat s fx)[j]? = some (κ, c, k) → j = b + k := by
    rintro fx (rfl | rfl) κ c
    · rw [readingSlots_eq_itemSlots]
      exact itemSlots_keyed s _ (List.Nodup.sublist ((List.sublist_append_left _ _).map _) hnd) κ c
    · rw [readingSlots_eq_itemSlots]
      exact itemSlots_keyed s _ (List.Nodup.sublist ((List.sublist_append_right _ _).map _) hnd) κ c
  have htgt : ∀ fx, (fx = fB ∨ fx = fD) → ∀ q < s.program.length,
      TgtCover Cat s.program (Record.nodeTagged Cat K s (Record.faceContent s fx))
        (if fx = fB then Cat.ports s.program tB else Cat.ports s.program tD) (Cat.flatAddr s.program q) := by
    rintro fx (rfl | rfl) q hq
    · rw [if_pos rfl]; exact Record.tgtCover_nodeTagged Cat K hWL hOW hwt hcov hq _ hlB
    · rw [if_neg (Ne.symm hne)]; exact Record.tgtCover_nodeTagged Cat K hWL hOW hwt hcov hq _ hlD
  have h := Record.mergeRun_of_itemsL (K := K) hRp hfB hfD hne hmF sB sD wB wD hrun rfl hreadS kept hkeyed htgt
  have ho : Record.MergeRunOccs Cat K s R fB fD mF ss n₀ (Cat.ports s.program tB) (Cat.ports s.program tD) := by
    refine ⟨n₀_le, hcu, hinv, hcl, hdisj, fun st hst t ht => ⟨hrun.gone_key st hst t ht, closes st hst t ht⟩, keys,
      ?_, hfc _ hfB tB hlB, hfc _ hfD tD hlD, slotKept, newLetter⟩
    unfold Record.facePairs
    rw [List.map_append, List.map_fst_zip (by rw [List.length_map]; exact h.lB.le),
      List.map_fst_zip (by rw [List.length_map]; exact h.lD.le), readingSlots_eq_itemSlots,
      readingSlots_eq_itemSlots, ← itemSlots_append]
    exact itemSlots_nodup s hnd'
  have hf := h.faceMerge (φ := φ) face_lt face_mF face_inj face_ne face_onto tag slots goneNew goneRead goneFace
    ho.hnd hcu hcodes
    (fun e he => marker_letterAt he (by
      rw [markers_sbmE] at he
      rcases List.mem_append.mp he with h1 | h1
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
        rw [marker_port_length htr hcov _ hy]; omega
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h1
        rw [marker_port_length htr hcov _ hy]; omega))
    legs shared
  have hnew : ∀ q, n₀ ≤ q → q < R.program.length → ¬ Record.SharedLeaf K R q →
      (∃ p x, Record.WOcc Cat K R q p x) →
      ∀ B B', Record.WBlockAt Cat K R q B → Record.WBlockAt Cat K R q B' → Record.WChainLinked Cat K R q B B' := by
    intro q hq0 hqR _ ⟨p, x, hx⟩
    have hq : q < s.program.length := by rw [← hRp]; exact hqR
    have hn : 0 < Record.itemLen Cat s q := by
      have := (block_of_wOcc Cat K hqR hx).1
      rw [itemLen_of_program Cat hRp] at this; omega
    refine h.newChains ho hqR hn ?_ ?_ ?_ ?_ (hW q hq0 hq) (hcapU q hq0 hq)
    · intro f hf' hfm X hX
      rw [tag f hf' hfm, hRp] at hX
      exact habs q hq0 hq (φ f) (face_lt f hf') X hX
    · rintro κ c sd ⟨-, p', hp', hk⟩
      have hpl := hRn κ p' hp'
      have hlt : Cat.flatAddr R.program p' < Cat.flatAddr R.program q :=
        (hF R.program (by rw [hRp]; exact hB) p' (by omega) q hqR).2.2 (by omega)
      rw [portOccs_of_lt _ (p := (Cat.flatAddr R.program p', Record.sideDual R κ c)) hlt] at hk
      exact absurd hk List.not_mem_nil
    · intro X hX; exact habs q hq0 hq _ hfB X hX
    · intro X hX; exact habs q hq0 hq _ hfD X hX
  exact h.plusRunInvW ho hf hnew hr

end SymPlGH.Paper.Section14Record
