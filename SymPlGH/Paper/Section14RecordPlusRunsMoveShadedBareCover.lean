module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBareStart
public import SymPlGH.Paper.Section14RecordPlusRunsSlotOccTensor

/-!
# The bare merged face of the shaded bigon is covered (proof of Lemma 14.23)

In the record before the normal forms with the merged face (`Record.sbWX`), the merged content is the juxtaposition of
the two old contents, each rotated past its items. A content rotated past at least one item carries the occurrences of
its ports at its target; a content rotated past none is the old content of its face, whose reading is its part of the
merged reading, and its ports stand where they stood in the old face (`Record.SlotOcc.tensorLeft`,
`Record.SlotOcc.tensorRight`). Since the normal forms keep the letters of the readings and the merged reading after
them has the letters of the ports of the merged content, the two parts of the merged reading have the letters of the
ports of the two factors; so the merged face is covered before the normal forms (`Record.sbWX_mergedCover`).

Then the normal forms carry the cover of all faces to the record with the crossings and readout leaves after the move
(`faceCover_foldDB`), whose merged face is the merged face after the move; so the merged face after the move is covered
also in the bare case (`Record.sbF_mergedBareCover`), all faces after the move are covered (`Record.sbF_faceCover`),
and the cover of the faces goes over to the record after the shaded bigon (`sbCoverPlus_holds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## A factor rotated or not -/

/-- **A content rotated past items is the old one, or carries the occurrences of its ports at its target.** -/
theorem sbRots_cases {ws : WordProgram} {x a : CExpr P.R.signature} {t b : List Item}
    (h : Relation.ReflTransGen (SbRot Cat ws) (x, t) (a, b)) :
    (a, b) = (x, t) ∨ ((tgtL (Cat.plusProgram ws) a 0).length = Cat.pLen ws (Cat.ports ws b) ∧
      ∀ Q, PortBlocks Cat ws a (Cat.ports ws b) Q) := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨c, -, hc⟩
  · exact .inl e
  · right
    obtain ⟨k, cY, cC, hs, he⟩ := hc
    rw [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨tgtLen_of_sbStep (SbStep.rot k hs), fun Q => portBlocks_of_rot hs Q⟩

theorem nodeTagged_of_expAt {R : Record} {c : ℕ} {x : CExpr P.R.signature} {t : List Item}
    (h : Record.ExpAt Cat K R c x t) : Record.nodeTagged Cat K R c = x := by
  have e : Record.plusAt Cat (Cat.legTag R.program) K R c = some x := h.1
  unfold Record.plusAt at e
  unfold Record.nodeTagged; rw [e]; rfl

/-! ## The merged face before the normal forms -/

section Merged

variable {r : Record} {d : ℕ} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem Record.slotsOf_sbWX_rr (l : List RItem) :
    slotsOf Cat (r.sbWX d ops) (l.map (r.sbRR d)) = (slotsOf Cat (r.sbR d ops) l).map (r.sbRrSlot d) := by
  unfold slotsOf
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun it _ => ?_
  rw [Record.itemLen_sbWX, r.sbRR_node d, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp, r.sbRrSlot_item d]

theorem Record.readingSlots_sbWX_m :
    Record.readingSlots Cat (r.sbWX d ops) (r.sbOtherIdx d).length = slotsOf Cat (r.sbWX d ops) (r.sbReading₀ d) := by
  rw [readingSlots_eq]
  have e : (r.sbWX d ops).faces.getD (r.sbOtherIdx d).length ([], [], 0) = r.sbMPre d ops := Record.sbL₀_getD_m r d ops
  rw [e, Record.sbMPre_reading]

theorem Record.faceContent_sbWX_m :
    Record.faceContent (r.sbWX d ops) (r.sbOtherIdx d).length = (r.sbPipe d ops).contentOf 0 := by
  unfold Record.faceContent
  rw [show (r.sbWX d ops).faces.getD (r.sbOtherIdx d).length ([], [], 0) = r.sbMPre d ops from
    Record.sbL₀_getD_m r d ops]
  rfl

theorem Record.sbWX_m_lt : (r.sbOtherIdx d).length < (r.sbWX d ops).faces.length := by
  show (r.sbOtherIdx d).length < (r.sbL₀ d ops).length
  rw [Record.sbL₀_length]; omega

/-- **The merged face before the normal forms is covered**, from the juxtaposition of the two old contents, each
rotated past its items, and the parts of the merged reading of the two factors. -/
theorem Record.sbWX_mergedCover (hI : RunInv K r) (h : SBShape r d) (hfs : r.FormsSound K Kt)
    (hFS : SBFaceShape r d) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r)
    {x₁ x₂ a₁ a₂ : CExpr P.R.signature} {t₁ t₂ b₁ b₂ : List Item}
    (X₁ : Record.ExpAt Cat K (r.sbF d ops) (r.sbF₁ d).2.2 x₁ t₁)
    (X₂ : Record.ExpAt Cat K (r.sbF d ops) (r.sbF₂ d).2.2 x₂ t₂)
    (sa₁ : Relation.ReflTransGen (SbRot Cat (r.sbF d ops).program) (x₁, t₁) (a₁, b₁))
    (sa₂ : Relation.ReflTransGen (SbRot Cat (r.sbF d ops).program) (x₂, t₂) (a₂, b₂))
    (hz : Record.ExpAt Cat K (r.sbF d ops) ((r.sbPipe d ops).contentOf 0) (.tensor a₂ a₁) (b₂ ++ b₁))
    (hone : (a₁, b₁) = (x₁, t₁) ∨ (a₂, b₂) = (x₂, t₂)) {X Y : List RItem} (hsplit : r.sbReading₀ d = X ++ Y)
    (hX : (a₂, b₂) = (x₂, t₂) → X = (Record.faceReading (r.sbF₂ d)).map (r.sbRR d))
    (hY : (a₁, b₁) = (x₁, t₁) → Y = (Record.faceReading (r.sbF₁ d)).map (r.sbRR d))
    (htot : (slotsOf Cat (r.sbWX d ops) (r.sbReading₀ d)).length =
      Cat.pLen (r.sbF d ops).program (Cat.ports (r.sbF d ops).program (b₂ ++ b₁))) :
    FaceCoverAt (Cat := Cat) (K := K) (r.sbWX d ops) (r.sbOtherIdx d).length := by
  set m := (r.sbOtherIdx d).length with hm_def
  have hm : m < (r.sbWX d ops).faces.length := Record.sbWX_m_lt ops
  have hext : r.Extends (r.sbF d ops) := Record.sb_extends_sbF (Cat := Cat) ops hI hfs hFS
  have hgrow : Record.ProgGrow r (r.sbR d ops) := ⟨hext.program, rfl, rfl, rfl, rfl, rfl⟩
  have hextR : r.Extends (r.sbR d ops) := hgrow.extends
  have hFCR : FaceCover Cat K (r.sbR d ops) := faceCover_extend hCat hNew hK hI.growInv hgrow hP hFC
  have hon := itemsOn_of_wellTyped hI.typed
  have hpWR : (r.sbWX d ops).program = (r.sbR d ops).program :=
    (Record.sbWX_program r d ops).trans (Record.sbR_program_eq r d ops).symm
  have hpRF : (r.sbR d ops).program = (r.sbF d ops).program := Record.sbR_program_eq r d ops
  have eσ : extRen Cat r (r.sbR d ops) = extRen Cat r (r.sbF d ops) := by unfold extRen; rw [hpRF]
  -- the old faces
  have hm₁ := sbF₁_mem hFS
  have hm₂ := sbF₂_mem hFS
  have lt₁ : (r.sbF₁ d).2.2 < r.exprs.length := by
    obtain ⟨g, hg, hgn⟩ := hfs.2 _ hm₁; rw [← hgn]; exact (hfs.1 g hg).1
  have lt₂ : (r.sbF₂ d).2.2 < r.exprs.length := by
    obtain ⟨g, hg, hgn⟩ := hfs.2 _ hm₂; rw [← hgn]; exact (hfs.1 g hg).1
  have hc₁ : Record.faceContent (r.sbR d ops) (r.sbI₁ d) = (r.sbF₁ d).2.2 := rfl
  have hc₂ : Record.faceContent (r.sbR d ops) (r.sbI₂ d) = (r.sbF₂ d).2.2 := rfl
  have tag : ∀ c, c < r.exprs.length → Record.nodeTagged Cat K (r.sbR d ops) c = Record.nodeTagged Cat K (r.sbF d ops) c := by
    intro c hc
    rw [nodeTagged_extend hCat hK hI hP.covered hextR hc, nodeTagged_extend hCat hK hI hP.covered hext hc, eσ]
  have legs : ∀ c, c < r.exprs.length → (r.sbR d ops).exprLegs K c = (r.sbF d ops).exprLegs K c := by
    intro c hc
    rw [exprLegs_extend hK hextR hI.backward hI.exprsBelow hon c hc, exprLegs_extend hK hext hI.backward hI.exprsBelow hon c hc]
  have tag₁ : Record.nodeTagged Cat K (r.sbR d ops) (Record.faceContent (r.sbR d ops) (r.sbI₁ d)) = x₁ := by
    rw [hc₁, tag _ lt₁]; exact nodeTagged_of_expAt X₁
  have tag₂ : Record.nodeTagged Cat K (r.sbR d ops) (Record.faceContent (r.sbR d ops) (r.sbI₂ d)) = x₂ := by
    rw [hc₂, tag _ lt₂]; exact nodeTagged_of_expAt X₂
  have leg₁ : (r.sbR d ops).exprLegs K (Record.faceContent (r.sbR d ops) (r.sbI₁ d)) = some ([], t₁) := by
    rw [hc₁, legs _ lt₁]; exact X₁.2
  have leg₂ : (r.sbR d ops).exprLegs K (Record.faceContent (r.sbR d ops) (r.sbI₂ d)) = some ([], t₂) := by
    rw [hc₂, legs _ lt₂]; exact X₂.2
  have cov₁ := hFCR (r.sbI₁ d) hFS.i₁_lt t₁ leg₁
  have cov₂ := hFCR (r.sbI₂ d) hFS.i₂_lt t₂ leg₂
  have rs₁ : Record.readingSlots Cat (r.sbR d ops) (r.sbI₁ d) = slotsOf Cat (r.sbR d ops) (Record.faceReading (r.sbF₁ d)) :=
    rfl
  have rs₂ : Record.readingSlots Cat (r.sbR d ops) (r.sbI₂ d) = slotsOf Cat (r.sbR d ops) (Record.faceReading (r.sbF₂ d)) :=
    rfl
  -- the merged content
  have htag : Record.nodeTagged Cat K (r.sbWX d ops) (Record.faceContent (r.sbWX d ops) m) = .tensor a₂ a₁ := by
    rw [Record.faceContent_sbWX_m, Record.nodeTagged_sbWX]; exact nodeTagged_of_expAt hz
  have hside : ∀ q κ c sd, Record.SideOcc Cat (r.sbR d ops) q κ c sd →
      Record.SideOcc Cat (r.sbWX d ops) q (r.sbRrSlot d (κ, c, 0)).1 (r.sbRrSlot d (κ, c, 0)).2.1 sd ∧
        ∀ k, r.sbRrSlot d (κ, c, k) = ((r.sbRrSlot d (κ, c, 0)).1, (r.sbRrSlot d (κ, c, 0)).2.1, k) :=
    fun q κ c sd hs => ⟨sideOcc_withState ((Record.sbRX_program r d ops).trans (Record.sbR_program_eq r d ops).symm)
      (sbW₀_sideOcc ops hI h hs), fun k => rfl⟩
  intro t ht
  rw [Record.faceContent_sbWX_m, Record.exprLegs_sbWX, hz.2] at ht
  cases ht
  rw [Record.readingSlots_sbWX_m, hsplit, slotsOf_append, htag]
  have hports : Cat.ports (r.sbWX d ops).program (b₂ ++ b₁) =
      Cat.ports (r.sbWX d ops).program b₂ ++ Cat.ports (r.sbWX d ops).program b₁ := ports_append_rots _ _
  have htgt : (tgtL (Cat.plusProgram (r.sbWX d ops).program) (.tensor a₂ a₁) 0).map (WPos.content m) =
      (tgtL (Cat.plusProgram (r.sbWX d ops).program) a₂ 0).map (WPos.content m) ++
        ((tgtL (Cat.plusProgram (r.sbWX d ops).program) a₁ 0).map (shiftL (leafCount a₂))).map (WPos.content m) := by
    rw [tgtL_tensor, Nat.zero_add, tgtL_offset Cat (r.sbWX d ops).program a₁ (leafCount a₂), List.map_append]
  rw [hports, htgt]
  -- the lengths of the parts
  have hlenY₁ : (a₁, b₁) = (x₁, t₁) →
      (slotsOf Cat (r.sbWX d ops) Y).length = Cat.pLen (r.sbF d ops).program (Cat.ports (r.sbF d ops).program b₁) := by
    intro e
    rw [hY e, Record.slotsOf_sbWX_rr, List.length_map, ← rs₁, cov₁.1, hpRF]
    rw [Prod.mk.injEq] at e; rw [e.2]
  have hlenX₂ : (a₂, b₂) = (x₂, t₂) →
      (slotsOf Cat (r.sbWX d ops) X).length = Cat.pLen (r.sbF d ops).program (Cat.ports (r.sbF d ops).program b₂) := by
    intro e
    rw [hX e, Record.slotsOf_sbWX_rr, List.length_map, ← rs₂, cov₂.1, hpRF]
    rw [Prod.mk.injEq] at e; rw [e.2]
  have hsum : (slotsOf Cat (r.sbWX d ops) X).length + (slotsOf Cat (r.sbWX d ops) Y).length =
      Cat.pLen (r.sbF d ops).program (Cat.ports (r.sbF d ops).program b₂) +
        Cat.pLen (r.sbF d ops).program (Cat.ports (r.sbF d ops).program b₁) := by
    rw [← List.length_append, ← slotsOf_append, ← hsplit, htot, ports_append_rots, pLen_append]
  have hlenX : (slotsOf Cat (r.sbWX d ops) X).length =
      Cat.pLen (r.sbF d ops).program (Cat.ports (r.sbF d ops).program b₂) := by
    rcases hone with e | e
    · have := hlenY₁ e; omega
    · exact hlenX₂ e
  have hlenY : (slotsOf Cat (r.sbWX d ops) Y).length =
      Cat.pLen (r.sbF d ops).program (Cat.ports (r.sbF d ops).program b₁) := by
    rcases hone with e | e
    · exact hlenY₁ e
    · have := hlenX₂ e; omega
  refine Record.SlotOcc.append ?_ ?_
  · -- the second content, first factor
    rcases sbRots_cases sa₂ with e | ⟨hT, hPB⟩
    · have hX' := hX e
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have L := Record.SlotOcc.tensorLeft (s₀ := r.sbR d ops) (s := r.sbWX d ops) (f₀ := r.sbI₂ d) (m := m)
        (r.sbRrSlot d) hpWR hm hside (B := a₁) (by rw [htag, tag₂]) cov₂
      rw [tag₂, rs₂] at L
      rw [hX', Record.slotsOf_sbWX_rr, hpWR]
      exact L
    · refine Record.SlotOcc.of_portBlocks_left (r := r.sbWX d ops) hm htag
        (by rw [Record.sbWX_program]; exact hlenX) (by rw [Record.sbWX_program]; rw [hT, hlenX]) ?_
      intro q _
      rw [Record.sbWX_program]
      exact hPB _
  · -- the first content, second factor
    rcases sbRots_cases sa₁ with e | ⟨hT, hPB⟩
    · have hY' := hY e
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have L := Record.SlotOcc.tensorRight (s₀ := r.sbR d ops) (s := r.sbWX d ops) (f₀ := r.sbI₁ d) (m := m)
        (r.sbRrSlot d) hpWR hm hside (A := a₂) (by rw [htag, tag₁]) cov₁
      rw [tag₁, rs₁] at L
      rw [hY', Record.slotsOf_sbWX_rr, hpWR]
      exact L
    · refine Record.SlotOcc.of_portBlocks_right (r := r.sbWX d ops) hm htag
        (by rw [Record.sbWX_program]; exact hlenY) (by rw [Record.sbWX_program]; rw [hT, hlenY]) ?_
      intro q _
      rw [Record.sbWX_program]
      exact hPB _

end Merged

end SymPlGH.Paper.Section14Record
