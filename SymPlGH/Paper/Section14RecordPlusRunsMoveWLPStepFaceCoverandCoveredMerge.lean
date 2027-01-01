module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFaceCoverandCoveredFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFreshOpt
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverEnds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeSb
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeExpansion
public import SymPlGH.Paper.Section14RecordPlusRunsSlotOccTensor
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSides

/-!
# Faces covered after a merge of two faces (proof of Lemma 14.23, the cover of the faces)

After two faces are merged into one, the record keeps the cover of the faces when every other face has the reading and
the content of a face of the record before, its keys agreeing on the two records (`faceCover_of_others`), and the merged
face is covered. The merged face is covered when its content ends in a rotation or a closing, which read the ports of
their target items by identity leaves (`faceCoverAt_of_endNode`), or, when its content is the juxtaposition of a
content without target items and a content of a face of the record before, read by the same reading
(`faceCoverAt_of_juxtEmpty`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-- **The cover of the ports of a face carried to a face of another record** whose content has the occurrences of
the old content, moved by `o` leaves, the keys of the slots agreeing on the two records. -/
theorem slotOcc_carry {s s' : Record} (hp : s'.program = s.program) {f ι o : ℕ} (hf : f < s'.faces.length)
    {W : List (ℕ × Bool)} {S : List (ℕ × ℕ × ℕ)}
    (hocc : ∀ (Q : ℕ) (B : OccBlock),
      OccAt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s ι)) Q B →
      OccAt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s' (Record.faceContent s' f)) Q (shiftB o B))
    (hagree : ∀ x ∈ S, Record.SideAgree s s' x.1)
    (h : Record.SlotOcc Cat K s W S
      ((tgtL (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s ι)) 0).map
        (WPos.content ι))) :
    Record.SlotOcc Cat K s' W S
      ((tgtL (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s ι)) o).map
        (WPos.content f)) := by
  have eI : Record.itemLen Cat s' = Record.itemLen Cat s := by funext q; unfold Record.itemLen; rw [hp]
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [h1, hp], by simp only [List.length_map] at h2 ⊢; rw [tgtL_offset, List.length_map]; exact h2,
    fun q hq hpos L w R hW kd hk => ?_⟩
  have hq₀ : q < s.program.length := hp ▸ hq
  have hidx : ∀ p, Cat.pLen s'.program L + occPos (Record.itemLen Cat s' q) kd p =
      Cat.pLen s.program L + occPos (Record.itemLen Cat s q) kd p := fun p => by rw [hp, eI]
  rcases h3 q hq₀ (eI ▸ hpos) L w R hW kd (by rw [← hp]; exact hk) with ⟨κ, c, sd, hs, hS⟩ | ⟨g, X, hX, hTX⟩
  · refine .inl ⟨κ, c, sd, ?_, fun p hp' => by rw [hidx, eI]; exact hS p (eI ▸ hp')⟩
    have ha := hagree _ (List.mem_of_getElem? (hS 0 (eI ▸ hpos)))
    exact (ha.sideOcc (Cat := Cat) q c sd).mpr hs
  · right
    have hpos₀ : 0 < Record.itemLen Cat s q := eI ▸ hpos
    have hg : g = ι := by
      have e := hTX 0 hpos₀
      rw [List.getElem?_map] at e
      simp only [Record.wLetter] at e
      cases hx : (tgtL (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s ι)) 0)[
          Cat.pLen s.program L + occPos (Record.itemLen Cat s q) kd 0]? with
      | none => rw [hx] at e; cases e
      | some u =>
        rw [hx] at e
        simp only [Option.map_some, Option.some.injEq, WPos.content.injEq] at e
        exact e.1.symm
    subst hg
    refine ⟨f, shiftB o X, ⟨hf, ?_⟩, fun p hp' => ?_⟩
    · rw [hp]; exact hocc _ X hX.2
    · have e := hTX p (eI ▸ hp')
      rw [hidx, List.getElem?_map, tgtL_offset, List.getElem?_map]
      rw [List.getElem?_map] at e
      cases hx : (tgtL (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s g)) 0)[
          Cat.pLen s.program L + occPos (Record.itemLen Cat s q) kd p]? with
      | none => rw [hx] at e; cases e
      | some u =>
        rw [hx] at e
        simp only [Option.map_some, Option.some.injEq, Record.wLetter, WPos.content.injEq] at e ⊢
        simp only [hp, blockLetter_shiftB, e.2, and_self]

/-- **A record whose faces other than `mF` have the slots and the contents of faces of another record, with agreeing
keys, is covered** when the face `mF` is covered. -/
theorem faceCover_of_others {s s' : Record} (hc : FaceCover Cat K s) (hp : s'.program = s.program)
    (he : s'.exprs = s.exprs) (mF : ℕ)
    (hother : ∀ f < s'.faces.length, f ≠ mF → ∃ ι < s.faces.length,
      Record.readingSlots Cat s' f = Record.readingSlots Cat s ι ∧ Record.faceContent s' f = Record.faceContent s ι)
    (hagree : ∀ f < s'.faces.length, f ≠ mF → ∀ x ∈ Record.readingSlots Cat s' f, Record.SideAgree s s' x.1)
    (hmF : mF < s'.faces.length → FaceCoverAt (Cat := Cat) (K := K) s' mF) : FaceCover Cat K s' := by
  intro f hf
  by_cases hfm : f = mF
  · subst hfm; exact hmF hf
  obtain ⟨ι, hι, hsl, hfc⟩ := hother f hf hfm
  intro t ht
  have htag : Record.nodeTagged Cat K s' (Record.faceContent s' f) =
      Record.nodeTagged Cat K s (Record.faceContent s ι) := by rw [hfc, nodeTagged_congr_fc hp he]
  rw [hfc, exprLegs_congr_fc hp he] at ht
  have h := slotOcc_carry (o := 0) hp hf (fun Q B hB => by rw [shiftB_zero, htag]; exact hB)
    (fun x hx => hagree f hf hfm x (hsl ▸ hx)) (hc ι hι t ht)
  rw [hsl, htag, hp]
  exact h

/-- **A face whose content ends in a rotation or a closing is covered**, at a record of a stage covered by the
catalogue. -/
theorem faceCoverAt_of_endNode {letters : List ℕ} {s : Record} (hS : StageInv K letters s)
    (hl : Cat.WordsListed s.program) (hold : Cat.OldWords s.program) (hcov : s.Covered Cat K) {f : ℕ}
    (hf : f < s.faces.length)
    (hend : (∃ a k, s.exprs[Record.faceContent s f]? = some (.rotate a k)) ∨
      ∃ a k p, s.exprs[Record.faceContent s f]? = some (.close a k p)) :
    FaceCoverAt (Cat := Cat) (K := K) s f := by
  refine faceCoverAt_of_portsOut hS hf fun t ht => ?_
  obtain ⟨x, hx⟩ := Record.plusAt_some hl hold hS.typed hcov ht
  rw [nodeTagged_of_plusAt Cat K hx]
  rcases hend with ⟨a, k, he⟩ | ⟨a, k, p, he⟩
  · exact Record.portsOut_of_rotate hS.typed he ⟨hx, ht⟩
  · exact Record.portsOut_of_close hS.typed he ⟨hx, ht⟩

/-- **A face holding the juxtaposition of a content and the content of a face of another record, read by the same
slots, is covered** when that face is covered and the keys of its slots agree on the two records: the first content
has no letters at its target, the slots being those of the second. -/
theorem faceCoverAt_of_juxtEmpty {letters : List ℕ} {s s' : Record} (hS' : StageInv K letters s')
    (hl : Cat.WordsListed s'.program) (hold : Cat.OldWords s'.program) (hcov : s'.Covered Cat K)
    (hp : s'.program = s.program) (he : s'.exprs = s.exprs) {m β e : ℕ} (hm : m < s'.faces.length)
    (hc : FaceCoverAt (Cat := Cat) (K := K) s β)
    (hj : s'.exprs[Record.faceContent s' m]? = some (.juxt e (Record.faceContent s β)))
    (hlt : e < Record.faceContent s' m ∧ Record.faceContent s β < Record.faceContent s' m)
    (hsl : Record.readingSlots Cat s' m = Record.readingSlots Cat s β)
    (hagree : ∀ x ∈ Record.readingSlots Cat s' m, Record.SideAgree s s' x.1) :
    FaceCoverAt (Cat := Cat) (K := K) s' m := by
  intro t ht
  have hT := hS'.typed
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨se, te, hle, -⟩ := hT e (by omega)
  obtain ⟨sb, tb, hlb, -⟩ := hT (Record.faceContent s β) (by omega)
  have hjl : s'.exprLegs K (Record.faceContent s' m) = some (se ++ sb, te ++ tb) := by
    obtain ⟨hi, hei⟩ := List.getElem?_eq_some_iff.mp hj
    rw [exprLegs_eq K s' _ hi, hei]
    simp [ENode.legs, hlt.1, hlt.2, hle, hlb]
  rw [hjl] at ht
  simp only [Option.some.injEq, Prod.mk.injEq, List.append_eq_nil_iff] at ht
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ht
  obtain ⟨xe, hxe⟩ := Record.plusAt_some hl hold hT hcov hle
  obtain ⟨xb, hxb⟩ := Record.plusAt_some hl hold hT hcov hlb
  obtain ⟨-, hpj⟩ := plusAt_juxt (Cat := Cat) (K := K) hj hlt.1 hlt.2 hxe hxb hle hlb
  have htag : Record.nodeTagged Cat K s' (Record.faceContent s' m) =
      .tensor xe (Record.nodeTagged Cat K s (Record.faceContent s β)) := by
    rw [nodeTagged_of_plusAt Cat K hpj, ← nodeTagged_congr_fc hp he, nodeTagged_of_plusAt Cat K hxb]
  have hlb₀ : s.exprLegs K (Record.faceContent s β) = some ([], tb) := by
    rw [← exprLegs_congr_fc hp he]; exact hlb
  have h0 := hc tb hlb₀
  have hports : Cat.ports s'.program (te ++ tb) = Cat.ports s'.program te ++ Cat.ports s'.program tb := by
    simp [PlusCatalogue.ports]
  have hz : Cat.pLen s'.program (Cat.ports s'.program te) = 0 := by
    have h1 := Record.pLen_faceTarget (Cat := Cat) hS' hm hjl
    have h2 := h0.1
    rw [hports, pLen_append, hsl, h2, hp] at h1
    rw [hp]
    omega
  have hxe0 : (tgtL (Cat.plusProgram s'.program) xe 0) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [← nodeTagged_of_plusAt Cat K hxe, length_tgtL, (Record.nodeTagged_lengths hl hold hT hcov hle 0).2, hz]
  have h := slotOcc_carry (o := leafCount xe) hp hm (fun Q B hB => by rw [htag]; exact occAt_tensor_right0 hB)
    (fun x hx => hagree x (hsl ▸ hx)) h0
  rw [hports, htag, tgtL_tensor, hxe0, List.nil_append, ← List.nil_append (Record.readingSlots Cat s' m),
    ← List.nil_append (List.map _ (tgtL _ _ _))]
  refine (Record.slotOcc_of_pLen_zero hz).append ?_
  rw [Nat.zero_add, hsl, hp]
  exact h

end SymPlGH.Paper.Section14Record
