module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitValues

/-!
# The unshaded bigon on records: a content after the visit read by names (Theorem 14.10, `The diagram`)

The content of a face after the visit, at the legs of its new reading, is the old content at the renamed legs of its
old reading, times one join for each cup (`WBVisitKeys.content_names`), when the single items of the new reading read
the renamed legs of their names back.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem readingLegs_append_prog (ws more : WordProgram) (nm : Naming) :
    ∀ (l : List RItem), (∀ it ∈ l, it.node < ws.length) → readingLegs (ws ++ more) nm l = readingLegs ws nm l
  | [], _ => rfl
  | a :: l, h => by
    simp only [readingLegs, List.flatMap_cons] at *
    have e : a.legs (ws ++ more) nm = a.legs ws nm := by
      simp only [RItem.legs, WordProgram.word_append ws more (h a List.mem_cons_self)]
    rw [e]
    congr 1
    exact readingLegs_append_prog ws more nm l fun it hit => h it (List.mem_cons_of_mem _ hit)

theorem itemsLen_eq_flatten {ws : WordProgram} {W : RItem → Word} (hlen : ∀ a, (W a).length = (ws.word a.node).length)
    (l : List RItem) : ((l.map W).flatten).length = itemsLen ws l := by
  simp only [List.length_flatten, List.map_map, itemsLen]
  exact congrArg List.sum (List.map_congr_left fun x _ => by simp [hlen])

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys}

/-- **A content after the visit read by names**: at the legs of the new reading it is the old content at the renamed
legs of the old reading, times one join for each cup. -/
theorem content_names {W : RItem → Word} (hlen : ∀ a, (W a).length = (r.program.word a.node).length) {fi : ℕ}
    (hfi : fi < r.faces.length) {s' : Record} {more : WordProgram} (hg' : s'.GState K Kt letters bank Gen)
    (hN : s'.FaceAt K fi (Record.faceReading (V.faceAfter r (faceAt r fi))) W)
    (hprog' : s'.program = r.program ++ more)
    (hNlt : ∀ it ∈ Record.faceReading (V.faceAfter r (faceAt r fi)), it.node < r.program.length)
    (hval : ValueAt K r V s' fi) (hg₀ : (V.visitBase r).GState K Kt letters bank Gen)
    (hO : (V.visitBase r).FaceAt K fi (Record.faceReading (faceAt r fi)) W) (Fi : V.FaceFacts r W fi)
    {nm nm' : Naming} {ren : ℕ → ℕ}
    (hlegs : ∀ a ∈ Record.faceReading (V.faceAfter r (faceAt r fi)), inCups (V.faceCups r (faceAt r fi)) a = false →
      a.legs r.program nm' = ((V.unrename r a).legs r.program nm).map ren) (ℓ : ℕ → ℕ) :
    contentMap K s' (s'.contentOf fi)
        ((readingLegs s'.program nm' (Record.faceReading (V.faceAfter r (faceAt r fi)))).map ℓ) =
      contentMap K r (r.contentOf fi) (((readingLegs r.program nm (Record.faceReading (faceAt r fi))).map ren).map ℓ) *
        ((cupsOfBlocks (V.faceCups r (faceAt r fi)) (startReading (V.faceCups r (faceAt r fi))
          (Record.faceReading (V.faceAfter r (faceAt r fi))))).map
          fun c => joinVal (c.1.legs r.program nm') (c.2.legs r.program nm').reverse ℓ).prod := by
  set O := Record.faceReading (faceAt r fi) with hO'
  set N := Record.faceReading (V.faceAfter r (faceAt r fi)) with hN'
  set C := V.faceCups r (faceAt r fi) with hC
  set k := V.shift r C O N with hk
  have hkO : k ≤ O.length := by
    rw [hk]; unfold shift
    split
    · exact Nat.zero_le _
    · exact List.findIdx_le_length
  unfold contentMap
  rw [hprog', readingLegs_append_prog _ _ _ _ hNlt]
  obtain ⟨fm', hfo', ht'⟩ := hN.tgt_eq hg'
  have hfm' : fm'.node = s'.contentOf fi := (Record.formOfNode_mem_node hfo').2
  have ho : ((readingLegs r.program nm' N).map ℓ).length = (nodeValue K s' (s'.contentOf fi)).tgt.length := by
    rw [← hfm', ht', itemsLen_eq_flatten hlen N, List.length_map, visit_readingLegs_length]
  rw [hval.2 _ [] ho]
  have e1 : (itemsWord r.program (V.stepItems r fi)).length = itemsLen r.program (O.take k) := by
    have : V.stepItems r fi = (O.take k).map r.itemOf := rfl
    rw [this]
    unfold itemsWord itemsLen
    rw [List.length_flatMap, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    simp only [Function.comp_apply]
    rw [(Fi.items x hx).2, hlen]
  have e2 : V.stepCups r fi = firstPos r.program C (startReading C N) 0 := cupPositions_eq_firstPos r C _
  have e3 : V.stepWraps r fi = wraps C N := rfl
  rw [e1, e2, e3]
  have hv : (nodeValue K r (r.contentOf fi)).tgt.length = itemsLen r.program O := by
    obtain ⟨fm, hfo, ht⟩ := hO.tgt_eq hg₀
    have hfm : fm.node = (V.visitBase r).contentOf fi := (Record.formOfNode_mem_node hfo).2
    rw [visitBase_contentOf hfi] at hfm
    have : nodeValue K r (r.contentOf fi) = nodeValue K (V.visitBase r) fm.node := by rw [hfm]; rfl
    rw [this, ht, itemsLen_eq_flatten hlen O]
  have hw : ∀ a ∈ N, inCups C a = true → (r.program.word a.node).length = (r.program.word V.PQ).length := by
    intro a ha hca
    obtain ⟨c, hc, hks⟩ := List.any_eq_true.mp hca
    simp only [Bool.or_eq_true, beq_iff_eq] at hks
    rw [← hlen]
    rcases hks with e | e
    · rw [Fi.leave c hc a ha e.symm]
    · rw [Fi.enter c hc a ha e.symm, length_dualWord']
  have hwrap : wraps C N = true → ∃ a ∈ N, N.getLast? = some a ∧ inCups C a = true := by
    intro hwr
    obtain ⟨c, hc, hcw⟩ := List.any_eq_true.mp hwr
    simp only [Bool.and_eq_true, beq_iff_eq] at hcw
    obtain ⟨hl, -⟩ := hcw
    cases h' : N.getLast? with
    | none => rw [h'] at hl; simp at hl
    | some x =>
      rw [h'] at hl
      simp only [Option.map_some, Option.some.injEq] at hl
      exact ⟨x, List.mem_of_getLast? h', rfl, List.any_eq_true.mpr ⟨c, hc, by simp [hl]⟩⟩
  exact visitVal_names r.program nm nm' (r.program.word V.PQ) C O N (V.unrename r) ren hkO Fi.reading.1
    Fi.reading.2 Fi.cupSides hw hlegs hwrap _ hv ℓ

end WBVisitKeys

end SymPlGH.Paper.Section14Record
