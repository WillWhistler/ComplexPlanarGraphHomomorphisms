module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitShape
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitRec
public import SymPlGH.Paper.Section14RecordPlusRunsFormSrcEnds

/-!
# The emitted vector on the left side of the hub replaces the content of the bigon (Lemma 14.40)

Let the record `s` hold the nodes of the emitted vector with another wire on the left side of the hub (the aligned
map at `j`, the nodes `n` to `n + 8`), and let `s'` be `s` with the bigon `fi` reading its reading followed by the
readout leaf `κ₀` on `pD`, with the content `n + 8`, and the readout leaf added to the tree of the hub. When the runs
of the aligned map follow those of the old content `C` of the bigon, `s'` is a content replaced in its face, the map
placed after `leafCount G + leafCount H + 1` leaves, with its outer part (`emitSomeL_parts`); with the ends of the
source runs of the map and the other facts of the created runs, it transfers the runs of `s`
(`emitSomeL_runTransferN`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The created runs and the facts of the transfer**, from the parts of a content replaced through a map. -/
theorem Record.SwapContent.runTransferN_emit {s s' : Record} {fi κ₀ pD : ℕ} {side : Bool}
    {E J C : CExpr P.R.signature} {oJ : ℕ} {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock}
    {NewM NewC : ℕ × ℕ → Prop} {TE : List ((ℕ × ℕ) × Bool)} {srcL : ℕ → Letter} {oEnd : ℕ → WPos}
    {olab : WPos → ℕ ⊕ ℕ} {iEnd₁ iEnd₂ : ℕ → WPos}
    (H : Record.SwapContent Cat K s s' fi κ₀ pD side E C (embNew oJ (leafCount J) NewM) NewC
      (fun x => back (unshiftL oJ x)) (fun y => shiftL oJ (fwd y)) TE
      ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB oJ)))
    (M : ExprEmbed (Cat.plusProgram s.program) E J oJ)
    (X : FormRunsS Cat K s J C back fwd bBack bFwd NewM NewC)
    (O : Record.EmitOuter Cat K s' fi κ₀ oJ (Cat.plusProgram s.program) J srcL oEnd olab iEnd₁ iEnd₂)
    (S : Record.EmitSrcEnds Cat K s (Cat.plusProgram s.program) J srcL)
    (hTE : ∀ vb ∈ TE, ¬ EmbIn oJ (leafCount J) vb.1) {NewLeaf : ℕ → Prop}
    (codes : ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K s' (Record.faceContent s' f)) →
      e' ∈ markers (Record.nodeTagged Cat K s' (Record.faceContent s' f')) → f < s'.faces.length →
      f' < s'.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e')
    (chains : Record.WRibbonsChain Cat K s')
    (shared : ∀ q, Record.SharedLeaf K s' q ↔ Record.SharedLeaf K s q)
    (occOld : ∀ q p x, (∃ c o, s.program.getD q .empty = .letter c o) → ¬ NewLeaf q →
      OccLetter (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) p x →
      ¬ embNew oJ (leafCount J) NewM x ∧ ∃ y, OccLetter (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) p y ∧
        ExprLinked (Cat.plusProgram s.program) C y (back (unshiftL oJ x)))
    (occNew : ∀ q p x, NewLeaf q → OccLetter (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) p x →
      embNew oJ (leafCount J) NewM x)
    (readOcc : ∀ q, (∃ c o, s.program.getD q .empty = .letter c o) → ¬ NewLeaf q →
      ∀ kd, kd ∉ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (Cat.flatAddr s.program pD, false))
    (newLeafOld : ∀ q, NewLeaf q → ∀ p x, ¬ Record.WOcc Cat K s q p x)
    (newLeafShared : ∀ q, NewLeaf q → ¬ Record.SharedLeaf K s' q)
    (newLeafWires : ∀ q q', NewLeaf q → NewLeaf q' → ∀ p p' x y, Record.WOcc Cat K s' q p x →
      Record.WOcc Cat K s' q' p' y → Record.WLinked Cat K s' x y → q = q' ∧ p = p') :
    Record.RunTransferN Cat K s s'
      (swapBack fi κ₀ (embNew oJ (leafCount J) NewM) (fun x => back (unshiftL oJ x)))
      (swapFwd fi (fun y => shiftL oJ (fwd y))) (swapNew fi κ₀ (embNew oJ (leafCount J) NewM))
      (swapGone fi NewC) (swapOld s.program NewLeaf) NewLeaf :=
  H.runTransferN (H.emit_newArcs M X O hTE) (H.emit_newStarts M X O hTE S) codes chains shared occOld occNew
    readOcc newLeafOld newLeafShared newLeafWires

/-- **The parts of the emitted vector on the left side of the hub** (see the head of the file). -/
theorem emitSomeL_parts {s : Record} (hE : Record.ExpOK Cat K s) {n t t' pA pM pD j ci : ℕ}
    (e0 : s.exprs[n]? = some (.fixedMap t [pA] [pA])) (e1 : s.exprs[n + 1]? = some (.cup pM))
    (e2 : s.exprs[n + 2]? = some (.mtensor n (n + 1))) (e3 : s.exprs[n + 3]? = some (.ident pD))
    (e4 : s.exprs[n + 4]? = some (.mtensor j (n + 3))) (hj : j < n + 4)
    (e5 : s.exprs[n + 5]? = some (.mcomp (n + 2) (n + 4))) (e6 : s.exprs[n + 6]? = some (.scalar ci (n + 5)))
    (e7 : s.exprs[n + 7]? = some (.fixed t' [] [pA])) (e8 : s.exprs[n + 8]? = some (.apply (n + 6) (n + 7)))
    (hwD : s.program.word pD = WordNode.dualWord (s.program.word pM)) (hpM : pM < s.program.length)
    (hpD : pD < s.program.length) {sJ tJ : List Item} (hlJ : s.exprLegs K j = some (sJ, tJ))
    {fi κ₀ h : ℕ} {tf : RTree → RTree} {Q : RTree → Prop} (hfi : fi < s.faces.length)
    (hcr : ∀ T, (tf T).crossingsKN = T.crossingsKN) (hci : ∀ T, (tf T).crossingsKI = T.crossingsKI)
    (hrd : ∀ T x, x ∈ (tf T).readoutsKND ↔ x ∈ T.readoutsKND ∨ (x = (κ₀, pD, 0) ∧ Q T))
    (hhub : ∃ T, (h, T) ∈ s.vertexTrees ∧ Q T)
    (hfc : ∀ p, (κ₀, p) ∉ Record.crossingItems s) (hfr : ∀ p d, (κ₀, p, d) ∉ Record.readoutItems s)
    (hff : ∀ f, ∀ it ∈ Record.faceReading (s.faces.getD f ([], [], 0)), it.key ≠ κ₀)
    (hCl : (runTgt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s (Record.faceContent s fi)) 0).length =
      (Record.readingSlots Cat s fi).length)
    {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsS Cat K s (Record.nodeTagged Cat K s j) (Record.nodeTagged Cat K s (Record.faceContent s fi))
      back fwd bBack bFwd NewM NewC) :
    ∃ (G H : CExpr P.R.signature) (oH : ℕ → ℕ) (oG : ℕ → ℕ),
      Record.SwapContent Cat K s
        (s.swapRec fi (Record.faceReading (s.faces.getD fi ([], [], 0)) ++ [⟨κ₀, none, pD⟩]) (n + 8) h tf)
        fi κ₀ pD false
        (emitLE G H (Record.nodeTagged Cat K s j) (Cat.flatAddr s.program pM, false) (Cat.flatAddr s.program pD, false))
        (Record.nodeTagged Cat K s (Record.faceContent s fi))
        (embNew (leafCount G + leafCount H + 1) (leafCount (Record.nodeTagged Cat K s j)) NewM) NewC
        (fun x => back (unshiftL (leafCount G + leafCount H + 1) x))
        (fun y => shiftL (leafCount G + leafCount H + 1) (fwd y))
        (lettersAt (leafCount G + leafCount H + 1 + leafCount (Record.nodeTagged Cat K s j))
          (Cat.flatW (s.program.word pM)).length false)
        ((runTgt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s j) 0).map
          (shiftLB (leafCount G + leafCount H + 1))) ∧
      ExprEmbed (Cat.plusProgram s.program)
        (emitLE G H (Record.nodeTagged Cat K s j) (Cat.flatAddr s.program pM, false) (Cat.flatAddr s.program pD, false))
        (Record.nodeTagged Cat K s j) (leafCount G + leafCount H + 1) ∧
      (∀ vb ∈ lettersAt (leafCount G + leafCount H + 1 + leafCount (Record.nodeTagged Cat K s j))
          (Cat.flatW (s.program.word pM)).length false,
        ¬ EmbIn (leafCount G + leafCount H + 1) (leafCount (Record.nodeTagged Cat K s j)) vb.1) ∧
      Record.EmitOuter Cat K
        (s.swapRec fi (Record.faceReading (s.faces.getD fi ([], [], 0)) ++ [⟨κ₀, none, pD⟩]) (n + 8) h tf)
        fi κ₀ (leafCount G + leafCount H + 1) (Cat.plusProgram s.program) (Record.nodeTagged Cat K s j)
        (fun k => (Cat.flatW (itemsWord s.program sJ)).getD k (0, false))
        (emitLoEnd fi κ₀ (leafCount G) oH (Cat.flatW (legWord s.program [pA])).length
          (Cat.flatW (s.program.word pM)).length)
        (emitLlab (Cat.plusProgram s.program) G H (Cat.flatW (legWord s.program [pA])).length
          (Cat.flatW (s.program.word pM)).length)
        (fun j => .content fi (oG j, 0)) (fun j => .content fi (j + leafCount G, 0)) ∧
      ∃ kH kG, Cat.fixed t (legWord s.program [pA]) (legWord s.program [pA]) = some kH ∧
        Cat.fixed t' (legWord s.program []) (legWord s.program [pA]) = some kG ∧
        G = Cat.wrapOcc s.program (Cat.legTag s.program (n + 7) 0) kG [] (Cat.flatW (legWord s.program [pA])) ∧
        H = Cat.wrapOcc s.program (Cat.legTag s.program n 0) kH (Cat.flatW (legWord s.program [pA]))
          (Cat.flatW (legWord s.program [pA])) := by
  obtain ⟨kH, kG, hkH, hkG, hET⟩ := emitSomeL_tagged (K := K) hE e0 e1 e2 e3 e4 hj e5 e6 e7 e8
  obtain ⟨hG, hH⟩ := emitSome_gather (Cat := Cat) (i := n) hkH hkG (n + 7)
  obtain ⟨hfl, hJs, hc, hd⟩ := emitSomeL_typing (K := K) hE e0 e1 e2 e3 e4 hj e5 hwD hpM hpD hlJ
  obtain ⟨hGf, hHi, hHo⟩ := emitSome_flags (K := K) e0 hkH e7 hkG
  obtain ⟨hsA, hsM⟩ := emit_srcL (Cat := Cat) hfl
  set v := Cat.flatW (legWord s.program [pA]) with hv
  set m := (Cat.flatW (s.program.word pM)).length with hm
  set G := Cat.wrapOcc s.program (Cat.legTag s.program (n + 7) 0) kG [] v with hGdef
  set H := Cat.wrapOcc s.program (Cat.legTag s.program n 0) kH v v with hHdef
  set J := Record.nodeTagged Cat K s j with hJdef
  set s' := s.swapRec fi (Record.faceReading (s.faces.getD fi ([], [], 0)) ++ [⟨κ₀, none, pD⟩]) (n + 8) h tf
    with hs'
  have hoJ : leafCount G + (leafCount (CExpr.tensor H (CExpr.cup (S := P.R.signature)
      (Cat.flatAddr s.program pM, false))) + 0) = leafCount G + leafCount H + 1 := by
    simp only [leafCount]; omega
  have M0 := ((exprEmbed_self (W := Cat.plusProgram s.program) (J := J)).tensorL
    (CExpr.identity (Cat.flatAddr s.program pD, false))).compR
    (CExpr.tensor H (CExpr.cup (Cat.flatAddr s.program pM, false))) |>.compR G
  rw [hoJ] at M0
  have hTE : ∀ vb ∈ lettersAt (leafCount G + leafCount H + 1 + leafCount J) m false,
      ¬ EmbIn (leafCount G + leafCount H + 1) (leafCount J) vb.1 := by
    intro vb hvb hin
    simp only [lettersAt, List.mem_map, List.mem_range] at hvb
    obtain ⟨i, -, rfl⟩ := hvb
    have := hin.2; simp only at this; omega
  have hiL : Record.itemLen Cat s pD = m := by
    unfold Record.itemLen; rw [hwD, length_flatW_dualWord]
  have H' : Record.SwapContent Cat K s s' fi κ₀ pD false
      (emitLE G H J (Cat.flatAddr s.program pM, false) (Cat.flatAddr s.program pD, false))
      (Record.nodeTagged Cat K s (Record.faceContent s fi))
      (embNew (leafCount G + leafCount H + 1) (leafCount J) NewM) NewC
      (fun x => back (unshiftL (leafCount G + leafCount H + 1) x))
      (fun y => shiftL (leafCount G + leafCount H + 1) (fwd y))
      (lettersAt (leafCount G + leafCount H + 1 + leafCount J) m false)
      ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB (leafCount G + leafCount H + 1))) := by
    refine Record.swapContent_of_embed M0 X Record.swapRec_program Record.swapRec_exprs Record.swapRec_length hfi
      (fun f hf => Record.swapRec_other hf) ?_ rfl (fun κ p => by rw [Record.swapRec_crossingItems hcr])
      (fun κ => by rw [Record.swapRec_crossingInvs hci]) ?_ hfc hfr hff
      (Record.swapRec_slots Cat hfi (side := false) rfl) ?_ hTE (by simp [lettersAt, hiL]) hCl
    · rw [Record.swapRec_content_fi hfi, hET]
    · intro κ p d
      rw [Record.swapRec_readouts (x := (κ, p, d)) (Q := fun T => (κ, p, d) = (κ₀, pD, 0) ∧ Q T)
        (fun T => hrd T (κ, p, d))]
      · constructor
        · rintro (h1 | ⟨T, -, h2, -⟩)
          · exact .inl h1
          · simp only [Prod.mk.injEq] at h2; exact .inr h2
        · rintro (h1 | ⟨rfl, rfl, rfl⟩)
          · exact .inl h1
          · obtain ⟨T, hT, hq⟩ := hhub; exact .inr ⟨T, hT, rfl, hq⟩
    · rw [emitL_tgt, hd]; rfl
  refine ⟨G, H, fun j => v.length + 2 + j, fun j => 2 + j, H', M0, hTE, ?_, kH, kG, hkH, hkG, rfl, rfl⟩
  exact H'.emitL_outer hG hH hc hd (by rw [hJs]) (fun i hi e he h1 => hGf i hi e he (by rw [h1]))
    hHi hHo (fun i hi => hsA i hi) (fun i hi => by
      obtain ⟨a, ha, h1, h2⟩ := hsM i hi
      exact ⟨a, by rw [hwD]; exact ha, h1, h2⟩)


theorem bool_eq_of_iff_sw {b x y : Bool} (h : b = true ↔ x = true ∧ y = false) : b = (x && !y) := by
  cases b <;> cases x <;> cases y <;> simp_all

/-- **The ends of the source runs of a map from `Record.FormSrcEnds`**, at a record with the same program and
expressions. -/
theorem emitSrcEnds_of {R s : Record} {m : ℕ} {sa ta : List Item} (hFS : Record.FormSrcEnds Cat K R m)
    (hp : R.program = s.program) (he : R.exprs = s.exprs) (hl : R.exprLegs K m = some (sa, ta))
    (hlen : (runSrc (Cat.plusProgram s.program) (Record.nodeTagged Cat K s m) 0).length =
      (Cat.flatW (itemsWord s.program sa)).length) :
    Record.EmitSrcEnds Cat K s (Cat.plusProgram s.program) (Record.nodeTagged Cat K s m)
      (fun k => (Cat.flatW (itemsWord s.program sa)).getD k (0, false)) := by
  obtain ⟨h1, h2⟩ := hFS sa ta hl
  rw [nodeTagged_congr hp he, hp, runStarts_congr_sw hp he, markerAux_congr_sw hp he] at h1
  rw [nodeTagged_congr hp he, hp] at h2
  have hget : ∀ k, k < (runSrc (Cat.plusProgram s.program) (Record.nodeTagged Cat K s m) 0).length →
      (runSrc (Cat.plusProgram s.program) (Record.nodeTagged Cat K s m) 0)[k]? =
        some (srcAt (Cat.plusProgram s.program) (Record.nodeTagged Cat K s m) k,
          ((runSrc (Cat.plusProgram s.program) (Record.nodeTagged Cat K s m) 0).getD k ((0, 0), false)).2) :=
    fun k hk => getElem?_src hk
  refine ⟨fun k hk e he' hle => ?_, fun k hk k' hk' hll => h2 k k' _ _ _ _ (hget k hk) (hget k' hk') hll⟩
  have ha : (Cat.flatW (itemsWord s.program sa))[k]? = some ((Cat.flatW (itemsWord s.program sa)).getD k (0, false)) := by
    rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
  obtain ⟨hst, hax⟩ := h1 k _ _ _ (hget k hk) ha e he' hle
  exact ⟨hax, bool_eq_of_iff_sw hst⟩


variable (Cat K) in
/-- **The other facts of the created runs** of a content replaced through a map: the codes of the markers, the
chains, the shared leaves and the occurrences of the old and the new leaves (the clauses of
`Record.SwapContent.runTransferN` besides the ends and the starts and the wires of the new leaves). -/
structure Record.EmitRest (s s' : Record) (fi pD : ℕ) (E J C : CExpr P.R.signature) (oJ : ℕ)
    (back : ℕ × ℕ → ℕ × ℕ) (NewM : ℕ × ℕ → Prop) (NewLeaf : ℕ → Prop) : Prop where
  codes : ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K s' (Record.faceContent s' f)) →
    e' ∈ markers (Record.nodeTagged Cat K s' (Record.faceContent s' f')) → f < s'.faces.length →
    f' < s'.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e'
  chains : Record.WRibbonsChain Cat K s'
  shared : ∀ q, Record.SharedLeaf K s' q ↔ Record.SharedLeaf K s q
  occOld : ∀ q p x, (∃ c o, s.program.getD q .empty = .letter c o) → ¬ NewLeaf q →
    OccLetter (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) p x →
    ¬ embNew oJ (leafCount J) NewM x ∧ ∃ y, OccLetter (Cat.plusProgram s.program) C (Cat.flatAddr s.program q) p y ∧
      ExprLinked (Cat.plusProgram s.program) C y (back (unshiftL oJ x))
  occNew : ∀ q p x, NewLeaf q → OccLetter (Cat.plusProgram s.program) E (Cat.flatAddr s.program q) p x →
    embNew oJ (leafCount J) NewM x
  readOcc : ∀ q, (∃ c o, s.program.getD q .empty = .letter c o) → ¬ NewLeaf q →
    ∀ kd, kd ∉ portOccs (Cat.plusProgram s.program) (Cat.flatAddr s.program q) (Cat.flatAddr s.program pD, false)
  newLeafOld : ∀ q, NewLeaf q → ∀ p x, ¬ Record.WOcc Cat K s q p x
  newLeafShared : ∀ q, NewLeaf q → ¬ Record.SharedLeaf K s' q

/-- **The runs are transferred**, from the parts of a content replaced through a map and the other facts. -/
theorem Record.SwapContent.runTransferN_rest {s s' : Record} {fi κ₀ pD : ℕ} {side : Bool}
    {E J C : CExpr P.R.signature} {oJ : ℕ} {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock}
    {NewM NewC : ℕ × ℕ → Prop} {TE : List ((ℕ × ℕ) × Bool)} {srcL : ℕ → Letter} {oEnd : ℕ → WPos}
    {olab : WPos → ℕ ⊕ ℕ} {iEnd₁ iEnd₂ : ℕ → WPos} {NewLeaf : ℕ → Prop}
    (H : Record.SwapContent Cat K s s' fi κ₀ pD side E C (embNew oJ (leafCount J) NewM) NewC
      (fun x => back (unshiftL oJ x)) (fun y => shiftL oJ (fwd y)) TE
      ((runTgt (Cat.plusProgram s.program) J 0).map (shiftLB oJ)))
    (M : ExprEmbed (Cat.plusProgram s.program) E J oJ)
    (X : FormRunsS Cat K s J C back fwd bBack bFwd NewM NewC)
    (O : Record.EmitOuter Cat K s' fi κ₀ oJ (Cat.plusProgram s.program) J srcL oEnd olab iEnd₁ iEnd₂)
    (S : Record.EmitSrcEnds Cat K s (Cat.plusProgram s.program) J srcL)
    (hTE : ∀ vb ∈ TE, ¬ EmbIn oJ (leafCount J) vb.1)
    (Rr : Record.EmitRest Cat K s s' fi pD E J C oJ back NewM NewLeaf)
    (newLeafWires : ∀ q q', NewLeaf q → NewLeaf q' → ∀ p p' x y, Record.WOcc Cat K s' q p x →
      Record.WOcc Cat K s' q' p' y → Record.WLinked Cat K s' x y → q = q' ∧ p = p') :
    Record.RunTransferN Cat K s s'
      (swapBack fi κ₀ (embNew oJ (leafCount J) NewM) (fun x => back (unshiftL oJ x)))
      (swapFwd fi (fun y => shiftL oJ (fwd y))) (swapNew fi κ₀ (embNew oJ (leafCount J) NewM))
      (swapGone fi NewC) (swapOld s.program NewLeaf) NewLeaf :=
  H.runTransferN_emit M X O S hTE Rr.codes Rr.chains Rr.shared Rr.occOld Rr.occNew Rr.readOcc Rr.newLeafOld
    Rr.newLeafShared newLeafWires

end SymPlGH.Paper.Section14Record
