module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddCodesRec

/-!
# The emitted vector of the disk as an emitted vector of an addition (Theorem 14.10, proof of Lemma 14.23)

The emitted vector `β ; ((h ⊗ C) ; (J ⊗ I))` with the right wire (`vacDiskShape_some`), resp. `1 ; (C ; (J ⊗ I))`
without it (`vacDiskShape_none`), is the new content of an addition in the sense of `VacDiskShape`, when the boxes
carry no occurrence of a node of the program, the cup and the identity have one letter, and the source of `J` is the
target of `h` and the letter of `M`. A crossing added with such a content and the facts of the created runs and of
the codes is a crossing added with a wire, and covers its faces (`Record.AddShape.vacAddCross`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Shapes

variable {r R : Record} {fD pM pD : ℕ} {xB xH xU J : CExpr P.R.signature} {fM fDd : ℕ}

/-- **The emitted vector with the right wire as the content of an addition.** -/
theorem vacDiskShape_some
    (hD : Record.nodeTagged Cat K R (Record.faceContent R fD) =
      .comp xB (.comp (.tensor xH (.cup (fM, false))) (.tensor J (.identity (fDd, false)))))
    (hfM : fM = Cat.flatAddr r.program pM) (hfDd : fDd = Cat.flatAddr r.program pD)
    (hB₀ : ∀ q < r.program.length, ∀ B, ¬ OccAt (Cat.plusProgram r.program) xB (Cat.flatAddr r.program q) B)
    (hH₀ : ∀ q < r.program.length, ∀ B, ¬ OccAt (Cat.plusProgram r.program) xH (Cat.flatAddr r.program q) B)
    (hwM : (portWordAt (Cat.plusProgram r.program) (fM, false)).length = 1)
    (hwD : (portWordAt (Cat.plusProgram r.program) (fDd, false)).length = 1)
    (hH1 : (runTgt (Cat.plusProgram r.program) xH 0).length = 1)
    (hJs : (runSrc (Cat.plusProgram r.program) J 0).length = 2) :
    VacDiskShape Cat K r R fD pM pD
      (.comp xB (.comp (.tensor xH (.cup (fM, false))) (.tensor J (.identity (fDd, false)))))
      (.comp xB (.tensor xH (.cup (fM, false)))) xB xH J (leafCount xB + leafCount xH) := by
  subst hfM hfDd
  set W := Cat.plusProgram r.program with hW
  have e1 : leafCount (CExpr.comp xB (.tensor xH (.cup (Cat.flatAddr r.program pM, false)))) =
      leafCount xB + leafCount xH + 1 := by simp only [leafCount]; omega
  have hQ : (W.word (Cat.flatAddr r.program pM)).length = (portWordAt W (Cat.flatAddr r.program pM, false)).length := by
    simp [portWordAt]
  refine
    { content := hD
      cases := ?_
      box₀ := hB₀
      box₁ := hH₀
      cl_lt := by rw [e1]; omega
      band := ?_
      cup := ?_
      ident := ?_
      tgt := ?_
      emb := embeds_disk _ _ _ _ }
  · rw [e1]; exact emitLE_occCases xB xH J _ _
  · have := emitE_band_left (W := W) (B₀ := xB) (H₀ := xH) (J := J) (fM := Cat.flatAddr r.program pM)
      (fD := Cat.flatAddr r.program pD) (Q := Cat.flatAddr r.program pM) hQ (by rw [hwM, hwD])
      (by rw [hJs, hH1, hwM])
    simp only [emitE, emitCL, emitIL, Bool.false_eq_true, ite_false] at this
    convert this using 2
    simp only [leafCount]
  · have h0 : OccAt W (CExpr.cup (S := P.R.signature) (Cat.flatAddr r.program pM, false)) (Cat.flatAddr r.program pM)
        ⟨0, 0, 0, false⟩ := occAt_cup_iff.mpr ⟨rfl, rfl, by rw [portOccs_self_node]; exact List.mem_singleton_self _⟩
    have := occAt_comp_right0 (f := xB) (occAt_comp_left0 (g := CExpr.tensor J (.identity (Cat.flatAddr r.program pD, false)))
      (occAt_tensor_right0 (f := xH) h0))
    convert this using 1
    simp only [shiftB, OccBlock.mk.injEq, and_true]; omega
  · intro Q kd hkd
    have := emitE_occAt_ident (side := false) (B₀ := xB) (H₀ := xH) (J := J) (fM := Cat.flatAddr r.program pM) hkd
    simp only [emitE, emitIL, Bool.false_eq_true, ite_false] at this
    convert this using 2
    simp only [leafCount]
  · have := emitE_runTgt (W := W) false xB xH J (Cat.flatAddr r.program pM) (Cat.flatAddr r.program pD)
    simp only [emitE, emitIL, emitOJ, Bool.false_eq_true, ite_false] at this
    rw [this, hwD]
    simp only [lettersAt, List.range_one, List.map_cons, List.map_nil, addI, leafCount]
    rfl

/-- **The emitted vector without the right wire as the content of an addition.** -/
theorem vacDiskShape_none
    (hD : Record.nodeTagged Cat K R (Record.faceContent R fD) =
      .comp xU (.comp (.cup (fM, false)) (.tensor J (.identity (fDd, false)))))
    (hfM : fM = Cat.flatAddr r.program pM) (hfDd : fDd = Cat.flatAddr r.program pD)
    (hU : ∀ q < r.program.length, ∀ B, ¬ OccAt (Cat.plusProgram r.program) xU (Cat.flatAddr r.program q) B)
    (hwM : (portWordAt (Cat.plusProgram r.program) (fM, false)).length = 1)
    (hwD : (portWordAt (Cat.plusProgram r.program) (fDd, false)).length = 1)
    (hJs : (runSrc (Cat.plusProgram r.program) J 0).length = 1) :
    VacDiskShape Cat K r R fD pM pD
      (.comp xU (.comp (.cup (fM, false)) (.tensor J (.identity (fDd, false)))))
      (.comp xU (.cup (fM, false))) xU xU J (leafCount xU) := by
  subst hfM hfDd
  set W := Cat.plusProgram r.program with hW
  have e1 : leafCount (CExpr.comp xU (.cup (S := P.R.signature) (Cat.flatAddr r.program pM, false))) =
      leafCount xU + 1 := rfl
  have hQ : (W.word (Cat.flatAddr r.program pM)).length = (portWordAt W (Cat.flatAddr r.program pM, false)).length := by
    simp [portWordAt]
  refine
    { content := hD
      cases := ?_
      box₀ := hU
      box₁ := hU
      cl_lt := by rw [e1]; omega
      band := ?_
      cup := ?_
      ident := ?_
      tgt := ?_
      emb := embeds_disk _ _ _ _ }
  · rw [e1]
    have := emitNLE_occCases (W := W) xU J (Cat.flatAddr r.program pM, false) (Cat.flatAddr r.program pD, false)
    convert this using 2
  · have := vacNone_band (W := W) (U := xU) (J := J) (fM := Cat.flatAddr r.program pM)
      (fD := Cat.flatAddr r.program pD) (Q := Cat.flatAddr r.program pM) hQ (by rw [hwM, hwD]) (by rw [hJs, hwM])
    convert this using 2
    simp only [leafCount]
  · have h0 : OccAt W (CExpr.cup (S := P.R.signature) (Cat.flatAddr r.program pM, false)) (Cat.flatAddr r.program pM)
        ⟨0, 0, 0, false⟩ := occAt_cup_iff.mpr ⟨rfl, rfl, by rw [portOccs_self_node]; exact List.mem_singleton_self _⟩
    have := occAt_comp_right0 (f := xU) (occAt_comp_left0 (g := CExpr.tensor J (.identity (Cat.flatAddr r.program pD, false))) h0)
    convert this using 1
    simp only [shiftB, OccBlock.mk.injEq, and_true]; omega
  · intro Q kd hkd
    have hI : OccAt W (CExpr.identity (S := P.R.signature) (Cat.flatAddr r.program pD, false)) Q ⟨0, 0, kd.1, kd.2⟩ :=
      occAt_ident_iff.mpr ⟨rfl, rfl, hkd⟩
    have := occAt_comp_right0 (f := xU) (occAt_comp_right0 (f := CExpr.cup (Cat.flatAddr r.program pM, false))
      (occAt_tensor_right0 (f := J) hI))
    convert this using 1
    simp only [shiftB, leafCount, OccBlock.mk.injEq, and_true]; omega
  · simp only [runTgt, leafCount, Nat.zero_add]
    rw [runTgt_offset W J, hwD]
    simp only [lettersAt, List.range_one, List.map_cons, List.map_nil, addI, leafCount]
    rfl

end Shapes

section Cross

variable {r R : Record} {fD fB kM pM pD : ℕ} {βD φD : ℕ × ℕ → ℕ × ℕ} {NewC : ℕ × ℕ → Prop}
  {uD uB : ℕ × ℕ} {CED CEB : ℕ → ℕ → Prop}
  {E A B₀ H₀ J C Y Bx : CExpr P.R.signature} {cl : ℕ}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC' : ℕ × ℕ → Prop}

/-- **A crossing added with an emitted vector is a crossing added with a wire, and covers its faces**, given the
facts of the created runs and of the codes. -/
theorem Record.AddShape.vacAddCross
    (h : Record.AddShape Cat K r R fD fB kM pM (fun x => back (unshiftL (leafCount A) x)) φD id id
      (embNew (leafCount A) (leafCount J) NewM) NewC (fun x => leafCount Y ≤ x.1) (fun _ => False) uD uB CED CEB)
    (D : VacDiskShape Cat K r R fD pM pD E A B₀ H₀ J cl)
    (X : FormRunsX Cat K r J C back fwd bBack bFwd NewM NewC')
    (hC : Record.nodeTagged Cat K r (Record.faceContent r fD) = C)
    (hYe : Record.nodeTagged Cat K R (Record.faceContent R fB) = .tensor Y Bx)
    (hYo : Record.nodeTagged Cat K r (Record.faceContent r fB) = Y)
    (hBx : ∀ q < r.program.length, ∀ B, ¬ OccAt (Cat.plusProgram r.program) Bx (Cat.flatAddr r.program q) B)
    (hBx1 : (runTgt (Cat.plusProgram r.program) Bx 0).length = 1)
    (hFC : Cat.FlatCat) (hFR : Cat.FlatReach) (hBk : Backward r.program)
    (hpM : ∃ c o, r.program.getD pM .empty = .letter c o) (hpD : r.program.getD pD .empty = .dual pM)
    (hDl : pD < r.program.length)
    (hplM : Cat.plen r.program (Cat.flatAddr r.program pM, false) = 1)
    (hplD : Cat.plen r.program (Cat.flatAddr r.program pD, false) = 1)
    (hdual : Record.sideDual R kM 1 = false)
    (hR : PlusRunInvW Cat K r)
    (hlegD : ∀ t, R.exprLegs K (Record.faceContent R fD) = some ([], t) →
      ∃ t₀, r.exprLegs K (Record.faceContent r fD) = some ([], t₀) ∧ t = t₀ ++ [Item.node pD false])
    (hlegB : ∀ t, R.exprLegs K (Record.faceContent R fB) = some ([], t) →
      ∃ t₀, r.exprLegs K (Record.faceContent r fB) = some ([], t₀) ∧ t = t₀ ++ [Item.node pM false])
    (hlegO : ∀ f, f ≠ fD → f ≠ fB → R.exprLegs K (Record.faceContent R f) = r.exprLegs K (Record.faceContent r f))
    (hreadO : ∀ f, f ≠ fD → f ≠ fB → (R.faces.getD f ([], [], 0)).2.1 = (r.faces.getD f ([], [], 0)).2.1)
    (hcov : FaceCover Cat K r)
    (noM : ∀ B, ¬ Record.WBlockAt Cat K r pM B) (noD : ∀ B, ¬ Record.WBlockAt Cat K r pD B)
    (hitems : ∀ x, x ∈ Record.itemNodes R ↔ x ∈ Record.itemNodes r ∨ x = pM)
    (newArcs : ∀ x, Record.WLetter Cat K R x →
      Record.addNew fD fB kM (embNew (leafCount A) (leafCount J) NewM) (fun x => leafCount Y ≤ x.1) x →
      Record.TwoEnds Cat K R x)
    (newStarts : ∀ x, Record.WLetter Cat K R x →
      Record.addNew fD fB kM (embNew (leafCount A) (leafCount J) NewM) (fun x => leafCount Y ≤ x.1) x →
      ((∃ f y, f < R.faces.length ∧ Record.WAuxEnd Cat K R f y ∧ Record.WLinked Cat K R x (.content f y)) ∨
       (∃ κ k, Record.WSideAux Cat R κ k ∧ Record.WLinked Cat K R x (.side κ 2 k))) →
      ∃! a, ((∃ f y, a = .content f y ∧ f < R.faces.length ∧ Record.WStart Cat K R f y) ∨
             (∃ κ k, a = .side κ 2 k ∧ Record.WSideStart Cat R κ k)) ∧ Record.WLinked Cat K R x a)
    (codes : ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R f)) →
      e' ∈ markers (Record.nodeTagged Cat K R (Record.faceContent R f')) → f < R.faces.length →
      f' < R.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e') :
    Record.AddCross Cat K r R fD fB kM pM (fun x => back (unshiftL (leafCount A) x)) φD id id
      (embNew (leafCount A) (leafCount J) NewM) NewC (fun x => leafCount Y ≤ x.1) (fun _ => False) uD uB CED CEB
      (fun q => q = pM) ∧ FaceCover Cat K R := by
  have hMl : pM < r.program.length := (lt_of_dual_occ hBk hpD hDl).trans hDl
  have hJlen : (runTgt (Cat.plusProgram r.program) J 0).length = (Record.readingSlots Cat r fD).length := by
    have := congrArg List.length X.tgt
    simp only [List.length_map] at this
    rw [this, ← hC]; exact h.tgtSlots fD h.fD_lt
  refine ⟨h.addCross (h.vacOccD D X hC hFR hBk hpM hpD hDl) (fun q hq _ => h.vacOccB hYe hYo hBx q hq)
    (h.vacOccM hFR hBk hpM hpD hDl) (h.vacSharedEq hpM hitems) newArcs newStarts codes
    (h.vacChains D X hC hYe hYo hBx hJlen hR.chains hFC hFR hBk hpM hpD hDl noM noD hitems)
    (by rintro q rfl; exact h.vacNewLeafOcc D X hC hYe hYo hBx hMl noM)
    (by rintro q rfl; exact h.vacNewLeafShared) (h.vacNewLeafWires hMl), ?_⟩
  exact h.vacFaceCover D X hC hYe hYo hJlen hFC hFR hBk hpM hpD hDl hplM hplD hdual hBx1 hR.sharedNoOcc hlegD hlegB
    hlegO hreadO hcov

end Cross

end SymPlGH.Paper.Section14Record
