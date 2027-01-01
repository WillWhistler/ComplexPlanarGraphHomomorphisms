module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBox

/-!
# The expansion of a detached tree is a tangle (Lemma 14.40, Lemma 14.22)

The expansion of a detached node (`PlusCatalogue.nodePlus` at `.detached`) is the inclusion of the wire into the two
colours, the map of the tree from the colour of its root below the equality tensor of one leg, the colour crossing the
whole string of the tree from the right, and the equality tensor of two legs closing the two colours (`detShapeE`).
When the parts are tangles, so is the whole (`tangle_detShape`): the letters of the wire go to the markers of the
inclusion, and the places of the target keep the pairing of the tree map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Detached

variable {n : ℕ} {S : CouponSignature n} {ws : WordProgram}

/-- **The shape of the expansion of a detached tree.** -/
def detShapeE (incl one tm two cl idY : CExpr S) (cT cF : ℕ × Bool) : CExpr S :=
  .comp incl (.comp (.tensor (.identity cT) (.tensor (.comp one tm) (.identity cF)))
    (.comp (.tensor (.identity cT) cl) (.tensor two idY)))

/-- **The specification of a map on its boundary**: a tangle with one source place paired with an end, `len` target
places paired by `part` (`none`: with an end). -/
def GSpec (ws : WordProgram) (e : CExpr S) (o len : ℕ) (part : ℕ → Option ℕ) : Prop :=
  ∃ π, Tangle ws e o π ∧ (runSrc ws e o).length = 1 ∧ (runTgt ws e o).length = len ∧ (∃ x, π (.s 0) = .e x) ∧
    ∀ k, k < len → (match part k with
      | some k' => π (.t k) = .t k'
      | none => ∃ x, π (.t k) = .e x)

section Main

variable (incl one tm two cl idY : CExpr S) (cT cF : ℕ × Bool) (o nN m : ℕ) (part : ℕ → Option ℕ)
  (hcT : (portWordAt ws cT).length = 1) (hcF : (portWordAt ws cF).length = 1)
  (hI : ∀ o', ∃ π, Tangle ws incl o' π ∧ (runSrc ws incl o').length = nN ∧ (runTgt ws incl o').length = 2 ∧
    (∀ i, i < nN → ∃ x, π (.s i) = .e x) ∧ (∃ x, π (.t 0) = .e x) ∧ (∃ x, π (.t 1) = .e x))
  (hO : ∀ o', ∃ π, Tangle ws one o' π ∧ (runSrc ws one o').length = 0 ∧ (runTgt ws one o').length = 1 ∧
    ∃ x, π (.t 0) = .e x)
  (hT : ∀ o', GSpec ws tm o' m part)
  (hW : ∀ o', ∃ π, Tangle ws two o' π ∧ (runSrc ws two o').length = 2 ∧ (runTgt ws two o').length = 0 ∧
    (∃ x, π (.s 0) = .e x) ∧ ∃ x, π (.s 1) = .e x)
  (hCL : ∀ o', ∃ π, Tangle ws cl o' π ∧ (runSrc ws cl o').length = m + 1 ∧ (runTgt ws cl o').length = m + 1 ∧
    π (.s m) = .t 0 ∧ ∀ i, i < m → π (.s i) = .t (i + 1))
  (hY : ∀ o', ∃ π, Tangle ws idY o' π ∧ (runSrc ws idY o').length = m ∧ (runTgt ws idY o').length = m ∧
    ∀ i, i < m → π (.s i) = .t i)

include hcT hcF hI hO hT hW hCL hY in
/-- **The expansion of a detached tree is a tangle** (see the head of the file). -/
theorem tangle_detShape : ∃ π, Tangle ws (detShapeE incl one tm two cl idY cT cF) o π ∧
    (runSrc ws (detShapeE incl one tm two cl idY cT cF) o).length = nN ∧
    (runTgt ws (detShapeE incl one tm two cl idY cT cF) o).length = m ∧
    (∀ i, i < nN → ∃ x, π (.s i) = .e x) ∧
    ∀ k, k < m → (match part k with
      | some k' => π (.t k) = .t k'
      | none => ∃ x, π (.t k) = .e x) := by
  -- the inclusion
  obtain ⟨πI, hIt, hIs, hItl, hIs', hI0, hI1⟩ := hI o
  set oL := o + leafCount incl
  -- the map below the equality tensor of one leg
  set oA := oL + leafCount (CExpr.identity (S := S) cT)
  obtain ⟨πO, hOt, hOs, hOtl, hO0⟩ := hO oA
  obtain ⟨πT, hTt, hTs, hTtl, hT0, hTp⟩ := hT (oA + leafCount one)
  have hTNS : ∀ k, k < m → (πT (.t k)).NotS := fun k hk => tangle_notS_tgt hTt hTs hT0 (by rw [hTtl]; exact hk)
  have hA := Tangle.comp hOt hTt (by rw [hOtl, hTs]) (Or.inl fun k hk => by
    rw [hOtl] at hk; rw [show k = 0 by omega]; obtain ⟨x, hx⟩ := hO0; rw [hx]; trivial)
  set πA := tangleCompPi (oA + leafCount one) πO πT with hπA
  have hAt : ∀ k, k < m → πA (.t k) = πT (.t k) := fun k hk => by
    rw [hπA, show tangleCompPi _ πO πT (.t k) = tangleCompG πO πT (.t k) from rfl, tangleCompG_of_notS (hTNS k hk)]
  set A : CExpr S := .comp one tm
  have hAs : (runSrc ws A oA).length = 0 := hOs
  have hAtl : (runTgt ws A oA).length = m := hTtl
  -- the second layer
  have hL2 := (tangle_identity (S := S) (ws := ws) cT oL).tensor
    (hA.tensor (tangle_identity (ws := ws) cF (oA + leafCount A)))
  rw [src_identity_length, tgt_identity_length, hcT, hAs, hAtl] at hL2
  set L2 : CExpr S := .tensor (.identity cT) (.tensor A (.identity cF))
  set πL2 := tensorTPi 1 1 oA idTPi (tensorTPi 0 m (oA + leafCount A) πA idTPi) with hπL2
  -- the third and fourth layers
  set oM := oL + leafCount L2
  obtain ⟨πC, hCt, hCs, hCtl, hCm, hCi⟩ := hCL (oM + leafCount (CExpr.identity (S := S) cT))
  have hL3 := (tangle_identity (S := S) (ws := ws) cT oM).tensor hCt
  rw [src_identity_length, tgt_identity_length, hcT] at hL3
  set L3 : CExpr S := .tensor (.identity cT) cl
  set πL3 := tensorTPi 1 1 (oM + leafCount (CExpr.identity (S := S) cT)) idTPi πC with hπL3
  obtain ⟨πW, hWt, hWs, hWtl, hW0, hW1⟩ := hW (oM + leafCount L3)
  obtain ⟨πY, hYt, hYs, hYtl, hYi⟩ := hY (oM + leafCount L3 + leafCount two)
  have hL4 := hWt.tensor hYt
  rw [hWs, hWtl] at hL4
  set L4 : CExpr S := .tensor two idY
  set πL4 := tensorTPi 2 0 (oM + leafCount L3 + leafCount two) πW πY with hπL4
  -- inverse values
  have iC0 : πC (.t 0) = .s m := by
    rw [← hCm, hCt.invol (.s m) (show m < (runSrc ws cl _).length by rw [hCs]; omega)]
  have iCi : ∀ i, i < m → πC (.t (i + 1)) = .s i := fun i hi => by
    rw [← hCi i hi, hCt.invol (.s i) (show i < (runSrc ws cl _).length by rw [hCs]; omega)]
  have iY : ∀ i, i < m → πY (.t i) = .s i := fun i hi => by
    rw [← hYi i hi, hYt.invol (.s i) (show i < (runSrc ws idY _).length by rw [hYs]; exact hi)]
  -- the pairing of the third and fourth layers
  have e3s0 : πL3 (.s 0) = .t 0 := by simp [hπL3, tensorTPi, idTPi]
  have e3si : ∀ i, i < m → πL3 (.s (1 + i)) = .t (i + 2) := fun i hi => by
    simp only [hπL3, tensorTPi, show ¬ 1 + i < 1 by omega, ↓reduceIte, show 1 + i - 1 = i by omega, hCi i hi,
      TPt.shift]
  have e3sm : πL3 (.s (1 + m)) = .t 1 := by
    simp only [hπL3, tensorTPi, show ¬ 1 + m < 1 by omega, ↓reduceIte, show 1 + m - 1 = m by omega, hCm, TPt.shift]
  have e3ti : ∀ i, i < m → πL3 (.t (i + 2)) = .s (1 + i) := fun i hi => by
    simp only [hπL3, tensorTPi, show ¬ i + 2 < 1 by omega, ↓reduceIte, show i + 2 - 1 = i + 1 by omega, iCi i hi,
      TPt.shift]; congr 1; omega
  have e4s0 : ∃ x, πL4 (.s 0) = .e x := by obtain ⟨x, hx⟩ := hW0; exact ⟨x, by simp [hπL4, tensorTPi, hx]⟩
  have e4s1 : ∃ x, πL4 (.s 1) = .e x := by obtain ⟨x, hx⟩ := hW1; exact ⟨x, by simp [hπL4, tensorTPi, hx]⟩
  have e4si : ∀ i, i < m → πL4 (.s (i + 2)) = .t i := fun i hi => by
    simp only [hπL4, tensorTPi, show ¬ i + 2 < 2 by omega, ↓reduceIte, show i + 2 - 2 = i by omega, hYi i hi,
      TPt.shift]; congr 1
  have e4ti : ∀ i, i < m → πL4 (.t i) = .s (i + 2) := fun i hi => by
    simp only [hπL4, tensorTPi, show ¬ i < 0 by omega, ↓reduceIte, show i - 0 = i by omega, iY i hi, TPt.shift]
  have hL3t : (runTgt ws L3 oM).length = 1 + (m + 1) := by
    show (runTgt ws (CExpr.identity (S := S) cT) _ ++ runTgt ws cl _).length = _
    rw [List.length_append, tgt_identity_length, hcT, hCtl]
  have hL4s : (runSrc ws L4 (oM + leafCount L3)).length = 2 + m := by
    show (runSrc ws two _ ++ runSrc ws idY _).length = _
    rw [List.length_append, hWs, hYs]
  have hC34 : (∀ k, k < (runTgt ws L3 oM).length → (πL3 (.t k)).NotT) ∨
      (∀ k, k < (runSrc ws L4 (oM + leafCount L3)).length → (πL4 (.s k)).NotS) := by
    left
    intro k hk
    rw [hL3t] at hk
    simp only [hπL3, tensorTPi]
    split
    · simp [idTPi, TPt.NotT]
    · next h =>
      rcases Nat.eq_zero_or_pos (k - 1) with h0 | h0
      · rw [h0, iC0]; trivial
      · rw [show k - 1 = (k - 2) + 1 by omega, iCi _ (by omega)]; trivial
  have hL34 := Tangle.comp hL3 hL4 (by rw [hL3t, hL4s]; omega) hC34
  set πL34 := tangleCompPi (oM + leafCount L3) πL3 πL4 with hπL34
  have f0 : ∃ x, πL34 (.s 0) = .e x := by
    obtain ⟨x, hx⟩ := e4s0
    exact ⟨x, by rw [hπL34, show tangleCompPi _ πL3 πL4 (.s 0) = tangleCompF πL3 πL4 (.s 0) from rfl,
      tangleCompF_of_t e3s0 (by rw [hx]; trivial), hx]⟩
  have fi : ∀ i, i < m → πL34 (.s (1 + i)) = .t i := fun i hi => by
    rw [hπL34, show tangleCompPi _ πL3 πL4 (.s (1 + i)) = tangleCompF πL3 πL4 (.s (1 + i)) from rfl,
      tangleCompF_of_t (e3si i hi) (by rw [e4si i hi]; trivial), e4si i hi]
  have fm : ∃ x, πL34 (.s (1 + m)) = .e x := by
    obtain ⟨x, hx⟩ := e4s1
    exact ⟨x, by rw [hπL34, show tangleCompPi _ πL3 πL4 (.s (1 + m)) = tangleCompF πL3 πL4 (.s (1 + m)) from rfl,
      tangleCompF_of_t e3sm (by rw [hx]; trivial), hx]⟩
  have ft : ∀ i, i < m → πL34 (.t i) = .s (1 + i) := fun i hi => by
    rw [hπL34, show tangleCompPi _ πL3 πL4 (.t i) = tangleCompG πL3 πL4 (.t i) from rfl,
      tangleCompG_of_s (e4ti i hi) (by rw [e3ti i hi]; trivial), e3ti i hi]
  -- the second layer against the third and fourth
  have hL2t : (runTgt ws L2 oL).length = 1 + (m + 1) := by
    show (runTgt ws (CExpr.identity (S := S) cT) _ ++ (runTgt ws A _ ++ runTgt ws (CExpr.identity (S := S) cF) _)).length
      = _
    rw [List.length_append, List.length_append, tgt_identity_length, tgt_identity_length, hcT, hcF, hAtl]
  have hL34s : (runSrc ws (CExpr.comp L3 L4) oM).length = 1 + (m + 1) := by
    show (runSrc ws (CExpr.identity (S := S) cT) _ ++ runSrc ws cl _).length = _
    rw [List.length_append, src_identity_length, hcT, hCs]
  have hC234 : (∀ k, k < (runTgt ws L2 oL).length → (πL2 (.t k)).NotT) ∨
      (∀ k, k < (runSrc ws (CExpr.comp L3 L4) oM).length → (πL34 (.s k)).NotS) := by
    right
    intro k hk
    rw [hL34s] at hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; obtain ⟨x, hx⟩ := f0; rw [hx]; trivial
    · rcases Nat.lt_or_ge k (1 + m) with h1 | h1
      · rw [show k = 1 + (k - 1) by omega, fi _ (by omega)]; trivial
      · obtain ⟨x, hx⟩ := fm; rw [show k = 1 + m by omega, hx]; trivial
  have hL234 := Tangle.comp hL2 hL34 (by rw [hL2t, hL34s]) hC234
  set π234 := tangleCompPi oM πL2 πL34 with hπ234
  have e2t : ∀ k, k < m → πL2 (.t (1 + k)) = (πT (.t k)).shiftT 1 := fun k hk => by
    simp only [hπL2, tensorTPi, show ¬ 1 + k < 1 by omega, ↓reduceIte, show 1 + k - 1 = k by omega, hk,
      hAt k hk]
    have hns := hTNS k hk
    cases hb : πT (.t k) with
    | e x => rfl
    | s j => rw [hb] at hns; exact hns.elim
    | t k' => simp [TPt.shift, TPt.shiftT]
  have g : ∀ k, k < m → (match part k with
      | some k' => π234 (.t k) = .t k'
      | none => ∃ x, π234 (.t k) = .e x) := by
    intro k hk
    have h3 := hTp k hk
    revert h3
    cases part k with
    | none =>
      intro h3
      obtain ⟨x, hx⟩ := h3
      refine ⟨x, ?_⟩
      rw [hπ234, show tangleCompPi _ πL2 πL34 (.t k) = tangleCompG πL2 πL34 (.t k) from rfl,
        tangleCompG_of_s (ft k hk) (by rw [e2t k hk, hx]; trivial), e2t k hk, hx]; rfl
    | some k' =>
      intro h3
      have hk' : k' < m := by
        have := hTt.valid (.t k) (show k < _ by rw [hTtl]; exact hk)
        rw [h3] at this; rw [← hTtl]; exact this
      show π234 (.t k) = .t k'
      rw [hπ234, show tangleCompPi _ πL2 πL34 (.t k) = tangleCompG πL2 πL34 (.t k) from rfl,
        tangleCompG_of_st (j := 1 + k') (ft k hk) (by rw [e2t k hk, h3]; simp only [TPt.shiftT]; congr 1; omega),
        fi k' hk']
  -- the inclusion above everything
  have hL234s : (runSrc ws (CExpr.comp L2 (CExpr.comp L3 L4)) oL).length = 2 := by
    show (runSrc ws (CExpr.identity (S := S) cT) _ ++ (runSrc ws A _ ++
      runSrc ws (CExpr.identity (S := S) cF) _)).length = _
    rw [List.length_append, List.length_append, src_identity_length, src_identity_length, hcT, hcF, hAs]
  have hCE : (∀ k, k < (runTgt ws incl o).length → (πI (.t k)).NotT) ∨
      (∀ k, k < (runSrc ws (CExpr.comp L2 (CExpr.comp L3 L4)) oL).length → (π234 (.s k)).NotS) := by
    left
    intro k hk
    rw [hItl] at hk
    rcases Nat.lt_or_ge k 1 with h | h
    · obtain ⟨x, hx⟩ := hI0; rw [show k = 0 by omega, hx]; trivial
    · obtain ⟨x, hx⟩ := hI1; rw [show k = 1 by omega, hx]; trivial
  have hE := Tangle.comp hIt hL234 (by rw [hItl, hL234s]) hCE
  have hL234t : (runTgt ws (CExpr.comp L2 (CExpr.comp L3 L4)) oL).length = m := by
    show (runTgt ws two _ ++ runTgt ws idY _).length = _
    rw [List.length_append, hWtl, hYtl]; omega
  refine ⟨_, hE, hIs, hL234t, fun i hi => ?_, fun k hk => ?_⟩
  · obtain ⟨x, hx⟩ := hIs' i hi
    exact ⟨x, by
      show tangleCompF πI π234 (.s i) = _
      rw [tangleCompF_of_notT (by rw [hx]; trivial), hx]⟩
  · have hg := g k hk
    revert hg
    cases part k with
    | none =>
      intro hg
      obtain ⟨x, hx⟩ := hg
      exact ⟨x, by
        show tangleCompG πI π234 (.t k) = _
        rw [tangleCompG_of_notS (by rw [hx]; trivial), hx]⟩
    | some k' =>
      intro hg
      show tangleCompG πI π234 (.t k) = _
      rw [tangleCompG_of_notS (by rw [hg]; trivial), hg]

end Main

end Detached

end SymPlGH.Paper.Section14Record
