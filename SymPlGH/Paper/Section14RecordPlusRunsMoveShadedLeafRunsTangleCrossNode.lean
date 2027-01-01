module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleCross

/-!
# A crossing of a tree map is a tangle (Lemma 14.40, Lemma 14.22)

The map of a crossing of a detached tree by a port `Y` (`PlusCatalogue.treeMap` at a crossing, and the map of a
listed readout with one more absorbed crossing, `PlusCatalogue.readoutMap`) has one shape (`crossShapeE`): the colour
letter beside the cup `Y Y^∨`, the colour crossing `Y` from the left, and the map `inner` of the subtree between `Y`
and `Y^∨`. When the crossing and the inner map are tangles, so is the whole (`tangle_crossShape`): the letter `k` of
`Y` at the target goes to the letter `L - 1 - k` of `Y^∨`, the colour letter of the source goes where the colour
letter of the inner map goes, and the target of the inner map keeps its pairing, moved on by `L` places.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section CrossShape

variable {n : ℕ} {S : CouponSignature n} {ws : WordProgram}

/-- **The shape of a crossing of a tree map**: the colour letter beside the cup of `Y`, the colour crossing `Y`
(`CR`) beside the identity of `Yd`, and the inner map between the identities of `Y` and `Yd`. -/
def crossShapeE (cp Y Yd : ℕ × Bool) (CR inner : CExpr S) : CExpr S :=
  .comp (.tensor (.identity cp) (.cup Y))
    (.comp (.tensor CR (.identity Yd)) (.tensor (.identity Y) (.tensor inner (.identity Yd))))

/-- The place of a pairing moved on by `L` places of the target. -/
def TPt.shiftT (L : ℕ) : TPt → TPt
  | .t k => .t (k + L)
  | b => b

theorem src_identity_length (w : ℕ × Bool) (o : ℕ) :
    (runSrc ws (CExpr.identity (S := S) w) o).length = (portWordAt ws w).length := by simp [runSrc, lettersAt]

theorem tgt_identity_length (w : ℕ × Bool) (o : ℕ) :
    (runTgt ws (CExpr.identity (S := S) w) o).length = (portWordAt ws w).length := by simp [runTgt, lettersAt]

theorem src_cup_length (w : ℕ × Bool) (o : ℕ) : (runSrc ws (CExpr.cup (S := S) w) o).length = 0 := rfl

theorem tgt_cup_length (w : ℕ × Bool) (o : ℕ) :
    (runTgt ws (CExpr.cup (S := S) w) o).length = 2 * (portWordAt ws w).length := by
  simp [runTgt, lettersAt]; omega

section Main

variable (cp Y Yd : ℕ × Bool) (CR inner : CExpr S) (o : ℕ) {πc πi : TPt → TPt}
  (hcp : (portWordAt ws cp).length = 1) (hYd : (portWordAt ws Yd).length = (portWordAt ws Y).length)
  (hc : Tangle ws CR (o + 2) πc) (hcs : (runSrc ws CR (o + 2)).length = (portWordAt ws Y).length + 1)
  (hct : (runTgt ws CR (o + 2)).length = (portWordAt ws Y).length + 1)
  (hc0 : πc (.s 0) = .t (portWordAt ws Y).length)
  (hci : ∀ i, i < (portWordAt ws Y).length → πc (.s (i + 1)) = .t i)
  (hi : Tangle ws inner (o + 2 + leafCount CR + 1 + 1) πi)
  (his : (runSrc ws inner (o + 2 + leafCount CR + 1 + 1)).length = 1)
  (hi0 : ∃ x, πi (.s 0) = .e x)

include hcp hYd hc hcs hct hc0 hci hi his hi0 in
/-- **A crossing of a tree map is a tangle** (see the head of the file). -/
theorem tangle_crossShape : ∃ π, Tangle ws (crossShapeE cp Y Yd CR inner) o π ∧
    (runSrc ws (crossShapeE cp Y Yd CR inner) o).length = 1 ∧
    (runTgt ws (crossShapeE cp Y Yd CR inner) o).length = (portWordAt ws Y).length +
      (runTgt ws inner (o + 2 + leafCount CR + 1 + 1)).length + (portWordAt ws Y).length ∧
    π (.s 0) = πi (.s 0) ∧
    (∀ k, k < (portWordAt ws Y).length → π (.t k) = .t (2 * (portWordAt ws Y).length +
      (runTgt ws inner (o + 2 + leafCount CR + 1 + 1)).length - 1 - k)) ∧
    (∀ k, k < (runTgt ws inner (o + 2 + leafCount CR + 1 + 1)).length →
      π (.t ((portWordAt ws Y).length + k)) = (πi (.t k)).shiftT (portWordAt ws Y).length) ∧
    (∀ k, k < (portWordAt ws Y).length → π (.t ((portWordAt ws Y).length +
      (runTgt ws inner (o + 2 + leafCount CR + 1 + 1)).length + k)) = .t ((portWordAt ws Y).length - 1 - k)) := by
  set L := (portWordAt ws Y).length with hL
  set oi := o + 2 + leafCount CR + 1 + 1 with hoi
  set m := (runTgt ws inner oi).length with hm
  set F : CExpr S := .tensor (.identity cp) (.cup Y)
  set G1 : CExpr S := .tensor CR (.identity Yd)
  set G2 : CExpr S := .tensor (.identity Y) (.tensor inner (.identity Yd))
  have hF := (tangle_identity (S := S) (ws := ws) cp o).tensor (tangle_cup (ws := ws) Y (o + 1))
  have hG1 := hc.tensor (tangle_identity (ws := ws) Yd (o + 2 + leafCount CR))
  have hG2 := (tangle_identity (S := S) (ws := ws) Y (o + 2 + leafCount CR + 1)).tensor
    (hi.tensor (tangle_identity (ws := ws) Yd (oi + leafCount inner)))
  rw [src_identity_length, tgt_identity_length, hcp] at hF
  rw [hcs, hct] at hG1
  rw [src_identity_length, tgt_identity_length, his] at hG2
  set πF := tensorTPi 1 1 (o + leafCount (CExpr.identity (S := S) cp)) idTPi (cupTPi L) with hπF
  set πG1 := tensorTPi (L + 1) (L + 1) (o + 2 + leafCount CR) πc idTPi with hπG1
  set πG2b := tensorTPi 1 m (oi + leafCount inner) πi idTPi with hπG2b
  set πG2 := tensorTPi L L (o + 2 + leafCount CR + 1 + leafCount (CExpr.identity (S := S) Y)) idTPi πG2b with hπG2
  -- the pairing of the crossing on its target
  have hct0 : πc (.t L) = .s 0 := by rw [← hc0, hc.invol _ (by show 0 < _; rw [hcs]; omega)]
  have hcti : ∀ i, i < L → πc (.t i) = .s (i + 1) := fun i hi' => by
    rw [← hci i hi', hc.invol _ (by show i + 1 < _; rw [hcs]; omega)]
  obtain ⟨x0, hx0⟩ := hi0
  -- the composite of the crossing and the inner map
  have hG1t : (runTgt ws G1 (o + 2)).length = L + 1 + L := by
    show (runTgt ws CR (o + 2) ++ runTgt ws (CExpr.identity (S := S) Yd) _).length = _
    rw [List.length_append, hct, tgt_identity_length, hYd]
  have hG2s : (runSrc ws G2 (o + 2 + leafCount G1)).length = L + 1 + L := by
    show (runSrc ws (CExpr.identity (S := S) Y) _ ++ (runSrc ws inner _ ++
      runSrc ws (CExpr.identity (S := S) Yd) _)).length = _
    rw [List.length_append, List.length_append, src_identity_length, src_identity_length, hYd]
    have : (runSrc ws inner (o + 2 + leafCount G1 + leafCount (CExpr.identity (S := S) Y))).length = 1 := his
    rw [this]; omega
  have hCG : (∀ k, k < (runTgt ws G1 (o + 2)).length → (πG1 (.t k)).NotT) ∨
      (∀ k, k < (runSrc ws G2 (o + 2 + leafCount G1)).length → (πG2 (.s k)).NotS) := by
    left
    intro k hk
    rw [hG1t] at hk
    simp only [hπG1, tensorTPi]
    split
    · next h =>
      rcases Nat.lt_or_ge k L with h' | h'
      · rw [hcti k h']; trivial
      · rw [show k = L by omega, hct0]; trivial
    · simp [idTPi, TPt.shift, TPt.NotT]
  have hG := Tangle.comp hG1 hG2 (by rw [hG1t, hG2s]) hCG
  set πG := tangleCompPi (o + 2 + leafCount G1) πG1 πG2 with hπG
  -- the pairing of the inner map on its target
  have hiNS : ∀ k, k < m → (πi (.t k)).NotS := by
    intro k hk
    rcases notS_or (πi (.t k)) with h | ⟨j, hj⟩
    · exact h
    · have hv := hi.valid (.t k) hk
      rw [hj] at hv
      have hj1 : j < 1 := by rw [← his]; exact hv
      have hj0 : j = 0 := by omega
      subst hj0
      have := hi.invol (.t k) hk
      rw [hj, hx0] at this
      cases this
  -- the pairing of the composite of the crossing and the inner map
  have ev1 : ∀ k, k < L + 1 → πG1 (.s k) = πc (.s k) := fun k hk => by simp [hπG1, tensorTPi, hk]
  have ev1t : ∀ k, k < L + 1 → πG1 (.t k) = πc (.t k) := fun k hk => by simp [hπG1, tensorTPi, hk]
  have ev1s' : ∀ j, πG1 (.s (L + 1 + j)) = .t (L + 1 + j) := fun j => by
    simp only [hπG1, tensorTPi, show ¬ L + 1 + j < L + 1 by omega, ↓reduceIte, idTPi, TPt.shift,
      show L + 1 + j - (L + 1) = j by omega]
    congr 1; omega
  have ev1t' : ∀ j, πG1 (.t (L + 1 + j)) = .s (L + 1 + j) := fun j => by
    simp only [hπG1, tensorTPi, show ¬ L + 1 + j < L + 1 by omega, ↓reduceIte, idTPi, TPt.shift,
      show L + 1 + j - (L + 1) = j by omega]
    congr 1; omega
  have ev2s : ∀ k, k < L → πG2 (.s k) = .t k := fun k hk => by simp [hπG2, tensorTPi, idTPi, hk]
  have ev2t : ∀ k, k < L → πG2 (.t k) = .s k := fun k hk => by simp [hπG2, tensorTPi, idTPi, hk]
  have ev2sL : πG2 (.s L) = .e x0 := by simp [hπG2, hπG2b, tensorTPi, hx0, TPt.shift]
  have ev2sY : ∀ j, πG2 (.s (L + 1 + j)) = .t (L + m + j) := fun j => by
    simp only [hπG2, hπG2b, tensorTPi, show ¬ L + 1 + j < L by omega, ↓reduceIte,
      show L + 1 + j - L = 1 + j by omega, show ¬ 1 + j < 1 by omega, show 1 + j - 1 = j by omega, idTPi,
      TPt.shift]
    congr 1; omega
  have ev2tin : ∀ k, k < m → πG2 (.t (L + k)) = (πi (.t k)).shiftT L := fun k hk => by
    simp only [hπG2, hπG2b, tensorTPi, show ¬ L + k < L by omega, ↓reduceIte, show L + k - L = k by omega, hk]
    rcases notT_or (πi (.t k)) with h | ⟨k', hk'⟩
    · cases hb : πi (.t k) with
      | e x => rfl
      | s j => have := hiNS k hk; rw [hb] at this; exact this.elim
      | t k' => rw [hb] at h; exact h.elim
    · rw [hk']; simp [TPt.shift, TPt.shiftT]
  have ev2tYd : ∀ j, πG2 (.t (L + m + j)) = .s (L + 1 + j) := fun j => by
    simp only [hπG2, hπG2b, tensorTPi, show ¬ L + m + j < L by omega, ↓reduceIte,
      show L + m + j - L = m + j by omega, show ¬ m + j < m by omega, show m + j - m = j by omega, idTPi,
      TPt.shift]
    congr 1; omega
  have hct' : ∀ i, i < L → (πc (.t i)) = .s (i + 1) := hcti
  have eGs0 : πG (.s 0) = .e x0 := by
    rw [hπG, show tangleCompPi _ πG1 πG2 (.s 0) = tangleCompF πG1 πG2 (.s 0) from rfl,
      tangleCompF_of_t (k := L) (by rw [ev1 0 (by omega), hc0]) (by rw [ev2sL]; trivial), ev2sL]
  have eGsk : ∀ k, k < L → πG (.s (k + 1)) = .t k := fun k hk => by
    rw [hπG, show tangleCompPi _ πG1 πG2 (.s (k + 1)) = tangleCompF πG1 πG2 (.s (k + 1)) from rfl,
      tangleCompF_of_t (k := k) (by rw [ev1 (k + 1) (by omega), hci k hk]) (by rw [ev2s k hk]; trivial), ev2s k hk]
  have eGsY : ∀ j, πG (.s (L + 1 + j)) = .t (L + m + j) := fun j => by
    rw [hπG, show tangleCompPi _ πG1 πG2 (.s (L + 1 + j)) = tangleCompF πG1 πG2 (.s (L + 1 + j)) from rfl,
      tangleCompF_of_t (k := L + 1 + j) (ev1s' j) (by rw [ev2sY j]; trivial), ev2sY j]
  have eGtY : ∀ k, k < L → πG (.t k) = .s (k + 1) := fun k hk => by
    rw [hπG, show tangleCompPi _ πG1 πG2 (.t k) = tangleCompG πG1 πG2 (.t k) from rfl,
      tangleCompG_of_s (k := k) (ev2t k hk) (by rw [ev1t k (by omega), hcti k hk]; trivial), ev1t k (by omega),
      hcti k hk]
  have hsNS : ∀ b : TPt, b.NotS → (b.shiftT L).NotS := by
    intro b hb; cases b <;> first | trivial | exact hb.elim
  have eGtin : ∀ k, k < m → πG (.t (L + k)) = (πi (.t k)).shiftT L := fun k hk => by
    rw [hπG, show tangleCompPi _ πG1 πG2 (.t (L + k)) = tangleCompG πG1 πG2 (.t (L + k)) from rfl,
      tangleCompG_of_notS (by rw [ev2tin k hk]; exact hsNS _ (hiNS k hk)), ev2tin k hk]
  have eGtYd : ∀ j, πG (.t (L + m + j)) = .s (L + 1 + j) := fun j => by
    rw [hπG, show tangleCompPi _ πG1 πG2 (.t (L + m + j)) = tangleCompG πG1 πG2 (.t (L + m + j)) from rfl,
      tangleCompG_of_s (k := L + 1 + j) (ev2tYd j) (by rw [ev1t' j]; trivial), ev1t' j]
  -- the whole
  have hGs : (runSrc ws (CExpr.comp G1 G2) (o + 2)).length = L + 1 + L := by
    show (runSrc ws CR (o + 2) ++ runSrc ws (CExpr.identity (S := S) Yd) _).length = _
    rw [List.length_append, hcs, src_identity_length, hYd]
  have hFt : (runTgt ws F o).length = 1 + 2 * L := by
    show (runTgt ws (CExpr.identity (S := S) cp) o ++ runTgt ws (CExpr.cup (S := S) Y) _).length = _
    rw [List.length_append, tgt_identity_length, tgt_cup_length, hcp]
  have hCE : (∀ k, k < (runTgt ws F o).length → (πF (.t k)).NotT) ∨
      (∀ k, k < (runSrc ws (CExpr.comp G1 G2) (o + leafCount F)).length → (πG (.s k)).NotS) := by
    right
    intro k hk
    have hk' : k < L + 1 + L := by rw [← hGs]; exact hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; rw [eGs0]; trivial
    · rcases Nat.lt_or_ge k (L + 1) with h1 | h1
      · rw [show k = (k - 1) + 1 by omega, eGsk (k - 1) (by omega)]; trivial
      · rw [show k = L + 1 + (k - (L + 1)) by omega, eGsY]; trivial
  have hE := Tangle.comp hF hG (by rw [hFt]; show _ = (runSrc ws (CExpr.comp G1 G2) (o + 2)).length; rw [hGs]; omega)
    hCE
  set πE := tangleCompPi (o + leafCount F) πF πG with hπE
  have evFs0 : πF (.s 0) = .t 0 := by simp [hπF, tensorTPi, idTPi]
  have evFt : ∀ k, k < 2 * L → πF (.t (k + 1)) = .t (2 * L - k) := fun k hk => by
    simp only [hπF, tensorTPi, show ¬ k + 1 < 1 by omega, ↓reduceIte, show k + 1 - 1 = k by omega, cupTPi,
      TPt.shift]
    congr 1; omega
  refine ⟨πE, hE, ?_, ?_, ?_, fun k hk => ?_, fun k hk => ?_, fun j hj => ?_⟩
  · show (runSrc ws (CExpr.identity (S := S) cp) o ++ runSrc ws (CExpr.cup (S := S) Y) _).length = _
    rw [List.length_append, src_identity_length, src_cup_length, hcp]
  · show (runTgt ws (CExpr.identity (S := S) Y) _ ++ (runTgt ws inner _ ++
      runTgt ws (CExpr.identity (S := S) Yd) _)).length = _
    rw [List.length_append, List.length_append, tgt_identity_length, tgt_identity_length, hYd]
    have : (runTgt ws inner (o + leafCount F + leafCount G1 + leafCount (CExpr.identity (S := S) Y))).length = m := rfl
    rw [this]; omega
  · rw [hπE, show tangleCompPi _ πF πG (.s 0) = tangleCompF πF πG (.s 0) from rfl,
      tangleCompF_of_t (k := 0) evFs0 (by rw [eGs0]; trivial), eGs0, hx0]
  · rw [hπE, show tangleCompPi _ πF πG (.t k) = tangleCompG πF πG (.t k) from rfl,
      tangleCompG_of_st (k := k + 1) (j := 2 * L - k) (eGtY k hk) (evFt k (by omega)),
      show 2 * L - k = L + 1 + (L - 1 - k) by omega, eGsY]
    congr 1; omega
  · rw [hπE, show tangleCompPi _ πF πG (.t (L + k)) = tangleCompG πF πG (.t (L + k)) from rfl,
      tangleCompG_of_notS (by rw [eGtin k hk]; exact hsNS _ (hiNS k hk)), eGtin k hk]
  · rw [hπE, show tangleCompPi _ πF πG (.t (L + m + j)) = tangleCompG πF πG (.t (L + m + j)) from rfl,
      tangleCompG_of_st (k := L + 1 + j) (j := L - j) (eGtYd j) (by rw [show L + 1 + j = (L + j) + 1 by omega, evFt (L + j) (by omega)]; congr 1; omega),
      show L - j = (L - 1 - j) + 1 by omega, eGsk (L - 1 - j) (by omega)]

end Main

section Forest

variable (dup R T : CExpr S) (o : ℕ) {πd πr πt : TPt → TPt}
  (hd : Tangle ws dup o πd) (hds : (runSrc ws dup o).length = 1) (hdt : (runTgt ws dup o).length = 2)
  (hd0 : ∃ x, πd (.s 0) = .e x) (hdt0 : ∃ x, πd (.t 0) = .e x) (hdt1 : ∃ x, πd (.t 1) = .e x)
  (hr : Tangle ws R (o + leafCount dup) πr) (hrs : (runSrc ws R (o + leafCount dup)).length = 1)
  (hr0 : ∃ x, πr (.s 0) = .e x)
  (ht : Tangle ws T (o + leafCount dup + leafCount R) πt)
  (hts : (runSrc ws T (o + leafCount dup + leafCount R)).length = 1)
  (ht0 : ∃ x, πt (.s 0) = .e x)

theorem tangle_notS_tgt {c : CExpr S} {o' : ℕ} {π : TPt → TPt} (h : Tangle ws c o' π)
    (hs : (runSrc ws c o').length = 1) (h0 : ∃ x, π (.s 0) = .e x) {k : ℕ} (hk : k < (runTgt ws c o').length) :
    (π (.t k)).NotS := by
  obtain ⟨x, hx⟩ := h0
  rcases notS_or (π (.t k)) with h1 | ⟨j, hj⟩
  · exact h1
  · have hv := h.valid (.t k) hk
    rw [hj] at hv
    have hj1 : j < 1 := by rw [← hs]; exact hv
    have hj0 : j = 0 := by omega
    subst hj0
    have := h.invol (.t k) hk
    rw [hj, hx] at this
    cases this

include hd hds hdt hd0 hdt0 hdt1 hr hrs hr0 ht hts ht0 in
/-- **An equality tensor of three legs above two maps is a tangle**: the colour letter of the source goes to the
leg of the equality tensor, and the targets of the two maps keep their pairings, the second moved on past the
first. -/
theorem tangle_forestShape : ∃ π, Tangle ws (.comp dup (.tensor R T)) o π ∧
    (runSrc ws (.comp dup (.tensor R T)) o).length = 1 ∧
    (runTgt ws (.comp dup (.tensor R T)) o).length =
      (runTgt ws R (o + leafCount dup)).length + (runTgt ws T (o + leafCount dup + leafCount R)).length ∧
    (∃ x, π (.s 0) = .e x) ∧
    (∀ k, k < (runTgt ws R (o + leafCount dup)).length → π (.t k) = πr (.t k)) ∧
    (∀ k, k < (runTgt ws T (o + leafCount dup + leafCount R)).length →
      π (.t ((runTgt ws R (o + leafCount dup)).length + k)) =
        (πt (.t k)).shiftT (runTgt ws R (o + leafCount dup)).length) := by
  set nr := (runTgt ws R (o + leafCount dup)).length with hnr
  have hT := hr.tensor ht
  rw [hrs] at hT
  set πT := tensorTPi 1 nr (o + leafCount dup + leafCount R) πr πt with hπT
  have hTs : (runSrc ws (CExpr.tensor R T) (o + leafCount dup)).length = 2 := by
    show (runSrc ws R _ ++ runSrc ws T _).length = _
    rw [List.length_append, hrs, hts]
  have hC : (∀ k, k < (runTgt ws dup o).length → (πd (.t k)).NotT) ∨
      (∀ k, k < (runSrc ws (CExpr.tensor R T) (o + leafCount dup)).length → (πT (.s k)).NotS) := by
    left
    intro k hk
    rw [hdt] at hk
    rcases Nat.lt_or_ge k 1 with h | h
    · obtain ⟨x, hx⟩ := hdt0; rw [show k = 0 by omega, hx]; trivial
    · obtain ⟨x, hx⟩ := hdt1; rw [show k = 1 by omega, hx]; trivial
  have hE := Tangle.comp hd hT (by rw [hdt, hTs]) hC
  obtain ⟨x0, hx0⟩ := hd0
  have hsNS : ∀ b : TPt, b.NotS → (b.shiftT nr).NotS := by
    intro b hb; cases b <;> first | trivial | exact hb.elim
  have evT1 : ∀ k, k < nr → πT (.t k) = πr (.t k) := fun k hk => by simp [hπT, tensorTPi, hk]
  have evT2 : ∀ k, k < (runTgt ws T (o + leafCount dup + leafCount R)).length →
      πT (.t (nr + k)) = (πt (.t k)).shiftT nr := fun k hk => by
    simp only [hπT, tensorTPi, show ¬ nr + k < nr by omega, ↓reduceIte, show nr + k - nr = k by omega]
    have hns := tangle_notS_tgt ht hts ht0 hk
    cases hb : πt (.t k) with
    | e x => rfl
    | s j => rw [hb] at hns; exact hns.elim
    | t k' => simp [TPt.shift, TPt.shiftT]
  refine ⟨_, hE, hds, ?_, ⟨x0, ?_⟩, fun k hk => ?_, fun k hk => ?_⟩
  · show (runTgt ws R _ ++ runTgt ws T _).length = _
    rw [List.length_append]
  · show tangleCompF πd πT (.s 0) = _
    rw [tangleCompF_of_notT (by rw [hx0]; trivial), hx0]
  · show tangleCompG πd πT (.t k) = _
    rw [tangleCompG_of_notS (by rw [evT1 k hk]; exact tangle_notS_tgt hr hrs hr0 hk), evT1 k hk]
  · show tangleCompG πd πT (.t (nr + k)) = _
    rw [tangleCompG_of_notS (by rw [evT2 k hk]; exact hsNS _ (tangle_notS_tgt ht hts ht0 hk)), evT2 k hk]

end Forest

end CrossShape

end SymPlGH.Paper.Section14Record
