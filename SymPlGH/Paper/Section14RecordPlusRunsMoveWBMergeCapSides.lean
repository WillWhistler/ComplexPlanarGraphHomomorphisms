module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCapBand
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTgtSteps

/-!
# The occurrences at the closed sides go to the bends (Theorem 14.10, `The diagram`)

An occurrence of a node at a closed side of the merge goes to the occurrence at the bend of its closing
(`Record.mgCap`, through `capBend`): the crossing of the key `kP` is closed by the first closing, after the
juxtaposition (far side read first), the root crossing `kR` by the second, after the last rotation (near side read
first). Two occurrences in one port at the same letters are one (`portOccs_eq_of_occPos`), so the two sides of one
step across a closed crossing go to one occurrence at the bend (`capSide_merge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **Two occurrences of a node of positive length in one port, at the same first letter, are one.** -/
theorem portOccs_eq_of_occPos {ws : WordProgram} {Q : ℕ} (hL : 0 < (ws.word Q).length) {w : ℕ × Bool}
    {kd kd' : ℕ × Bool} (hk : kd ∈ portOccs ws Q w) (hk' : kd' ∈ portOccs ws Q w)
    (h0 : occPos (ws.word Q).length kd 0 = occPos (ws.word Q).length kd' 0) : kd = kd' := by
  by_contra hne
  unfold portOccs at hk hk'
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hk
  obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hk'
  have hne' : u ≠ u' := fun h => hne (by rw [h])
  have hd := subOcc_disjoint (ws := ws) Q hL _ _ u u' hu hu' hne'
  have h1 := subOcc_inside (ws := ws) Q _ _ u hu
  have h2 := subOcc_inside (ws := ws) Q _ _ u' hu'
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := u'
  simp only at hd h1 h2
  unfold occPos at h0
  by_cases hw : w.2 <;> simp only [hw, ↓reduceIte, Bool.false_eq_true] at h0 <;>
    cases b <;> cases b' <;> simp at h0 <;> omega

section Cap

variable (Cat) in
/-- **The occurrence at the bend of an occurrence at a closed side** (see the head of the file). -/
def Record.mgCap (r : Record) (xB xD : CExpr P.R.signature) (o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool)))
    (o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (kP pP pR : ℕ)
    (q κ c off : ℕ) (rev : Bool) : OccBlock :=
  let second : OccBlock := match o₆ with
    | some t => capBlock (Cat := Cat) (ws := r.program) (mgZ5 Cat r.program xB xD o₁ o₂ o₅ o₃) t.1
        (capBend (Record.itemLen Cat r pR) (Record.itemLen Cat r q) c nearSide (off, rev))
    | none => ⟨0, 0, 0, false⟩
  match o₃ with
  | some t => if κ = kP then shiftB (Cat.rotOShift r.program o₅) (capBlock (Cat := Cat) (ws := r.program)
        (mgT Cat r.program xB xD o₁ o₂) t.1 (capBend (Record.itemLen Cat r pP) (Record.itemLen Cat r q) c farSide (off, rev)))
      else second
  | none => second

theorem Record.mgCap_first {r : Record} {xB xD : CExpr P.R.signature} {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
    {o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} {kP pP pR : ℕ} {t : List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)}
    (ht : o₃ = some t) (q c off : ℕ) (rev : Bool) :
    Record.mgCap Cat r xB xD o₁ o₂ o₅ o₃ o₆ kP pP pR q kP c off rev =
      shiftB (Cat.rotOShift r.program o₅) (capBlock (Cat := Cat) (ws := r.program) (mgT Cat r.program xB xD o₁ o₂) t.1
        (capBend (Record.itemLen Cat r pP) (Record.itemLen Cat r q) c farSide (off, rev))) := by
  subst ht; simp [Record.mgCap]

theorem Record.mgCap_second {r : Record} {xB xD : CExpr P.R.signature} {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
    {o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} {kP pP pR : ℕ} {t : List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)}
    (ht : o₆ = some t) {κ : ℕ} (hn : ∀ t', o₃ = some t' → κ ≠ kP) (q c off : ℕ) (rev : Bool) :
    Record.mgCap Cat r xB xD o₁ o₂ o₅ o₃ o₆ kP pP pR q κ c off rev =
      capBlock (Cat := Cat) (ws := r.program) (mgZ5 Cat r.program xB xD o₁ o₂ o₅ o₃) t.1
        (capBend (Record.itemLen Cat r pR) (Record.itemLen Cat r q) c nearSide (off, rev)) := by
  subst ht
  unfold Record.mgCap
  cases ho : o₃ with
  | none => rfl
  | some t' => simp [hn t' ho]

end Cap

/-- **A step across a closed crossing goes to one occurrence at the bend.** -/
theorem capSide_merge {r : Record} {xB xD : CExpr P.R.signature} {o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool))}
    {o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))} {kP kR pP pR : ℕ}
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems r → (κ, p') ∈ Record.crossingItems r → p = p')
    (hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems r → ∃ v, (Record.crossingInvs r).lookup κ = some v)
    (hP : ∀ t, o₃ = some t → (kP, pP) ∈ Record.crossingItems r)
    (hR : ∀ t, o₆ = some t → (kR, pR) ∈ Record.crossingItems r)
    (hcl : ∀ κ p, (κ, p) ∈ Record.crossingItems r → p < r.program.length)
    (hdisj : ∀ κ p p' d, (κ, p) ∈ Record.crossingItems r → (κ, p', d) ∈ Record.readoutItems r → False)
    {q : ℕ} (hq : q < r.program.length) (hn : 0 < Record.itemLen Cat r q) {κ c off c' off' : ℕ} {rev rev' : Bool}
    (hg : mgGone o₃ o₆ kP kR κ)
    (hB : Record.WBlockAt Cat K r q (.side κ c off rev)) (hB' : Record.WBlockAt Cat K r q (.side κ c' off' rev'))
    (hst : Record.WStep Cat K r q (.side κ c off rev) (.side κ c' off' rev')) :
    Record.mgCap Cat r xB xD o₁ o₂ o₅ o₃ o₆ kP pP pR q κ c off rev =
      Record.mgCap Cat r xB xD o₁ o₂ o₅ o₃ o₆ kP pP pR q κ c' off' rev' := by
  set n := Record.itemLen Cat r q
  set Q := Cat.flatAddr r.program q
  have hqn : ((Cat.plusProgram r.program).word Q).length = n := by
    rw [Cat.word_flatAddr _ _ hq]; rfl
  -- the crossing of the step
  obtain ⟨-, hj0⟩ := hst 0 hn
  rcases hj0 with ⟨p₁, hp₁, rfl, rfl, -, -⟩ | ⟨p₁, d, hp₁, h2, h2', -⟩
  swap
  · -- a closed key is the key of a crossing, never of a readout leaf
    exfalso
    rcases hg with ⟨⟨t, ht⟩, rfl⟩ | ⟨⟨t, ht⟩, rfl⟩
    · exact hdisj _ _ _ _ (hP t ht) hp₁
    · exact hdisj _ _ _ _ (hR t ht) hp₁
  set m := Record.itemLen Cat r p₁
  -- the letters of the two sides at mirror places
  have hmir : ∀ p < n, occPos n (off', rev') p = m - 1 - occPos n (off, rev) p := by
    intro p hp
    obtain ⟨-, hj⟩ := hst p hp
    rcases hj with ⟨p₂, hp₂, -, -, -, he⟩ | ⟨p₂, d, -, h1, -, -⟩
    · rw [hcu _ _ _ hp₂ hp₁] at he
      simpa [Record.wLetter, occPos] using he
    · exact absurd h1 (by simp)
  have hmlt : ∀ p < n, occPos n (off, rev) p < m := by
    intro p hp
    obtain ⟨-, hj⟩ := hst p hp
    rcases hj with ⟨p₂, hp₂, -, -, hk, -⟩ | ⟨p₂, d, -, h1, -, -⟩
    · rw [hcu _ _ _ hp₂ hp₁] at hk
      simpa [Record.wLetter, occPos] using hk
    · exact absurd h1 (by simp)
  obtain ⟨v, hv⟩ := hinv _ _ hp₁
  have hsd0 : Record.sideDual r κ 0 = !v := by simp [Record.sideDual, hv]
  have hsd1 : Record.sideDual r κ 1 = v := by simp [Record.sideDual, hv]
  have hcross : ∀ {p₂ : ℕ}, ((κ, p₂) ∈ Record.crossingItems r ∨ ∃ d, (κ, p₂, d) ∈ Record.readoutItems r) →
      p₂ = p₁ := by
    intro p₂ hp₂
    rcases hp₂ with h | ⟨d, h⟩
    · exact hcu _ _ _ h hp₁
    · exact (hdisj _ _ _ _ hp₁ h).elim
  obtain ⟨-, p₂, hp₂, hk⟩ := hB
  obtain ⟨-, p₃, hp₃, hk'⟩ := hB'
  rw [hcross hp₂, hsd0] at hk
  rw [hcross hp₃, hsd1] at hk'
  have hp₁l := hcl _ _ hp₁
  have hpl : Cat.plen r.program (Cat.flatAddr r.program p₁, v) = m := plen_flatAddr_itemLen hp₁l v
  have hle' := occ_le Cat r.program hk'
  have hqQ : Cat.qLen r.program Q = n := (itemLen_eq_qLen hq).symm
  rw [hpl, hqQ] at hle'
  have hfl := flipK_mem Cat r.program hk'
  unfold PlusCatalogue.flipK at hfl
  rw [hpl, hqQ] at hfl
  simp only [dualP] at hfl
  have E1 : (m - off' - n, !rev') = (off, rev) := by
    refine portOccs_eq_of_occPos (by rw [hqn]; exact hn) hfl hk ?_
    rw [hqn, occPos_reflect hle' hn, hmir 0 hn]
    have := hmlt 0 hn
    omega
  simp only [Prod.mk.injEq] at E1
  obtain ⟨e1, e2⟩ := E1
  have E2 : m - off - n = off' ∧ (!rev) = rev' := by
    refine ⟨by omega, by rw [← e2]; simp⟩
  have hgB : ∀ t, o₃ = some t → κ = kP → pP = p₁ := fun t ht hκ => by
    subst hκ; exact hcu _ _ _ (hP t ht) hp₁
  have hgR : ∀ t, o₆ = some t → κ = kR → pR = p₁ := fun t ht hκ => by
    subst hκ; exact hcu _ _ _ (hR t ht) hp₁
  by_cases hfirst : (∃ t, o₃ = some t) ∧ κ = kP
  · obtain ⟨⟨t, ht⟩, rfl⟩ := hfirst
    have := hgB t ht rfl
    subst this
    rw [Record.mgCap_first ht, Record.mgCap_first ht]
    congr 2
    simp only [capBend, farSide, show (0 : ℕ) ≠ 1 by omega, if_false, if_true]
    rw [e1, e2]
  · obtain ⟨⟨t, ht⟩, hκ⟩ : (∃ t, o₆ = some t) ∧ κ = kR := by
      rcases hg with h3 | h6
      · exact absurd h3 hfirst
      · exact h6
    have hn3 : ∀ t', o₃ = some t' → κ ≠ kP := fun t' h' he => hfirst ⟨⟨t', h'⟩, he⟩
    have := hgR t ht hκ
    subst this
    rw [Record.mgCap_second ht hn3, Record.mgCap_second ht hn3]
    congr 1
    simp only [capBend, nearSide, show (1 : ℕ) ≠ 0 by omega, if_false, if_true]
    rw [← E2.1, ← E2.2]

end SymPlGH.Paper.Section14Record
