module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCapMeets

/-!
# An occurrence at a closed side meets the bend (Theorem 14.10, `The diagram`)

`capBend`: the occurrence of the bend of a closing that corresponds to an occurrence at one of the two closed sides
of the crossing of `p`: read from the other end for the side read first (`c₁`), unchanged for the side read second
(`c₂`). `capStep_of_side`: an occurrence at the target in the closed ports whose letters stand at an occurrence at a
closed side (letter by letter, at the letters of the reading `S`) meets the bend of the closing at `capBend`, one band
apart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {r : Record}

/-- **The occurrence at the bend of an occurrence `sd` at a closed side `c`**, the side `c₁` read first. -/
def capBend (m n c c₁ : ℕ) (sd : ℕ × Bool) : ℕ × Bool := if c = c₁ then (m - sd.1 - n, !sd.2) else sd

/-- **An occurrence at a closed side meets the bend** (see the head of the file). -/
theorem capStep_of_side (x : CExpr P.R.signature) {A M B : List (ℕ × Bool)} {y : ℕ × Bool}
    {S : List (ℕ × ℕ × ℕ)} {p q κ c₁ c₂ c : ℕ} (hp : p < r.program.length) (hq : q < r.program.length)
    (hpos : 0 < Record.itemLen Cat r q) {L R L' R' : List (ℕ × Bool)} {w : ℕ × Bool} {kd : ℕ × Bool}
    {TB : OccBlock} (hTB : TgtBlockAt (Cat := Cat) (ws := r.program) x (A ++ M ++ B) (Cat.flatAddr r.program q) TB L w R kd)
    (hL : L = A ++ L') (hM' : M = L' ++ w :: R') {sd : ℕ × Bool}
    (hside : Record.SideOcc Cat r q κ c sd)
    (hslot : ∀ p' < Record.itemLen Cat r q,
      S[Cat.pLen r.program L + occPos (Record.itemLen Cat r q) kd p']? =
        some (κ, c, occPos (Record.itemLen Cat r q) sd p'))
    (hM : Cat.pLen r.program M = 2 * Record.itemLen Cat r p)
    (hS₁ : ∀ k < Record.itemLen Cat r p, S[Cat.pLen r.program A + k]? = some (κ, c₁, k))
    (hS₂ : ∀ k < Record.itemLen Cat r p,
      S[Cat.pLen r.program A + Record.itemLen Cat r p + k]? = some (κ, c₂, k))
    (hkey : ∀ p', ((κ, p') ∈ Record.crossingItems r ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r) → p' = p)
    (hdual : Record.sideDual r κ c₁ = !Record.sideDual r κ c₂)
    (hy : ∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program p, Record.sideDual r κ c₂) →
      kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) y)
    (hyl : Cat.plen r.program y = Record.itemLen Cat r p) :
    (c = c₁ ∨ c = c₂) ∧
    capBend (Record.itemLen Cat r p) (Record.itemLen Cat r q) c c₁ sd ∈
      portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) y ∧
    StepO Cat r.program (.comp x (Cat.capStepM r.program A y B)) 0 (Cat.flatAddr r.program q) TB
      (capBlock (Cat := Cat) (ws := r.program) x A
        (capBend (Record.itemLen Cat r p) (Record.itemLen Cat r q) c c₁ sd)) := by
  obtain ⟨hWL, hk, hTBo, hlet⟩ := hTB
  set n := Record.itemLen Cat r q with hn
  set m := Record.itemLen Cat r p with hm
  set Q := Cat.flatAddr r.program q
  have hqn : Cat.qLen r.program Q = n := (itemLen_eq_qLen hq).symm
  have hjM : ∀ p' < n, Cat.pLen r.program L' + occPos n kd p' < 2 * m := by
    intro p' hp'
    have h1 : occPos n kd p' < Cat.plen r.program w := occPos_lt_plen hq hk hp'
    have h2 : Cat.pLen r.program M = Cat.pLen r.program L' + (Cat.plen r.program w + Cat.pLen r.program R') := by
      rw [hM', pLen_append, pLen_cons']
    omega
  have hidx : ∀ p' < n, Cat.pLen r.program L + occPos n kd p' =
      Cat.pLen r.program A + (Cat.pLen r.program L' + occPos n kd p') := by
    intro p' _; rw [hL, pLen_append]; omega
  have hc12 : c₁ ≠ c₂ := by
    intro h; rw [h] at hdual; cases hb : Record.sideDual r κ c₂ <;> simp [hb] at hdual
  have hcase : ∀ p' < n,
      (Cat.pLen r.program L' + occPos n kd p' < m ∧ c = c₁ ∧
        occPos n sd p' = Cat.pLen r.program L' + occPos n kd p') ∨
      (m ≤ Cat.pLen r.program L' + occPos n kd p' ∧ c = c₂ ∧
        occPos n sd p' = Cat.pLen r.program L' + occPos n kd p' - m) := by
    intro p' hp'
    have h1 := hslot p' hp'
    rw [hidx p' hp'] at h1
    by_cases hlt : Cat.pLen r.program L' + occPos n kd p' < m
    · rw [hS₁ _ hlt] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      exact .inl ⟨hlt, h1.2.1.symm, h1.2.2.symm⟩
    · have hj := hjM p' hp'
      have e : Cat.pLen r.program A + (Cat.pLen r.program L' + occPos n kd p') =
          Cat.pLen r.program A + m + (Cat.pLen r.program L' + occPos n kd p' - m) := by omega
      rw [e, hS₂ _ (by omega)] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      exact .inr ⟨by omega, h1.2.1.symm, h1.2.2.symm⟩
  obtain ⟨-, p'', hp'', hsd⟩ := hside
  have hpp : p'' = p := hkey p'' hp''
  subst p''
  have hsdle := occ_le Cat r.program hsd
  rw [plen_flatAddr_itemLen hp, hqn] at hsdle
  set lx := leafCount x
  set lA := leafCount (Cat.idPorts r.program A)
  have hcp : (tgtL (Cat.plusProgram r.program) x 0, srcLs (Cat.plusProgram r.program) (Cat.capStepM r.program A y B) lx) ∈
      compPairs (Cat.plusProgram r.program) (.comp x (Cat.capStepM r.program A y B)) 0 := by
    simp only [compPairs, Nat.zero_add, List.mem_cons]; exact .inl rfl
  have hS := srcLs_capStepM Cat r.program A y B lx
  have hlA : (tgtL (Cat.plusProgram r.program) (Cat.idPorts r.program A) lx).length = Cat.pLen r.program A :=
    length_tgtL_idPorts' Cat _ A lx
  have hsrc : ∀ j < 2 * m, (srcLs (Cat.plusProgram r.program) (Cat.capStepM r.program A y B) lx)[Cat.pLen r.program A + j]? =
      some (lx + lA, if j < m then m - 1 - j else j - m) := by
    intro j hj
    rw [hS, List.append_assoc, List.getElem?_append_right (by omega), hlA, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp only [List.length_append, List.length_reverse, length_lts]; omega), hyl]
    by_cases hjm : j < m
    · rw [List.getElem?_append_left (by simp only [List.length_reverse, length_lts]; omega), lts_rev_getElem?,
        ite_t hjm, ite_t hjm]
    · rw [List.getElem?_append_right (by simp only [List.length_reverse, length_lts]; omega)]
      simp only [List.length_reverse, length_lts]
      rw [lts_getElem?, ite_t (by omega), ite_f hjm]
  have hTk : ∀ p' < n, (tgtL (Cat.plusProgram r.program) x 0)[Cat.pLen r.program L + occPos n kd p']? =
      some (blockLetter (Cat.plusProgram r.program) Q TB p') := by
    intro p' hp'
    rw [occPos_itemLen hq]; exact hlet p' (by rw [hqn]; exact hp')
  have hqn' : ((Cat.plusProgram r.program).word Q).length = n := hqn
  have hblk : ∀ (kd' : ℕ × Bool) (p' : ℕ), blockLetter (Cat.plusProgram r.program) Q
      (capBlock (Cat := Cat) (ws := r.program) x A kd') p' = (lx + lA, occPos n kd' p') := by
    intro kd' p'
    simp only [blockLetter, capBlock, occPos, hqn', Nat.zero_add]; rfl
  rcases hcase 0 hpos with ⟨-, hc, -⟩ | ⟨-, hc, -⟩
  · subst hc
    have hb : capBend m n c c sd = (m - sd.1 - n, !sd.2) := by simp [capBend]
    rw [hb]
    refine ⟨.inl rfl, ?_, tgtL (Cat.plusProgram r.program) x 0, _, hcp,
      fun p' hp' => ⟨_, hTk p' (by rw [← hqn]; exact hp'), ?_⟩⟩
    · have h1 := flipK_mem Cat r.program hsd
      unfold PlusCatalogue.flipK at h1
      rw [plen_flatAddr_itemLen hp, hqn] at h1
      apply hy
      have e : dualP (Cat.flatAddr r.program p, Record.sideDual r κ c) =
          (Cat.flatAddr r.program p, Record.sideDual r κ c₂) := by
        simp only [dualP, hdual, Bool.not_not]
      rw [e] at h1; exact h1
    · have hp'n : p' < n := by rw [← hqn]; exact hp'
      rcases hcase p' hp'n with ⟨hlt, -, ho⟩ | ⟨-, hc2, -⟩
      · rw [hidx p' hp'n, hsrc _ (hjM p' hp'n), ite_t hlt]
        rw [hblk]
        simp only [Option.some.injEq, Prod.mk.injEq, true_and]
        rw [occPos_reflect hsdle hp'n, ho]
      · exact absurd hc2 hc12
  · subst hc
    have hb : capBend m n c c₁ sd = sd := by simp [capBend, Ne.symm hc12]
    rw [hb]
    refine ⟨.inr rfl, hy sd hsd, tgtL (Cat.plusProgram r.program) x 0, _, hcp,
      fun p' hp' => ⟨_, hTk p' (by rw [← hqn]; exact hp'), ?_⟩⟩
    have hp'n : p' < n := by rw [← hqn]; exact hp'
    rcases hcase p' hp'n with ⟨-, hc1, -⟩ | ⟨hle, -, ho⟩
    · exact absurd hc1.symm hc12
    · rw [hidx p' hp'n, hsrc _ (hjM p' hp'n), ite_f (show ¬ _ < m by omega)]
      rw [hblk]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      rw [ho]

end SymPlGH.Paper.Section14Record
