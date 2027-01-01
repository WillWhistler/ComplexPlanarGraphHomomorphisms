module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTgtOld
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlots

/-!
# A closing meets its bend at the closed ports, from the sides of the reading (Theorem 14.10, `The diagram`)

The closing of the merge pairs the two sides of one crossing: the closed ports `M` of the target before it carry,
at the letters of the reading, first the letters of one side of the crossing of the key `κ` (code `c₁`) and then
those of the other (code `c₂`), each of the `m` letters of the string of the node `p` of the crossing. When the
occurrences in the closed ports of the target stand at sides of the reading (the side clause of `Record.SlotOcc` at
`M`), an occurrence of a node at the target in `M` stands at one side of the crossing, and the occurrence of the node in the port of the bend
read at the same letters (unchanged on the second half, read from the other end on the first) is joined to it by
the composite of the closing. An occurrence at the target that stands instead at the letters of an old occurrence of
the diagram is chained to an inherited one (`BackRep.chain`): `capMeets_of_slots`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {r : Record}

theorem occPos_itemLen {q : ℕ} (hq : q < r.program.length) (kd : ℕ × Bool) (p : ℕ) :
    occPos (Record.itemLen Cat r q) kd p = Cat.occPos r.program (Cat.flatAddr r.program q) kd p := by
  unfold occPos PlusCatalogue.occPos
  rw [itemLen_eq_qLen hq]

theorem occPos_reflect {n m off p : ℕ} {rev : Bool} (h : off + n ≤ m) (hp : p < n) :
    occPos n (m - off - n, !rev) p = m - 1 - occPos n (off, rev) p := by
  unfold occPos; cases rev <;> simp <;> omega

theorem plen_flatAddr_itemLen {p : ℕ} (hp : p < r.program.length) (b : Bool) :
    Cat.plen r.program (Cat.flatAddr r.program p, b) = Record.itemLen Cat r p := by
  rw [plen_eq, itemLen_eq_qLen hp]

/-- **A closing meets its bend at the closed ports** (see the head of the file). -/
theorem capMeets_of_slots (x : CExpr P.R.signature) {Inh : OccBlock → Prop} {A M B : List (ℕ × Bool)} {y : ℕ × Bool}
    {S : List (ℕ × ℕ × ℕ)} {T : List WPos} {Old : (ℕ → WPos) → Prop} {p q κ c₁ c₂ : ℕ} (hp : p < r.program.length) (hq : q < r.program.length)
    (hpos : 0 < Record.itemLen Cat r q)
    (hSO : ∀ L w R, A ++ M ++ B = L ++ w :: R → (∃ L' R', L = A ++ L' ∧ M = L' ++ w :: R') →
      ∀ kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w,
        (∃ κ' c' sd, Record.SideOcc Cat r q κ' c' sd ∧ ∀ p' < Record.itemLen Cat r q,
          S[Cat.pLen r.program L + occPos (Record.itemLen Cat r q) kd p']? =
            some (κ', c', occPos (Record.itemLen Cat r q) sd p')) ∨
        ∃ g, Old g ∧ ∀ p' < Cat.qLen r.program (Cat.flatAddr r.program q),
          T[Cat.pLen r.program L + Cat.occPos r.program (Cat.flatAddr r.program q) kd p']? = some (g p'))
    (hback : BackRep (Cat := Cat) (ws := r.program) x (A ++ M ++ B) (Cat.flatAddr r.program q) Inh T Old)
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
    CapMeets (Cat := Cat) (ws := r.program) x (some (A, y, B)) (A ++ M ++ B) (Cat.flatAddr r.program q) Inh := by
  intro t M' ht hW L w R kd TB hTB hmid
  cases ht
  have hMM : M' = M := by
    have h1 := hW
    simp only [List.append_assoc] at h1
    have h2 := List.append_cancel_left h1
    exact (List.append_cancel_right h2).symm
  subst M'
  obtain ⟨L', R', hL, hM'⟩ := hmid
  obtain ⟨hWL, hk, hTBo, hlet⟩ := hTB
  simp only at hL hM' ⊢
  set n := Record.itemLen Cat r q with hn
  set m := Record.itemLen Cat r p with hm
  set Q := Cat.flatAddr r.program q
  have hqn : Cat.qLen r.program Q = n := (itemLen_eq_qLen hq).symm
  rcases hSO L w R hWL ⟨L', R', hL, hM'⟩ kd hk with ⟨κ', c', sd, hside, hslot⟩ | ⟨g, hg, hT⟩
  swap
  · exact .inr (hback.chain (by rw [hqn]; exact hpos) ⟨hWL, hk, hTBo, hlet⟩ hg hT)
  refine .inl ?_
  -- the places of the letters of the occurrence in the closed ports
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
  -- the slot of the letter `p'`
  have hcase : ∀ p' < n,
      (Cat.pLen r.program L' + occPos n kd p' < m ∧ κ' = κ ∧ c' = c₁ ∧
        occPos n sd p' = Cat.pLen r.program L' + occPos n kd p') ∨
      (m ≤ Cat.pLen r.program L' + occPos n kd p' ∧ κ' = κ ∧ c' = c₂ ∧
        occPos n sd p' = Cat.pLen r.program L' + occPos n kd p' - m) := by
    intro p' hp'
    have h1 := hslot p' hp'
    rw [hidx p' hp'] at h1
    by_cases hlt : Cat.pLen r.program L' + occPos n kd p' < m
    · rw [hS₁ _ hlt] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      exact .inl ⟨hlt, h1.1.symm, h1.2.1.symm, h1.2.2.symm⟩
    · have hj := hjM p' hp'
      have e : Cat.pLen r.program A + (Cat.pLen r.program L' + occPos n kd p') =
          Cat.pLen r.program A + m + (Cat.pLen r.program L' + occPos n kd p' - m) := by omega
      rw [e, hS₂ _ (by omega)] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      exact .inr ⟨by omega, h1.1.symm, h1.2.1.symm, h1.2.2.symm⟩
  -- the side is a side of the crossing of `p`
  obtain ⟨-, p'', hp'', hsd⟩ := hside
  have hκ : κ' = κ := by rcases hcase 0 hpos with h | h <;> exact h.2.1
  subst hκ
  have hpp : p'' = p := hkey p'' hp''
  subst p''
  have hsdle := occ_le Cat r.program hsd
  rw [plen_flatAddr_itemLen hp, hqn] at hsdle
  -- the composite of the closing
  set lx := leafCount x
  set lA := leafCount (Cat.idPorts r.program A)
  have hcp : (tgtL (Cat.plusProgram r.program) x 0, srcLs (Cat.plusProgram r.program) (Cat.capStepM r.program A y B) lx) ∈
      compPairs (Cat.plusProgram r.program) (.comp x (Cat.capStepM r.program A y B)) 0 := by
    simp only [compPairs, Nat.zero_add, List.mem_cons]; exact .inl rfl
  have hS := srcLs_capStepM Cat r.program A y B lx
  have hlA : (tgtL (Cat.plusProgram r.program) (Cat.idPorts r.program A) lx).length = Cat.pLen r.program A := length_tgtL_idPorts' Cat _ A lx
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
  have hTk : ∀ p' < n, (tgtL (Cat.plusProgram r.program) x 0)[Cat.pLen r.program L + occPos n kd p']? = some (blockLetter (Cat.plusProgram r.program) Q TB p') := by
    intro p' hp'
    rw [occPos_itemLen hq]; exact hlet p' (by rw [hqn]; exact hp')
  have hqn' : ((Cat.plusProgram r.program).word Q).length = n := hqn
  have hblk : ∀ (kd' : ℕ × Bool) (p' : ℕ), blockLetter (Cat.plusProgram r.program) Q
      (capBlock (Cat := Cat) (ws := r.program) x A kd') p' = (lx + lA, occPos n kd' p') := by
    intro kd' p'
    simp only [blockLetter, capBlock, occPos, hqn', Nat.zero_add]; rfl
  rcases hcase 0 hpos with ⟨-, -, hc, -⟩ | ⟨-, -, hc, -⟩
  · -- the first half: read from the other end
    subst hc
    refine ⟨(m - sd.1 - n, !sd.2), ?_, tgtL (Cat.plusProgram r.program) x 0, _, hcp, fun p' hp' => ⟨_, hTk p' (by rw [← hqn]; exact hp'), ?_⟩⟩
    · have h1 := flipK_mem Cat r.program hsd
      unfold PlusCatalogue.flipK at h1
      rw [plen_flatAddr_itemLen hp, hqn] at h1
      apply hy
      have e : dualP (Cat.flatAddr r.program p, Record.sideDual r κ' c') =
          (Cat.flatAddr r.program p, Record.sideDual r κ' c₂) := by
        simp only [dualP, hdual, Bool.not_not]
      rw [e] at h1; exact h1
    · have hp'n : p' < n := by rw [← hqn]; exact hp'
      rcases hcase p' hp'n with ⟨hlt, -, -, ho⟩ | ⟨-, -, hc2, -⟩
      · rw [hidx p' hp'n, hsrc _ (hjM p' hp'n), ite_t hlt]
        rw [hblk]
        simp only [Option.some.injEq, Prod.mk.injEq, true_and]
        rw [occPos_reflect hsdle hp'n, ho]
      · exact absurd hc2 hc12
  · -- the second half: unchanged
    subst hc
    refine ⟨sd, hy sd hsd, tgtL (Cat.plusProgram r.program) x 0, _, hcp, fun p' hp' => ⟨_, hTk p' (by rw [← hqn]; exact hp'), ?_⟩⟩
    have hp'n : p' < n := by rw [← hqn]; exact hp'
    rcases hcase p' hp'n with ⟨-, -, hc1, -⟩ | ⟨hle, -, -, ho⟩
    · exact absurd hc1.symm hc12
    · rw [hidx p' hp'n, hsrc _ (hjM p' hp'n), ite_f (show ¬ _ < m by omega)]
      rw [hblk]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      rw [ho]

end SymPlGH.Paper.Section14Record
