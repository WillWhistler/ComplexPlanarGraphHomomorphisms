module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseEnds
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansFacts

/-!
# The occurrences of the identities of a closing (proof of Lemma 14.8)

The identities on a list of ports `ps` read from the leaf `o` have one leaf for each port, the leaf `o + i` the identity
on the port `ps[i]` (`leavesFrom_idPorts`), and the letters of their target are the letters of these leaves one after
the other (`tgtL_idPorts_at`). An occurrence in one of them stands, letter by letter, at the same places of the target
as the occurrence of the same port in another expression whose target reads the same port at the same places
(`occ_transfer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The leaves of the identities on a nonempty list of ports.** -/
theorem leavesFrom_idPorts : ∀ (ps : List (ℕ × Bool)), ps ≠ [] → ∀ o,
    leavesFrom (Cat.idPorts ws ps) o = ps.mapIdx fun i p => (o + i, (CExpr.identity p : CExpr P.R.signature))
  | [], h, _ => absurd rfl h
  | [p], _, o => by simp [PlusCatalogue.idPorts, leavesFrom]
  | p :: q :: ps, _, o => by
      simp only [PlusCatalogue.idPorts, leavesFrom, leafCount]
      rw [leavesFrom_idPorts (q :: ps) (by simp) (o + 1)]
      simp only [List.mapIdx_cons, List.singleton_append, Nat.add_zero, List.cons.injEq, true_and]
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp [Nat.add_assoc, Nat.add_comm 1]

theorem leafCount_idPorts : ∀ (ps : List (ℕ × Bool)), ps ≠ [] → leafCount (Cat.idPorts ws ps) = ps.length
  | [], h => absurd rfl h
  | [p], _ => rfl
  | p :: q :: ps, _ => by
      simp only [PlusCatalogue.idPorts, leafCount]
      rw [leafCount_idPorts (q :: ps) (by simp)]
      simp [Nat.add_comm]

/-- **The letters of the target of the identities**, port after port. -/
theorem tgtL_idPorts_cons (p : ℕ × Bool) (ps : List (ℕ × Bool)) (o : ℕ) :
    tgtL (Cat.plusProgram ws) (Cat.idPorts ws (p :: ps)) o =
      lts o (Cat.plen ws p) ++ tgtL (Cat.plusProgram ws) (Cat.idPorts ws ps) (o + 1) := by
  cases ps with
  | nil =>
      unfold tgtL
      simp only [PlusCatalogue.idPorts, runTgt, lettersAt_fst_lts, PlusCatalogue.plen]
      simp [lettersAt, portWordAt, Cat.word_emptyAddr ws, lts]
  | cons q ps =>
      unfold tgtL
      simp only [PlusCatalogue.idPorts, runTgt, List.map_append, lettersAt_fst_lts, PlusCatalogue.plen, leafCount]

/-- **The letter `t` of the port `ps[i]`** stands at the place `|ps.take i| + t` of the target of the identities,
as the letter `t` of the leaf `o + i`. -/
theorem tgtL_idPorts_at : ∀ (ps : List (ℕ × Bool)) (o i t : ℕ) (hi : i < ps.length), t < Cat.plen ws ps[i] →
    (tgtL (Cat.plusProgram ws) (Cat.idPorts ws ps) o)[Cat.pLen ws (ps.take i) + t]? = some (o + i, t)
  | [], _, _, _, hi, _ => absurd hi (by simp)
  | p :: ps, o, 0, t, _, ht => by
      have ht' : t < Cat.plen ws p := by simpa using ht
      have e0 : Cat.pLen ws ((p :: ps).take 0) + t = t := by simp [PlusCatalogue.pLen]
      rw [e0, tgtL_idPorts_cons, List.getElem?_append_left (by simpa [lts] using ht')]
      simp [lts, List.getElem?_range ht']
  | p :: ps, o, i + 1, t, hi, ht => by
      rw [tgtL_idPorts_cons]
      have hlen : (lts o (Cat.plen ws p)).length = Cat.plen ws p := by simp [lts]
      have e : Cat.pLen ws ((p :: ps).take (i + 1)) + t = Cat.plen ws p + (Cat.pLen ws (ps.take i) + t) := by
        simp [PlusCatalogue.pLen, Nat.add_assoc]
      rw [e, List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left,
        tgtL_idPorts_at ps (o + 1) i t (by simpa using hi) (by simpa using ht)]
      simp [Nat.add_assoc, Nat.add_comm 1]

section Transfer

variable {n : ℕ} {S : CouponSignature n} (W : WordProgram)

/-- **An occurrence moved to another leaf reading the same port at the same places**: an occurrence in a port at the
first place of the leaf `ℓ₂`, whose letters stand at the places `s + t` of the list `L₂`, is an occurrence at the leaf
`ℓ₁` of `E₁` reading the same port, whose letters stand at the same places of `L₁`. -/
theorem occ_transfer {E₁ : CExpr S} {ℓ₁ ℓ₂ s : ℕ} {w : ℕ × Bool} {L₁ L₂ : List (ℕ × ℕ)} {Q : ℕ}
    (h₁ : ∃ c₁, (ℓ₁, c₁) ∈ leavesFrom E₁ 0 ∧ (0, w) ∈ leafPorts W c₁)
    (hL₁ : ∀ t < (portWordAt W w).length, L₁[s + t]? = some (ℓ₁, t))
    (hL₂ : ∀ t < (portWordAt W w).length, L₂[s + t]? = some (ℓ₂, t))
    {B : OccBlock} (hB : B.leaf = ℓ₂) (hport : B.port = 0) (hkd : (B.off, B.rev) ∈ portOccs W Q w) :
    OccAt W E₁ Q { B with leaf := ℓ₁ } ∧ ∀ p < (W.word Q).length, ∃ k : ℕ, s ≤ k ∧ k < s + (portWordAt W w).length ∧
      L₁[k]? = some (blockLetter W Q { B with leaf := ℓ₁ } p) ∧ L₂[k]? = some (blockLetter W Q B p) := by
  obtain ⟨c₁, hc₁, hw⟩ := h₁
  have hbd := portOccs_le_length W Q w _ hkd
  refine ⟨⟨(ℓ₁, c₁), hc₁, rfl, (0, w), hw, hport.symm, hkd⟩, fun p hp => ?_⟩
  have ht : (if B.rev then B.off + (W.word Q).length - 1 - p else B.off + p) < (portWordAt W w).length := by
    simp only at hbd; split <;> omega
  refine ⟨s + (if B.rev then B.off + (W.word Q).length - 1 - p else B.off + p), by omega, by omega, ?_, ?_⟩
  · rw [hL₁ _ ht]; simp [blockLetter, hport]
  · rw [hL₂ _ ht]; simp [blockLetter, hport, hB]

end Transfer

/-! ## The regions of the closing and of the old content -/

section Regions

variable (x' : CExpr P.R.signature) (A' M B : List (ℕ × Bool)) (pk : ℕ) (y : ℕ × Bool) {B' : List (ℕ × Bool)}

/-- The old content of the shape: the cup of `pk` placed on `x'` between `A'` and `M ++ B`. -/
abbrev shX : CExpr P.R.signature := .comp x' (Cat.cupStepM ws A' (pk, false) (M ++ B))

/-- The closing of the old content. -/
abbrev shQ : CExpr P.R.signature := Cat.capStepM ws (A' ++ [(pk, false)]) y B

theorem pLen_take_append_left {A' : List (ℕ × Bool)} {a : ℕ × Bool} {i : ℕ} (hi : i ≤ A'.length) :
    Cat.pLen ws ((A' ++ [a]).take i) = Cat.pLen ws (A'.take i) := by
  rw [List.take_append_of_le_length hi]

theorem tgtL_shX :
    tgtL (Cat.plusProgram ws) (shX Cat ws x' A' M B pk) 0 =
      tgtL (Cat.plusProgram ws) (Cat.idPorts ws A') (leafCount x') ++
        (lts (leafCount x' + leafCount (Cat.idPorts ws A')) (Cat.plen ws (pk, false)) ++
          (lts (leafCount x' + leafCount (Cat.idPorts ws A')) (Cat.plen ws (pk, false))).reverse) ++
        tgtL (Cat.plusProgram ws) (Cat.idPorts ws (M ++ B)) (leafCount x' + leafCount (Cat.idPorts ws A') + 1) := by
  unfold tgtL
  simp only [runTgt, Nat.zero_add]
  rw [PlusCatalogue.runTgt_cupStepM]
  simp only [List.map_append, List.map_reverse, lettersAt_fst_lts, PlusCatalogue.plen]

theorem length_tgtL_idPorts'' (ps : List (ℕ × Bool)) (o : ℕ) :
    (tgtL (Cat.plusProgram ws) (Cat.idPorts ws ps) o).length = Cat.pLen ws ps :=
  length_tgtL_idPorts' Cat ws ps o

/-- **The letters of the region before the closed letters**: the identity on `A[i]` in the closing, the identity
on `A'[i]` or the first half of the cup of `pk` in the old content. -/
theorem region_A {i t : ℕ} (hi : i < (A' ++ [(pk, false)]).length) (ht : t < Cat.plen ws (A' ++ [(pk, false)])[i]) :
    (srcLs (Cat.plusProgram ws) (shQ Cat ws A' B pk y) (leafCount (shX Cat ws x' A' M B pk)))[
        Cat.pLen ws ((A' ++ [(pk, false)]).take i) + t]? =
      some (leafCount (shX Cat ws x' A' M B pk) + i, t) ∧
    (tgtL (Cat.plusProgram ws) (shX Cat ws x' A' M B pk) 0)[Cat.pLen ws ((A' ++ [(pk, false)]).take i) + t]? =
      some (if i < A'.length then leafCount x' + i else leafCount x' + leafCount (Cat.idPorts ws A'), t) := by
  have hiA : Cat.pLen ws ((A' ++ [(pk, false)]).take i) + t < Cat.pLen ws (A' ++ [(pk, false)]) := by
    have := tgtL_idPorts_at Cat ws (A' ++ [(pk, false)]) 0 i t hi ht
    have hl := (List.getElem?_eq_some_iff.mp this).1
    rwa [length_tgtL_idPorts''] at hl
  constructor
  · rw [srcLs_capStepM, List.append_assoc, List.getElem?_append_left (by rw [length_tgtL_idPorts'']; exact hiA)]
    exact tgtL_idPorts_at Cat ws _ _ i t hi ht
  · rw [tgtL_shX]
    by_cases hi' : i < A'.length
    · rw [if_pos hi', pLen_take_append_left Cat ws (by omega)]
      have hA' : t < Cat.plen ws A'[i] := by rwa [List.getElem_append_left hi'] at ht
      have hpos := tgtL_idPorts_at Cat ws A' (leafCount x') i t hi' hA'
      rw [List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hpos).1]
      exact hpos
    · have hi'' : i = A'.length := by simp at hi; omega
      subst hi''
      rw [if_neg (lt_irrefl _), List.take_append_of_le_length (le_refl _), List.take_length]
      have ht' : t < Cat.plen ws (pk, false) := by simpa using ht
      rw [List.append_assoc, List.getElem?_append_right (by rw [length_tgtL_idPorts'']; omega),
        length_tgtL_idPorts'', Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [lts]; omega),
        List.getElem?_append_left (by simp [lts]; omega)]
      simp [lts, List.getElem?_range ht']

theorem pLen_appendC' (a b : List (ℕ × Bool)) : Cat.pLen ws (a ++ b) = Cat.pLen ws a + Cat.pLen ws b := by
  simp [PlusCatalogue.pLen]

/-- **The letters of the region after the closed letters**: the identity on `B[i]` in the closing and in the old
content. -/
theorem region_B (hM : Cat.pLen ws M + Cat.plen ws (pk, false) = 2 * Cat.plen ws y) {i t : ℕ} (hi : i < B.length)
    (ht : t < Cat.plen ws B[i]) :
    (srcLs (Cat.plusProgram ws) (shQ Cat ws A' B pk y) (leafCount (shX Cat ws x' A' M B pk)))[
        Cat.pLen ws (A' ++ [(pk, false)]) + 2 * Cat.plen ws y + Cat.pLen ws (B.take i) + t]? =
      some (leafCount (shX Cat ws x' A' M B pk) + leafCount (Cat.idPorts ws (A' ++ [(pk, false)])) + 1 + i, t) ∧
    (tgtL (Cat.plusProgram ws) (shX Cat ws x' A' M B pk) 0)[
        Cat.pLen ws (A' ++ [(pk, false)]) + 2 * Cat.plen ws y + Cat.pLen ws (B.take i) + t]? =
      some (leafCount x' + leafCount (Cat.idPorts ws A') + 1 + (M.length + i), t) := by
  have hB := tgtL_idPorts_at Cat ws B (leafCount (shX Cat ws x' A' M B pk) +
    leafCount (Cat.idPorts ws (A' ++ [(pk, false)])) + 1) i t hi ht
  have hplA : Cat.pLen ws (A' ++ [(pk, false)]) = Cat.pLen ws A' + Cat.plen ws (pk, false) := by
    rw [pLen_appendC']; simp [PlusCatalogue.pLen]
  constructor
  · rw [srcLs_capStepM, List.getElem?_append_right (by simp [lts, length_tgtL_idPorts'']; omega)]
    simp only [List.length_append, List.length_reverse, lts, List.length_map, List.length_range,
      length_tgtL_idPorts'']
    rw [show Cat.pLen ws (A' ++ [(pk, false)]) + 2 * Cat.plen ws y + Cat.pLen ws (B.take i) + t -
      (Cat.pLen ws (A' ++ [(pk, false)]) + (Cat.plen ws y + Cat.plen ws y)) = Cat.pLen ws (B.take i) + t by
        unfold PlusCatalogue.plen at *; omega]
    exact hB
  · rw [tgtL_shX, List.getElem?_append_right (by simp [lts, length_tgtL_idPorts'']; omega)]
    simp only [List.length_append, List.length_reverse, lts, List.length_map, List.length_range,
      length_tgtL_idPorts'']
    have hMB : (M ++ B)[M.length + i]'(by simp; omega) = B[i] := by
      rw [List.getElem_append_right (by omega)]; simp
    have hpos := tgtL_idPorts_at Cat ws (M ++ B) (leafCount x' + leafCount (Cat.idPorts ws A') + 1) (M.length + i) t
      (by simp; omega) (by rw [hMB]; exact ht)
    have htake : (M ++ B).take (M.length + i) = M ++ B.take i := by
      rw [List.take_append, List.take_of_length_le (by omega)]; simp
    rw [htake, pLen_appendC'] at hpos
    rw [show Cat.pLen ws (A' ++ [(pk, false)]) + 2 * Cat.plen ws y + Cat.pLen ws (B.take i) + t -
      (Cat.pLen ws A' + (Cat.plen ws (pk, false) + Cat.plen ws (pk, false))) =
        Cat.pLen ws M + Cat.pLen ws (B.take i) + t by unfold PlusCatalogue.plen at *; omega]
    exact hpos

/-- **The target of the closing**: the identities on `A`, then those on `B`. -/
theorem tgtQ_A {i t : ℕ} (hi : i < (A' ++ [(pk, false)]).length) (ht : t < Cat.plen ws (A' ++ [(pk, false)])[i]) :
    (tgtL (Cat.plusProgram ws) (.comp (shX Cat ws x' A' M B pk) (shQ Cat ws A' B pk y)) 0)[
        Cat.pLen ws ((A' ++ [(pk, false)]).take i) + t]? = some (leafCount (shX Cat ws x' A' M B pk) + i, t) := by
  have hpos := tgtL_idPorts_at Cat ws (A' ++ [(pk, false)]) (leafCount (shX Cat ws x' A' M B pk)) i t hi ht
  rw [tgtL_close, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hpos).1]
  exact hpos

theorem tgtQ_B {i t : ℕ} (hi : i < B.length) (ht : t < Cat.plen ws B[i]) :
    (tgtL (Cat.plusProgram ws) (.comp (shX Cat ws x' A' M B pk) (shQ Cat ws A' B pk y)) 0)[
        Cat.pLen ws (A' ++ [(pk, false)]) + Cat.pLen ws (B.take i) + t]? =
      some (leafCount (shX Cat ws x' A' M B pk) + leafCount (Cat.idPorts ws (A' ++ [(pk, false)])) + 1 + i, t) := by
  have hpos := tgtL_idPorts_at Cat ws B (leafCount (shX Cat ws x' A' M B pk) +
    leafCount (Cat.idPorts ws (A' ++ [(pk, false)])) + 1) i t hi ht
  rw [tgtL_close, List.getElem?_append_right (by rw [length_tgtL_idPorts'']; omega), length_tgtL_idPorts'',
    show Cat.pLen ws (A' ++ [(pk, false)]) + Cat.pLen ws (B.take i) + t - Cat.pLen ws (A' ++ [(pk, false)]) =
      Cat.pLen ws (B.take i) + t by omega]
  exact hpos

theorem mem_mapIdx_leaf {α : Type} (ps : List (ℕ × Bool)) (o i : ℕ) (hi : i < ps.length) (f : (ℕ × Bool) → α) :
    (o + i, f ps[i]) ∈ ps.mapIdx (fun j p => (o + j, f p)) := by
  have : (ps.mapIdx (fun j p => (o + j, f p)))[i]'(by simpa using hi) = (o + i, f ps[i]) := by simp
  rw [← this]; exact List.getElem_mem _

theorem leaves_close (X : CExpr P.R.signature) (A B : List (ℕ × Bool)) (hA : A ≠ []) :
    leavesFrom (.comp X (Cat.capStepM ws A y B)) 0 = leavesFrom X 0 ++
      (A.mapIdx fun i p => (leafCount X + i, (CExpr.identity p : CExpr P.R.signature))) ++
      ((leafCount X + A.length, (CExpr.cap y : CExpr P.R.signature)) :: leavesFrom (Cat.idPorts ws B)
        (leafCount X + A.length + 1)) := by
  simp only [leavesFrom, PlusCatalogue.capStepM, Nat.zero_add, leafCount]
  rw [leavesFrom_idPorts Cat ws A hA, leafCount_idPorts Cat ws A hA]
  simp [List.append_assoc]

theorem leaves_shX :
    leavesFrom (shX Cat ws x' A' M B pk) 0 = leavesFrom x' 0 ++ (leavesFrom (Cat.idPorts ws A') (leafCount x') ++
      ((leafCount x' + leafCount (Cat.idPorts ws A'), (CExpr.cup (pk, false) : CExpr P.R.signature)) ::
        leavesFrom (Cat.idPorts ws (M ++ B)) (leafCount x' + leafCount (Cat.idPorts ws A') + 1))) := by
  simp only [leavesFrom, PlusCatalogue.cupStepM, Nat.zero_add, leafCount]
  simp [List.append_assoc, Nat.add_assoc]

/-- The leaf of the old content reading the port `A[i]`. -/
theorem leafX_A {i : ℕ} (hi : i < (A' ++ [(pk, false)]).length) :
    ∃ c, ((if i < A'.length then leafCount x' + i else leafCount x' + leafCount (Cat.idPorts ws A')), c) ∈
      leavesFrom (shX Cat ws x' A' M B pk) 0 ∧ leafPorts (Cat.plusProgram ws) c = [(0, (A' ++ [(pk, false)])[i])] := by
  rw [leaves_shX]
  by_cases hi' : i < A'.length
  · rw [if_pos hi']
    have hA' : A' ≠ [] := List.ne_nil_of_length_pos (by omega)
    refine ⟨.identity A'[i], ?_, by rw [List.getElem_append_left hi']; rfl⟩
    rw [leavesFrom_idPorts Cat ws A' hA']
    exact List.mem_append_right _ (List.mem_append_left _ (mem_mapIdx_leaf A' _ i hi' (CExpr.identity (S := P.R.signature))))
  · rw [if_neg hi']
    have hi'' : i = A'.length := by simp at hi; omega
    subst hi''
    refine ⟨.cup (pk, false), ?_, by simp [leafPorts]⟩
    simp

theorem leafX_B {i : ℕ} (hi : i < B.length) :
    (leafCount x' + leafCount (Cat.idPorts ws A') + 1 + (M.length + i), (CExpr.identity B[i] : CExpr P.R.signature)) ∈
      leavesFrom (shX Cat ws x' A' M B pk) 0 := by
  rw [leaves_shX]
  have hMB : M ++ B ≠ [] := by
    intro h; have hb : B = [] := (List.append_eq_nil_iff.mp h).2; rw [hb] at hi; simp at hi
  rw [leavesFrom_idPorts Cat ws (M ++ B) hMB]
  have hj : M.length + i < (M ++ B).length := by simp; omega
  have := mem_mapIdx_leaf (M ++ B) (leafCount x' + leafCount (Cat.idPorts ws A') + 1) (M.length + i) hj (CExpr.identity (S := P.R.signature))
  rw [List.getElem_append_right (by omega)] at this
  simp only [Nat.add_sub_cancel_left] at this
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ this))

/-- **Every place of the target of the identities** is a letter of one of the ports. -/
theorem pLen_decomp : ∀ (ps : List (ℕ × Bool)) (j : ℕ), j < Cat.pLen ws ps →
    ∃ i, ∃ hi : i < ps.length, ∃ t, t < Cat.plen ws ps[i] ∧ j = Cat.pLen ws (ps.take i) + t
  | [], j, h => by simp [PlusCatalogue.pLen] at h
  | p :: ps, j, h => by
      by_cases hj : j < Cat.plen ws p
      · exact ⟨0, by simp, j, by simpa using hj, by simp [PlusCatalogue.pLen]⟩
      · have hc : Cat.pLen ws (p :: ps) = Cat.plen ws p + Cat.pLen ws ps := by simp [PlusCatalogue.pLen]
        have h' : j - Cat.plen ws p < Cat.pLen ws ps := by omega
        obtain ⟨i, hi, t, ht, he⟩ := pLen_decomp ps (j - Cat.plen ws p) h'
        have hc' : Cat.pLen ws ((p :: ps).take (i + 1)) = Cat.plen ws p + Cat.pLen ws (ps.take i) := by
          simp [PlusCatalogue.pLen]
        refine ⟨i + 1, by simpa using hi, t, by simpa using ht, ?_⟩
        rw [hc']; omega

theorem pLen_take_le (ps : List (ℕ × Bool)) {i : ℕ} (hi : i < ps.length) :
    Cat.pLen ws (ps.take i) + Cat.plen ws ps[i] ≤ Cat.pLen ws ps := by
  have h1 : Cat.pLen ws ps = Cat.pLen ws (ps.take (i + 1)) + Cat.pLen ws (ps.drop (i + 1)) := by
    rw [← pLen_appendC', List.take_append_drop]
  have h2 : Cat.pLen ws (ps.take (i + 1)) = Cat.pLen ws (ps.take i) + Cat.plen ws ps[i] := by
    rw [List.take_succ, pLen_appendC', List.getElem?_eq_getElem hi]; simp [PlusCatalogue.pLen]
  omega

/-- **An occurrence in an identity before the closed letters** has an occurrence of the old content at the same
places. -/
theorem block_QA {Qn : ℕ} {B : OccBlock}
    (hB : OccAt (Cat.plusProgram ws) (.comp (shX Cat ws x' A' M B' pk) (shQ Cat ws A' B' pk y)) Qn B)
    (hl₁ : leafCount (shX Cat ws x' A' M B' pk) ≤ B.leaf)
    (hl₂ : B.leaf < leafCount (shX Cat ws x' A' M B' pk) + (A' ++ [(pk, false)]).length) :
    ∃ D, OccAt (Cat.plusProgram ws) (shX Cat ws x' A' M B' pk) Qn D ∧ ∀ p < ((Cat.plusProgram ws).word Qn).length,
      ∃ k, k < Cat.pLen ws (A' ++ [(pk, false)]) ∧
        (tgtL (Cat.plusProgram ws) (shX Cat ws x' A' M B' pk) 0)[k]? = some (blockLetter (Cat.plusProgram ws) Qn D p) ∧
        (srcLs (Cat.plusProgram ws) (shQ Cat ws A' B' pk y) (leafCount (shX Cat ws x' A' M B' pk)))[k]? =
          some (blockLetter (Cat.plusProgram ws) Qn B p) := by
  set lX := leafCount (shX Cat ws x' A' M B' pk)
  set i := B.leaf - lX with hi_def
  have hi : i < (A' ++ [(pk, false)]).length := by omega
  obtain ⟨e, he, h1, bp, hbp, h2, hkd⟩ := hB
  have hmem : (lX + i, (CExpr.identity (A' ++ [(pk, false)])[i] : CExpr P.R.signature)) ∈
      leavesFrom (.comp (shX Cat ws x' A' M B' pk) (shQ Cat ws A' B' pk y)) 0 := by
    rw [leaves_close Cat ws y _ _ _ (by simp)]
    exact List.mem_append_left _ (List.mem_append_right _ (mem_mapIdx_leaf _ _ i hi (CExpr.identity (S := P.R.signature))))
  have he' := leavesFrom_eq_of_fst he hmem (by rw [h1]; omega)
  rw [he'] at hbp
  simp only [leafPorts, List.mem_singleton] at hbp
  subst hbp
  obtain ⟨hD, hk⟩ := occ_transfer (E₁ := shX Cat ws x' A' M B' pk) (Cat.plusProgram ws)
    (leafX_A Cat ws x' A' M B' pk hi |>.imp fun c hc => ⟨hc.1, by rw [hc.2]; simp⟩)
    (s := Cat.pLen ws ((A' ++ [(pk, false)]).take i))
    (fun t ht => (region_A Cat ws x' A' M B' pk y hi ht).2)
    (fun t ht => (region_A Cat ws x' A' M B' pk y hi ht).1)
    (B := B) (by omega) h2.symm hkd
  refine ⟨_, hD, fun p hp => ?_⟩
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := hk p hp
  exact ⟨k, by have := pLen_take_le Cat ws (A' ++ [(pk, false)]) hi; unfold PlusCatalogue.plen at this; omega, hk3, hk4⟩

/-- **An occurrence in an identity after the closed letters** has an occurrence of the old content at the same
places. -/
theorem block_QB (hM : Cat.pLen ws M + Cat.plen ws (pk, false) = 2 * Cat.plen ws y) {Qn : ℕ}
    (hQ : 0 < ((Cat.plusProgram ws).word Qn).length) {B : OccBlock}
    (hB : OccAt (Cat.plusProgram ws) (.comp (shX Cat ws x' A' M B' pk) (shQ Cat ws A' B' pk y)) Qn B)
    (hl₁ : leafCount (shX Cat ws x' A' M B' pk) + (A' ++ [(pk, false)]).length + 1 ≤ B.leaf) :
    ∃ D, OccAt (Cat.plusProgram ws) (shX Cat ws x' A' M B' pk) Qn D ∧ ∀ p < ((Cat.plusProgram ws).word Qn).length,
      ∃ k, Cat.pLen ws (A' ++ [(pk, false)]) + 2 * Cat.plen ws y ≤ k ∧
        (tgtL (Cat.plusProgram ws) (shX Cat ws x' A' M B' pk) 0)[k]? = some (blockLetter (Cat.plusProgram ws) Qn D p) ∧
        (srcLs (Cat.plusProgram ws) (shQ Cat ws A' B' pk y) (leafCount (shX Cat ws x' A' M B' pk)))[k]? =
          some (blockLetter (Cat.plusProgram ws) Qn B p) := by
  have hlcA : leafCount (Cat.idPorts ws (A' ++ [(pk, false)])) = (A' ++ [(pk, false)]).length :=
    leafCount_idPorts Cat ws _ (by simp)
  obtain ⟨e, he, h1, bp, hbp, h2, hkd⟩ := hB
  rw [leaves_close Cat ws y _ _ _ (by simp)] at he
  have heB : e ∈ leavesFrom (Cat.idPorts ws B')
      (leafCount (shX Cat ws x' A' M B' pk) + (A' ++ [(pk, false)]).length + 1) := by
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · have := (leavesFrom_bound _ 0 e he).2; omega
      · obtain ⟨j, hj, hje⟩ := List.mem_mapIdx.mp he
        rw [← hje] at h1; simp only at h1; omega
    · rcases List.mem_cons.mp he with he | he
      · rw [he] at h1; simp only at h1; omega
      · exact he
  have hport : ∀ w, (0, w) ∈ leafPorts (Cat.plusProgram ws) e.2 → e.2 = .identity w →
      bp = (0, w) := by
    intro w _ hw; rw [hw] at hbp; simpa [leafPorts] using hbp
  by_cases hB0 : B' = []
  · subst hB0
    simp only [PlusCatalogue.idPorts, leavesFrom, List.mem_singleton] at heB
    rw [heB] at hbp
    simp only [leafPorts, List.mem_singleton] at hbp
    rw [hbp] at hkd
    have := portOccs_le_length (Cat.plusProgram ws) Qn _ _ hkd
    rw [show (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).length = 0 by
      simp [portWordAt, Cat.word_emptyAddr ws]] at this
    simp only at this; omega
  rw [leavesFrom_idPorts Cat ws B' hB0] at heB
  obtain ⟨i, hi, hie⟩ := List.mem_mapIdx.mp heB
  rw [← hie] at hbp h1
  simp only [leafPorts, List.mem_singleton] at hbp
  simp only at h1
  rw [hbp] at hkd h2
  have hmemB := leafX_B Cat ws x' A' M B' pk hi
  obtain ⟨hD, hk⟩ := occ_transfer (E₁ := shX Cat ws x' A' M B' pk) (Cat.plusProgram ws)
    ⟨_, hmemB, by simp [leafPorts]⟩
    (s := Cat.pLen ws (A' ++ [(pk, false)]) + 2 * Cat.plen ws y + Cat.pLen ws (B'.take i))
    (fun t ht => (region_B Cat ws x' A' M B' pk y hM hi ht).2)
    (fun t ht => (region_B Cat ws x' A' M B' pk y hM hi ht).1)
    (B := B) (by rw [hlcA]; omega) h2.symm hkd
  refine ⟨_, hD, fun p hp => ?_⟩
  obtain ⟨k, hk1, -, hk3, hk4⟩ := hk p hp
  exact ⟨k, by omega, hk3, hk4⟩

theorem phiA_inj {i i' : ℕ} (hi : i < (A' ++ [(pk, false)]).length) (hi' : i' < (A' ++ [(pk, false)]).length)
    (h : (if i < A'.length then leafCount x' + i else leafCount x' + leafCount (Cat.idPorts ws A')) =
      (if i' < A'.length then leafCount x' + i' else leafCount x' + leafCount (Cat.idPorts ws A'))) : i = i' := by
  simp at hi hi'
  by_cases hA : A' = []
  · subst hA; simp at hi hi'; omega
  have hl := leafCount_idPorts Cat ws A' hA
  split at h <;> split at h <;> omega

/-- **An occurrence of the old content at places before the closed letters** is an occurrence of an identity of the
closing at the same places. -/
theorem block_XA {Qn : ℕ} {D : OccBlock} (hD : OccAt (Cat.plusProgram ws) (shX Cat ws x' A' M B' pk) Qn D)
    (ks : ℕ → ℕ) (hQ : 0 < ((Cat.plusProgram ws).word Qn).length)
    (hks : ∀ p < ((Cat.plusProgram ws).word Qn).length, ks p < Cat.pLen ws (A' ++ [(pk, false)]) ∧
      (tgtL (Cat.plusProgram ws) (shX Cat ws x' A' M B' pk) 0)[ks p]? = some (blockLetter (Cat.plusProgram ws) Qn D p)) :
    ∃ B, OccAt (Cat.plusProgram ws) (.comp (shX Cat ws x' A' M B' pk) (shQ Cat ws A' B' pk y)) Qn B ∧
      ∀ p < ((Cat.plusProgram ws).word Qn).length,
        (srcLs (Cat.plusProgram ws) (shQ Cat ws A' B' pk y) (leafCount (shX Cat ws x' A' M B' pk)))[ks p]? =
          some (blockLetter (Cat.plusProgram ws) Qn B p) := by
  have dec : ∀ p < ((Cat.plusProgram ws).word Qn).length, ∃ i, ∃ hi : i < (A' ++ [(pk, false)]).length, ∃ t,
      t < Cat.plen ws (A' ++ [(pk, false)])[i] ∧ ks p = Cat.pLen ws ((A' ++ [(pk, false)]).take i) + t :=
    fun p hp => pLen_decomp Cat ws _ _ (hks p hp).1
  obtain ⟨i, hi, t₀, ht₀, he₀⟩ := dec 0 hQ
  have hr0 := (region_A Cat ws x' A' M B' pk y hi ht₀).2
  rw [← he₀, (hks 0 hQ).2] at hr0
  simp only [Option.some.injEq, blockLetter, Prod.mk.injEq] at hr0
  obtain ⟨hleaf, -⟩ := hr0
  obtain ⟨c, hc, hcp⟩ := leafX_A Cat ws x' A' M B' pk hi
  obtain ⟨e, he, h1, bp, hbp, h2, hkd⟩ := hD
  have he' := leavesFrom_eq_of_fst he hc (by rw [h1, hleaf])
  rw [he', hcp, List.mem_singleton] at hbp
  rw [hbp] at hkd h2
  have hmem : (leafCount (shX Cat ws x' A' M B' pk) + i,
      (CExpr.identity (A' ++ [(pk, false)])[i] : CExpr P.R.signature)) ∈
      leavesFrom (.comp (shX Cat ws x' A' M B' pk) (shQ Cat ws A' B' pk y)) 0 := by
    rw [leaves_close Cat ws y _ _ _ (by simp)]
    exact List.mem_append_left _ (List.mem_append_right _ (mem_mapIdx_leaf _ _ i hi (CExpr.identity (S := P.R.signature))))
  refine ⟨{ D with leaf := leafCount (shX Cat ws x' A' M B' pk) + i }, ⟨_, hmem, rfl, (0, _), by simp [leafPorts], h2,
    hkd⟩, fun p hp => ?_⟩
  obtain ⟨i', hi', t, ht, he⟩ := dec p hp
  have hr := region_A Cat ws x' A' M B' pk y hi' ht
  rw [← he] at hr
  have hx := hr.2
  rw [(hks p hp).2] at hx
  simp only [Option.some.injEq, blockLetter, Prod.mk.injEq] at hx
  obtain ⟨hl', ht'⟩ := hx
  have hii : i = i' := phiA_inj Cat ws x' A' pk hi hi' (by rw [← hleaf, ← hl'])
  subst hii
  rw [hr.1]
  simp only [blockLetter, Option.some.injEq, Prod.mk.injEq, true_and]
  exact ht'.symm

/-- **An occurrence of the old content at places after the closed letters** is an occurrence of an identity of the
closing at the same places. -/
theorem block_XB (hM : Cat.pLen ws M + Cat.plen ws (pk, false) = 2 * Cat.plen ws y) {Qn : ℕ} {D : OccBlock}
    (hD : OccAt (Cat.plusProgram ws) (shX Cat ws x' A' M B' pk) Qn D)
    (ks : ℕ → ℕ) (hQ : 0 < ((Cat.plusProgram ws).word Qn).length)
    (hks : ∀ p < ((Cat.plusProgram ws).word Qn).length,
      Cat.pLen ws (A' ++ [(pk, false)]) + 2 * Cat.plen ws y ≤ ks p ∧
      ks p < Cat.pLen ws (A' ++ [(pk, false)]) + 2 * Cat.plen ws y + Cat.pLen ws B' ∧
      (tgtL (Cat.plusProgram ws) (shX Cat ws x' A' M B' pk) 0)[ks p]? = some (blockLetter (Cat.plusProgram ws) Qn D p)) :
    ∃ B, OccAt (Cat.plusProgram ws) (.comp (shX Cat ws x' A' M B' pk) (shQ Cat ws A' B' pk y)) Qn B ∧
      ∀ p < ((Cat.plusProgram ws).word Qn).length,
        (srcLs (Cat.plusProgram ws) (shQ Cat ws A' B' pk y) (leafCount (shX Cat ws x' A' M B' pk)))[ks p]? =
          some (blockLetter (Cat.plusProgram ws) Qn B p) := by
  set o := Cat.pLen ws (A' ++ [(pk, false)]) + 2 * Cat.plen ws y with ho
  have dec : ∀ p < ((Cat.plusProgram ws).word Qn).length, ∃ i, ∃ hi : i < B'.length, ∃ t,
      t < Cat.plen ws B'[i] ∧ ks p = o + Cat.pLen ws (B'.take i) + t := by
    intro p hp
    obtain ⟨i, hi, t, ht, he⟩ := pLen_decomp Cat ws B' (ks p - o) (by have := hks p hp; omega)
    exact ⟨i, hi, t, ht, by have := hks p hp; omega⟩
  obtain ⟨i, hi, t₀, ht₀, he₀⟩ := dec 0 hQ
  have hr0 := (region_B Cat ws x' A' M B' pk y hM hi ht₀).2
  rw [← ho, ← he₀, (hks 0 hQ).2.2] at hr0
  simp only [Option.some.injEq, blockLetter, Prod.mk.injEq] at hr0
  obtain ⟨hleaf, -⟩ := hr0
  have hc := leafX_B Cat ws x' A' M B' pk hi
  obtain ⟨e, he, h1, bp, hbp, h2, hkd⟩ := hD
  have he' := leavesFrom_eq_of_fst he hc (by rw [h1, hleaf])
  rw [he'] at hbp
  simp only [leafPorts, List.mem_singleton] at hbp
  rw [hbp] at hkd h2
  have hB0 : B' ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlcA : leafCount (Cat.idPorts ws (A' ++ [(pk, false)])) = (A' ++ [(pk, false)]).length :=
    leafCount_idPorts Cat ws _ (by simp)
  have hmem : (leafCount (shX Cat ws x' A' M B' pk) + (A' ++ [(pk, false)]).length + 1 + i,
      (CExpr.identity B'[i] : CExpr P.R.signature)) ∈
      leavesFrom (.comp (shX Cat ws x' A' M B' pk) (shQ Cat ws A' B' pk y)) 0 := by
    rw [leaves_close Cat ws y _ _ _ (by simp), leavesFrom_idPorts Cat ws B' hB0]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (mem_mapIdx_leaf _ _ i hi (CExpr.identity (S := P.R.signature))))
  refine ⟨{ D with leaf := leafCount (shX Cat ws x' A' M B' pk) + (A' ++ [(pk, false)]).length + 1 + i },
    ⟨_, hmem, rfl, (0, _), by simp [leafPorts], h2, hkd⟩, fun p hp => ?_⟩
  obtain ⟨i', hi', t, ht, he⟩ := dec p hp
  have hr := region_B Cat ws x' A' M B' pk y hM hi' ht
  rw [← ho, ← he] at hr
  have hx := hr.2
  rw [(hks p hp).2.2] at hx
  simp only [Option.some.injEq, blockLetter, Prod.mk.injEq] at hx
  obtain ⟨hl', ht'⟩ := hx
  have hii : i = i' := by omega
  subst hii
  rw [hr.1, hlcA]
  simp only [blockLetter, Option.some.injEq, Prod.mk.injEq, true_and]
  exact ht'.symm

end Regions

variable {Cat} in
/-- **The occurrences in the port of the pairing are those of the string `Y`**: the pairing reads the dual of the node
for `Y^∨`, which is `Y`. -/
theorem portOccs_pair (hF : Cat.FlatCat) {ws : WordProgram} (hB : Backward ws) {y q : ℕ} (hy : y < ws.length)
    (hq : q < ws.length) (kd : ℕ × Bool) :
    kd ∈ portOccs (Cat.plusProgram (ws ++ [.dual y])) (Cat.flatAddr (ws ++ [.dual y]) q)
        (Cat.flatAddr (ws ++ [.dual y]) ws.length, true) ↔
      kd ∈ portOccs (Cat.plusProgram (ws ++ [.dual y])) (Cat.flatAddr (ws ++ [.dual y]) q)
        (Cat.flatAddr (ws ++ [.dual y]) y, false) := by
  set ws' := ws ++ [WordNode.dual y]
  have hB' : Backward ws' := backward_snoc_dual hB hy
  have hl : ws.length < ws'.length := by simp [ws']
  have hd := (hF ws' hB' ws.length hl q (by simp [ws']; omega)).2.1 y (by simp [ws'])
  rw [if_neg (by omega), List.nil_append] at hd
  have hwP : ((Cat.plusProgram ws').word (Cat.flatAddr ws' ws.length)).length =
      ((Cat.plusProgram ws').word (Cat.flatAddr ws' y)).length := by
    rw [Cat.word_flatAddr ws' _ hl, Cat.word_flatAddr ws' _ (by simp [ws']; omega)]
    have e : ws'.word ws.length = WordNode.dualWord (ws'.word y) := by
      simp only [ws']; rw [word_dual_snoc, WordProgram.word_append _ _ hy]
    rw [e]
    have := length_flatW_dualWord (Cat := Cat) (ws'.word y)
    unfold PlusCatalogue.flatW at this; exact this
  rw [portOccs_true_eq, hd, portOccs_true_eq, List.map_map]
  constructor
  · intro h
    obtain ⟨kd₀, h₀, rfl⟩ := List.mem_map.mp h
    have hb := portOccs_le_length (Cat.plusProgram ws') _ _ _ h₀
    simp only [portWordAt, Bool.false_eq_true, if_false] at hb
    convert h₀ using 1
    simp only [Function.comp_apply, Bool.not_not]
    ext <;> simp <;> omega
  · intro h
    refine List.mem_map.mpr ⟨kd, h, ?_⟩
    have hb := portOccs_le_length (Cat.plusProgram ws') _ _ _ h
    simp only [portWordAt, Bool.false_eq_true, if_false] at hb
    simp only [Function.comp, Bool.not_not]; ext <;> simp <;> omega

end SymPlGH.Paper.Section14Record
