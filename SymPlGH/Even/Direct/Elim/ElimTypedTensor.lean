module

public import SymPlGH.Even.Direct.Elim.ElimTypedRot

/-!
# The tensor product keeps typed states typed

Lemma 13.25 (in a tensor product the first arm is read at the left lift of the output of the second, and the tensor
rule of the twists), on the tensor product of two node states of the elimination (Lemmas 14.23 and 14.37).

The tensor product of two states reads the second at the right lift `ρ` and the first at the left lift of the row
word of the second. The runs, the oracle values and the start marks of the second move past the variables and the
word nodes of the first, so they read their leaves shifted (`eval_shift`); every run and every oracle value keeps its
lift. So the tensor product of two typed states is typed (`typedSt_tensorW`), and its top label is its twist
(`twistOK_tensorW`): the twists telescope.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Tensor

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (segs : ℕ → List (ℕ × Bool))
  (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)

/-- There is one selected lift kind per letter. -/
theorem length_selectLiftKinds : ∀ (ls : List (Fin R₀.letters)) (ρ : H),
    (selectLiftKinds T ls ρ).length = ls.length
  | [], _ => rfl
  | _ :: ls, ρ => by simp [selectLiftKinds, length_selectLiftKinds ls ρ]

/-- There is one lifted variable kind per variable kind. -/
theorem length_liftVarKinds : ∀ (c : CExpr R₀.signature) (ρ : H),
    (CExpr.liftVarKinds T X ws c ρ).length = (CExpr.varKinds c).length
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select ls, ρ => by simp [CExpr.liftVarKinds, CExpr.varKinds, length_selectLiftKinds]
  | .table _ _ _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .comp f g, ρ => by
      simp [CExpr.liftVarKinds, CExpr.varKinds, length_liftVarKinds f, length_liftVarKinds g]
  | .tensor f g, ρ => by
      simp [CExpr.liftVarKinds, CExpr.varKinds, length_liftVarKinds f, length_liftVarKinds g]

/-- **A top label read at a base is the top label read from the leaves after the base.** -/
theorem eval_rootTerm_base (fr : ℕ → H) : ∀ (c : CExpr R₀.signature) (base : ℕ) (leaf : ℕ → H),
    (rootTerm c base).eval leaf fr = (rootTerm c 0).eval (fun i => leaf (base + i)) fr
  | .occ _, base, leaf => by simp [rootTerm, AccTerm.eval]
  | .read _, _, _ => rfl
  | .select _, _, _ => rfl
  | .table _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .comp f g, base, leaf => by
      simp only [rootTerm, AccTerm.eval]
      rw [eval_rootTerm_base fr g, eval_rootTerm_base fr g (0 + _), eval_rootTerm_base fr f base]
      congr 2
      funext i
      congr 1
      omega
  | .tensor f g, base, leaf => by
      simp only [rootTerm, AccTerm.eval]
      rw [eval_rootTerm_base fr g, eval_rootTerm_base fr g (0 + _), eval_rootTerm_base fr f base]
      congr 2
      funext i
      congr 1
      omega

variable {T X ws wp st tw P segs e0 addr ent rr}

variable {rowx rowy : List (ℕ × Bool)} {x y : NodeW R₀}

/-- The members of a tensor are those of the left node followed by the shifted members of the right. -/
theorem members_tensorW (x y : NodeW R₀) :
    (tensorW x y).2.1 = x.2.1 ++ y.2.1.map (List.map (AccTerm.shift (CExpr.varKinds x.1).length)) := rfl

/-- The member list of a tensor at a left index is that of the left node. -/
theorem memberList_tensor_left (hlx : x.2.1.length = rowx.length) {k : ℕ} (hk : k < rowx.length) :
    (tensorW x y).2.1.getD k [] = x.2.1.getD k [] := by
  rw [members_tensorW, List.getD_append _ _ _ _ (by omega)]

/-- The member list of a tensor at a right index is the shifted member list of the right node. -/
theorem memberList_tensor_right (hlx : x.2.1.length = rowx.length) (k : ℕ) :
    (tensorW x y).2.1.getD (rowx.length + k) [] =
      (y.2.1.getD k []).map (AccTerm.shift (CExpr.varKinds x.1).length) := by
  rw [members_tensorW, List.getD_append_right _ _ _ _ (by omega), ← hlx, Nat.add_sub_cancel_left]
  by_cases hk : k < y.2.1.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getD_eq_getElem _ _ hk]
  · rw [List.getD_eq_default _ _ (by simpa using hk), List.getD_eq_default _ _ (by omega), List.map_nil]

/-- The entry of a concatenated row at a left index is that of the left row. -/
theorem getD_append_left_row {α : Type} {r r' : List α} {k : ℕ} (hk : k < r.length) (d : α) :
    (r ++ r').getD k d = r.getD k d := List.getD_append _ _ _ _ hk

/-- The entry of a concatenated row at a right index is that of the right row. -/
theorem getD_append_right_row {α : Type} (r r' : List α) (k : ℕ) (d : α) :
    (r ++ r').getD (r.length + k) d = r'.getD k d := by
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

variable (T X ws addr) in
/-- The port lift in a tensor at a left index is shifted by the right row. -/
theorem portLift_tensor_left (rowx rowy : List (ℕ × Bool)) (ρ : H) {k : ℕ} (hk : k < rowx.length) :
    rowPortLift T X ws addr (rowx ++ rowy) ρ k =
      rowPortLift T X ws addr rowx (leftLift T.σ (rowWordLetters X ws addr rowy) ρ) k := by
  unfold rowPortLift
  rw [List.drop_append_of_le_length hk.le, rowWordLetters_append, leftLift_append]

variable (T X ws addr) in
/-- The port lift in a tensor at a right index is that of the right row. -/
theorem portLift_tensor_right (rowx rowy : List (ℕ × Bool)) (ρ : H) (k : ℕ) :
    rowPortLift T X ws addr (rowx ++ rowy) ρ (rowx.length + k) = rowPortLift T X ws addr rowy ρ k := by
  unfold rowPortLift
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]

/-- The output of a state is the word of its row. -/
abbrev OutOK (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ) (row : List (ℕ × Bool))
    (x : NodeW R₀) : Prop :=
  outLettersC X ws x.1 = rowWordLetters X ws addr row

/-- **The leaves of a tensor product read at the twists of their occurrences** are those of the first state at the
left lift of the output of the second, and those of the second, shifted. -/
theorem leafAt_tensor {f g : CExpr R₀.signature} {ρ : H} {leaf : ℕ → H}
    (h : LeafAt T X ws (.tensor f g) ρ leaf) :
    LeafAt T X ws f (leftLift T.σ (outLettersC X ws g) ρ) leaf ∧
      LeafAt T X ws g ρ (fun i => leaf (i + (CExpr.varKinds f).length)) := by
  have hlf := CExpr.length_occLifts (outPC T X ws) ((outPC T X ws g)⁻¹ * ρ) f
  constructor
  · intro j hj
    have := h j (by simp only [CExpr.varKinds, List.length_append]; omega)
    simp only [CExpr.occLifts] at this
    rwa [List.getD_append _ _ _ _ (by omega)] at this
  · intro j hj
    have := h ((CExpr.varKinds f).length + j) (by simp only [CExpr.varKinds, List.length_append]; omega)
    simp only [CExpr.occLifts] at this
    rw [← hlf, getD_append_length_add, hlf] at this
    show leaf (j + _) = _
    rw [Nat.add_comm]
    exact this

/-- **The start readers of a tensor product** are those of the first state at the left lift of the output of the
second, and those of the second. -/
theorem readsAt_tensor {f g : CExpr R₀.signature} {mx my : StartMarks} {ρ : H}
    (h : ReadsAt T X ws st (tensorMarks f mx my) (.tensor f g) ρ) :
    ReadsAt T X ws st mx f (leftLift T.σ (outLettersC X ws g) ρ) ∧ ReadsAt T X ws st my g ρ := by
  have hl : (varLifts T X ws f (leftLift T.σ (outLettersC X ws g) ρ)).length = (CExpr.varKinds f).length := by
    rw [length_varLifts, length_liftVarKinds]
  constructor
  · intro m hm a l hy
    have hlt : m.2 < (varLifts T X ws f (leftLift T.σ (outLettersC X ws g) ρ)).length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hy
      cases hy
    refine h m (List.mem_append_left _ hm) a l ?_
    rw [varLifts_tensor, List.getElem?_append_left hlt]
    exact hy
  · intro m hm a l hy
    refine h (m.1, m.2 + nVars f) (List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩)) a l ?_
    rw [varLifts_tensor, List.getElem?_append_right (by rw [hl]; simp [nVars]), hl]
    simpa [nVars] using hy

/-- **The top label of a tensor product of two states is its twist** Lemma 13.25: the twists telescope. -/
theorem twistOK_tensorW (hox : OutOK X ws addr rowy y) (htx : TwistOK T X ws addr rowx x)
    (hty : TwistOK T X ws addr rowy y) : TwistOK T X ws addr (rowx ++ rowy) (tensorW x y) := by
  intro ρ leaf fr hleaf
  obtain ⟨hlx, hly⟩ := leafAt_tensor hleaf
  have e1 := htx _ leaf fr hlx
  have e2 := hty ρ _ fr hly
  have e3 : (rootTerm y.1 (0 + (CExpr.varKinds x.1).length)).eval leaf fr =
      (rootTerm y.1 0).eval (fun i => leaf (i + (CExpr.varKinds x.1).length)) fr := by
    rw [eval_rootTerm_base fr y.1]
    congr 1
    funext i
    congr 1
    omega
  simp only [tensorW, rootTerm, AccTerm.eval]
  rw [e3, e1, e2, hox, rowWordLetters_append, leftLift_append]
  group

/-- A member of a tensor at a right index is the shifted member of the right node. -/
theorem member_tensor_right (hlx : x.2.1.length = rowx.length) (j i : ℕ) :
    ((tensorW x y).2.1.getD (rowx.length + j) []).getD i .one =
      AccTerm.shift (CExpr.varKinds x.1).length ((y.2.1.getD j []).getD i .one) := by
  rw [memberList_tensor_right hlx]
  by_cases hi : i < (y.2.1.getD j []).length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]
  · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by omega)]
    rfl

variable (T X ws st tw P segs addr) in
/-- A typed run of a tensor at a left index is a typed run of the left node with shifted lift. -/
theorem stRun_tensor_left (hlx : x.2.1.length = rowx.length) (hoy : OutOK X ws addr rowy y) (ρ : H)
    (leaf fr : ℕ → H) {k : ℕ} (hk : k < rowx.length) (i : ℕ) :
    StRun T X ws st tw P segs addr (rowx ++ rowy) (tensorW x y) ρ leaf fr k i ↔
      StRun T X ws st tw P segs addr rowx x (leftLift T.σ (outLettersC X ws y.1) ρ) leaf fr k i := by
  unfold StRun
  rw [getD_append_left_row hk, portLift_tensor_left T X ws addr rowx rowy ρ hk, memberList_tensor_left hlx hk, hoy]

variable (T X ws st tw P segs addr) in
/-- A typed run of a tensor at a right index is a typed run of the right node. -/
theorem stRun_tensor_right (hlx : x.2.1.length = rowx.length) (ρ : H) (leaf fr : ℕ → H) (j i : ℕ) :
    StRun T X ws st tw P segs addr (rowx ++ rowy) (tensorW x y) ρ leaf fr (rowx.length + j) i ↔
      StRun T X ws st tw P segs addr rowy y ρ (fun v => leaf (v + (CExpr.varKinds x.1).length)) fr j i := by
  unfold StRun
  rw [getD_append_right_row, portLift_tensor_right, member_tensor_right hlx, AccTerm.eval_shift]

/-- **The tensor product of two typed states is typed** Lemma 13.25. -/
theorem typedSt_tensorW {mx my : StartMarks} (hlx : x.2.1.length = rowx.length) (hoy : OutOK X ws addr rowy y)
    (hkx : KeysOK x) (hx : TypedSt T X ws wp st tw P segs addr ent rr rowx x mx)
    (hy : TypedSt T X ws wp st tw P segs addr ent rr rowy y my) :
    TypedSt T X ws wp st tw P segs addr ent rr (rowx ++ rowy) (tensorW x y) (tensorMarks x.1 mx my) := by
  intro ρ leaf fr hleaf hrd
  obtain ⟨hlfx, hlfy⟩ := leafAt_tensor (f := x.1) (g := y.1) hleaf
  obtain ⟨hrdx, hrdy⟩ := readsAt_tensor (f := x.1) (g := y.1) hrd
  obtain ⟨hRx, hLx, hTx⟩ := hx _ leaf fr hlfx hrdx
  obtain ⟨hRy, hLy, hTy⟩ := hy ρ _ fr hlfy hrdy
  have split : ∀ k, k < rowx.length ∨ ∃ j, k = rowx.length + j := fun k => by
    by_cases hk : k < rowx.length
    · exact Or.inl hk
    · exact Or.inr ⟨k - rowx.length, by omega⟩
  have idxL : ∀ k i, k < rowx.length → (RunIdx (rowx ++ rowy) (tensorW x y) k i ↔ RunIdx rowx x k i) := by
    intro k i hk
    simp only [RunIdx, List.length_append, memberList_tensor_left hlx hk]
    omega
  have idxR : ∀ j i, RunIdx (rowx ++ rowy) (tensorW x y) (rowx.length + j) i ↔ RunIdx rowy y j i := by
    intro j i
    simp only [RunIdx, List.length_append, memberList_tensor_right hlx, List.length_map]
    omega
  have entL : ∀ k i, k < rowx.length → (RunEnt ent (rowx ++ rowy) k i ↔ RunEnt ent rowx k i) := by
    intro k i hk
    simp only [RunEnt, getD_append_left_row hk]
  have entR : ∀ j i, RunEnt ent (rowx ++ rowy) (rowx.length + j) i ↔ RunEnt ent rowy j i := by
    intro j i
    simp only [RunEnt, getD_append_right_row]
  have frL : ∀ k i, k < rowx.length → (RunFrame (tensorW x y) k i ↔ RunFrame x k i) := by
    intro k i hk
    simp only [RunFrame, memberList_tensor_left hlx hk]
  have frR : ∀ j i, RunFrame (tensorW x y) (rowx.length + j) i ↔ RunFrame y j i := by
    intro j i
    simp only [RunFrame, member_tensor_right hlx, frameOf_shift, Option.isSome_map]
  have rkL : ∀ k i, k < rowx.length → runRank rr (rowx ++ rowy) k i = runRank rr rowx k i := by
    intro k i hk
    simp only [runRank, getD_append_left_row hk]
  have rkR : ∀ j i, runRank rr (rowx ++ rowy) (rowx.length + j) i = runRank rr rowy j i := by
    intro j i
    simp only [runRank, getD_append_right_row]
  have stL := fun k (hk : k < rowx.length) i =>
    stRun_tensor_left T X ws st tw P segs addr (rowy := rowy) hlx hoy ρ leaf fr hk i
  have stR := fun j i => stRun_tensor_right T X ws st tw P segs addr (rowy := rowy) (y := y) hlx ρ leaf fr j i
  -- the hypotheses on the entering runs with a frame pass to the two states
  have hypx : ∀ r : ℕ → Prop, (∀ k i, RunIdx (rowx ++ rowy) (tensorW x y) k i → RunEnt ent (rowx ++ rowy) k i →
      RunFrame (tensorW x y) k i → r (runRank rr (rowx ++ rowy) k i) →
        StRun T X ws st tw P segs addr (rowx ++ rowy) (tensorW x y) ρ leaf fr k i) →
      ∀ k i, RunIdx rowx x k i → RunEnt ent rowx k i → RunFrame x k i → r (runRank rr rowx k i) →
        StRun T X ws st tw P segs addr rowx x (leftLift T.σ (outLettersC X ws y.1) ρ) leaf fr k i := by
    intro r hyp k i hki he hf hr
    have hk : k < rowx.length := hki.1
    exact (stL k hk i).mp (hyp k i ((idxL k i hk).mpr hki) ((entL k i hk).mpr he) ((frL k i hk).mpr hf)
      (by rwa [rkL k i hk]))
  have hypy : ∀ r : ℕ → Prop, (∀ k i, RunIdx (rowx ++ rowy) (tensorW x y) k i → RunEnt ent (rowx ++ rowy) k i →
      RunFrame (tensorW x y) k i → r (runRank rr (rowx ++ rowy) k i) →
        StRun T X ws st tw P segs addr (rowx ++ rowy) (tensorW x y) ρ leaf fr k i) →
      ∀ j i, RunIdx rowy y j i → RunEnt ent rowy j i → RunFrame y j i → r (runRank rr rowy j i) →
        StRun T X ws st tw P segs addr rowy y ρ (fun v => leaf (v + (CExpr.varKinds x.1).length)) fr j i := by
    intro r hyp j i hji he hf hr
    exact (stR j i).mp (hyp (rowx.length + j) i ((idxR j i).mpr hji) ((entR j i).mpr he) ((frR j i).mpr hf)
      (by rwa [rkR j i]))
  refine ⟨fun k i hki he hf => ?_, fun r hyp k i hki he hr => ?_, fun hyp t ht => ?_⟩
  · rcases split k with hk | ⟨j, rfl⟩
    · exact (stL k hk i).mpr (hRx k i ((idxL k i hk).mp hki) ((entL k i hk).mp he) (by rwa [← frL k i hk]))
    · exact (stR j i).mpr (hRy j i ((idxR j i).mp hki) ((entR j i).mp he) (by rwa [← frR j i]))
  · rcases split k with hk | ⟨j, rfl⟩
    · exact (stL k hk i).mpr (hLx r (hypx (· < r) hyp) k i ((idxL k i hk).mp hki) (by rwa [← entL k i hk])
        (by rwa [← rkL k i hk]))
    · exact (stR j i).mpr (hLy r (hypy (· < r) hyp) j i ((idxR j i).mp hki) (by rwa [← entR j i])
        (by rwa [← rkR j i]))
  · have hx' := hTx fun k i a b c => hypx (fun _ => True) (fun k i a b c _ => hyp k i a b c) k i a b c trivial
    have hy' := hTy fun j i a b c => hypy (fun _ => True) (fun k i a b c _ => hyp k i a b c) j i a b c trivial
    simp only [tensorW, List.mem_append] at ht
    rcases ht with ht | ht
    · rw [slotLift_tensorW_left T X ws wp x y ρ (hkx.2 t ht)]
      exact hx' t ht
    · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      have e : slotLift T X ws wp (tensorW x y) ρ (t₀.1 + wordCount x.1) = slotLift T X ws wp y ρ t₀.1 := by
        rw [Nat.add_comm]
        exact slotLift_tensorW_right T X ws wp x y ρ t₀.1
      simp only
      rw [e, DecoSel.map_map']
      have e2 : ((fun a : AccTerm => a.eval leaf fr) ∘ AccTerm.shift (CExpr.varKinds x.1).length) =
          fun a => a.eval (fun v => leaf (v + (CExpr.varKinds x.1).length)) fr := by
        funext a
        exact AccTerm.eval_shift leaf fr _ a
      rw [e2]
      exact hy' t₀ ht₀

end Tensor

end SymPlGH.Record.Direct
