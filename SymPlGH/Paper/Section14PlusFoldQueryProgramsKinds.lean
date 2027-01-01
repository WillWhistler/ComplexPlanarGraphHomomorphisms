module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterChains
public import SymPlGH.Evaluation.Odd.Record.TwistMembership

/-!
# The variables read at letters are readers of the expanded text (proof of Lemma 14.36)

A label of an expression whose kind index is that of a reader has a reader as its kind at every lift
(`liftKinds_reader_of_kindIdx`), and every variable read at a letter of a compressed expression has the kind of a
reader (`readerKind_of_varLetters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  (T : LiftedLetters R n H)

theorem getElem?_cons_append_left {α : Type*} (a : α) (A B : List α) {p : ℕ} (h : p < A.length) :
    (a :: (A ++ B))[p + 1]? = A[p]? := by
  rw [List.getElem?_cons_succ, List.getElem?_append_left h]

theorem getElem?_cons_append_right {α : Type*} (a : α) (A B : List α) {p : ℕ} (h : A.length ≤ p) :
    (a :: (A ++ B))[p + 1]? = B[p - A.length]? := by
  rw [List.getElem?_cons_succ, List.getElem?_append_right h]

theorem kindIdx_head_ne (a : Fin n) (l : List (Fin (n + 1))) : ((0 : Fin (n + 1)) :: l)[0]? ≠ some a.succ := by
  simp only [List.getElem?_cons_zero, ne_eq, Option.some.injEq]
  exact fun h => Fin.succ_ne_zero a h.symm

/-- **A label of reader kind index has a reader kind at every lift.** -/
theorem liftKinds_reader_of_kindIdx : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (p : ℕ) (a : Fin n),
    (Expr.kindIdx e)[p]? = some a.succ → ∃ b, (T.liftKinds ρ e)[p]? = some (.reader b)
  | _, _, _, .coupon _, p, a, h => by
      rcases p with _ | p
      · exact absurd h (kindIdx_head_ne a [])
      · simp [Expr.kindIdx] at h
  | _, _, _, .id _, p, a, h => by
      rcases p with _ | p
      · exact absurd h (kindIdx_head_ne a [])
      · simp [Expr.kindIdx] at h
  | ρ, _, _, .read c, p, a, h => by
      rcases p with _ | _ | p
      · exact absurd h (kindIdx_head_ne a _)
      · exact ⟨_, rfl⟩
      · simp [Expr.kindIdx] at h
  | ρ, _, _, .comp f g, p, a, h => by
      rcases p with _ | p
      · exact absurd h (kindIdx_head_ne a _)
      · simp only [Expr.kindIdx] at h
        simp only [LiftedLetters.liftKinds]
        by_cases hp : p < (Expr.kindIdx f).length
        · rw [getElem?_cons_append_left _ _ _ hp] at h
          rw [getElem?_cons_append_left _ _ _ (by rw [T.length_liftKinds, ← Expr.length_kindIdx]; exact hp)]
          exact liftKinds_reader_of_kindIdx ρ f p a h
        · rw [getElem?_cons_append_right _ _ _ (by omega)] at h
          rw [getElem?_cons_append_right _ _ _ (by rw [T.length_liftKinds, ← Expr.length_kindIdx]; omega),
            T.length_liftKinds, ← Expr.length_kindIdx]
          exact liftKinds_reader_of_kindIdx ρ g _ a h
  | ρ, _, _, .tensor (v' := v') f g, p, a, h => by
      rcases p with _ | p
      · exact absurd h (kindIdx_head_ne a _)
      · simp only [Expr.kindIdx] at h
        simp only [LiftedLetters.liftKinds]
        by_cases hp : p < (Expr.kindIdx f).length
        · rw [getElem?_cons_append_left _ _ _ hp] at h
          rw [getElem?_cons_append_left _ _ _ (by rw [T.length_liftKinds, ← Expr.length_kindIdx]; exact hp)]
          exact liftKinds_reader_of_kindIdx _ f p a h
        · rw [getElem?_cons_append_right _ _ _ (by omega)] at h
          rw [getElem?_cons_append_right _ _ _ (by rw [T.length_liftKinds, ← Expr.length_kindIdx]; omega),
            T.length_liftKinds, ← Expr.length_kindIdx]
          exact liftKinds_reader_of_kindIdx ρ g _ a h

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record

/-- **Every variable read at a letter has the kind of a reader.** -/
theorem readerKind_of_varLetters {n : ℕ} {S : CouponSignature n} :
    ∀ (c : CExpr S) (vb o : ℕ) (x : ℕ × ℕ) (v : ℕ), (x, v) ∈ varLetters c vb o →
      vb ≤ v ∧ ∃ a, (CExpr.varKinds c)[v - vb]? = some (some a)
  | .comp f g, vb, o, x, v, h => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨hv, a, ha⟩ := readerKind_of_varLetters f vb o x v h
        refine ⟨hv, a, ?_⟩
        simp only [CExpr.varKinds]
        rw [List.getElem?_append_left (by
          by_contra hc
          rw [List.getElem?_eq_none (by omega)] at ha
          cases ha)]
        exact ha
      · obtain ⟨hv, a, ha⟩ := readerKind_of_varLetters g _ _ x v h
        have hl : (CExpr.varKinds f).length = nVars f := by unfold nVars; rfl
        refine ⟨by omega, a, ?_⟩
        simp only [CExpr.varKinds]
        rw [List.getElem?_append_right (by omega), show v - vb - (CExpr.varKinds f).length = v - (vb + nVars f) by
          omega]
        exact ha
  | .tensor f g, vb, o, x, v, h => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨hv, a, ha⟩ := readerKind_of_varLetters f vb o x v h
        refine ⟨hv, a, ?_⟩
        simp only [CExpr.varKinds]
        rw [List.getElem?_append_left (by
          by_contra hc
          rw [List.getElem?_eq_none (by omega)] at ha
          cases ha)]
        exact ha
      · obtain ⟨hv, a, ha⟩ := readerKind_of_varLetters g _ _ x v h
        have hl : (CExpr.varKinds f).length = nVars f := by unfold nVars; rfl
        refine ⟨by omega, a, ?_⟩
        simp only [CExpr.varKinds]
        rw [List.getElem?_append_right (by omega), show v - vb - (CExpr.varKinds f).length = v - (vb + nVars f) by
          omega]
        exact ha
  | .read a, vb, o, x, v, h => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨le_refl _, a, by simp [CExpr.varKinds]⟩
  | .select ls, vb, o, x, v, h => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, hj, -, rfl⟩ := h
      exact ⟨by omega, ls[j], by simp [CExpr.varKinds, hj]⟩
  | .occ _, _, _, _, _, h | .table _ _ _, _, _, _, _, h | .identity _, _, _, _, _, h | .cup _, _, _, _, _, h
  | .cap _, _, _, _, _, h => by simp [varLetters] at h

end SymPlGH.Paper.Section14Record
