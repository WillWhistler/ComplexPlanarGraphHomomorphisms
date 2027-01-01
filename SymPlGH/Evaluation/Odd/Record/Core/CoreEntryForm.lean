module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportClosed
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeEval

/-!
# The visits of an island core read by the evaluator are in the enlarged form

Lemma 14.37 (the enlarged recursion form of an island core), Lemma 14.36 (the nested fold over the
nodes of the enlarged tree).

A node in the enlarged form of the probe evaluator (`ProbeForm` at the tests of the island cores) is read by the
evaluator at its own entry (`coreEntryKind_of_probeForm`). Along the walk of a core from a root in the enlarged form,
every reached node is in the enlarged form, the first table of a composite, an outer identity of a word
subdivision, or one of the two tensor products around the child of a subdivision, whose child is in the enlarged form
(`CoreFormInv`, `coreFormInv_reached`). So the reached visits read at their own entries are in the enlarged form
(`probeForm_coreReachedE`: the premise `hfor` of the native facts of a core), and the child of a reached subdivision
is read at its own entry (`coreReached_childKind`, `coreReached_childKindS`: the premises `hchild`, `hchildS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)

section Form

variable {n : ℕ} {S : CouponSignature n} {closeL localL stripL leafL : ℕ → Bool}

/-- **A node in the enlarged form is read by the evaluator at its own entry**, when the closure labels are local
labels of the kinds. -/
theorem coreEntryKind_of_probeForm (hcl : ∀ l, closeL l = true → localL l = true) :
    ∀ {c : CExpr S}, ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) c →
      CoreEntryKind localL stripL leafL c := by
  intro c h
  cases c with
  | table l s t =>
      have hl : leafL l = true := h
      left
      simp [coreKind, hl]
  | comp f g =>
      cases f with
      | table l s t =>
          by_cases hloc : (closeL l || localL l) = true
          · have hll : localL l = true := by
              rcases Bool.or_eq_true_iff.mp hloc with h₁ | h₁
              · exact hcl l h₁
              · exact h₁
            right; left
            simp [coreKind, hll]
          · have hll : localL l = false := by
              cases h₂ : localL l
              · rfl
              · exact absurd (by simp [h₂]) hloc
            unfold ProbeForm at h
            simp only [isLocalC, hloc, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · rename_i i₁ C i₂
              split_ifs at h with hs
              · right; right; left
                simp [coreKind, hll, hs]
              · exact absurd h (by simp [isLeafC])
            · exact absurd h (by simp [isLeafC])
      | _ =>
          unfold ProbeForm at h
          simp only [isLocalC, Bool.false_eq_true, ↓reduceIte] at h
          left
          split at h
          · split_ifs at h with hs
            · exact absurd hs (by simp [isStripC])
            · simp [coreKind, h]
          · simp [coreKind, h]
  | tensor f g =>
      obtain ⟨hf, hg⟩ := h
      cases g with
      | identity w₂ => exact absurd hg (by simp [ProbeForm, isLeafC])
      | tensor g₁ g₂ =>
          cases f with
          | identity w₁ =>
              cases g₂ with
              | identity w₂ => exact absurd hf (by simp [ProbeForm, isLeafC])
              | _ => right; right; right; rfl
          | _ =>
              cases g₂ with
              | identity w₂ => right; right; right; rfl
              | _ => right; right; right; rfl
      | _ =>
          cases f with
          | identity w₁ => right; right; right; rfl
          | _ => right; right; right; rfl
  | _ => exact absurd h (by simp [ProbeForm, isLeafC])

/-- **The forms of the nodes of the walk of a core**: in the enlarged form, a table (the first arm of a composite),
an identity (an outer identity of a word subdivision), or one of the two tensor products around the child of a
subdivision, with its child in the enlarged form. -/
def CoreFormInv (c : CExpr S) : Prop :=
  ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) c ∨ (∃ l s t, c = .table l s t) ∨
    (∃ w, c = .identity w) ∨
    (∃ w₁ C w₂, c = .tensor (.identity w₁) (.tensor C (.identity w₂)) ∧
      ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) C) ∨
    (∃ C w₂, c = .tensor C (.identity w₂) ∧ ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) C)

/-- The first arm of a composite that is no leaf of the walk keeps the forms. -/
theorem coreFormInv_compL {f g : CExpr S} {carries : Fin S.coupons → Bool}
    (h : CoreFormInv (closeL := closeL) (localL := localL) (stripL := stripL) (leafL := leafL) (.comp f g))
    (hi : (isLeafC leafL (.comp f g) || occReadNode carries f g) = false) :
    CoreFormInv (closeL := closeL) (localL := localL) (stripL := stripL) (leafL := leafL) f := by
  have hl : isLeafC leafL (.comp f g) = false := (Bool.or_eq_false_iff.mp hi).1
  rcases h with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩
  · cases f with
    | table l s t => exact Or.inr (Or.inl ⟨l, s, t, rfl⟩)
    | _ =>
        unfold ProbeForm at h
        simp only [isLocalC, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · split_ifs at h with hs
          · exact absurd hs (by simp [isStripC])
          · rw [hl] at h; exact absurd h (by simp)
        · rw [hl] at h; exact absurd h (by simp)
  all_goals exact absurd h (by simp)

/-- The second arm of a composite that is no leaf of the walk keeps the forms. -/
theorem coreFormInv_compR {f g : CExpr S} {carries : Fin S.coupons → Bool}
    (h : CoreFormInv (closeL := closeL) (localL := localL) (stripL := stripL) (leafL := leafL) (.comp f g))
    (hi : (isLeafC leafL (.comp f g) || occReadNode carries f g) = false) :
    CoreFormInv (closeL := closeL) (localL := localL) (stripL := stripL) (leafL := leafL) g := by
  have hl : isLeafC leafL (.comp f g) = false := (Bool.or_eq_false_iff.mp hi).1
  rcases h with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩
  · unfold ProbeForm at h
    by_cases hloc : isLocalC closeL localL f = true
    · simp only [hloc, ↓reduceIte] at h
      exact Or.inl h
    · simp only [hloc, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i i₁ C i₂
        split_ifs at h with hs
        · cases f with
          | table l s t =>
              cases i₁ with
              | identity w₁ =>
                  cases i₂ with
                  | identity w₂ => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w₁, C, w₂, rfl, h⟩)))
                  | _ => exact absurd hs (by simp [isStripC])
              | _ => exact absurd hs (by simp [isStripC])
          | _ => exact absurd hs (by simp [isStripC])
        · rw [hl] at h; exact absurd h (by simp)
      · rw [hl] at h; exact absurd h (by simp)
  all_goals exact absurd h (by simp)

/-- The left arm of a tensor product keeps the forms. -/
theorem coreFormInv_tensorL {f g : CExpr S}
    (h : CoreFormInv (closeL := closeL) (localL := localL) (stripL := stripL) (leafL := leafL) (.tensor f g)) :
    CoreFormInv (closeL := closeL) (localL := localL) (stripL := stripL) (leafL := leafL) f := by
  rcases h with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨w₁, C, w₂, h, hC⟩ | ⟨C, w₂, h, hC⟩
  · exact Or.inl h.1
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj h
    exact Or.inr (Or.inr (Or.inl ⟨w₁, rfl⟩))
  · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj h
    exact Or.inl hC

/-- The right arm of a tensor product keeps the forms. -/
theorem coreFormInv_tensorR {f g : CExpr S}
    (h : CoreFormInv (closeL := closeL) (localL := localL) (stripL := stripL) (leafL := leafL) (.tensor f g)) :
    CoreFormInv (closeL := closeL) (localL := localL) (stripL := stripL) (leafL := leafL) g := by
  rcases h with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨w₁, C, w₂, h, hC⟩ | ⟨C, w₂, h, hC⟩
  · exact Or.inl h.2
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨C, w₂, rfl, hC⟩)))
  · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj h
    exact Or.inr (Or.inr (Or.inl ⟨w₂, rfl⟩))

end Form

section Walk

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {closeL localL stripL leafL : ℕ → Bool} {carries : Fin S.coupons → Bool}

/-- **The nodes of the walk of a core from a root in the enlarged form keep the forms** (`CoreFormInv`). -/
theorem coreFormInv_reached {u₀ w : CoreVisit.Of Wk}
    (h₀ : ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) u₀.row.node)
    (h : CoreReached Wk leafL carries u₀ w) :
    CoreFormInv (closeL := closeL) (localL := localL) (stripL := stripL) (leafL := leafL) w.row.node := by
  induction h with
  | root => exact Or.inl h₀
  | compL _ hc hi ih =>
      rw [hc] at ih
      exact coreFormInv_compL ih hi
  | compR _ hc hi ih =>
      rw [hc] at ih
      exact coreFormInv_compR ih hi
  | tensorL _ hc ih =>
      rw [hc] at ih
      exact coreFormInv_tensorL ih
  | tensorR _ hc ih =>
      rw [hc] at ih
      exact coreFormInv_tensorR ih

/-- **The reached visits read at their own entries are in the enlarged form** (the premise `hfor` of the native facts
of a core). -/
theorem probeForm_coreReachedE {u₀ w : CoreVisit.Of Wk}
    (h₀ : ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) u₀.row.node)
    (h : CoreReachedE Wk localL stripL leafL carries u₀ w) :
    ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) w.row.node := by
  obtain ⟨hw, hk⟩ := h
  rcases coreFormInv_reached h₀ hw with h | ⟨l, s, t, h⟩ | ⟨w', h⟩ | ⟨w₁, C, w₂, h, _⟩ | ⟨C, w₂, h, _⟩
  · exact h
  · rw [h] at hk ⊢
    show leafL l = true
    rcases hk with hk | hk | hk | hk <;> simp only [coreKind] at hk <;> split_ifs at hk with hl
    exact hl
  all_goals
    rw [h] at hk
    rcases hk with hk | hk | hk | hk <;> simp [coreKind] at hk

/-- **The child of a reached tensor product around the child of a subdivision is read at its own entry** (the premise
`hchild` of the native facts of a core). -/
theorem coreReached_childKind (hcl : ∀ l, closeL l = true → localL l = true) {u₀ w : CoreVisit.Of Wk}
    (h₀ : ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) u₀.row.node)
    (hw : CoreReached Wk leafL carries u₀ w)
    (hk : coreKind localL stripL leafL w.row.node = .outer ∨ coreKind localL stripL leafL w.row.node = .inner) :
    CoreEntryKind localL stripL leafL (CoreVisit.stripChild Wk w).row.node := by
  rcases coreFormInv_reached h₀ hw with h | ⟨l, s, t, h⟩ | ⟨w', h⟩ | ⟨w₁, C, w₂, h, hC⟩ | ⟨C, w₂, h, hC⟩
  · rcases coreEntryKind_of_probeForm hcl h with e | e | e | e <;> rcases hk with k | k <;> rw [e] at k <;>
      exact absurd k (by decide)
  · rw [h] at hk; rcases hk with hk | hk <;> simp only [coreKind] at hk <;> split_ifs at hk
  · rw [h] at hk; rcases hk with hk | hk <;> simp [coreKind] at hk
  · unfold CoreVisit.stripChild
    rw [h]
    exact coreEntryKind_of_probeForm hcl hC
  · unfold CoreVisit.stripChild
    rw [h]
    cases C <;> exact coreEntryKind_of_probeForm hcl hC

/-- **The child of a reached word subdivision is read at its own entry** (the premise `hchildS` of the native facts of
a core, at `stripChildOf_comp`). -/
theorem coreReached_childKindS (hcl : ∀ l, closeL l = true → localL l = true) {u₀ w : CoreVisit.Of Wk}
    (h₀ : ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) u₀.row.node)
    (hw : CoreReached Wk leafL carries u₀ w) {f₁ g₁ : CExpr S} (hn : w.row.node = .comp f₁ g₁)
    (hk : coreKind localL stripL leafL (.comp f₁ g₁) = .strip) :
    CoreEntryKind localL stripL leafL (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f₁ g₁)).row.node := by
  obtain ⟨l, s, t, w₁, C, w₂, rfl, rfl⟩ := coreKind_strip_shape localL stripL leafL hk
  have hni : (isLeafC leafL (.comp (.table l s t) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) ||
      occReadNode carries (.table l s t) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = false := rfl
  exact coreReached_childKind hcl h₀ (WalkVisits.compR hw hn hni) (Or.inl rfl)

end Walk

end SymPlGH.Evaluation.Odd.Record
