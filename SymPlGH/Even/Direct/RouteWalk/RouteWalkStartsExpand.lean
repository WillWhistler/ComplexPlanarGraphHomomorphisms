module

public import SymPlGH.Even.Direct.Route.RouteWordTabsWalk
public import SymPlGH.Even.Direct.Route.RouteTDKappaP

/-!
# The starts and twists of the walk under equal closed expansions

See Lemma 14.34, read in the labelled frame of Lemmas 13.25 and 14.37.

The start table of the labels reads, at each reader variable, the lift of the reader and its letter before the
letters are mapped to the datum. Both are recorded at the selected positions of the closed expansion
(`readerLabels_vars`), so two compressed expressions with one closed expansion have the same starts
(`routeStart_eq_expand`), the same twists of the words (`routeWordTw_eq_expand`) and the same twists of the
decorations (`routeKappaL_eq_expand`); no injectivity of the label map is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Lifts

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature) (ws : WordProgram)

def readerLabels : H → ∀ {u v : List (Fin R.letters)}, OExpr R.signature u v → List (Option (H × Fin R.letters))
  | _, _, _, .coupon _ => [none]
  | _, _, _, .id _ => [none]
  | ρ, _, _, .read a => [none, some (leftLift T.σ [a] ρ, a)]
  | ρ, _, _, .comp f g => none :: (readerLabels ρ f ++ readerLabels ρ g)
  | ρ, _, _, .tensor (v' := v') f g => none :: (readerLabels (leftLift T.σ v' ρ) f ++ readerLabels ρ g)

theorem length_readerLabels : ∀ (ρ : H) {u v : List (Fin R.letters)} (e : OExpr R.signature u v),
    (readerLabels T ρ e).length = SymPlGH.Evaluation.Odd.Record.Expr.arity e
  | _, _, _, .coupon _ => rfl
  | _, _, _, .id _ => rfl
  | _, _, _, .read _ => rfl
  | ρ, _, _, .comp f g => by
    simp only [readerLabels, SymPlGH.Evaluation.Odd.Record.Expr.arity, List.length_cons, List.length_append,
      length_readerLabels ρ f, length_readerLabels ρ g]
    omega
  | ρ, _, _, .tensor f g => by
    simp only [readerLabels, SymPlGH.Evaluation.Odd.Record.Expr.arity, List.length_cons, List.length_append,
      length_readerLabels _ f, length_readerLabels ρ g]
    omega

def selectReaderLabels : List (Fin R.letters) → H → List (Option (H × Fin R.letters))
  | [], _ => []
  | a :: w, ρ => some (leftLift T.σ (a :: w) ρ, a) :: selectReaderLabels w ρ

/-- **The kinds of the variables of a compressed expression at the lifts** from the right lift `ρ` (Lemma 13.25):
an occurrence is a slot permutation, a reader reads its typed letter at the left lift of its letter, a composite keeps
the right lift, and the first arm of a tensor product is read at the left lift of the output of the second. -/
def CExpr.readerVarLabels : CExpr R.signature → H → List (Option (H × Fin R.letters))
  | .occ _, _ => [none]
  | .read a, ρ => [some (leftLift T.σ [a] ρ, a)]
  | .select ls, ρ => selectReaderLabels T ls ρ
  | .comp f g, ρ => CExpr.readerVarLabels f ρ ++ CExpr.readerVarLabels g ρ
  | .tensor f g, ρ => CExpr.readerVarLabels f (leftLift T.σ (outLettersC X ws g) ρ) ++ CExpr.readerVarLabels g ρ
  | _, _ => []

theorem readerLabels_castSource {u u' v : List (Fin R.letters)} (h : u = u') (e : OExpr R.signature u v) (ρ : H) :
    readerLabels T ρ (castSource h e) = readerLabels T ρ e := by
  subst h
  rfl

/-- The kinds at the lifts of the readers of a reader layer, at the reader slots of the layer. -/
theorem readerLabels_readsOn : ∀ (ls : List (Fin R.letters)) (ρ : H),
    List.Forall₂ (fun k p => (readerLabels T ρ (readsOn (S := R.signature) ls))[p]? = some k)
      (selectReaderLabels T ls ρ) (readsSlots ls)
  | [], _ => List.Forall₂.nil
  | a :: w, ρ => by
      have hk : readerLabels T ρ (readsOn (S := R.signature) (a :: w)) =
          none :: ([none, some (leftLift T.σ [a] (leftLift T.σ w ρ), a)] ++
            readerLabels T ρ (readsOn (S := R.signature) w)) := by
        simp only [readsOn, readerLabels_castSource]
        rfl
      have hl : leftLift T.σ [a] (leftLift T.σ w ρ) = leftLift T.σ (a :: w) ρ :=
        (leftLift_append T.σ [a] w ρ).symm
      change List.Forall₂ _ (_ :: selectReaderLabels T w ρ) (2 :: (readsSlots w).map (· + 3))
      refine List.Forall₂.cons ?_ ?_
      · rw [hk, hl]
        rfl
      · refine List.forall₂_map_right_iff.mpr ((readerLabels_readsOn w ρ).imp ?_)
        intro k p hp
        rw [hk, show p + 3 = (2 + p) + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_append_right (by simp)]
        simpa using hp
/-- **The kind at the lifts of the label at the coordinate of every variable is the kind of the variable at the
lifts.** -/
theorem readerLabels_vars : ∀ (c : CExpr R.signature) (ρ : H) {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) →
      List.Forall₂ (fun k p => (readerLabels T ρ E.2.2)[p]? = some k) (CExpr.readerVarLabels T X ws c ρ) ps
  | .occ k, ρ, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact List.Forall₂.cons rfl List.Forall₂.nil
  | .read a, ρ, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact List.Forall₂.cons rfl List.Forall₂.nil
  | .table l s t, ρ, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      exact List.Forall₂.nil
  | .identity w, ρ, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact List.Forall₂.nil
  | .cup w, ρ, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      exact List.Forall₂.nil
  | .cap w, ρ, E, ps, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, _, rfl, rfl⟩ := h
      exact List.Forall₂.nil
  | .select ls, ρ, E, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact readerLabels_readsOn T ls ρ
  | .comp f g, ρ, E, ps, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v e pf v' w e' pg hf hg
        split_ifs at h with hv
        subst hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        change List.Forall₂
          (fun k p => (none :: (readerLabels T ρ e ++ readerLabels T ρ (castSource rfl e')))[p]? = some k)
          (CExpr.readerVarLabels T X ws f ρ ++ CExpr.readerVarLabels T X ws g ρ) _
        exact List.rel_append (forall₂_liftKinds_left _ (readerLabels_vars f ρ hf))
          (forall₂_liftKinds_right _ (length_readerLabels T ρ e) (readerLabels_vars g ρ hg))
      · exact absurd h (by simp)
  | .tensor f g, ρ, E, ps, h => by
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hv : outLettersC X ws g = v' := (outLettersC_spec X ws g hg).symm
        change List.Forall₂
          (fun k p => (none :: (readerLabels T (leftLift T.σ v' ρ) e ++ readerLabels T ρ e'))[p]? = some k)
          (CExpr.readerVarLabels T X ws f (leftLift T.σ (outLettersC X ws g) ρ) ++ CExpr.readerVarLabels T X ws g ρ) _
        rw [hv]
        exact List.rel_append (forall₂_liftKinds_left _ (readerLabels_vars f (leftLift T.σ v' ρ) hf))
          (forall₂_liftKinds_right _ (length_readerLabels T _ e) (readerLabels_vars g ρ hg))
      · exact absurd h (by simp)
/-- The kind at the lifts of a variable with its offset, from the right lift `ρ`. -/
def readerOffset (ρ : H) : Option (Fin R.letters) × H → Option (H × Fin R.letters)
  | (none, _) => none
  | (some a, π) => some (π * ρ, a)

theorem selectReaderLabels_eq_offsets : ∀ (ls : List (Fin R.letters)) (ρ : H),
    selectReaderLabels T ls ρ = (selectOffsets T ls).map (readerOffset ρ)
  | [], _ => rfl
  | a :: w, ρ => by
      simp only [selectReaderLabels, selectOffsets, List.map_cons, readerOffset, selectReaderLabels_eq_offsets w ρ]
      rfl

/-- **The kinds of the variables at the lifts are read off their offsets.** -/
theorem readerVarLabels_eq_offsets : ∀ (c : CExpr R.signature) (ρ : H),
    CExpr.readerVarLabels T X ws c ρ = (CExpr.liftOffsets T X ws c).map (readerOffset ρ)
  | .occ _, _ => rfl
  | .read a, ρ => by
      simp [CExpr.readerVarLabels, CExpr.liftOffsets, readerOffset, leftLift]
  | .table _ _ _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .select ls, ρ => selectReaderLabels_eq_offsets T ls ρ
  | .comp f g, ρ => by
      simp only [CExpr.readerVarLabels, CExpr.liftOffsets, List.map_append, readerVarLabels_eq_offsets f ρ,
        readerVarLabels_eq_offsets g ρ]
  | .tensor f g, ρ => by
      simp only [CExpr.readerVarLabels, CExpr.liftOffsets, List.map_append, List.map_map,
        readerVarLabels_eq_offsets f, readerVarLabels_eq_offsets g ρ]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      obtain ⟨o, π⟩ := x
      cases o <;> simp [readerOffset, leftLift, mul_assoc]


theorem readerOffsets_eq_expand {ws ws' : WordProgram} {c c' : CExpr R.signature} {e : OExpr R.signature [] []}
    {ps : List ℕ} (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    (h' : CExpr.expandVars X ws' c' = some (⟨[], [], e⟩, ps)) :
    (CExpr.liftOffsets T X ws c).map (readerOffset 1) =
      (CExpr.liftOffsets T X ws' c').map (readerOffset 1) := by
  rw [← readerVarLabels_eq_offsets, ← readerVarLabels_eq_offsets]
  exact forall₂_unique (fun _ _ _ hk hk' => Option.some.inj (hk.symm.trans hk'))
    (readerLabels_vars T X ws c 1 h) (readerLabels_vars T X ws' c' 1 h')

variable {ws₀ ws₁ : WordProgram} {c₀ c₁ : CExpr R.signature}
    {e : OExpr R.signature [] []} {ps : List ℕ}
    (h₀ : CExpr.expandVars X ws₀ c₀ = some (⟨[], [], e⟩, ps))
    (h₁ : CExpr.expandVars X ws₁ c₁ = some (⟨[], [], e⟩, ps))

include h₀ h₁ in
theorem routeStart_eq_expand (mk : StartMarks) (a₀ : ℕ × ℕ → Fin R.letters) :
    routeStart T X ws₀ c₀ mk a₀ = routeStart T X ws₁ c₁ mk a₀ := by
  funext lab
  unfold routeStart
  cases mk.1.find? (fun s => s.1 == lab) with
  | none => rfl
  | some s =>
    have hx := congrArg (fun l => l[s.2]?) (readerOffsets_eq_expand T X h₀ h₁)
    simp only [List.getElem?_map] at hx
    cases ha : (CExpr.liftOffsets T X ws₀ c₀)[s.2]? with
    | none =>
      cases hb : (CExpr.liftOffsets T X ws₁ c₁)[s.2]? with
      | none => simp [ha, hb]
      | some b => simp [ha, hb] at hx
    | some a =>
      cases hb : (CExpr.liftOffsets T X ws₁ c₁)[s.2]? with
      | none => simp [ha, hb] at hx
      | some b =>
        rcases a with ⟨_ | a, i⟩ <;> rcases b with ⟨_ | b, j⟩ <;>
          simp [ha, hb, readerOffset] at hx ⊢
        all_goals exact hx

include h₀ h₁ in
theorem routeWordTw_eq_expand (words : List GroupWordNode) :
    routeWordTw T X ws₀ c₀ words = routeWordTw T X ws₁ c₁ words := by
  have hl : liftLeafTwist T (EvenProg.outPC T X ws₀) c₀ = liftLeafTwist T (EvenProg.outPC T X ws₁) c₁ := by
    funext j
    unfold liftLeafTwist
    rw [occLifts_eq_expand T X h₀ h₁]
  unfold routeWordTw
  rw [hl]

include h₀ h₁ in
theorem routeKappaL_eq_expand [Fintype H] (mk : StartMarks) (words : List GroupWordNode) (P : DecoProgram) :
    routeKappaL T X ws₀ c₀ mk words P = routeKappaL T X ws₁ c₁ mk words P := by
  funext i
  unfold routeKappaL
  rw [routeStart_eq_expand T X h₀ h₁, routeWordTw_eq_expand T X h₀ h₁]

end Lifts
end SymPlGH.Record.Direct
