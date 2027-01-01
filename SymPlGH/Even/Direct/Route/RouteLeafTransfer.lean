module

public import SymPlGH.Even.Direct.Route.RouteTermPairs
public import SymPlGH.Even.Direct.ConsistentCompletion

/-!
# The leaves of the variables of two expressions with one expansion

Lemma 14.36, read in the labelled frame of
Section 13.

The kinds of the variables of a compressed expression are read off the labels of its expansion at their coordinates
(`kindIdx_vars`), and every occurrence variable sits at a coupon of the expansion with its right lift
(`occLifts_couponLifts`), one coupon at a coordinate (`couponLifts_unique`). So two compressed expressions with one
closed expansion, over word programs whose output permutations are those of the output words of their expansions, have
the same kinds of variables (`varKinds_congr_expand`), the same occurrences at the same right lifts
(`occLifts_congr_expand`), and the same leaves at the lifts at every tuple of codes (`liftLeaf_congr_expand`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Transfer

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) {ws ws' : WordProgram} {c c' : CExpr S}
  {e : OExpr S [] []} {ps : List ℕ}

/-- The kind code is injective. -/
theorem kindCode_injective : Function.Injective (kindCode (n := n)) := by
  intro k k' h
  cases k <;> cases k' <;> simp_all [kindCode, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- A relation functional in its left argument makes pointwise related lists equal. -/
theorem forall₂_unique {α β : Type} {Rel : α → β → Prop} (hR : ∀ a a' b, Rel a b → Rel a' b → a = a') :
    ∀ {l l' : List α} {ps : List β}, List.Forall₂ Rel l ps → List.Forall₂ Rel l' ps → l = l'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => by rw [hR _ _ _ h₁ h₂, forall₂_unique hR t₁ t₂]

/-- **Two compressed expressions with one closed expansion have the same kinds of variables.** -/
theorem varKinds_congr_expand (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    (h' : CExpr.expandVars X ws' c' = some (⟨[], [], e⟩, ps)) : CExpr.varKinds c = CExpr.varKinds c' :=
  forall₂_unique (fun _ _ _ hk hk' => kindCode_injective (Option.some.inj (hk.symm.trans hk')))
    (kindIdx_vars X ws c h) (kindIdx_vars X ws' c' h')

variable {H : Type} [Group H] (σ : Fin n → H) {outP outP' : CExpr S → H}
  (houtP : ∀ (g : CExpr S) {E : Σ u v, OExpr S u v} {qs : List ℕ}, CExpr.expandVars X ws g = some (E, qs) →
    outP g = wordPerm σ E.2.1)
  (houtP' : ∀ (g : CExpr S) {E : Σ u v, OExpr S u v} {qs : List ℕ}, CExpr.expandVars X ws' g = some (E, qs) →
    outP' g = wordPerm σ E.2.1)

include houtP houtP' in
/-- **Two compressed expressions with one closed expansion have the same occurrences at the same right lifts.** -/
theorem occLifts_congr_expand (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    (h' : CExpr.expandVars X ws' c' = some (⟨[], [], e⟩, ps)) (ρ : H) (j : ℕ) :
    (CExpr.occLifts outP ρ c)[j]? = (CExpr.occLifts outP' ρ c')[j]? := by
  have hv := varKinds_congr_expand X h h'
  have hlen : (CExpr.occLifts outP ρ c).length = (CExpr.occLifts outP' ρ c').length := by
    rw [CExpr.length_occLifts, CExpr.length_occLifts, hv]
  by_cases hj : j < (CExpr.occLifts outP ρ c).length
  · obtain ⟨o, ho⟩ : ∃ o, (CExpr.occLifts outP ρ c)[j]? = some o := ⟨_, List.getElem?_eq_getElem hj⟩
    obtain ⟨o', ho'⟩ : ∃ o', (CExpr.occLifts outP' ρ c')[j]? = some o' :=
      ⟨_, List.getElem?_eq_getElem (hlen ▸ hj)⟩
    rw [ho, ho']
    have hs := CExpr.occLifts_isSome outP ρ c j o ho
    have hs' := CExpr.occLifts_isSome outP' ρ c' j o' ho'
    rw [hv] at hs
    cases o with
    | none =>
        cases o' with
        | none => rfl
        | some _ => exact absurd (hs.mp (hs'.mpr rfl)) (by simp)
    | some kρ =>
        cases o' with
        | none => exact absurd (hs'.mp (hs.mpr rfl)) (by simp)
        | some kρ' =>
            obtain ⟨k, ρ₁⟩ := kρ
            obtain ⟨k', ρ₂⟩ := kρ'
            obtain ⟨p, hp, hm⟩ := occLifts_couponLifts σ X ws outP houtP c h ρ j k ρ₁ ho
            obtain ⟨p', hp', hm'⟩ := occLifts_couponLifts σ X ws' outP' houtP' c' h' ρ j k' ρ₂ ho'
            obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
            have e := Expr.couponLifts_unique σ ρ e _ hm _ hm' rfl
            simp only [Prod.mk.injEq] at e
            rw [e.2.1, e.2.2]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end Transfer

section Leaves

variable {L : ExactFieldPresentation} {R RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R.letters H)

/-- **Two compressed expressions with one closed expansion have the same leaves at the lifts** at every tuple of codes.
-/
theorem liftLeaf_congr_expand (X : CompressedExpansion R.signature) {ws ws' : WordProgram} {c c' : CExpr R.signature}
    {e : OExpr R.signature [] []} {ps : List ℕ} {outP outP' : CExpr R.signature → H}
    (houtP : ∀ (g : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {qs : List ℕ},
      CExpr.expandVars X ws g = some (E, qs) → outP g = wordPerm T.σ E.2.1)
    (houtP' : ∀ (g : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {qs : List ℕ},
      CExpr.expandVars X ws' g = some (E, qs) → outP' g = wordPerm T.σ E.2.1)
    (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (h' : CExpr.expandVars X ws' c' = some (⟨[], [], e⟩, ps))
    {d : ℕ} (code : RT.Perms ↪ Fin d) (y : List (Fin d)) :
    liftLeaf T code outP c y = liftLeaf T code outP' c' y := by
  funext j
  unfold liftLeaf
  rw [occLifts_congr_expand X T.σ houtP houtP' h h' 1 j]

end Leaves

/-! ## The values of the group words at the leaves of another expression with the expansion of the text -/

section Text

attribute [local instance] Classical.propDecidable

open SymPlGH.Evaluation.Summation (Decodes)

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} [R'.PrincipalReaders] {H : Type} [Group H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature) (ws : WordProgram)
  {c : CExpr R.signature} {e : OExpr R.signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
  {laws : R'.Laws} (M : MoritaLines R' laws)
  (mat : ∀ k, Matrix (WordIdx T.dim (R.signature.output k)) (WordIdx T.dim (R.signature.input k)) L.K)
  (A : H → Matrix R'.Reg R'.Reg L.K) (readers : Fin R.letters → ℕ)
  (hreaders : ∀ l a, R'.readerCount (T.lo l a) = readers a)
  {q : ℕ} (hq : R'.slotWidth ≤ q) (τ : H → Equiv.Perm (Σ s, Fin (R'.slots s)))
  (π : Fin (Fintype.card (T.OccVar e (CExpr.selectOf X ws hE))) → Equiv.Perm R'.sorts)
  (hτπ : ∀ f x, (τ (occTwist T X ws (EvenProg.outPC T X ws) hE M f) x).1 = π f x.1)
  (hπ : ∀ f s, π f s ∈ (Finset.univ : Finset R'.sorts) ↔ s ∈ (Finset.univ : Finset R'.sorts))
  (hΦ : ∀ r, R'.letterSort (T.rdLetter e (CExpr.selectOf X ws hE) r) ∈ (Finset.univ : Finset R'.sorts))
  (words : List GroupWordNode) {d : ℕ} (code : R'.Perms ↪ Fin d) {act : H → R'.Perms → R'.Perms}
  (hτ : SlotTwist T A act readers hreaders τ)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (R'.sortFrame hq Finset.univ) op)
  (closed : hop.Closed (T.textLayout laws hq e (CExpr.selectOf X ws hE) Finset.univ τ
    (occTwist T X ws (EvenProg.outPC T X ws) hE M) π hτπ hπ
    (occPermitted T X ws (EvenProg.outPC T X ws) hE M mat A readers hreaders) hΦ words))
  {D : (Fin (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) → Fin q) → Prop} (hD : PreservesRelation op D)
  (hDt : ∀ t, D t → T.TextDomain laws hq e (CExpr.selectOf X ws hE) Finset.univ τ
    (occTwist T X ws (EvenProg.outPC T X ws) hE M) π hτπ hπ
    (occPermitted T X ws (EvenProg.outPC T X ws) hE M mat A readers hreaders) hΦ words t)
  (decL : (Fin (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) → Fin q) → List (Fin d))
  (hdecL : ∀ t, D t → ∃ y, Decodes (T.textWidth laws hq e (CExpr.selectOf X ws hE))
    (fun j => (RecordCodeLegs.ofSlots R' hq laws).kindBlocks code
      (T.liftKindAt 1 e (CExpr.selectOf X ws hE j)).kindIndex) y t ∧ decL t = List.ofFn y)

include closed hD hDt hdecL in
/-- **The values of a group word at the leaves of an expression with the expansion of the text, at four tuples of the
domain of the text, the fourth combining the first three, commute with the operation** (Section 13 and Lemma 14.36):
`comm4_pairValue`, the leaves of the two expressions being the same (`liftLeaf_congr_expand`). -/
theorem comm4_pairValue_of_expand {ws₀ : WordProgram} {c₀ : CExpr R.signature}
    (h₀ : CExpr.expandVars X ws₀ c₀ = some (⟨[], [], e⟩, ps)) (gw : List GroupWordNode) (i : ℕ)
    {t : Fin 4 → Fin (∑ j, T.textWidth laws hq e (CExpr.selectOf X ws hE) j) → Fin q} (ht : ∀ w, D (t w))
    (h3 : t 3 = fun j => op (t 0 j) (t 1 j) (t 2 j)) :
    Comm4 hτ hq hop fun w => pairValue hτ.act hτ.mul gw
      (liftLeaf T code (EvenProg.outPC T X ws₀) c₀ (decL (t w))) i := by
  have hl : ∀ y, liftLeaf T code (EvenProg.outPC T X ws₀) c₀ y = liftLeaf T code (EvenProg.outPC T X ws) c y :=
    liftLeaf_congr_expand T X (fun g _ _ hg => outPC_expandVars T X ws₀ g hg)
      (fun g _ _ hg => outPC_expandVars T X ws g hg) h₀ hE code
  simp only [hl]
  exact comm4_pairValue T X ws hE M mat A readers hreaders hq τ π hτπ hπ hΦ words code hτ hop closed hD hDt decL hdecL
    gw i ht h3

end Text

end SymPlGH.Record.Direct
