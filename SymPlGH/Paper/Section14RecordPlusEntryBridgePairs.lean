module

public import SymPlGH.Paper.Section14RecordPlusEntryBridgeMatch

/-!
# The sites of a pair of compressed expressions (Lemma 14.37)

The sites of a public and a private compressed expression are computed from the pair itself (`pairSites`): every
variable kept where the two are equal; at a special pair (an island core against its detached tree) the sites `special`
of the pair; at two composites or two tensor products the sites of the arms, concatenated; at any other pair the sites
`special` of the pair. The pair is **good** (`PairGood`) where equal expressions expand alike, special pairs and other
leaves match on their sites, and composites and tensor products are good arm by arm. A good pair matches on its sites
(`matchAt_pairSites`). Goodness passes through composites and tensor products which are not special
(`PairGood.comp`, `PairGood.tensor`), and holds for an expression with itself where it expands alike
(`PairGood.refl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)
open scoped BigOperators Kronecker

section Pairs

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (X Xe : CompressedExpansion S) (ws ws' : WordProgram)
  (isSpecial : CExpr S → CExpr S → Prop)
  (special : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d)))

/-- The concatenation of the sites of two arms. -/
def catSites (a b : List (Option ℕ) × List (Option (Fin d))) : List (Option ℕ) × List (Option (Fin d)) :=
  (a.1 ++ shiftSrc a.2.length b.1, a.2 ++ b.2)

open Classical in
/-- **The sites of a pair of compressed expressions.** -/
def pairSites (c c' : CExpr S) : List (Option ℕ) × List (Option (Fin d)) :=
  if c = c' then (reflSrc X ws c, reflForced X ws c)
  else if isSpecial c c' then special c c'
  else match c, c' with
    | .comp f g, .comp f' g' => catSites (pairSites f f') (pairSites g g')
    | .tensor f g, .tensor f' g' => catSites (pairSites f f') (pairSites g g')
    | c, c' => special c c'

open Classical in
/-- **A good pair**: equal expressions expand alike, special pairs and other leaves match on their sites, composites
and tensor products are good arm by arm. -/
def PairGood (c c' : CExpr S) : Prop :=
  if c = c' then CExpr.expandVars Xe ws' c = CExpr.expandVars X ws c
  else if isSpecial c c' then
    MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' c c' (special c c').1 (special c c').2
  else match c, c' with
    | .comp f g, .comp f' g' => PairGood f f' ∧ PairGood g g'
    | .tensor f g, .tensor f' g' => PairGood f f' ∧ PairGood g g'
    | c, c' => MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' c c' (special c c').1 (special c c').2

theorem pairSites_eq (c : CExpr S) :
    pairSites X ws isSpecial special c c = (reflSrc X ws c, reflForced X ws c) := by
  unfold pairSites; rw [if_pos rfl]

theorem pairGood_eq (c : CExpr S) :
    PairGood A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special c c ↔
      CExpr.expandVars Xe ws' c = CExpr.expandVars X ws c := by
  unfold PairGood; rw [if_pos rfl]

/-- A good pair whose public expression is neither a composite nor a tensor product matches on its sites. -/
theorem matchAt_pairSites_leaf (c c' : CExpr S) (hc : ∀ f g, c ≠ .comp f g) (ht : ∀ f g, c ≠ .tensor f g)
    (h : PairGood A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special c c') :
    MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' c c' (pairSites X ws isSpecial special c c').1
      (pairSites X ws isSpecial special c c').2 := by
  by_cases he : c = c'
  · subst he
    rw [pairSites_eq]
    exact MatchAt.refl A dim σ P mat Pi readers Θ code hr ((pairGood_eq A dim σ P mat Pi readers Θ code hr X Xe
      ws ws' isSpecial special _).mp h)
  · by_cases hs : isSpecial c c'
    · unfold PairGood at h; rw [if_neg he, if_pos hs] at h
      unfold pairSites; rw [if_neg he, if_pos hs]
      exact h
    · unfold PairGood at h; rw [if_neg he, if_neg hs] at h
      unfold pairSites; rw [if_neg he, if_neg hs]
      cases c with
      | comp f g => exact absurd rfl (hc f g)
      | tensor f g => exact absurd rfl (ht f g)
      | _ => exact h

/-- **A good pair matches on its sites.** -/
theorem matchAt_pairSites (complete : ∀ t, ∑ g, Pi t g = 1) (c c' : CExpr S)
    (h : PairGood A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special c c') :
    MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' c c' (pairSites X ws isSpecial special c c').1
      (pairSites X ws isSpecial special c c').2 := by
  induction c generalizing c' with
  | comp f g ihf ihg =>
      by_cases he : CExpr.comp f g = c'
      · subst he
        rw [pairSites_eq]
        exact MatchAt.refl A dim σ P mat Pi readers Θ code hr ((pairGood_eq A dim σ P mat Pi readers Θ code hr X Xe
          ws ws' isSpecial special _).mp h)
      · by_cases hs : isSpecial (.comp f g) c'
        · unfold PairGood at h; rw [if_neg he, if_pos hs] at h
          unfold pairSites; rw [if_neg he, if_pos hs]
          exact h
        · unfold PairGood at h; rw [if_neg he, if_neg hs] at h
          unfold pairSites; rw [if_neg he, if_neg hs]
          cases c' <;> first
            | exact h
            | exact MatchAt.comp A dim σ P mat Pi readers Θ code hr complete (ihf _ h.1) (ihg _ h.2)
  | tensor f g ihf ihg =>
      by_cases he : CExpr.tensor f g = c'
      · subst he
        rw [pairSites_eq]
        exact MatchAt.refl A dim σ P mat Pi readers Θ code hr ((pairGood_eq A dim σ P mat Pi readers Θ code hr X Xe
          ws ws' isSpecial special _).mp h)
      · by_cases hs : isSpecial (.tensor f g) c'
        · unfold PairGood at h; rw [if_neg he, if_pos hs] at h
          unfold pairSites; rw [if_neg he, if_pos hs]
          exact h
        · unfold PairGood at h; rw [if_neg he, if_neg hs] at h
          unfold pairSites; rw [if_neg he, if_neg hs]
          cases c' <;> first
            | exact h
            | exact MatchAt.tensor A dim σ P mat Pi readers Θ code hr complete (ihf _ h.1) (ihg _ h.2)
  | occ _ => exact matchAt_pairSites_leaf A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special _ c' (by intro _ _ h; cases h) (by intro _ _ h; cases h) h
  | read _ => exact matchAt_pairSites_leaf A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special _ c' (by intro _ _ h; cases h) (by intro _ _ h; cases h) h
  | table _ _ _ => exact matchAt_pairSites_leaf A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special _ c' (by intro _ _ h; cases h) (by intro _ _ h; cases h) h
  | identity _ => exact matchAt_pairSites_leaf A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special _ c' (by intro _ _ h; cases h) (by intro _ _ h; cases h) h
  | cup _ => exact matchAt_pairSites_leaf A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special _ c' (by intro _ _ h; cases h) (by intro _ _ h; cases h) h
  | cap _ => exact matchAt_pairSites_leaf A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special _ c' (by intro _ _ h; cases h) (by intro _ _ h; cases h) h
  | select _ => exact matchAt_pairSites_leaf A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special _ c' (by intro _ _ h; cases h) (by intro _ _ h; cases h) h

/-- An expression expanded alike is good with itself. -/
theorem PairGood.refl {c : CExpr S} (h : CExpr.expandVars Xe ws' c = CExpr.expandVars X ws c) :
    PairGood A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special c c :=
  (pairGood_eq A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special c).mpr h

/-- **Goodness passes through a composite which is not special.** -/
theorem PairGood.comp {f g f' g' : CExpr S}
    (hf : PairGood A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special f f')
    (hg : PairGood A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special g g')
    (hs : ¬ isSpecial (.comp f g) (.comp f' g')) :
    PairGood A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special (.comp f g) (.comp f' g') := by
  by_cases he : CExpr.comp f g = CExpr.comp f' g'
  · obtain ⟨rfl, rfl⟩ : f = f' ∧ g = g' := by injection he; exact ⟨by assumption, by assumption⟩
    rw [pairGood_eq] at hf hg ⊢
    simp only [CExpr.expandVars, hf, hg]
  · unfold PairGood; rw [if_neg he, if_neg hs]
    exact ⟨hf, hg⟩

/-- **Goodness passes through a tensor product which is not special.** -/
theorem PairGood.tensor {f g f' g' : CExpr S}
    (hf : PairGood A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special f f')
    (hg : PairGood A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special g g')
    (hs : ¬ isSpecial (.tensor f g) (.tensor f' g')) :
    PairGood A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special (.tensor f g) (.tensor f' g') := by
  by_cases he : CExpr.tensor f g = CExpr.tensor f' g'
  · obtain ⟨rfl, rfl⟩ : f = f' ∧ g = g' := by injection he; exact ⟨by assumption, by assumption⟩
    rw [pairGood_eq] at hf hg ⊢
    simp only [CExpr.expandVars, hf, hg]
  · unfold PairGood; rw [if_neg he, if_neg hs]
    exact ⟨hf, hg⟩

/-- A special pair matching on its special sites is good. -/
theorem PairGood.ofSpecial {c c' : CExpr S} (hne : c ≠ c') (hs : isSpecial c c')
    (h : MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' c c' (special c c').1 (special c c').2) :
    PairGood A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special c c' := by
  unfold PairGood; rw [if_neg hne, if_pos hs]
  exact h

end Pairs

end SymPlGH.Paper.Section14Record
