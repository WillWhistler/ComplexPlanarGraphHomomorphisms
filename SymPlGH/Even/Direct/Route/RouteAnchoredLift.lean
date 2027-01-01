module

public import SymPlGH.Even.Direct.Route.RouteTableCoords
public import SymPlGH.Even.Direct.Route.RouteTextOccs
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLive

/-!
# Anchored turn slots over two tables and two carrying tests

Lemma 14.34, in the labelled frame of Lemma 14.24.

The strand compatibility of an expression at the lifts reads the expansion only through its letters, its caps and the
word coordinates of its arms, and the table only at the words of its table nodes. So over two expansions with unread
rail caps whose tables agree at the table nodes of an expression the carried positions, the strand compatibility, the
internal turn slots and the anchoring agree (`flowCL_congr_tables`, `strandCompatibleCL_congr_tables`,
`internalIdx_congr_tables`, `anchoredCL_congr_tables`). The carrying test is read only at the occurrences of the
expression, so two carrying tests agreeing at its occurrences give the same strand compatibility and the same anchoring
(`strandCompatibleCL_congr_carries`, `anchoredCL_congr_carries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Tables

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (lo : Letter → Fin R₀.letters) (hd : ∀ a, lo (dualLetter a) = R₀.dual (lo a)) (rail : Letter → Bool)
  (table table' : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo) (v.map lo))) (ws : WordProgram)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

set_option hygiene false in
/-- The expansion over the first table. -/
local notation "𝐗₁" => datumExpansionAt lo hd rail table
set_option hygiene false in
/-- The expansion over the second table. -/
local notation "𝐗₂" => datumExpansionAt lo hd rail table'

/-- **The carried positions over two tables agreeing at the table nodes are equal.** -/
theorem flowCL_congr_tables : ∀ (c : CExpr R₀.signature),
    c.TablesAll (fun l s t => table' l (portWordAt ws s) (portWordAt ws t) =
      table l (portWordAt ws s) (portWordAt ws t)) →
    ∀ (ρ : H) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
      T.flowCL hreaders code act inProgram outP 𝐗₂ ws (letterCupOf lo hd) couponOutL tabF ρ c y t σ =
        T.flowCL hreaders code act inProgram outP 𝐗₁ ws (letterCupOf lo hd) couponOutL tabF ρ c y t σ
  | .comp f g, h, ρ, y, t, σ => by
      simp only [LiftedLetters.flowCL, wordCoords_turnCoords_congr_tables lo hd rail table table' ws f h.1,
        flowCL_congr_tables f h.1, flowCL_congr_tables g h.2]
  | .tensor f g, h, ρ, y, t, σ => by
      simp only [LiftedLetters.flowCL, wordCoords_turnCoords_congr_tables lo hd rail table table' ws f h.1,
        flowCL_congr_tables f h.1, flowCL_congr_tables g h.2]
  | .occ _, _, _, _, _, _ => rfl
  | .read _, _, _, _, _, _ => rfl
  | .select _, _, _, _, _, _ => rfl
  | .identity _, _, _, _, _, _ => rfl
  | .cup _, _, _, _, _, _ => rfl
  | .cap _, _, _, _, _, _ => rfl
  | .table _ _ _, _, _, _, _, _ => rfl

/-- **The strand compatibility over two tables agreeing at the table nodes is the same.** -/
theorem strandCompatibleCL_congr_tables : ∀ (c : CExpr R₀.signature),
    c.TablesAll (fun l s t => table' l (portWordAt ws s) (portWordAt ws t) =
      table l (portWordAt ws s) (portWordAt ws t)) →
    ∀ (ρ : H) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
      T.StrandCompatibleCL hreaders code act inProgram outP 𝐗₂ ws (letterCupOf lo hd) couponOutL carries tabC tabF ρ c y t
          σ ↔
        T.StrandCompatibleCL hreaders code act inProgram outP 𝐗₁ ws (letterCupOf lo hd) couponOutL carries tabC tabF ρ c y
          t σ
  | .comp f g, h, ρ, y, t, σ => by
      simp only [LiftedLetters.StrandCompatibleCL, nTurns,
        wordCoords_turnCoords_congr_tables lo hd rail table table' ws f h.1,
        flowCL_congr_tables T hreaders code act inProgram outP lo hd rail table table' ws couponOutL tabF f h.1,
        strandCompatibleCL_congr_tables f h.1, strandCompatibleCL_congr_tables g h.2]
  | .tensor f g, h, ρ, y, t, σ => by
      simp only [LiftedLetters.StrandCompatibleCL, nTurns,
        wordCoords_turnCoords_congr_tables lo hd rail table table' ws f h.1,
        strandCompatibleCL_congr_tables f h.1, strandCompatibleCL_congr_tables g h.2]
  | .occ _, _, _, _, _, _ => Iff.rfl
  | .read _, _, _, _, _, _ => Iff.rfl
  | .select _, _, _, _, _, _ => Iff.rfl
  | .identity _, _, _, _, _, _ => Iff.rfl
  | .cup _, _, _, _, _, _ => Iff.rfl
  | .cap _, _, _, _, _, _ => Iff.rfl
  | .table _ _ _, _, _, _, _, _ => Iff.rfl

/-- **The internal turn slots over two tables agreeing at the table nodes are the same.** -/
theorem internalIdx_congr_tables (intl : ℕ → Word → Word → List ℕ) : ∀ (c : CExpr R₀.signature),
    c.TablesAll (fun l s t => table' l (portWordAt ws s) (portWordAt ws t) =
      table l (portWordAt ws s) (portWordAt ws t)) →
    internalIdx 𝐗₂ ws (letterCupOf lo hd) intl c = internalIdx 𝐗₁ ws (letterCupOf lo hd) intl c
  | .comp f g, h => by
      simp only [internalIdx, nTurns, wordCoords_turnCoords_congr_tables lo hd rail table table' ws f h.1,
        internalIdx_congr_tables intl f h.1, internalIdx_congr_tables intl g h.2]
  | .tensor f g, h => by
      simp only [internalIdx, nTurns, wordCoords_turnCoords_congr_tables lo hd rail table table' ws f h.1,
        internalIdx_congr_tables intl f h.1, internalIdx_congr_tables intl g h.2]
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .table _ _ _, _ => rfl

/-- **Anchored turn slots over one table are anchored over a second table agreeing at the table nodes.** -/
theorem anchoredCL_congr_tables (intl : ℕ → Word → Word → List ℕ) (ρ : H) (c : CExpr R₀.signature)
    (h : c.TablesAll (fun l s t => table' l (portWordAt ws s) (portWordAt ws t) =
      table l (portWordAt ws s) (portWordAt ws t)))
    (hA : T.AnchoredCL hreaders code act inProgram outP 𝐗₁ ws (letterCupOf lo hd) couponOutL carries tabC tabF intl ρ c) :
    T.AnchoredCL hreaders code act inProgram outP 𝐗₂ ws (letterCupOf lo hd) couponOutL carries tabC tabF intl ρ c := by
  intro y t t' ht ht' hy hc hc' hi
  have hw := wordCoords_turnCoords_congr_tables lo hd rail table table' ws c h
  rw [hw] at ht ht'
  rw [strandCompatibleCL_congr_tables T hreaders code act inProgram outP lo hd rail table table' ws couponOutL carries tabC
    tabF c h] at hc hc'
  rw [internalIdx_congr_tables lo hd rail table table' ws intl c h] at hi
  exact hA y t t' ht ht' hy hc hc' hi

end Tables

section Carries

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries carries' : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

/-- The reads of an occurrence agree for two carrying tests agreeing at the occurrence. -/
theorem occRead_congr_carries {f : CExpr R₀.signature} (g : CExpr R₀.signature)
    (h : f.OccsAll fun k => carries' k = carries k) :
    (occReadNode carries' f g || occReadLeg carries' f g) = (occReadNode carries f g || occReadLeg carries f g) := by
  cases f with
  | occ k =>
      have hk : carries' k = carries k := h
      unfold occReadNode occReadLeg
      split <;> split <;> simp_all
  | _ => simp [occReadNode, occReadLeg]

/-- **The strand compatibility for two carrying tests agreeing at the occurrences is the same.** -/
theorem strandCompatibleCL_congr_carries : ∀ (c : CExpr R₀.signature),
    c.OccsAll (fun k => carries' k = carries k) →
    ∀ (ρ : H) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
      T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries' tabC tabF ρ c y t σ ↔
        T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t σ
  | .comp f g, h, ρ, y, t, σ => by
      simp only [LiftedLetters.StrandCompatibleCL, occRead_congr_carries carries carries' g h.1,
        strandCompatibleCL_congr_carries f h.1, strandCompatibleCL_congr_carries g h.2]
  | .tensor f g, h, ρ, y, t, σ => by
      simp only [LiftedLetters.StrandCompatibleCL, strandCompatibleCL_congr_carries f h.1,
        strandCompatibleCL_congr_carries g h.2]
  | .occ _, _, _, _, _, _ => Iff.rfl
  | .read _, _, _, _, _, _ => Iff.rfl
  | .select _, _, _, _, _, _ => Iff.rfl
  | .identity _, _, _, _, _, _ => Iff.rfl
  | .cup _, _, _, _, _, _ => Iff.rfl
  | .cap _, _, _, _, _, _ => Iff.rfl
  | .table _ _ _, _, _, _, _, _ => Iff.rfl

/-- **Anchored turn slots for one carrying test are anchored for a second agreeing at the occurrences.** -/
theorem anchoredCL_congr_carries (intl : ℕ → Word → Word → List ℕ) (ρ : H) (c : CExpr R₀.signature)
    (h : c.OccsAll fun k => carries' k = carries k)
    (hA : T.AnchoredCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF intl ρ c) :
    T.AnchoredCL hreaders code act inProgram outP X ws letterCup couponOutL carries' tabC tabF intl ρ c := by
  intro y t t' ht ht' hy hc hc' hi
  rw [strandCompatibleCL_congr_carries T hreaders code act inProgram outP X ws letterCup couponOutL carries carries' tabC
    tabF c h] at hc hc'
  exact hA y t t' ht ht' hy hc hc' hi

end Carries

end SymPlGH.Record.Direct
