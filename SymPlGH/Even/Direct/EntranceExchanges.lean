module

public import SymPlGH.Even.Direct.EntranceCodes
public import SymPlGH.Problem.Native.NativeOriginalThreeCodeBank
public import SymPlGH.Problem.Native.NativeExchangeBraid
public import SymPlGH.Even.Record.ExchangeFamily

/-!
# The placed exchanges of the three codes of an even datum

Lemma 14.24 (the family D_R, Q_L, Q_R opens), Corollary 13.8 and Theorem 13.16. The three codes
`Q_R`, `Q_L`, `D_R` on their charts carry a
placed exchange for every ordered pair: the self exchanges are those of the three regular bank factors of the
record frame (involutions fixing the copied diagonal), the mixed exchanges `Q_R → Q_L`, `Q_R → D_R`,
`Q_L → D_R` are the three mixed exchanges of the frame, and the opposite exchanges are their reflected
rectangles (`NativeProbeExchange.inverse`), with the adjoint matrices.

* `NativeProbeExchange.recast`: a placed exchange read on literally equal words and charts.
* `exists_entranceExchanges`: the nine exchanges, opposite exchanges adjoint, self exchanges fixing the
  copied diagonal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle
open scoped Matrix

section Recast

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- A placed exchange read on literally equal words and charts of equal lengths. -/
def NativeProbeExchange.recast {a b a' b' : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
    {u' : Fin a' → Bool} {v' : Fin b' → Bool}
    {J : Matrix (Fin a → Fin l ⊕ Fin r) X ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) Y ℂ}
    {J' : Matrix (Fin a' → Fin l ⊕ Fin r) X ℂ} {K' : Matrix (Fin b' → Fin l ⊕ Fin r) Y ℂ}
    (ha : a = a') (hb : b = b') (hu : HEq u u') (hv : HEq v v') (hJ : HEq J J') (hK : HEq K K')
    (G : NativeProbeExchange R emb u v J K) : NativeProbeExchange R emb u' v' J' K' := by
  subst ha hb
  cases hu
  cases hv
  cases hJ
  cases hK
  exact G

/-- Recasting a probe exchange along equalities of its data keeps the exchange. -/
theorem NativeProbeExchange.recast_exchange {a b a' b' : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
    {u' : Fin a' → Bool} {v' : Fin b' → Bool}
    {J : Matrix (Fin a → Fin l ⊕ Fin r) X ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) Y ℂ}
    {J' : Matrix (Fin a' → Fin l ⊕ Fin r) X ℂ} {K' : Matrix (Fin b' → Fin l ⊕ Fin r) Y ℂ}
    (ha : a = a') (hb : b = b') (hu : HEq u u') (hv : HEq v v') (hJ : HEq J J') (hK : HEq K K')
    (G : NativeProbeExchange R emb u v J K) :
    (NativeProbeExchange.recast ha hb hu hv hJ hK G).exchange = G.exchange := by
  subst ha hb
  cases hu
  cases hv
  cases hJ
  cases hK
  rfl

end Recast

/-- A self exchange read in pair coordinates: self-adjoint and fixing the copied diagonal, from the seed
laws of a regular bank factor. -/
theorem seedExchange_laws {C : Type} [Fintype C] [DecidableEq C] (T : Matrix (C × C) (C × C) ℂ)
    (S : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (read : T.submatrix (twoCodeIndex C) (twoCodeIndex C) = S)
    (adjoint : Sᴴ = S) (fixed : ∀ c x, S x (fun _ => c) = if x = (fun _ => c) then 1 else 0) :
    Tᴴ = T ∧ T * copyMatrix C = copyMatrix C := by
  have back : T = S.submatrix (twoCodeIndex C).symm (twoCodeIndex C).symm := by
    rw [← read]
    ext x y
    simp
  constructor
  · rw [back, Matrix.conjTranspose_submatrix, adjoint]
  · ext ⟨i, j⟩ c
    rw [Matrix.mul_apply, back]
    simp only [Matrix.submatrix_apply, copyMatrix]
    rw [Finset.sum_eq_single (c, c)]
    · simp only [and_self, ↓reduceIte, mul_one]
      have hc : (twoCodeIndex C).symm (c, c) = fun _ => c := by
        funext k
        fin_cases k <;> rfl
      rw [hc, fixed c]
      by_cases e : i = c ∧ j = c
      · obtain ⟨rfl, rfl⟩ := e
        simp [hc]
      · have ne : (twoCodeIndex C).symm (i, j) ≠ fun _ => c := by
          intro h
          apply e
          have h0 := congrFun h 0
          have h1 := congrFun h 1
          exact ⟨h0, h1⟩
        simp [ne, e]
    · intro p _ hp
      have : ¬(p.1 = c ∧ p.2 = c) := fun h => hp (Prod.ext h.1 h.2)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h

section Datum

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

include DL in
/-- The entrance code type is nonempty. -/
theorem entranceCodeType_nonempty (c : EntranceCode) :
    Nonempty (EntranceCodeType D (L := L) (T := T) DR c) := by
  cases c
  · exact ⟨DR.root⟩
  · exact ⟨DL.root⟩
  · exact ⟨SymPlGH.Envelope.fieldReaderClass _ (Classical.arbitrary _)⟩

/-- **The exchange family of the three codes** (for Lemma 14.24): the codes `Q_R`, `Q_L`, `D_R` with
their words, charts, placed COPY and identity (from probe placements of the codes) and the placed
exchanges `ex`, opposite exchanges adjoint and self exchanges fixing the copied diagonal. -/
def entranceExchangeFamily
    (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
    (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
    (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
      copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
    {I : Type} [Fintype I] [DecidableEq I] {side : Bool} {colour : I ↪ Fin q ⊕ Fin q}
    (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side
      (entranceCodeWord c) (entranceCodeChart D DL DR C c))) :
    SymPlGH.Even.Record.ExchangeFamily D.residuePalette EntranceCode where
  X := EntranceCodeType D (L := L) (T := T) DR
  nonempty := entranceCodeType_nonempty D DL DR
  len := entranceCodeLength
  word := entranceCodeWord
  chart := entranceCodeChart D DL DR C
  isometry := entranceCodeChart_isometry D DL DR C
  copy c := by
    obtain ⟨U⟩ := probes c
    exact ⟨U.copy.castWordsAndCurrents rfl rfl rfl (fin_append_zero _ _).symm, U.copyScale, U.copyLive,
      by rw [table_castWordsAndCurrents, U.copyRead]⟩
  wire c := by
    obtain ⟨U⟩ := probes c
    exact ⟨U.identity, U.identityScale, U.identityLive, by rw [U.identityRead, Matrix.mul_one]⟩
  exchange := ex
  opposite := opposite
  fixesCopy := fixes

end Datum

end SymPlGH.Record.Direct
