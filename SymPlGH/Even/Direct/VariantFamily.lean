module

public import SymPlGH.Even.Direct.ClassVariants
public import SymPlGH.Even.Direct.EntranceExchanges

/-!
# The local code family with copies of the class code

See Lemma 14.24 (one copy `D_v` of `D` for each label, the crossing `S_D` for every pair `D_v, D_w`,
the same `r_(D,s)` for `D_v, Q_s` for every `v`, and the crossings of `Q` kept): the local family is
indexed by two pointed labels and a finite type of variants over `.classCode`, with the fields of the exchange family
pulled back along the forgetful function and no injectivity hypothesis.

* `ExchangeFamily.comap`: a family of placed exchanges pulled back along any function of the index types; the
  words, charts, COPY, identities and exchanges are those of the images, so every code-level member of the
  family is a member of the pulled-back family.
* `LocalCode V`: the variants `V` and the two pointed codes; `LocalCode.forget` sends a variant to the class code.
* `variantFamily`: the entrance exchange family pulled back to the local codes of the class variants.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Record

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {σ τ : Type} [Fintype σ] [DecidableEq σ]
  [Fintype τ] [DecidableEq τ]

/-- **A family of placed exchanges pulled back along a function of the index types** (for Lemma 14.32): every
index carries the code of its image, with the same word, chart, COPY, identity and exchanges. -/
def ExchangeFamily.comap (E : ExchangeFamily R σ) (f : τ → σ) : ExchangeFamily R τ where
  X t := E.X (f t)
  len t := E.len (f t)
  word t := E.word (f t)
  chart t := E.chart (f t)
  isometry t := E.isometry (f t)
  copy t := E.copy (f t)
  wire t := E.wire (f t)
  exchange s t := E.exchange (f s) (f t)
  opposite s t := E.opposite (f s) (f t)
  fixesCopy t := E.fixesCopy (f t)

end SymPlGH.Even.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
open scoped Matrix

/-- **The local codes** (for Lemma 14.24): the variants of the class code and the two pointed codes
`Q_L` (`false`) and `Q_R` (`true`). -/
abbrev LocalCode (V : Type) := V ⊕ Bool

/-- The physical code of a local code: a variant is a copy of the class code. -/
def LocalCode.forget {V : Type} : LocalCode V → EntranceCode
  | .inl _ => .classCode
  | .inr false => .left
  | .inr true => .right

section Family

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
  {V : Type} [Fintype V] [DecidableEq V]

/-- **The local family of the variants** (for Lemma 14.24): the entrance exchange family pulled back to the
local codes, one copy of the class code for each variant. -/
abbrev variantFamily : ExchangeFamily D.residuePalette (LocalCode V) :=
  (entranceExchangeFamily D DL DR C ex opposite fixes probes).comap LocalCode.forget

end Family

end SymPlGH.Record.Direct
