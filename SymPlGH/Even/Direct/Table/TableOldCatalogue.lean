module

public import SymPlGH.Even.Direct.Table.TableVacua
public import SymPlGH.Even.Direct.Table.TableOldCoupons

/-!
# The old-label catalogue of the replay table of an even datum

See Section 14 and Lemmas 14.13, 14.20 and 14.23.

The old coupons of the table of an even datum, read on the letters of `EvenTableLetters`: for every old label
`x` (a vacuum, a current product, its adjoint, a completed coupon of the catalogue `Cat`) an entry on its word
`oldWord x`, a nonzero multiple of the compression of an actual placed gadget, natural for both strands (the
vacua for the opposite strand only), with the vacuum identities of the products (Section 14).

* `CompletedCoupons`: the completed coupons of the catalogue on their words (Lemma 14.20).
* `EvenTableLetters.OldCatalogue`: the old coupons with their laws.
* `EvenTableLetters.OldCatalogue.CodeNatural`: their naturality for the passages of the codes (Lemma 14.24).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.TwoSorted
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **A coupon is actual on a word** (for Lemma 14.20): a nonzero multiple of the compression, by the
coordinates of the letters, of an actual placed state on the physical word of `V`. -/
def ActualState (V : Word) (e : List ℕ → E.K.K) : Prop :=
  ∃ (G : MarkedRectangularOperator D.residuePalette (wordFine E.fine []).get (wordFine E.fine V).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current []))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V))) (σ : E.K.K),
    σ ≠ 0 ∧ ∀ o, Valid E.dim V o → e o = σ * compress E.ι E.fine E.embed [] V G.table o []

/-- **The completed coupons of the catalogue** (Lemma 14.20): each `c : Cat` on its word (its bent
boundary followed by the dual letters of its two vacuum inputs), an actual state natural for both strands. -/
structure CompletedCoupons (Cat : Type) where
  word : Cat → Word
  entry : Cat → List ℕ → E.K.K
  letters : ∀ c, ∀ a ∈ word c, a.1 ∈ E.oldLetters
  actual : ∀ c, E.ActualState (word c) (entry c)
  natural : ∀ c s, IsNaturalState E.dim q (E.pass s) (word c) (entry c)

variable (St : Bool → Type) [∀ s, Fintype (St s)] (Cat : Type) [Fintype Cat]

/-- **The old-label catalogue** (Lemmas 14.13 and 14.20): the product current of two currents of a
bank, the words of the completed coupons, and an entry on its word for every old label, actual, natural for
both strands (a vacuum for the opposite strand), with `R₁₂(ω₁ ⊗ ω₂) = ω₁₂` and `R₁₂^* ω₁₂ = ω₁ ⊗ ω₂` read on
the flagged vacua. -/
structure OldCatalogue where
  prod : ∀ s, TableBank DL DR s → TableBank DL DR s → TableBank DL DR s
  word : Cat → Word
  entry : TableLabel (TableBank DL DR) St Cat → List ℕ → E.K.K
  letters : ∀ x : TableLabel (TableBank DL DR) St Cat, x.IsOld = true →
    ∀ a ∈ oldWord (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR) prod word x, a.1 ∈ E.oldLetters
  actual : ∀ x : TableLabel (TableBank DL DR) St Cat, x.IsOld = true →
    E.ActualState (oldWord (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR) prod word x) (entry x)
  natural : ∀ x : TableLabel (TableBank DL DR) St Cat, x.IsOld = true → (∀ s, x.isVacuum s = false) → ∀ s,
    IsNaturalState E.dim q (E.pass s) (oldWord (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR)
      prod word x) (entry x)
  vacuumNatural : ∀ s (M : TableBank DL DR s), IsNaturalState E.dim q (E.pass (!s))
    [(bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M, true)] (entry (.vacuum s M))
  productScale : ∀ s, TableBank DL DR s → TableBank DL DR s → E.K.Kˣ
  productVacuum : ∀ s (M₁ M₂ : TableBank DL DR s) n,
    n < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s (prod s M₁ M₂)) →
    ∑ a : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M₁)),
      ∑ b : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M₂)),
        entry (.product s M₁ M₂) [a.val, b.val, n] * (entry (.vacuum s M₁) [a.val] * entry (.vacuum s M₂) [b.val]) =
      (productScale s M₁ M₂ : E.K.K) * entry (.vacuum s (prod s M₁ M₂)) [n]
  productAdjointScale : ∀ s, TableBank DL DR s → TableBank DL DR s → E.K.Kˣ
  productAdjointVacuum : ∀ s (M₁ M₂ : TableBank DL DR s) a b,
    a < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M₁) →
    b < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M₂) →
    ∑ n : Fin (E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s (prod s M₁ M₂))),
        entry (.productAdjoint s M₁ M₂) [n.val, b, a] * entry (.vacuum s (prod s M₁ M₂)) [n.val] =
      (productAdjointScale s M₁ M₂ : E.K.K) * entry (.vacuum s M₁) [a] * entry (.vacuum s M₂) [b]

variable {E St Cat}

/-- **The old coupons are natural for the passages of the codes** (Lemma 14.24). -/
def OldCatalogue.CodeNatural (O : E.OldCatalogue St Cat) : Prop :=
  ∀ x : TableLabel (TableBank DL DR) St Cat, x.IsOld = true → (∀ s, x.isVacuum s = false) → ∀ c,
    IsNaturalState E.dim (E.codeSize c) (E.codePass c)
      (oldWord (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR) O.prod O.word x) (O.entry x)

end EvenTableLetters

end SymPlGH.Record.Direct
