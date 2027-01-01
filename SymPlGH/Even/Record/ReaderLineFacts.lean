module

public import SymPlGH.Even.Record.MoritaLinesEven

/-!
# Readers of rank one with carried readers of rank one

See Section 13.

`ReaderLineFacts P s ρ`: the fibres `ρ_x` of a reader of the carrier `P` by the code `s` have rank at
most one, and its carried fibres `E'_x = ∑_y B_(x y) ρ_y` through the passage of `s` are idempotents
of rank at most one. `exists_even_moritaLines_of_facts` is `exists_even_moritaLines` with the line
letters given by these facts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
open scoped Matrix

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The letter facts of a two-sided reader of rank one** (Lemma 13.23). -/
def ReaderLineFacts {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (s : σ) (ρ : F.Reader P s) :
    Prop :=
  (∀ x, (ρ.proj x).rank ≤ 1) ∧
    (∀ x, ComplexRecordData.carriedFibre (P.pass s) ρ.proj x * ComplexRecordData.carriedFibre (P.pass s) ρ.proj x =
      ComplexRecordData.carriedFibre (P.pass s) ρ.proj x) ∧
    ∀ x, (ComplexRecordData.carriedFibre (P.pass s) ρ.proj x).rank ≤ 1

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
  (letters : ℕ) (oldDim : Fin letters → ℕ) (carrier : ∀ x, F.Carrier (Fin (oldDim x)))
  (dual : Fin letters → Fin letters)

/-- **The even record datum with its Morita lines** (Lemma 13.23): the letters `isLine` whose readers
satisfy the letter facts (`W`, `Wᵛ`, the currents and pads of the banks, Lemma 13.23) are the lines. -/
theorem exists_even_moritaLines_of_facts (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (p : ∀ s, F.X s) (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
    (rd : ∀ a, F.Reader (carrier a) (I.letterSort a))
    (laws : (evenActionData R letters oldDim carrier dual I rd).Laws)
    (alg : ∀ z ∈ (evenActionData R letters oldDim carrier dual I rd).entries, IsAlgebraic ℚ z)
    (isLine : Fin letters → Prop)
    (facts : ∀ a, isLine a → ReaderLineFacts (carrier a) (I.letterSort a) (rd a))
    (Fld : PlanarCounting.Statement.ExactFieldPresentation) (S : Finset ℂ)
    (algS : ∀ z ∈ S, IsAlgebraic ℚ z) :
    ∃ (L : PlanarCounting.Statement.ExactFieldPresentation) (φ : Fld.K →ₐ[ℚ] L.K) (f : ℂ → L.K)
      (conj : L.K →+* L.K),
      (∀ x, L.complexEmbedding (φ x) = Fld.complexEmbedding x) ∧
      (∀ z ∈ (evenActionData R letters oldDim carrier dual I rd).entries, L.complexEmbedding (f z) = z) ∧
      (∀ z ∈ S, L.complexEmbedding (f z) = z) ∧
      ∃ rlaws : ((evenActionData R letters oldDim carrier dual I rd).lift L f conj).Laws,
        ∃ ML : MoritaLines ((evenActionData R letters oldDim carrier dual I rd).lift L f conj) rlaws,
          ML.isLine = isLine :=
  exists_even_moritaLines R letters oldDim carrier dual full p I rd laws alg isLine
    (fun a ha => (facts a ha).1) (fun a ha => (facts a ha).2.1) (fun a ha => (facts a ha).2.2) Fld S algS

end SymPlGH.Even.Record
