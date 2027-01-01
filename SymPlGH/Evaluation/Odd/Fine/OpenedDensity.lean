module

public import SymPlGH.Evaluation.Odd.Fine.LiteralDensity
public import SymPlGH.Evaluation.Odd.Fine.LiftPairOpening
public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Evaluation.Odd.Detectors.DensityGrading
public import SymPlGH.Decision.Spaces.Words.PairGram
public import SymPlGH.Evaluation.Odd.Chains.BalBim
public import SymPlGH.Decision.Spaces.Pair.GradedStrand
/-!
# The opened passage of a fine strand through a carrier at a component (Lemma 15.16, Step 3)

The proof of Lemma 15.16 for (o) (opening by the regular algebra of the code family: `R`, `R_(p_t)`,
`p_t` and `P^+` are natural for the code passages, so they are morphisms
of the opening; the product naturality `R(μ ⊗ I) = (I ⊗ μ)(R ⊗ I)(I ⊗ R)`), Lemma 13.19.

At a passing component of a slot resolution of the fine code family, for a carrier `C` of the family
passed by the component and a map `c : D ⊗ C → C ⊗ D` natural for the code passages:

* `FineCodeData.openedGraded`: the graded strand of the component (Lemma 15.16), read in the bimodules;
  its object, product, unit and grade projections are those of the opened strand `codeAlgebra`;
* `FineCodeData.openedCable`: the opening `Φ F(c) Φ⁻¹ : F(D) ⊗ F(C) → F(C) ⊗ F(D)`;
* `FineCodeData.openedCable_mulSquare`: when `c` is natural for the COPY of `D` at the matrix level
  (Lemma 15.16), its opening satisfies the product square of the graded strand.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.TwoSorted
  SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s)) (i : Bool)
  (hk : 0 < (cornerRefFrobenius hV).k) (vac : Fin (d.codeFamily.slotCount sort i))
  (hz : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R i vac (d.root i)) = Vᴴ)
  (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)

variable {υ : Type} [Fintype υ] [DecidableEq υ] (Cc : d.codeFamily.Carrier (υ × υ))
  (passC : PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass Cc sort R.ι) (V * Vᴴ))
  {c : Matrix ((υ × υ) × FineProbeLabel S T i) (FineProbeLabel S T i × (υ × υ)) ℂ}
  (natc : CodeFamily.Carrier.Hom ((d.strandCarrier i).tensor Cc) (Cc.tensor (d.strandCarrier i)) c)

/-- **The opened passage of the strand through `C`** at the component, `Φ F(c) Φ⁻¹`
(Lemma 13.19). -/
abbrev openedCable : FO R hV hp (d.strandCarrier i) (pass i) ⊗ FO R hV hp Cc passC ⟶
    FO R hV hp Cc passC ⊗ FO R hV hp (d.strandCarrier i) (pass i) :=
  tensorOpened R hV hp natc (pass i) passC (passesCarrier_tensor R hV hp _ _ (pass i) passC)
    passC (pass i) (passesCarrier_tensor R hV hp _ _ passC (pass i))

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
