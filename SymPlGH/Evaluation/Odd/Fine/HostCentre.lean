module

public import SymPlGH.Evaluation.Odd.Fine.HostStandard
public import SymPlGH.Evaluation.Odd.Fine.PassingScalar

@[expose] public section

attribute [local simp] Function.swap

/-!
# The centre of the fine host at a minimal passing component (Lemma 15.16, Lemma 15.17, Lemma 15.16)

Lemma 15.16, Lemma 15.17 (at the common reference with the
middle `K := z_c R` one column survives), Lemma 15.16 (the passing components of
the reference: central projections passing every word, of which a minimal one is the coefficient of the
opening).

The flat host has trivial centre once its central elements are images of the reference
(`GradedHost.FlatCornerCentral`, the column statement of Lemma 15.16): such an image `l(x) 1_H` acts on the
host on both sides as `x` (`GradedHost.left_eq_right_of_central`), and then

* `CutStrands.strands_left_eq_right`: `x` acts equally on both sides of each strand, because each strand
  embeds in the host through the unit of the other one (`R ≅ R ⊗ 1 → R ⊗ L`, `L ≅ 1 ⊗ L → R ⊗ L`),
  an isometry up to the nonzero Gram of that unit (`left_eq_right_of_embed`);
* `OpenedLetterData.commute_of_passes`: a corner element acting equally on both sides of a nonempty
  opened letter is central in the corner;
* a central element of the corner passing every strand is a scalar at a minimal passing component
  (`corner_scalar_of_passes`, PassingScalar: its spectral projections lift to passing projections of the
  reference below `V Vᴴ`, hence are `0` or `1`).

`FineCodeData.cutStrands_flatSimple`: at the fine data the flat host has trivial centre, from
`FlatCornerCentral` alone; `FineCodeData.cutComponentOfCentral` is the cut component with its chart from
that one input.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.CopyPartition SymPlGH.Algebra.SuperStar SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Symmetric
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

/-! ### Central elements of the flat host coming from the reference -/

section Central

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

variable (Hs : GradedHost (BalObj.monoidalDagger A) Γ) (laws : Hs.FrobeniusLaws)

end Central

/-! ### Each strand embeds in the host through the unit of the other -/

section Embed

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F}

end Embed

/-! ### Corner elements passing the strands at a minimal passing component -/

section Corner

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedLetterData

variable (D : OpenedLetterData laws std hV hp)

end OpenedLetterData

end Corner

/-! ### The fine host at a component -/

section Fine

open SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))
  (hk : 0 < (cornerRefFrobenius hV).k)
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))

end FineCodeData

end Fine

end SymPlGH.Evaluation.Odd.Fine
