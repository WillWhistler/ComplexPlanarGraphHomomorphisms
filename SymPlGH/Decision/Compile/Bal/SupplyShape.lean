module

public import SymPlGH.Decision.Compile.Bal.SkelSupply
public import SymPlGH.Decision.Compile.Bal.PosSearch

/-!
# A passing shape from bounded sharp shapes and the listed data of a branch

See Theorem 45.2. At finite type at least one shape passes, by completeness, with the bounds of
Theorem 43.9 and Lemma 43.8 and
Section 43.

The bounded pair theorem gives, at a realized category, the letters `D` and remainders `R` of the sharp data and,
for every choice of declared slots and generators within the integers, a skeleton with its facts whose
extensions within the budget have bounded norm and a model in the realized category. The data a branch lists
there (`SkelSupply`) choose the declared slots and generators and, at every skeleton, the appended slots and
identities that make the completed shape valid with true literals, identities and linear tests. Together they
give a shape of bounded norm whose completion is valid and whose sentence holds at every environment
(`shape_of_supply`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open SymPlGH.Decision.Compile SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-- **A passing shape from bounded sharp shapes and the listed data** (Theorem 45.2, Theorem 43.9 and Lemma 43.8):
skeletons with their facts, of bounded norm under every extension within the budget and with a model in the
realized category, together with the data a branch lists on every such skeleton (`SkelSupply`), give a shape of
norm at most `pnorm prm` whose completion is valid and whose sentence holds at every environment of `Env`. -/
theorem shape_of_supply {E : Type u} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear ℂ E]
    [MonoidalPreadditive E] [MonoidalLinear ℂ E] {d : MonoidalDagger E}
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) (prm : PairInts)
    {D : Bool → TargetRanges d} {κ : Type} (hκ : Fintype κ) {Rm : κ → TargetRanges d}
    (hall : ∀ (dG cnt litN extraN : ℕ) (hs : List DSlot)
      (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl Rm D) X ⟶ real (gl Rm D) Y)),
      (∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) → hs.length + Gs.length ≤ cnt →
      (∀ h ∈ hs, h.Within dG litN) →
      ∃ (s₀ : Shape) (A₀ : ℕ → FM),
        SkelFacts G.ranges Rm D id_zeroRangeOf (prm.1, prm.2.1, prm.2.2.1, dG, cnt, litN, extraN) bnd hs Gs s₀ A₀ ∧
        ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
          tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ extraN →
          tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pnorm (prm.1, prm.2.1, prm.2.2.1, dG, cnt, litN, extraN) ∧
          SkelModel G.ranges Rm D id_zeroRangeOf (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl))
    (valid : Shape → Bool) (tests : Shape → List TestSpec) (Env : List ℝ → Prop)
    (hsup : SkelSupply G.ranges Rm D id_zeroRangeOf prm bnd valid tests Env) :
    ∃ s₀ : Shape, tyNorm Prog.shapeT s₀ ≤ pnorm prm ∧ valid s₀.fillUniv = true ∧
      ∀ L, Env L → (s₀.fillUniv.compileV (tests s₀.fillUniv)).Holds (envOf L) := by
  obtain ⟨hd, Gs, hw, hc, hh, hsk⟩ := hsup
  obtain ⟨s₀, A₀, hF, hext⟩ := hall _ _ _ _ hd Gs hw hc hh
  obtain ⟨tl, extra, hbt, hsz, hv, hLits, hExtra, hR⟩ := hsk s₀ A₀ hF
  obtain ⟨hnorm, hbx, ha, hsym, Mo, Da, hD, hch, hT⟩ := hext tl extra hbt hsz
  exact ⟨s₀.extend tl extra, hnorm, hv, fun L hL =>
    Shape.compileV_of_listed _ _ L hbx (hLits L hL) hExtra ha hsym Mo hD hch
      (replicaAt_of_repSem G.ranges Rm D id_zeroRangeOf Mo hT hR)⟩

end SymPlGH.Decision.Compile.Bal
