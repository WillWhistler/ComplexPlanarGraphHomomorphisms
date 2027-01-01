module

public import SymPlGH.Decision.Compile.Bal.DetectorBranchE
public import SymPlGH.Decision.Spaces.Pair.CornerSum

/-!
# The bounded pair theorem at a sum of corners, over the full reference

Section 44 (the pair theorem is used over the resulting sum of corners), Theorem 43.9 (reassembled over the
components), Theorem 45.2.

`PairShapeDataBEsum pnorm bnd` is `PairShapeDataBE` for a separated finite family of corners (`CornerSep`): a pair setup
of the corner of each unit `o_κ` over the same central letters and chains, with the uncut pair data and self-dual
chains, the restricted words and central letters of every corner bounded as in Theorem 43.9, at most `k` corners, and a
realization of the symmetric ranges of the sum of the units over the reference of the whole category. Its conclusion:
every chain restricted to each corner is unitarily a restricted remainder of that corner, and for every choice of
declared slots and generators of the whole category a skeleton at the alphabet of the sum (`sumRem`, `sumLetter`)
with its facts, whose extensions within the budget have norm at most `pnorm` and a model in the realized category.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Compile SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language SymPlGH.Decision.Branch

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-- **Bounded sharp shapes at a sum of corners, over the full reference** (Sections 43 and 44; Theorem 45.2):
for a separated finite family of unit projections `o` with a pair setup `U κ` of the corner of each
`o_κ` over the same central letters `Zl` (each commuting with `o_κ`) and chains `Pc` with uncut pair data and
self-dualities, every restricted word `o_κ P_w o_κ` realized with at most `p^|w| k` coordinates and every restricted
central letter with at most `p³`, at most `k` corners, and a realization `G` of the symmetric ranges of the sum of the
units: every chain restricted to each corner is unitarily a restricted remainder of that corner, and the conclusion of
`PairShapeDataBE` holds at the alphabet of the sum — the letters `sumLetter` and the remainders `sumRem`, orthogonal
sums over the corners of the flattened letters and restricted remainders of the corners. -/
def PairShapeDataBEsum (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) : Prop :=
  ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
    {ι : Type} [Fintype ι] (o : ι → (𝟙_ C ⟶ 𝟙_ C)) [∀ κ, Fact (UnitProj d (o κ))] (hsep : CornerSep o)
    (_ : ∀ X : C, d.toComplexDagger.RowState X) (_ : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (sums : HasOrthSums d)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor (symDagger d (oSum o)) F)
    {Λ : Type} {Zl : Λ → TargetRanges d}
    (_ : ∀ κ l, lact (unitK d (o κ)) (Zl l) = ract (unitK d (o κ)) (Zl l))
    (U : ∀ κ, PairSetup (Corner.dagger (d := d) (o := o κ)) (fun l => cmp (o κ) (Zl l)))
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ)
    (Pc : Γ → TargetRanges d) (_ : PairData (DaggerKaroubi.monoidalDagger d) Pc (fun p => Zl (lt p)))
    (_ : ∀ p, ExactPairing (Pc p) (Pc p)) (n p k : ℕ),
    Fintype.card Γ ≤ n → F.k ≤ k → k ≤ p → Fintype.card ι ≤ k →
    (∀ κ (w : List Γ), Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (listObj Pc w)))).bim.ι ≤
      p ^ w.length * k) →
    (∀ κ (l : Λ), Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl l)))).bim.ι ≤ p ^ 3) →
      (∀ κ q, ∃ (i : Finset Γ × Bool) (w : incl (Corner.dagger (d := d) (o := o κ)) (cmp (o κ) (Pc q)) ⟶
          (U κ).remObjO lt (corner_has_orth_sums sums) Pc i),
        IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ))) w) ∧
      ∀ (dG cnt litN extraN : ℕ) (hs : List DSlot)
        (Gs : List (Σ X Y : Word (Bool ⊕ (Finset Γ × Bool)),
          real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) X ⟶
            real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) Y)),
        (∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) → hs.length + Gs.length ≤ cnt →
        (∀ h ∈ hs, h.Within dG litN) →
        ∃ (s₀ : Shape) (A₀ : ℕ → FM),
          SkelFacts G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) id_zeroRangeOf
            (n, p, k, dG, cnt, litN, extraN) bnd hs Gs s₀ A₀ ∧
          ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
            tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ extraN →
            tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pnorm (n, p, k, dG, cnt, litN, extraN) ∧
            SkelModel G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) id_zeroRangeOf
              (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl)

end SymPlGH.Decision.Compile.Bal
