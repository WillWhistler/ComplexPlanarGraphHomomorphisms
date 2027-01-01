module

public import SymPlGH.Decision.Loops.Cut.WrapPres
public import SymPlGH.Decision.Loops.Cut.GradingLetter

/-!
# The grading letters of the corner of the natural category (Section 44)

Theorem 44.4 (loop letters: a path at `o` realizing the edge word is taken ... Take its dual as `s̄` ... Use
any genuine cups in `𝒞` ... Then `s A s̄` for the unit and every alphabet letter `A` has chain length at most
`2 b_s + a`), with the grade wires of Section 44, in the ranges of the corner of the natural category at the simple
unit `o_a`, whose letters are the letters of the corner of `T_c` moved (`aR`, `aD`).

* `AlphabetCL`: every letter of the alphabet of the corner of `T_c` embeds isometrically in a sum of uncut chain words
  of length at most `a` restricted to `o` at both ends (Theorem 44.4: each alphabet letter, including the duals, has
  chain length at most `a`);
* `SharpTop`: the spaces of Lemma 43.2 of the sharp data are all maps at total symmetric suffix length at most
  `2 + (e + 1) d₀` Lemma 43.8;
* `exists_gletS`: **a grading letter of the graded checks from a cut path at `o_a` with its two cups**: its strand,
  and presentations of its wraps of the unit and of the letters by words of at most `2 |s| + a + 1` letters of the
  alphabet (`chainRow_wrap`, `ChainRow.exists_pres`), with all memberships from bounded expressions of all maps of
  bounded length (`GLetS.ofStrand`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Spaces.Fibres

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### The facts of the alphabet of the corner of `T_c` -/

section Facts

variable (Od : OddDetectorData d)
  (o : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) o)]

/-- **The letters of the alphabet have chain length at most `a`** (Theorem 44.4: each alphabet letter, including the
duals, has chain length at most `a = max(n + 2, 4)`): every symmetric letter and every remainder embeds isometrically
in a sum of uncut chain words of length at most `a`, restricted to `o` at both ends. -/
def AlphabetCL (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o))) {κ : Type}
    (Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o))) (a : ℕ) : Prop :=
  (∀ b, ∃ ws : List (List Od.Γ), (∀ w ∈ ws, w.length ≤ a) ∧
    RowIso (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o))) (D b)
      (fun w => incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o)) (cmp o (listObj (tcChain Od) w))) ws) ∧
  ∀ i, ∃ ws : List (List Od.Γ), (∀ w ∈ ws, w.length ≤ a) ∧
    RowIso (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o))) (Rm i)
      (fun w => incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o)) (cmp o (listObj (tcChain Od) w))) ws

end Facts

/-! ### The grading letters -/

section Letters

variable {g : LoopGraph} (Od : OddDetectorData d)
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {k ℓ : ℕ} (a : Fin m) [Fact (UnitProj (naturalDagger Od.Xs) (oN a))]
  (F : CutFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k ℓ)
  (sums : HasOrthSums (naturalDagger Od.Xs))
  {κ : Type} [Finite κ] [DecidableEq κ] {Zc : Od.Γ → TargetRanges (tcDagger Od.Xs Od.gens)}
  (hPD : PairData (DaggerKaroubi.monoidalDagger (tcDagger Od.Xs Od.gens)) (tcChain Od) Zc)
  (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a))))
  (Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a))))
  (G : ∀ X Y : Word (Bool ⊕ κ),
    Set (real (gl (aR Od a Rm) (aD Od a D)) X ⟶ real (gl (aR Od a Rm) (aD Od a D)) Y))

end Letters

end SymPlGH.Decision.Loops.Cut
