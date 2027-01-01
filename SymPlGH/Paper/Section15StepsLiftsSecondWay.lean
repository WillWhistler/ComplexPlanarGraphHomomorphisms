module

public import SymPlGH.Paper.Section15StepsLiftsPassesOn
public import SymPlGH.Paper.Section15StepsLiftsPassing
public import SymPlGH.Paper.Section15StepsLiftsPadConj

/-!
# Section 15.11, Lemma 15.48 ((10d)): the second way of passing one wire

Pad at the place `c` of a lift `X^♮`, and let `Y^♮` be lifted at `c'`, with a realisation `ρ_Y` into `𝒩 ⊗ T_Y`.
The wire `Z = (Y^♮)⁺ = M ⊗_𝒩 Y^♮ ⊗_𝒩 H` is a part of the padded string `T_Y⁺` by the realised padding
`ρ_Y⁺ = C (1 ⊗ ρ_Y ⊗ 1)`, `C` the concatenation `M ⊗ (𝒩 ⊗ T_Y) ⊗ H → T_Y⁺`. For the lift `P` at `c` of a single
wire `D`, with a realisation `ρ_P`, the padding of `u_{Y,P}⁻¹ = u_{Y,P}^*` (Lemma 15.47) is a passage
`c^Z_D : D ⊗ Z → Z ⊗ D` of `D` through `Z`, the *second way*; realised in `T_Y⁺` it is
`ν_Y⁻¹ (ρ_Y⁺ ⊗ 1) c^Z_D (1 ⊗ ρ_Y⁺*)`, a passage on the range of `Q_Z = ν_Y⁻¹ ρ_Y⁺ Π_Z ρ_Y⁺*`, `Π_Z` the projection onto
`Z` (the legs at `c` and the two products over `𝒩`).

* `realPad`: `ρ⁺ = C (1 ⊗ ρ ⊗ 1)`.
* `zProj`: the projection `Π_Z` of `M ⊗ Y^♮ ⊗ H` onto `M ⊗_𝒩 Y^♮ ⊗_𝒩 H`, cut by the legs.
* `zLegs`, `zRange`: the legs `M ⊗ 1 ⊗ H`, and `Q_Z = ν⁻¹ ρ⁺ (M ⊗ 1 ⊗ H) ρ⁺* = ν⁻¹ ρ⁺ Π_Z ρ⁺*`.
* `letterEquiv`: the coordinates of the string of one letter.
* `secondPassZ`: `c^Z_D`, the padding of `u_{Y,P}^*` read on `D ⊗ Z`.
* `secondPass`: `ν⁻¹ (ρ⁺ ⊗ 1) c^Z_D (1 ⊗ ρ⁺*)`, the second way realised in `T_Y⁺`.
* `zSeed`, `secondSeed`: `𝔱 = u_Y⁺(u_E)` in `Z`, and `ρ⁺ 𝔱` in `T_Y⁺`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} (sort : Fin N → Bool)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

/-- **The realised padding** `ρ⁺ = C (1 ⊗ ρ ⊗ 1) : M ⊗ L ⊗ H → T⁺` of a map `ρ : L → 𝒩 ⊗ T`. -/
def realPad {L : Type} [Fintype L] [DecidableEq L] (T : List Bool) (ρ : Matrix (G × strType q T) L ℂ) :
    Matrix (G × strType q (padded T)) ((Gm × L) × Gh) ℂ :=
  padConc (shoreKindCharts M) sort T * (((1 : Matrix Gm Gm ℂ) ⊗ₖ ρ) ⊗ₖ (1 : Matrix Gh Gh ℂ))

/-- **The projection `Π_Z` onto `Z = M ⊗_𝒩 Y^♮ ⊗_𝒩 H`** of a bimodule wire `L`, cut by the legs `M = l(p_c)(𝒩 ⊗ V)`
and `H = r(p_c)(𝒩 ⊗ Vᵛ)` at the place. -/
def zProj (pc : G → ℂ) {L : Type} [Fintype L] [DecidableEq L]
    (B : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) L) :
    Matrix ((Gm × L) × Gh) ((Gm × L) × Gh) ℂ :=
  ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) *
    (balanceWith sort (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true])) B.l ⊗ₖ
      (1 : Matrix Gh Gh ℂ)) *
    (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort B.r (adjLeft (Y := strType q [false]) (shoreFamily M) sort)).submatrix
      (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))

/-- **The legs `M ⊗ 1 ⊗ H` at the place**, `l(p_c) ⊗ 1 ⊗ r(p_c)` on `(𝒩 ⊗ V) ⊗ L ⊗ (𝒩 ⊗ Vᵛ)`. -/
def zLegs (pc : G → ℂ) (L : Type) [Fintype L] [DecidableEq L] : Matrix ((Gm × L) × Gh) ((Gm × L) × Gh) ℂ :=
  (legMs (q := q) sort pc ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc

/-- **The range `Q_Z = ν⁻¹ ρ⁺ (M ⊗ 1 ⊗ H) ρ⁺*` of the wire `Z` in the padded string**; `ρ⁺` vanishes off the two
products over `𝒩`, so this is `ν⁻¹ ρ⁺ Π_Z ρ⁺*`. -/
def zRange (pc : G → ℂ) {L : Type} [Fintype L] [DecidableEq L]
    (B : BimoduleWire ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) L) (T : List Bool)
    (ρ : Matrix (G × strType q T) L ℂ) (ν : ℝ) :
    Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ :=
  ((ν : ℂ)⁻¹) • (realPad M sort T ρ * zLegs M sort pc L * (realPad M sort T ρ)ᴴ)

variable {M sort}

/-- The coordinates of the string of one letter of the side `b`. -/
def letterEquiv (b : Bool) : stringWire d [(b, false)] ≃ fineWire d b :=
  (stringWireCons d (b, false) []).trans (Equiv.prodPUnit _)

variable {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {Yo : Type} [Fintype Yo] [DecidableEq Yo]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **The second way, on `Z`**: the padding at `c` of `u_{Y,P}^* : P ⊗_𝒩 Y^♮ → Y^♮ ⊗_𝒩 P`,
`c^Z_D = (1 ⊗ 1 ⊗ ψ_P)(1 ⊗ u_{Y,P}^* ⊗ 1)(φ_P ⊗ 1 ⊗ 1) : D ⊗ M ⊗ Y^♮ ⊗ H → M ⊗ Y^♮ ⊗ H ⊗ D`, for the lift `P` at `c`
of the single wire `D` of the side `b` with the realisation `ρ_P`. -/
def secondPassZ (Y : PlaceLift (pc := pc') Yo cY) (b : Bool) (Pw : LiftedString (FP := FP) [(b, false)])
    (ρP : Matrix (G × strType q (realPow 1)) Pw.Λ.L ℂ) (νP : ℝ) :
    Matrix (((Gm × Y.Λ.L) × Gh) × fineWire d b) (fineWire d b × ((Gm × Y.Λ.L) × Gh)) ℂ :=
  (padA2 (Mt := Gm) (Ut := Y.Λ.L) Pw.Λ.ψ * padA3 (Mt := Gm) (Ht := Gh) (liftCross Y Pw 1 ρP νP)ᴴ *
      padA4 (Ut := Y.Λ.L) (Ht := Gh) Pw.Λ.φ).submatrix
    (fun p => (p.1, (letterEquiv b).symm p.2)) (fun p => ((letterEquiv b).symm p.1, p.2))

/-- **The second way, realised in the padded string `T_Y⁺`**: `ν_Y⁻¹ (ρ_Y⁺ ⊗ 1) c^Z_D (1 ⊗ ρ_Y⁺*)`. -/
def secondPass (Y : PlaceLift (pc := pc') Yo cY) (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ)
    (b : Bool) (Pw : LiftedString (FP := FP) [(b, false)]) (ρP : Matrix (G × strType q (realPow 1)) Pw.Λ.L ℂ)
    (νP : ℝ) :
    Matrix ((G × strType q (padded (realPow n))) × fineWire d b) (fineWire d b × (G × strType q (padded (realPow n)))) ℂ :=
  ((ν : ℂ)⁻¹) • ((realPad M sort (realPow n) ρ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
    secondPassZ Y b Pw ρP νP * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ (realPad M sort (realPow n) ρ)ᴴ))

/-- **The transparent vector `𝔱 = u_Y⁺(u_E)` of `Z`**: the lifted unit `u_Y` of `Y`, padded, applied to the unit
`u_E` of the host. -/
def zSeed (Y : PlaceLift (pc := pc') Yo cY) (u : Matrix Y.Λ.L G ℂ) : (Gm × Y.Λ.L) × Gh → ℂ :=
  ((((1 : Matrix Gm Gm ℂ) ⊗ₖ (u * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
    (padConc (shoreKindCharts M) sort [])ᴴ) *ᵥ hostUnit M sort pc

/-- **The transparent vector realised in `T_Y⁺`**: `ρ_Y⁺ 𝔱`. -/
def secondSeed (Y : PlaceLift (pc := pc') Yo cY) (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ)
    (u : Matrix Y.Λ.L G ℂ) : G × strType q (padded (realPow n)) → ℂ :=
  realPad M sort (realPow n) ρ *ᵥ zSeed (pc := pc) Y u

end SymPlGH.Paper.Section15Steps
