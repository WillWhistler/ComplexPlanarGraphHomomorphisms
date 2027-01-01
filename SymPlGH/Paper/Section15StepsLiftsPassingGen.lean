module

public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsPassing

/-!
# Places, realisations and the passage of the lifts through the letters over a variable `K`

The declarations of `Section15StepsLiftsPassing` that depend on the charts of the wires, restated for any charts `K`
over the coarse label wires of the shores (the charts of the shore and those with the legs exchanged, Lemma 15.17(a)),
with the passages `FP T` of the fine classes through the padded strings of `K`. Each name carries the suffix `Gen`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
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
  (M : pair.ShoreMatrices C finite charts) (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} (sort : Fin N → Bool)

local notation "Fo" => shoreFamily M
local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- A realisable central projection of the list algebra. -/
def RealisableCentralProjectionGen (y : CodeFamily.Tup (shoreFamily M) sort → ℂ) : Prop :=
  ListCentral M sort y ∧ CodeFamily.frameProd (shoreFamily M) sort y y = y ∧
    (listLeft (shoreFamily M) sort y)ᴴ = listLeft (shoreFamily M) sort y ∧
    K.Realisable sort [] [] (listLeft (shoreFamily M) sort y ⊗ₖ (1 : Matrix (strType q []) _ ℂ))

variable {M K sort} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}

/-- **Lemma 15.45 ((10a) Places and cups pass every lift).** Let `X` be an object of grade zero, lifted at
the place `c`. Every realisable central projection `y` of the list algebra acts in the same way from the
left and from the right on `X^♮`; so `R_{X,T}` commutes with the action of `y` (in particular of `p_{c'}`,
for every place `c'`) at every junction of `T`. And the lift passes the two cups of a leg, with no junction
cut, and their adjoint caps (15.cuppass). -/
def places_cups_statementGen {X : GradeZeroRangeGen M K d sort pc FP} (Y : LiftedGen X) : Prop :=
  (∀ y, RealisableCentralProjectionGen M K sort y → Y.Λ.bim.l y = Y.Λ.bim.r y) ∧
  (∀ y, RealisableCentralProjectionGen M K sort y → ∀ S S' : List Bool,
    relRuleGen Y (S ++ S') (junctionAction K sort S S' y)) ∧
  LiftPassesUnchangedGen Y [false, true] (cupMap (shoreFamily M) sort) ∧
  LiftPassesUnchangedGen Y [true, false] (cupMap' (shoreFamily M) sort) ∧
  anchorRuleGen Y [false, true] [] (cap M sort) ∧ anchorRuleGen Y [true, false] [] (cap' M sort)

/-- **The passage through the empty string is the identity** (Lemma 15.45, proof): `R_{X,∅}` is the
canonical identification `X^♮ ⊗_𝒩 𝒩 = X^♮ = 𝒩 ⊗_𝒩 X^♮`, that is, it passes the identity of `𝒩`
unchanged. -/
def liftPassage_empty_statementGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) : Prop :=
  LiftPassesUnchangedGen Y [] (emptyIns (M := M) (sort := sort) (q := q))

variable (M K sort pc) in
/-- **The product of `n` realised units** `𝗎_c ⊗_𝒩 ⋯ ⊗_𝒩 𝗎_c`, a map from `𝒩` to `𝒩 ⊗ (Vᵛ V Vᵛ V)^n`. -/
def realUnitPowGen : (n : ℕ) → Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n))
    (CodeFamily.Tup (shoreFamily M) sort) ℂ
  | 0 => Matrix.of fun a η => if a.1 = η then 1 else 0
  | n + 1 => Matrix.of fun a η => ∑ b, ∑ c, strConcat K sort realString (realPow n) a (b, c) *
      realUnit K sort pc b η * (realUnitPowGen n *ᵥ (shoreFamily M).frameUnit sort) c

/-- **A realisation** of a lift (Lemma 15.46): a map `ρ` from the lift into `𝒩 ⊗ (Vᵛ V Vᵛ V)^n` that commutes
with the two actions, with `ρ^* ρ = ν > 0` and the idempotent `ν⁻¹ ρ ρ^*` realisable. -/
def IsRealisationGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) : Prop :=
  0 < ν ∧ ρᴴ * ρ = (ν : ℂ) • 1 ∧
  (∀ η, ρ * Y.Λ.bim.l η = adjLeft Fo sort η * ρ ∧
    ρ * Y.Λ.bim.r η = adjRight Fo sort (K.strCarrier (realPow n)) η * ρ) ∧
  K.Realisable sort (realPow n) (realPow n) (((ν : ℂ)⁻¹) • (ρ * ρᴴ))

/-- **The lift of a vector `v` of the passing object** ((L2), the lift of the map `ℂ → X` that inserts `v`):
the map `u : 𝒩 → X^♮` that commutes with the two actions of `𝒩` and whose padding is `v ⊗ 1`, read on
the two legs: `φ (v ⊗ 1) = (1 ⊗ u)` on `M = M ⊗_𝒩 𝒩` and `ψ (u ⊗ 1) = 1 ⊗ v` on `𝒩 ⊗_𝒩 H = H`. -/
def IsLiftedVectorGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) (v : Xo → ℂ) (u : Matrix Y.Λ.L G ℂ) : Prop :=
  (∀ η, u * listLeft Fo sort η = Y.Λ.bim.l η * u ∧ u * listRight Fo sort η = Y.Λ.bim.r η * u) ∧
  Y.Λ.φ * (Matrix.of fun (p : Xo × (G × strType q [true])) (m : G × strType q [true]) =>
      v p.1 * if p.2 = m then (1 : ℂ) else 0) =
    ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ u) *
      balanceWith sort (adjRight Fo sort (K.strCarrier [true])) (listLeft Fo sort) *
      (Matrix.of fun (p : (G × strType q [true]) × G) (m : G × strType q [true]) =>
        if p.1 = m then (1 : ℂ) else 0) * legMs (q := q) sort pc ∧
  Y.Λ.ψ * (u ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
      balanceWith sort (listRight Fo sort) (adjLeft (Y := strType q [false]) Fo sort) *
      (Matrix.of fun (p : G × (G × strType q [false])) (h : G × strType q [false]) => if p.2 = h then (1 : ℂ) else 0) =
    (Matrix.of fun (p : (G × strType q [false]) × Xo) (h : G × strType q [false]) =>
      (if p.1 = h then (1 : ℂ) else 0) * v p.2) * legHs K sort pc

/-- **The leg `H` is not zero** when the cap of the leg is a nonzero multiple of a coisometry. -/
theorem legHs_ne_zero_of_capGen [Nonempty G] {lam : ℂ} (hlam : lam ≠ 0)
    (hcap : legCap K sort pc * (legCap K sort pc)ᴴ = lam • 1) :
    legHs K sort pc ≠ 0 := by
  intro h0
  have h1 : legCap K sort pc = 0 := by
    unfold legCap
    rw [h0, Matrix.zero_kronecker]
    exact Matrix.mul_zero _
  rw [h1, Matrix.zero_mul] at hcap
  obtain ⟨g⟩ := ‹Nonempty G›
  have e := congrFun (congrFun hcap g) g
  simp at e
  exact hlam e.symm

/-- **The lift of a nonzero vector is not zero**: on the leg `H ≠ 0` its padding `ψ (u ⊗ 1)` inserts the
vector. -/
theorem isLiftedVector_ne_zeroGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) {v : Xo → ℂ} {u : Matrix Y.Λ.L G ℂ} (hu : IsLiftedVectorGen Y v u)
    (hH : legHs K sort pc ≠ 0) (hv : v ≠ 0) : u ≠ 0 := by
  intro h0
  have k := hu.2.2
  rw [h0, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul] at k
  obtain ⟨h, h', hh⟩ : ∃ h h', legHs K sort pc h h' ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hH (Matrix.ext hc)
  obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hv (funext hc)
  have e := congrFun (congrFun k (h, x)) h'
  rw [Matrix.mul_apply, Finset.sum_eq_single h (fun b _ hb => by simp [Ne.symm hb]) (by simp)] at e
  simp only [Matrix.zero_apply, Matrix.of_apply, ite_true, one_mul] at e
  exact mul_ne_zero hx hh e.symm

/-- **A realisation that carries the lifted unit** (Lemma 15.46, (15.realunit)): a realisation `ρ` of
the lift that carries the lift of the vector `v` to a positive multiple of the product `U` of `n` realised
units `𝗎_c`, cut by the range projection `E = ν⁻¹ ρ ρ^*` of the realisation: `ρ u = a E U`, `a > 0`. On a
string, which contains the vector `𝟙` on every letter, `E U = U`. The passages `c_{X,Y}` of Lemma 15.47
are made with such realisations. -/
def IsUnitRealisationGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y : PlaceLiftGen (K := K) (pc := pc) Xo cX) (v : Xo → ℂ) (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ)
    (ν : ℝ) : Prop :=
  IsRealisationGen Y n ρ ν ∧
    ∀ u, IsLiftedVectorGen Y v u → ∃ c : ℝ, 0 < c ∧
      ρ * u = (c : ℂ) • ((((ν : ℂ)⁻¹) • (ρ * ρᴴ)) * realUnitPowGen M K sort pc n)

/-- **The passage `c_{X,Y}` of the lift of `X` through the lift of `Y`** (15.liftcross): the passage of
`X^♮` through the string `T_Y` compressed by the realisation `ρ_Y` of the second lift,
`ν_Y⁻¹ (ρ_Y^* ⊗ 1) R_{X,T_Y} (1 ⊗ ρ_Y)`. -/
def liftCrossGen {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Yo] [DecidableEq Yo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    {pc' : G → ℂ}
    {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
      (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (Y₁ : PlaceLiftGen (K := K) (pc := pc) Xo cX) (Y₂ : PlaceLiftGen (K := K) (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) :
    Matrix (Y₂.Λ.L × Y₁.Λ.L) (Y₁.Λ.L × Y₂.Λ.L) ℂ :=
  ((ν : ℂ)⁻¹) • ((ρᴴ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * Y₁.R (realPow n) *
    ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ))

/-- **Lemma 15.47 ((10c) The passage of one lift through another).** For objects `X`, `Y` of grade zero,
lifted at `c` and at `c'`, and a realisation `ρ_Y` of the second lift, `c_{X,Y}` is a unitary from
`X^♮ ⊗_𝒩 Y^♮` onto `Y^♮ ⊗_𝒩 X^♮` that commutes with the two actions, with
`R_{X,T_Y} (1 ⊗ ρ_Y) = (ρ_Y ⊗ 1) c_{X,Y}`, and carries both lifted units across. -/
def liftCross_statementGen {pc' : G → ℂ}
    {FP' : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc' (padded T)}
    {X : GradeZeroRangeGen M K d sort pc FP} {X' : GradeZeroRangeGen M K d sort pc' FP'} (Y₁ : LiftedGen X) (Y₂ : LiftedGen X')
    (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) : Prop :=
  IsUnitRealisationGen Y₂ (X'.inclᴴ *ᵥ fun _ => 1) n ρ ν →
  let c := liftCrossGen Y₁ Y₂ n ρ ν
  cᴴ * c = balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ∧ c * cᴴ = balanceWith sort Y₂.Λ.bim.r Y₁.Λ.bim.l ∧
  (∀ η, c * (Y₁.Λ.bim.l η ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) = (Y₂.Λ.bim.l η ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * c ∧
    c * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ Y₂.Λ.bim.r η) = ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ Y₁.Λ.bim.r η) * c) ∧
  Y₁.R (realPow n) * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ ρ) * balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l =
    (ρ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * c ∧
  (∀ u₁ u₂, IsLiftedVectorGen Y₁ (X.inclᴴ *ᵥ fun _ => 1) u₁ → IsLiftedVectorGen Y₂ (X'.inclᴴ *ᵥ fun _ => 1) u₂ →
    c * ((1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ) ⊗ₖ u₂) *
        (Matrix.of fun (p : Y₁.Λ.L × G) (x : Y₁.Λ.L) => if p.1 = x then (1 : ℂ) else 0) =
      (u₂ ⊗ₖ (1 : Matrix Y₁.Λ.L Y₁.Λ.L ℂ)) * balanceWith sort (listRight Fo sort) Y₁.Λ.bim.l *
        (Matrix.of fun (p : G × Y₁.Λ.L) (x : Y₁.Λ.L) => if p.2 = x then (1 : ℂ) else 0) ∧
    c * (u₁ ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) *
        (Matrix.of fun (p : G × Y₂.Λ.L) (x : Y₂.Λ.L) => if p.2 = x then (1 : ℂ) else 0) =
      ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ u₁) * balanceWith sort Y₂.Λ.bim.r (listLeft Fo sort) *
        (Matrix.of fun (p : Y₂.Λ.L × G) (x : Y₂.Λ.L) => if p.1 = x then (1 : ℂ) else 0))

/-- **Lemma 15.47, second part: the passage of a lift of grade zero through a lifted single wire.** For the
lift `P` of `F_L` or `F_R` (side `b`) at `c`, with a realisation `ρ_P`, the lifted product
`μ^♮ : P ⊗_𝒩 P → P` (the lift of `μ` read through the identification `U` of the lift of the string of two
letters with `P ⊗_𝒩 P`) and the lifted unit `u_P`, the same formula gives a unitary `u_{Y,P}` from
`Y^♮ ⊗_𝒩 P` onto `P ⊗_𝒩 Y^♮` that commutes with the two actions, respects the lifted product and the
lifted unit (15.umult), and carries the lifted unit of `Y` across. -/
def liftCross_single_statementGen {pc' : G → ℂ}
    {FP' : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc' (padded T)}
    {X' : GradeZeroRangeGen M K d sort pc' FP'} (Y₁ : LiftedGen X') (b : Bool)
    (Pw : LiftedStringGen (K := K) (FP := FP) [(b, false)]) (P2 : LiftedStringGen (K := K) (FP := FP) [(b, false), (b, false)])
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ) (ul : Matrix Pw.Λ.L G ℂ)
    (ρ : Matrix (G × strType q (realPow 1)) Pw.Λ.L ℂ) (ν : ℝ) : Prop :=
  IsUnitRealisationGen Pw (fun _ => 1) 1 ρ ν → IsProductLiftGen Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U → IsLiftOfGen P2 Pw (strMul d b) μl →
  IsLiftedVectorGen Pw (fun _ => 1) ul →
  let u := liftCrossGen Y₁ Pw 1 ρ ν
  let μ : Matrix Pw.Λ.L (Pw.Λ.L × Pw.Λ.L) ℂ := μl * Uᴴ
  let A := Y₁.Λ.L
  let B := Pw.Λ.L
  let dom : Matrix (A × (B × B)) (A × (B × B)) ℂ :=
    (balanceWith sort Y₁.Λ.bim.r Pw.Λ.bim.l ⊗ₖ (1 : Matrix B B ℂ)).submatrix
        (Equiv.prodAssoc A B B).symm (Equiv.prodAssoc A B B).symm *
      ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort Pw.Λ.bim.r Pw.Λ.bim.l)
  uᴴ * u = balanceWith sort Y₁.Λ.bim.r Pw.Λ.bim.l ∧ u * uᴴ = balanceWith sort Pw.Λ.bim.r Y₁.Λ.bim.l ∧
  (∀ η, u * (Y₁.Λ.bim.l η ⊗ₖ (1 : Matrix B B ℂ)) = (Pw.Λ.bim.l η ⊗ₖ (1 : Matrix A A ℂ)) * u ∧
    u * ((1 : Matrix A A ℂ) ⊗ₖ Pw.Λ.bim.r η) = ((1 : Matrix B B ℂ) ⊗ₖ Y₁.Λ.bim.r η) * u) ∧
  u * ((1 : Matrix A A ℂ) ⊗ₖ μ) * dom =
    (μ ⊗ₖ (1 : Matrix A A ℂ)).submatrix id (Equiv.prodAssoc B B A).symm * ((1 : Matrix B B ℂ) ⊗ₖ u) *
      (u ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc B A B).symm (Equiv.prodAssoc A B B).symm * dom ∧
  u * ((1 : Matrix A A ℂ) ⊗ₖ ul) * (Matrix.of fun (p : A × G) (x : A) => if p.1 = x then (1 : ℂ) else 0) =
    (ul ⊗ₖ (1 : Matrix A A ℂ)) * balanceWith sort (listRight Fo sort) Y₁.Λ.bim.l *
      (Matrix.of fun (p : G × A) (x : A) => if p.2 = x then (1 : ℂ) else 0) ∧
  ∀ uY, IsLiftedVectorGen Y₁ (X'.inclᴴ *ᵥ fun _ => 1) uY →
    u * (uY ⊗ₖ (1 : Matrix B B ℂ)) * (Matrix.of fun (p : G × B) (x : B) => if p.2 = x then (1 : ℂ) else 0) =
      ((1 : Matrix B B ℂ) ⊗ₖ uY) * balanceWith sort Pw.Λ.bim.r (listLeft Fo sort) *
        (Matrix.of fun (p : B × G) (x : B) => if p.1 = x then (1 : ℂ) else 0)

/-- **Lemma 15.49 ((10e)), naturality in the first argument**: for a map `f : X → X₁` of `𝔉₀`, the passages
`c_{X,Y}` commute with the lift `f^♮` in the first argument, `c_{X₁,Y} (f^♮ ⊗ 1) = (1 ⊗ f^♮) c_{X,Y}`. The
inverse (Lemma 15.48) and the naturality in the second argument are stated for the realisations read out of
a string (`Section15StepsLiftsReadout`). -/
def liftCross_natural_statementGen {pc' : G → ℂ}
    {FP' : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc' (padded T)}
    {X X₁ : GradeZeroRangeGen M K d sort pc FP} {X' : GradeZeroRangeGen M K d sort pc' FP'}
    (Y : LiftedGen X) (Y₁ : LiftedGen X₁) (Y₂ : LiftedGen X') (n : ℕ) (ρ₂ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ)
    (ν₂ : ℝ) : Prop :=
  IsUnitRealisationGen Y₂ (X'.inclᴴ *ᵥ fun _ => 1) n ρ₂ ν₂ →
  ∀ f fl, F0MapGen X X₁ f → IsLiftOfGen Y Y₁ f fl →
    liftCrossGen Y₁ Y₂ n ρ₂ ν₂ * (fl ⊗ₖ (1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ)) =
      ((1 : Matrix Y₂.Λ.L Y₂.Λ.L ℂ) ⊗ₖ fl) * liftCrossGen Y Y₂ n ρ₂ ν₂

/-- **Lemma 15.49 ((10e)), the Yang–Baxter relation** (15.liftyb): for every string `T` of legs,
`(R^{c'}_{Y,T} ⊗ 1)(1 ⊗ R^c_{X,T})(c_{X,Y} ⊗ 1) = (1 ⊗ c_{X,Y})(R^c_{X,T} ⊗ 1)(1 ⊗ R^{c'}_{Y,T})` on
`X^♮ ⊗_𝒩 Y^♮ ⊗_𝒩 (𝒩 ⊗ T)`. -/
def liftCross_yb_statementGen {pc' : G → ℂ}
    {FP' : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc' (padded T)}
    {X : GradeZeroRangeGen M K d sort pc FP} {X' : GradeZeroRangeGen M K d sort pc' FP'} (Y₁ : LiftedGen X) (Y₂ : LiftedGen X')
    (n : ℕ) (ρ : Matrix (G × strType q (realPow n)) Y₂.Λ.L ℂ) (ν : ℝ) : Prop :=
  IsUnitRealisationGen Y₂ (X'.inclᴴ *ᵥ fun _ => 1) n ρ ν → ∀ T : List Bool,
    let c := liftCrossGen Y₁ Y₂ n ρ ν
    let A := Y₁.Λ.L
    let B := Y₂.Λ.L
    let S := G × strType q T
    let dom : Matrix (A × (B × S)) (A × (B × S)) ℂ :=
      (balanceWith sort Y₁.Λ.bim.r Y₂.Λ.bim.l ⊗ₖ (1 : Matrix S S ℂ)).submatrix
          (Equiv.prodAssoc A B S).symm (Equiv.prodAssoc A B S).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ balanceWith sort Y₂.Λ.bim.r (adjLeft (Y := strType q T) Fo sort))
    (Y₂.R T ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Equiv.prodAssoc S B A).symm id *
        ((1 : Matrix B B ℂ) ⊗ₖ Y₁.R T).submatrix (Equiv.prodAssoc B S A) (Equiv.prodAssoc B A S) *
        (c ⊗ₖ (1 : Matrix S S ℂ)).submatrix id (Equiv.prodAssoc A B S).symm * dom =
      ((1 : Matrix S S ℂ) ⊗ₖ c) *
        (Y₁.R T ⊗ₖ (1 : Matrix B B ℂ)).submatrix (Equiv.prodAssoc S A B).symm (Equiv.prodAssoc A S B).symm *
        ((1 : Matrix A A ℂ) ⊗ₖ Y₂.R T) * dom

end SymPlGH.Paper.Section15Steps
