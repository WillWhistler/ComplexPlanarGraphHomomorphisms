module

public import SymPlGH.Paper.Section15StepsLiftsPad
public import SymPlGH.Paper.Section15StepsLiftsCross
public import SymPlGH.Paper.Section15StepsLiftsShores
public import SymPlGH.Paper.Section15StepsNeutral

/-!
# Section 15.11, Lemma 15.43 (8b): objects of grade zero, the maps that have lifts, and the rules of lifts

At the matrices `M` of the shores, with a fine code datum `d`, lists of sorts `sort`, a place `p_c` and
the passages `FP T` of the fine classes of both sides through the padded strings `T⁺ = (V T Vᵛ)^c`
(Lemma 15.39 at the padded strings), this file states:

* `paddedFinePass`, `stringThrough`, `cutStringThrough`: the passage of a fine class, and of a string of copies of
  `F_L`, `F_R` and their duals letter by letter, through `T⁺`.
* `stringAppendEquiv`: the coordinates of a juxtaposition of two strings.
* `PassesUnchanged c Q x₀`: `c (x₀ ⊗ t) = t ⊗ x₀` for every `t` of the range of `Q`.
* `finePassOf`: the passages of the fine classes through a wire `T^c` that they pass.
* `PassageTest`, `PassageTest.pass`, `FinePasses.asTest`: **a wire that the fine classes pass** (Section 15.10,
  (O2)): a charted wire, cut by a projection `Q`, with realisable passages of the fine classes of rows and of
  columns through its range that satisfy the Yang–Baxter relation with the passage of the two fine wires through
  each other, and a nonzero vector of the range transparent for both; the strings returning to a place, over any
  list algebra, are such wires.
* `PassesEveryWire L x₀`, `KeepsEveryWire L e`: every wire that the fine classes pass passes the vector `x₀` of
  the string unchanged; the projection `e` commutes with the passages of the letters through every such wire.
* `QMap`, `AnchorVector`, `Anchored`: the maps of the kinds (PS1) to (PS3), the vectors obtained from the
  vectors `𝟙` and the cups of the letters by them, and the anchored projections, which fix such a vector.
* `FineMap`: the maps between strings composed, by composition, juxtaposition and adjoints, of the products
  and units of the two sides, the passages of Lemma 15.26, the cups of the letters and anchored projections
  (the set `𝔉₁` of Lemma 15.50), and the projections onto objects of grade zero, which are counted among the
  maps of `𝔉₀`.
* `GradeZeroRange`: **an object of grade zero** (O1), (O2): the range of the part of grade zero of a string
  (Lemma 15.30), or of a realisable projection below it that commutes with the passages of the letters
  through every wire that the fine classes pass; its passages through `T⁺` and `T^c`
  (`GradeZeroRange.pass`, `GradeZeroRange.passAt`) are those of the letters, compressed to the range.
* `QMap.transfer`, `AnchorVector.transfer`, `Anchored.transfer`, `FineMap.transfer`, `GradeZeroRange.reindex`:
  these maps and the objects of grade zero do not depend on the list algebra or on the place.
* `F0Map`: the set `𝔉₀` of Lemma 15.43, the maps of `FineMap` between objects of grade zero; `F0Map.reindex_iff`:
  it does not depend on the list algebra or on the place.
* `Lifted`: an object of grade zero with its lift at the place and its passages `R_{X,T}`.
* `hostMul`, `HostCentral`, `ListCentral`, `hostHat`, `hostHat_centres`: the product of the host
  (Lemma 15.43(i)), the two centres and the map `y ↦ ŷ` between them.
* `rule_L1`, `rule_L2`, `rule_L2_product` (with `IsJuxt`, `IsProductLift`), `rule_L2_tensor`, `rule_L3`,
  `rule_L4`, `rule_L5`, with `relRule` (15.relrule) and `anchorRule` (15.anchor): the rules (L1) to (L5)
  of lifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Strings

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-! ### Strings of fine classes -/

/-- The coordinates of a string with one more letter in front. -/
def stringWireCons (l : FineLetter) (L : List FineLetter) :
    stringWire d (l :: L) ≃ fineWire d l.1 × stringWire d L := Equiv.refl _

/-- **The coordinates of the juxtaposition of two strings.** -/
def stringAppendEquiv : (L L' : List FineLetter) → stringWire d (L ++ L') ≃ stringWire d L × stringWire d L'
  | [], _ => (Equiv.punitProd _).symm
  | l :: L, L' => (stringWireCons d l (L ++ L')).trans
      ((Equiv.prodCongr (Equiv.refl _) (stringAppendEquiv L L')).trans (Equiv.prodAssoc _ _ _).symm)

/-- **The juxtaposition of two strings as a unitary** `X ⊗ X' → X X'`, read through `stringAppendEquiv`. -/
def stringJuxt (L L' : List FineLetter) : Matrix (stringWire d L × stringWire d L') (stringWire d (L ++ L')) ℂ :=
  Matrix.of fun p x => if stringAppendEquiv d L L' x = p then 1 else 0

/-- The product `μ` of the side `b`, on the string of two letters. -/
def strMul (b : Bool) : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false), (b, false)]) ℂ :=
  Matrix.of fun x y => if (stringWireCons d _ _ x).1 = (stringWireCons d _ _ y).1 ∧
    (stringWireCons d _ _ x).1 = (stringWireCons d _ _ (stringWireCons d _ _ y).2).1 then 1 else 0

/-- The unit `𝟙` of the side `b`. -/
def strUnit (b : Bool) : Matrix (stringWire d [(b, false)]) (stringWire d []) ℂ := Matrix.of fun _ _ => 1

/-- The passage of Lemma 15.26 of the fine classes of the side `i` through those of the side `j`. -/
def strPass (i j : Bool) : Matrix (stringWire d [(j, false), (i, false)]) (stringWire d [(i, false), (j, false)]) ℂ :=
  Matrix.of fun y x => finePass d i j ((stringWireCons d _ _ y).1, (stringWireCons d _ _ (stringWireCons d _ _ y).2).1)
    ((stringWireCons d _ _ x).1, (stringWireCons d _ _ (stringWireCons d _ _ x).2).1)

/-- The cup `∑ₓ eₓ ⊗ ēₓ` of a letter of the side `b` and its dual, in either order (`dualFirst`). -/
def strCup (b dualFirst : Bool) :
    Matrix (stringWire d [(b, dualFirst), (b, !dualFirst)]) (stringWire d []) ℂ :=
  Matrix.of fun y _ => if (stringWireCons d _ _ y).1 = (stringWireCons d _ _ (stringWireCons d _ _ y).2).1 then 1 else 0

end Strings

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- The code family of the two coarse label wires at the shores. -/
abbrev shoreFamily (M : pair.ShoreMatrices C finite charts) : CodeFamily Bool := outerCodeFamily _ _ M.hL M.hR

variable (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool)

local notation "Fo" => shoreFamily M
local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- `c (x₀ ⊗ t) = t ⊗ x₀` for every `t` of the range of `Q`: **the vector `x₀` passes the cut space `Q`
unchanged.** -/
def PassesUnchanged {Tw S : Type} [Fintype Tw] [Fintype S] (c : Matrix (Tw × S) (S × Tw) ℂ) (Q : Matrix Tw Tw ℂ)
    (x₀ : S → ℂ) : Prop :=
  ∀ t : Tw → ℂ, Q *ᵥ t = t → c *ᵥ (fun p => x₀ p.1 * t p.2) = fun r => t r.1 * x₀ r.2

variable (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)
  (FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T))

variable {M d sort pc} in
/-- **The passages of the fine classes of the side `b`** through a wire `T^c` that the fine classes pass. -/
def finePassOf {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) : (b : Bool) →
    Matrix ((G × strType q T) × fineWire d b) (fineWire d b × (G × strType q T)) ℂ
  | false => W.cL
  | true => W.cR

/-- **A wire that the fine classes pass** (Section 15.10, (O2)): a wire `Y` with a chart `A` on the boundary of the
local palette, cut by a projection `Q`; realisable passages `c_L`, `c_R` of the fine classes of rows and of columns
through the range of `Q`, with self-adjoint blocks, which satisfy the Yang–Baxter relation with the passage of the
two fine wires through each other (Lemma 15.26); and a nonzero vector of the range transparent for both. -/
structure PassageTest (Y : Type) [Fintype Y] [DecidableEq Y] where
  A : WordChart (FramedCyclicPresentation.localPalette D period) Y
  Q : Matrix Y Y ℂ
  cL : Matrix (Y × (shoreFineWires M d).SL) ((shoreFineWires M d).SL × Y) ℂ
  cR : Matrix (Y × (shoreFineWires M d).SR) ((shoreFineWires M d).SR × Y) ℂ
  realL : (A.tensor (shoreFineWires M d).wordL).Realisable ((shoreFineWires M d).wordL.tensor A) cLᴴ
  realR : (A.tensor (shoreFineWires M d).wordR).Realisable ((shoreFineWires M d).wordR.tensor A) cRᴴ
  onRangeL : PassageOnRange Q cL
  onRangeR : PassageOnRange Q cR
  blocks_hermL : ∀ a b, (passageBlock cL a b)ᴴ = passageBlock cL a b
  blocks_hermR : ∀ a b, (passageBlock cR a b)ᴴ = passageBlock cR a b
  braid : ProbeHalfBraid (shoreFineWires M d).cross cL cR
  seed : Y → ℂ
  seed_mem : Q *ᵥ seed = seed
  seed_ne : seed ≠ 0
  seed_transparentL : Transparent cL seed
  seed_transparentR : Transparent cR seed

/-- **The passages of the fine classes of the side `b`** through a wire that they pass. -/
def PassageTest.pass {Y : Type} [Fintype Y] [DecidableEq Y] (W : PassageTest M d Y) : (b : Bool) →
    Matrix (Y × fineWire d b) (fineWire d b × Y) ℂ
  | false => W.cL
  | true => W.cR

variable {M d sort pc} in
/-- **A string returning to a place is a wire that the fine classes pass**, cut by `l(p_c) r(p_c)`. -/
def FinePasses.asTest {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    PassageTest M d (CodeFamily.Tup (shoreFamily M) sort × strType q T) :=
  ⟨((shoreKindCharts M).listChart sort).tensor ((shoreKindCharts M).legString T),
    returning (shoreKindCharts M) sort pc T, W.cL, W.cR, W.realL, W.realR, W.onRangeL, W.onRangeR,
    W.blocks_hermL, W.blocks_hermR, W.braid, W.seed, W.seed_mem, W.seed_ne, W.seed_transparentL,
    W.seed_transparentR⟩

variable {M d sort pc} in
theorem FinePasses.asTest_pass {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    W.asTest.pass = finePassOf W := by
  funext b; cases b <;> rfl

/-- **Every wire that the fine classes pass passes the vector `x₀` of a string unchanged** (PS3):
`c_{L,𝒯} (x₀ ⊗ t) = t ⊗ x₀` for every wire `𝒯` that the fine classes pass and every `t` of `𝒯`. -/
def PassesEveryWire (L : List FineLetter) (x₀ : stringWire d L → ℂ) : Prop :=
  ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (W : PassageTest M d Y), PassesUnchanged (stringPass d W.pass L) W.Q x₀

/-- **A projection of a string commutes with the passages of its letters through every wire that the fine classes
pass** (O2): `(1 ⊗ e) c_{L,𝒯} = c_{L,𝒯} (e ⊗ 1)` for every wire `𝒯` that the fine classes pass. -/
def KeepsEveryWire (L : List FineLetter) (e : Matrix (stringWire d L) (stringWire d L) ℂ) : Prop :=
  ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (W : PassageTest M d Y),
    ((1 : Matrix Y Y ℂ) ⊗ₖ e) * stringPass d W.pass L = stringPass d W.pass L * (e ⊗ₖ (1 : Matrix Y Y ℂ))

variable {M d} in
/-- At a string returning to a place, over any list algebra. -/
theorem PassesEveryWire.atList {L : List FineLetter} {x₀ : stringWire d L → ℂ} (h : PassesEveryWire M d L x₀)
    {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ} {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort' (shoreFineWires M d) pc' T) :
    PassesUnchanged (stringPass d (finePassOf W) L) (returning (shoreKindCharts M) sort' pc' T) x₀ := by
  have e := h W.asTest
  rwa [FinePasses.asTest_pass] at e

variable {M d} in
/-- At a string returning to a place, over any list algebra. -/
theorem KeepsEveryWire.atList {L : List FineLetter} {e : Matrix (stringWire d L) (stringWire d L) ℂ}
    (h : KeepsEveryWire M d L e)
    {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ} {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort' (shoreFineWires M d) pc' T) :
    ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort' × strType q T)
        (CodeFamily.Tup (shoreFamily M) sort' × strType q T) ℂ) ⊗ₖ e) * stringPass d (finePassOf W) L =
      stringPass d (finePassOf W) L *
        (e ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort' × strType q T)
          (CodeFamily.Tup (shoreFamily M) sort' × strType q T) ℂ)) := by
  have h' := h W.asTest
  rwa [FinePasses.asTest_pass] at h'

/-- **The passage of the fine classes of the side `b` through the padded string `T⁺`.** -/
abbrev paddedFinePass (T : List Bool) (b : Bool) :
    Matrix ((G × strType q (padded T)) × fineWire d b) (fineWire d b × (G × strType q (padded T))) ℂ :=
  finePassOf (FP T) b

/-- **The passage of a string of fine classes through `T⁺`**, letter by letter. -/
abbrev stringThrough (T : List Bool) (L : List FineLetter) :
    Matrix ((G × strType q (padded T)) × stringWire d L) (stringWire d L × (G × strType q (padded T))) ℂ :=
  stringPass d (paddedFinePass M d sort pc FP T) L

/-- The realisable maps between two strings of fine classes, read on the boundaries of the local
palette (where the passages of the fine classes are realisable). -/
def StringRealisable (L L' : List FineLetter) (f : Matrix (stringWire d L') (stringWire d L) ℂ) : Prop :=
  f ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (stringWord d L) (stringWord d L') 0 0
    (stringChart d L) (stringChart d L')

/-- **The maps of the kinds (PS1) to (PS3)** of Lemma 15.43 between strings of fine classes: the passages of
Lemma 15.26 (PS1); the products and units of the two sides, their adjoints and the cups of the letters
(PS2); the realisable projections that fix a nonzero vector which every wire that the fine classes pass passes
unchanged (PS3); with identities, composites and juxtapositions. -/
inductive QMap {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)
    (FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)) :
    (L L' : List FineLetter) → Matrix (stringWire d L') (stringWire d L) ℂ → Prop
  | pass (i j : Bool) : QMap sort pc FP [(i, false), (j, false)] [(j, false), (i, false)] (strPass d i j)
  | mul (b : Bool) : QMap sort pc FP [(b, false), (b, false)] [(b, false)] (strMul d b)
  | mulAdj (b : Bool) : QMap sort pc FP [(b, false)] [(b, false), (b, false)] (strMul d b)ᴴ
  | unit (b : Bool) : QMap sort pc FP [] [(b, false)] (strUnit d b)
  | unitAdj (b : Bool) : QMap sort pc FP [(b, false)] [] (strUnit d b)ᴴ
  | cup (b dualFirst : Bool) : QMap sort pc FP [] [(b, dualFirst), (b, !dualFirst)] (strCup d b dualFirst)
  | cupAdj (b dualFirst : Bool) : QMap sort pc FP [(b, dualFirst), (b, !dualFirst)] [] (strCup d b dualFirst)ᴴ
  | proj (L : List FineLetter) (e : Matrix (stringWire d L) (stringWire d L) ℂ) :
      StringRealisable M d L L e → eᴴ = e → e * e = e →
      (∃ x₀ : stringWire d L → ℂ, x₀ ≠ 0 ∧ e *ᵥ x₀ = x₀ ∧ PassesEveryWire M d L x₀) →
      QMap sort pc FP L L e
  | id (L : List FineLetter) : QMap sort pc FP L L 1
  | comp {L L' L'' : List FineLetter} {f : Matrix (stringWire d L') (stringWire d L) ℂ}
      {g : Matrix (stringWire d L'') (stringWire d L') ℂ} : QMap sort pc FP L L' f → QMap sort pc FP L' L'' g →
      QMap sort pc FP L L'' (g * f)
  | juxt {L₁ L₁' L₂ L₂' : List FineLetter} {f₁ : Matrix (stringWire d L₁') (stringWire d L₁) ℂ}
      {f₂ : Matrix (stringWire d L₂') (stringWire d L₂) ℂ} : QMap sort pc FP L₁ L₁' f₁ → QMap sort pc FP L₂ L₂' f₂ →
      QMap sort pc FP (L₁ ++ L₂) (L₁' ++ L₂')
        ((f₁ ⊗ₖ f₂).submatrix (stringAppendEquiv d L₁' L₂') (stringAppendEquiv d L₁ L₂))

/-- **The vectors of an anchor** (Lemma 15.43): obtained from the vectors that are `𝟙` on every letter of a
string and from the cups of the letters by maps of the kinds (PS1) to (PS3), and their juxtapositions. -/
inductive AnchorVector : (L : List FineLetter) → (stringWire d L → ℂ) → Prop
  | ones (L : List FineLetter) : AnchorVector L fun _ => 1
  | cup (b dualFirst : Bool) : AnchorVector [(b, dualFirst), (b, !dualFirst)] fun y => strCup d b dualFirst y ()
  | map {L L' : List FineLetter} {x : stringWire d L → ℂ} {f : Matrix (stringWire d L') (stringWire d L) ℂ} :
      AnchorVector L x → QMap M d sort pc FP L L' f → AnchorVector L' (f *ᵥ x)
  | juxt {L₁ L₂ : List FineLetter} {x₁ : stringWire d L₁ → ℂ} {x₂ : stringWire d L₂ → ℂ} :
      AnchorVector L₁ x₁ → AnchorVector L₂ x₂ →
      AnchorVector (L₁ ++ L₂) fun z => x₁ (stringAppendEquiv d L₁ L₂ z).1 * x₂ (stringAppendEquiv d L₁ L₂ z).2

/-- **An anchored projection** (Lemma 15.43): a realisable orthogonal projection on a string that fixes a
nonzero vector of an anchor. -/
def Anchored (L : List FineLetter) (e : Matrix (stringWire d L) (stringWire d L) ℂ) : Prop :=
  StringRealisable M d L L e ∧ eᴴ = e ∧ e * e = e ∧
    ∃ x₀ : stringWire d L → ℂ, x₀ ≠ 0 ∧ e *ᵥ x₀ = x₀ ∧ AnchorVector M d sort pc FP L x₀

/-- **The set `𝔉₁`** (Lemma 15.50), with the projections onto objects of grade zero (and so `𝔉₀` of Lemma 15.43
on objects of grade zero): the maps between strings of fine classes composed, by composition, juxtaposition and
adjoints, of the products and units of the two sides, the passages of Lemma 15.26, the cups of the letters,
anchored projections, and the realisable projections below the part of grade zero that commute with the
passages of the letters through every wire that the fine classes pass (the projections onto the objects of grade
zero of (O2), counted among the maps of `𝔉₀`). -/
inductive FineMap : (L L' : List FineLetter) → Matrix (stringWire d L') (stringWire d L) ℂ → Prop
  | mul (b : Bool) : FineMap [(b, false), (b, false)] [(b, false)] (strMul d b)
  | unit (b : Bool) : FineMap [] [(b, false)] (strUnit d b)
  | pass (i j : Bool) : FineMap [(i, false), (j, false)] [(j, false), (i, false)] (strPass d i j)
  | cup (b dualFirst : Bool) : FineMap [] [(b, dualFirst), (b, !dualFirst)] (strCup d b dualFirst)
  | anchored (L : List FineLetter) (e : Matrix (stringWire d L) (stringWire d L) ℂ) :
      Anchored M d sort pc FP L e → FineMap L L e
  | objProj (L : List FineLetter) (Pz : GradeZeroString d L) (e : Matrix (stringWire d L) (stringWire d L) ℂ) :
      eᴴ = e → e * e = e → Pz.P * e = e → StringRealisable M d L L e → KeepsEveryWire M d L e →
      FineMap L L e
  | id (L : List FineLetter) : FineMap L L 1
  | comp {L L' L'' : List FineLetter} {f : Matrix (stringWire d L') (stringWire d L) ℂ}
      {g : Matrix (stringWire d L'') (stringWire d L') ℂ} : FineMap L L' f → FineMap L' L'' g → FineMap L L'' (g * f)
  | adjoint {L L' : List FineLetter} {f : Matrix (stringWire d L') (stringWire d L) ℂ} :
      FineMap L L' f → FineMap L' L fᴴ
  | juxt {L₁ L₁' L₂ L₂' : List FineLetter} {f₁ : Matrix (stringWire d L₁') (stringWire d L₁) ℂ}
      {f₂ : Matrix (stringWire d L₂') (stringWire d L₂) ℂ} : FineMap L₁ L₁' f₁ → FineMap L₂ L₂' f₂ →
      FineMap (L₁ ++ L₂) (L₁' ++ L₂') ((f₁ ⊗ₖ f₂).submatrix (stringAppendEquiv d L₁' L₂') (stringAppendEquiv d L₁ L₂))

/-! ### Objects of grade zero -/

/-- **An object of grade zero** (Section 15.10, (O1) and (O2)): the range of the part of grade zero `P_X` of a
string of copies of `F_L`, `F_R` and their duals (Lemma 15.30), or of a realisable projection below it that
commutes with the passages of the letters of the string through every wire that the fine classes pass; given
with an isometry `incl` onto the range. Its passages are those of the letters, compressed to the range
(`GradeZeroRange.pass`, through the padded strings by the passages `FP`). -/
structure GradeZeroRange (FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)) where
  word : List FineLetter
  Xo : Type
  [fin : Fintype Xo]
  [dec : DecidableEq Xo]
  incl : Matrix (stringWire d word) Xo ℂ
  iso : inclᴴ * incl = 1
  part : GradeZeroString d word
  admitted : incl * inclᴴ = part.P ∨
    (part.P * (incl * inclᴴ) = incl * inclᴴ ∧ StringRealisable M d word word (incl * inclᴴ) ∧
      KeepsEveryWire M d word (incl * inclᴴ))

attribute [instance] GradeZeroRange.fin GradeZeroRange.dec

variable {M d sort pc FP}

/-! ### The maps do not depend on the list algebra or on the place

The vectors of (PS3) and the projections of (O2) are tested at every wire that the fine classes pass, so the maps
of the kinds (PS1) to (PS3), the vectors of an anchor, the anchored projections and the maps of `FineMap` are the
same over every list algebra, at every place and for all passages through the padded strings. -/

/-- The maps of the kinds (PS1) to (PS3) do not depend on the list algebra or on the place. -/
theorem QMap.transfer {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ}
    {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort' (shoreFineWires M d) pc' (padded T)}
    {L L' : List FineLetter} {f : Matrix (stringWire d L') (stringWire d L) ℂ} (h : QMap M d sort pc FP L L' f) :
    QMap M d sort' pc' FP' L L' f := by
  induction h with
  | pass i j => exact QMap.pass i j
  | mul b => exact QMap.mul b
  | mulAdj b => exact QMap.mulAdj b
  | unit b => exact QMap.unit b
  | unitAdj b => exact QMap.unitAdj b
  | cup b df => exact QMap.cup b df
  | cupAdj b df => exact QMap.cupAdj b df
  | proj L e h1 h2 h3 h4 => exact QMap.proj L e h1 h2 h3 h4
  | id L => exact QMap.id L
  | comp _ _ ih₁ ih₂ => exact QMap.comp ih₁ ih₂
  | juxt _ _ ih₁ ih₂ => exact QMap.juxt ih₁ ih₂

/-- The vectors of an anchor do not depend on the list algebra or on the place. -/
theorem AnchorVector.transfer {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ}
    {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort' (shoreFineWires M d) pc' (padded T)}
    {L : List FineLetter} {x : stringWire d L → ℂ} (h : AnchorVector M d sort pc FP L x) :
    AnchorVector M d sort' pc' FP' L x := by
  induction h with
  | ones L => exact AnchorVector.ones L
  | cup b df => exact AnchorVector.cup b df
  | map _ hf ih => exact AnchorVector.map ih hf.transfer
  | juxt _ _ ih₁ ih₂ => exact AnchorVector.juxt ih₁ ih₂

/-- The anchored projections do not depend on the list algebra or on the place. -/
theorem Anchored.transfer {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ}
    {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort' (shoreFineWires M d) pc' (padded T)}
    {L : List FineLetter} {e : Matrix (stringWire d L) (stringWire d L) ℂ} (h : Anchored M d sort pc FP L e) :
    Anchored M d sort' pc' FP' L e := by
  obtain ⟨h1, h2, h3, x₀, h0, hfix, hx⟩ := h
  exact ⟨h1, h2, h3, x₀, h0, hfix, hx.transfer⟩

/-- The maps of `FineMap` do not depend on the list algebra or on the place. -/
theorem FineMap.transfer {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ}
    {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort' (shoreFineWires M d) pc' (padded T)}
    {L L' : List FineLetter} {g : Matrix (stringWire d L') (stringWire d L) ℂ} (h : FineMap M d sort pc FP L L' g) :
    FineMap M d sort' pc' FP' L L' g := by
  induction h with
  | mul b => exact FineMap.mul b
  | unit b => exact FineMap.unit b
  | pass i j => exact FineMap.pass i j
  | cup b df => exact FineMap.cup b df
  | anchored L e he => exact FineMap.anchored L e he.transfer
  | objProj L Pz e h1 h2 h3 h4 h5 => exact FineMap.objProj L Pz e h1 h2 h3 h4 h5
  | id L => exact FineMap.id L
  | comp _ _ ih₁ ih₂ => exact FineMap.comp ih₁ ih₂
  | adjoint _ ih => exact FineMap.adjoint ih
  | juxt _ _ ih₁ ih₂ => exact FineMap.juxt ih₁ ih₂

/-- **An object of grade zero read over another list algebra or at another place**: the same string, inclusion and
part of grade zero; (O1) and (O2) do not depend on the list algebra or on the place. -/
def GradeZeroRange.reindex {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ}
    (X : GradeZeroRange M d sort pc FP)
    (FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort' (shoreFineWires M d) pc' (padded T)) :
    GradeZeroRange M d sort' pc' FP' :=
  ⟨X.word, X.Xo, X.incl, X.iso, X.part, X.admitted⟩

/-- **The passage of an object of grade zero through `T⁺`**: those of the letters of its string,
compressed to the range, on `X ⊗ T⁺` cut to the padded string returning to the place. -/
def GradeZeroRange.pass (X : GradeZeroRange M d sort pc FP) (T : List Bool) :
    Matrix ((G × strType q (padded T)) × X.Xo) (X.Xo × (G × strType q (padded T))) ℂ :=
  ((1 : Matrix (G × strType q (padded T)) _ ℂ) ⊗ₖ X.inclᴴ) * stringThrough M d sort pc FP T X.word *
    (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) _ ℂ)) *
    ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T))

/-- **The set `𝔉₀`** (Lemma 15.43): the maps between objects of grade zero that are compressions of maps
of `𝔉₁` between their strings which carry the one range into the other. -/
def F0Map (X X' : GradeZeroRange M d sort pc FP) (f : Matrix X'.Xo X.Xo ℂ) : Prop :=
  ∃ g, FineMap M d sort pc FP X.word X'.word g ∧ g * (X.incl * X.inclᴴ) = (X'.incl * X'.inclᴴ) * g ∧
    f = X'.inclᴴ * g * X.incl

/-- **The maps of `𝔉₀` do not depend on the list algebra or on the place**: a map of `𝔉₀` between two objects of
grade zero is one between the objects read over another list algebra or at another place, and conversely. -/
theorem F0Map.reindex_iff {N' : ℕ} {sort' : Fin N' → Bool} {pc' : CodeFamily.Tup (shoreFamily M) sort' → ℂ}
    (FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort' (shoreFineWires M d) pc' (padded T))
    {X X' : GradeZeroRange M d sort pc FP} {f : Matrix X'.Xo X.Xo ℂ} :
    F0Map (X.reindex FP') (X'.reindex FP') f ↔ F0Map X X' f :=
  ⟨fun ⟨g, hg, hc, hf⟩ => ⟨g, hg.transfer, hc, hf⟩, fun ⟨g, hg, hc, hf⟩ => ⟨g, hg.transfer, hc, hf⟩⟩

/-- **An object with its lift at the place** (Lemma 15.43(iv)): an object `Xo` with its passages `cX` through
the padded strings, its lift `X^♮` and its passages `R_{X,T}` through the strings of legs. -/
structure PlaceLift (Xo : Type) [Fintype Xo] [DecidableEq Xo]
    (cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ) where
  Λ : LiftAt (shoreKindCharts M) sort pc Xo cX
  R : ∀ T : List Bool, Matrix ((G × strType q T) × Λ.L) (Λ.L × (G × strType q T)) ℂ
  isPass : ∀ T, IsLiftPassage Λ T (R T)

/-- **An object of grade zero with its lift at the place** and its passages `R_{X,T}`. -/
abbrev Lifted (X : GradeZeroRange M d sort pc FP) := PlaceLift (M := M) (sort := sort) (pc := pc) X.Xo X.pass

/-- **The passage of a string of fine classes through `T⁺`, on the cut space**: `C (1 ⊗ Q)`, with `Q` the
projection onto the padded string returning to the place (the same as `C` on nonempty strings). -/
abbrev cutStringThrough (T : List Bool) (L : List FineLetter) :
    Matrix ((G × strType q (padded T)) × stringWire d L) (stringWire d L × (G × strType q (padded T))) ℂ :=
  stringThrough M d sort pc FP T L *
    ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T))

/-- **A string of fine classes with its lift at the place** (Lemmas 15.43(iv), 15.50) and its passages. -/
abbrev LiftedString (L : List FineLetter) := PlaceLift (M := M) (sort := sort) (pc := pc) (stringWire d L)
  (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L)

variable {X X' X'' : GradeZeroRange M d sort pc FP} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo) (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-! ### The rules of lifts -/

/-- The product over `𝒩` of the lift and the strings `T`, `T'`: the projection onto
`X^♮ ⊗_𝒩 (𝒩 ⊗ T) ⊗_𝒩 (𝒩 ⊗ T')`. -/
def liftDom (Y : PlaceLift (pc := pc) Xo cX) (T T' : List Bool) :
    Matrix (Y.Λ.L × ((G × strType q T) × (G × strType q T'))) (Y.Λ.L × ((G × strType q T) × (G × strType q T'))) ℂ :=
  ((balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) Fo sort) ⊗ₖ
      (1 : Matrix (G × strType q T') (G × strType q T') ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) *
    ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ
      balanceWith sort (adjRight Fo sort ((shoreKindCharts M).strCarrier T)) (adjLeft (Y := strType q T') Fo sort))

/-- **(L1) Letter by letter**: `R_{X,T T'} = (1 ⊗ R_{X,T'}) (R_{X,T} ⊗ 1)`, on
`X^♮ ⊗_𝒩 (𝒩 ⊗ T) ⊗_𝒩 (𝒩 ⊗ T')`, the product of the two strings over `𝒩` read on `𝒩 ⊗ T T'` by
the concatenation. -/
def rule_L1 (Y : PlaceLift (pc := pc) Xo cX) : Prop :=
  ∀ T T' : List Bool,
    (strConcat (shoreKindCharts M) sort T T' ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)).submatrix id
        (Equiv.prodAssoc (G × strType q T) (G × strType q T') Y.Λ.L).symm *
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ Y.R T').submatrix id
        (Equiv.prodAssoc (G × strType q T) Y.Λ.L (G × strType q T')) *
      (Y.R T ⊗ₖ (1 : Matrix (G × strType q T') (G × strType q T') ℂ)).submatrix id
        (Equiv.prodAssoc Y.Λ.L (G × strType q T) (G × strType q T')).symm *
      liftDom Y T T' =
    Y.R (T ++ T') * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ strConcat (shoreKindCharts M) sort T T') * liftDom Y T T'

/-- **A lift of a map** `f : X → X'`: a map of bimodules `f^♮ : X^♮ → X'^♮` whose padding is
`f ⊗ 1`, that is `φ' (f ⊗ 1) = (1 ⊗ f^♮) φ` on `X ⊗ M` and `ψ' (f^♮ ⊗ 1) = (1 ⊗ f) ψ` on `X^♮ ⊗ H`. -/
def IsLiftOf {Xo' : Type} [Fintype Xo'] [DecidableEq Xo']
    {cX' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo') (Xo' × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (pc := pc) Xo cX) (Y' : PlaceLift (pc := pc) Xo' cX') (f : Matrix Xo' Xo ℂ)
    (fl : Matrix Y'.Λ.L Y.Λ.L ℂ) : Prop :=
  BimodHom sort Y.Λ.bim Y'.Λ.bim fl ∧
    Y'.Λ.φ * (f ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ fl) * Y.Λ.φ ∧
    Y'.Λ.ψ * (fl ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ f) * Y.Λ.ψ

/-- **(L2) Lifts of maps**, for two lifted objects: every map of `𝔉₀` has exactly one lift; lifting
respects adjoints (and composition, by uniqueness); and the lifts commute with the passages through
every string. -/
def rule_L2 (Y : Lifted X) (Y' : Lifted X') : Prop :=
  (∀ f, F0Map X X' f → ∃! fl, IsLiftOf Y Y' f fl) ∧
  (∀ f fl, F0Map X X' f → IsLiftOf Y Y' f fl → IsLiftOf Y' Y fᴴ flᴴ) ∧
  (∀ f fl, F0Map X X' f → IsLiftOf Y Y' f fl →
    ∀ T, Y'.R T * (fl ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ fl) * Y.R T)

/-- `X''` is the juxtaposition `X ⊗ X'`, by the unitary `j`. -/
def IsJuxt (X X' X'' : GradeZeroRange M d sort pc FP) (j : Matrix (X.Xo × X'.Xo) X''.Xo ℂ) : Prop :=
  jᴴ * j = 1 ∧ j * jᴴ = 1 ∧ ∃ hw : X''.word = X.word ++ X'.word,
    (X.incl ⊗ₖ X'.incl) * j =
      X''.incl.submatrix ((Equiv.cast (congrArg (stringWire d) hw)).trans (stringAppendEquiv d X.word X'.word)).symm id

/-- The unitary `U : X''^♮ → X^♮ ⊗_𝒩 X'^♮` identifies the lift of the juxtaposition `X'' = X ⊗ X'` (by the unitary
`j`) with the product of the lifts over `𝒩`: onto the product, carrying the two actions, with the passages
through every string made letter by letter, and with the paddings of the product (8b): `φ''` is
`(φ ⊗ 1)(1 ⊗ φ') : X X' M → X M X'^♮ → M X^♮ X'^♮` and `ψ''` is `(ψ ⊗ 1)(1 ⊗ ψ') : X^♮ X'^♮ H → X^♮ H X' → H X X'`,
read through `U` and `j`. -/
def IsProductLift {Xo' Xo'' : Type} [Fintype Xo'] [DecidableEq Xo'] [Fintype Xo''] [DecidableEq Xo'']
    {cX' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo') (Xo' × (G × strType q (padded T))) ℂ}
    {cX'' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo'') (Xo'' × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (pc := pc) Xo cX) (Y' : PlaceLift (pc := pc) Xo' cX') (Y'' : PlaceLift (pc := pc) Xo'' cX'')
    (j : Matrix (Xo × Xo') Xo'' ℂ) (U : Matrix (Y.Λ.L × Y'.Λ.L) Y''.Λ.L ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = balanceWith sort Y.Λ.bim.r Y'.Λ.bim.l ∧
    (∀ η, U * Y''.Λ.bim.l η = (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)) * U) ∧
    (∀ η, U * Y''.Λ.bim.r η = ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.bim.r η) * U) ∧
    (∀ T, ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ U) * Y''.R T =
      (Y.R T ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.R T).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
        (U ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) ∧
    -- the padding `φ''` of the product
    ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ U) * Y''.Λ.φ *
        (jᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      (Y.Λ.φ ⊗ₖ (1 : Matrix Y'.Λ.L Y'.Λ.L ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ Y'.Λ.φ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) ∧
    -- the padding `ψ''` of the product
    ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ j) * Y''.Λ.ψ =
      (Y.Λ.ψ ⊗ₖ (1 : Matrix Xo' Xo' ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Y'.Λ.ψ).submatrix id (Equiv.prodAssoc _ _ _) *
        (U ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))

/-- **(L2), the lift of a product**: `(X ⊗ X')^♮ = X^♮ ⊗_𝒩 X'^♮`. -/
def rule_L2_product (Y : Lifted X) (Y' : Lifted X') (Y'' : Lifted X'') : Prop :=
  ∀ j, IsJuxt X X' X'' j → ∃ U, IsProductLift Y Y' Y'' j U

/-- **(L2), the lift of a product of maps**: `(f ⊗ f')^♮ = f^♮ ⊗_𝒩 f'^♮` for maps `f : X → X₁`,
`f' : X' → X₁'` of `𝔉₀`, between the juxtapositions `X'' = X ⊗ X'` and `X₁'' = X₁ ⊗ X₁'`, read through the
identifications `U`, `U₁` of their lifts with the products of the lifts. -/
def rule_L2_tensor {X₁ X₁' X₁'' : GradeZeroRange M d sort pc FP} (Y : Lifted X) (Y' : Lifted X')
    (Y'' : Lifted X'') (Y₁ : Lifted X₁) (Y₁' : Lifted X₁') (Y₁'' : Lifted X₁'') : Prop :=
  ∀ (j : Matrix (X.Xo × X'.Xo) X''.Xo ℂ) (j₁ : Matrix (X₁.Xo × X₁'.Xo) X₁''.Xo ℂ) U U₁ f f' fl fl' Fl,
    IsJuxt X X' X'' j → IsJuxt X₁ X₁' X₁'' j₁ → IsProductLift Y Y' Y'' j U → IsProductLift Y₁ Y₁' Y₁'' j₁ U₁ →
    F0Map X X₁ f → F0Map X' X₁' f' → IsLiftOf Y Y₁ f fl → IsLiftOf Y' Y₁' f' fl' →
    IsLiftOf Y'' Y₁'' (j₁ᴴ * (f ⊗ₖ f') * j) Fl → U₁ * Fl = (fl ⊗ₖ fl') * U

variable (M sort pc) in
/-- The unit `u_E` of the host `E = (V Vᵛ)^c`: the cup of `V Vᵛ` cut by the place. -/
def hostUnit : G × strType q (padded []) → ℂ :=
  returning (shoreKindCharts M) sort pc (padded []) *ᵥ
    fun a => if (paddedEquiv [] a.2).1 = (paddedEquiv [] a.2).2.2 then 1 else 0

variable (M sort pc) in
/-- The element `ŷ` of the host by which a central element `y` of `𝒩` acts on `M` from the right:
`ŷ = r₁(y) u_E`. -/
def hostHat (y : G → ℂ) : G × strType q (padded []) → ℂ :=
  junctionAt (shoreKindCharts M) sort [true] [false] (T := padded []) rfl y *ᵥ hostUnit M sort pc

variable (M sort pc) in
/-- The cap of the leg on the two middle letters of `V Vᵛ V Vᵛ`, onto `V Vᵛ`. -/
def hostCapMid : Matrix (G × strType q (padded [])) (G × strType q [true, false, true, false]) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 ∧ (paddedEquiv [] a.2).1 = b.2.1 ∧ (paddedEquiv [] a.2).2.2 = b.2.2.2.2.1 ∧
    b.2.2.1 = b.2.2.2.1 then 1 else 0

variable (M sort pc) in
/-- **The product of the host** `m_E = ε_{V,Vᵛ}` (Lemma 15.43(i)): on two copies of `E = (V Vᵛ)^c`, cut to
the place, the two strings concatenated, the cap of the leg applied to the two letters in the middle, cut
to the place. -/
def hostMul : Matrix (G × strType q (padded [])) ((G × strType q (padded [])) × (G × strType q (padded []))) ℂ :=
  returning (shoreKindCharts M) sort pc (padded []) * hostCapMid M sort *
    strConcatTo (shoreKindCharts M) sort (padded []) (padded []) [true, false, true, false] rfl *
    (returning (shoreKindCharts M) sort pc (padded []) ⊗ₖ returning (shoreKindCharts M) sort pc (padded []))

variable (M sort pc) in
/-- **A central element of the host**: a vector of `E` that commutes with every vector of `E` for the
product of the host. -/
def HostCentral (h : G × strType q (padded []) → ℂ) : Prop :=
  returning (shoreKindCharts M) sort pc (padded []) *ᵥ h = h ∧
    ∀ h' : G × strType q (padded []) → ℂ, returning (shoreKindCharts M) sort pc (padded []) *ᵥ h' = h' →
      hostMul M sort pc *ᵥ (fun p => h p.1 * h' p.2) = hostMul M sort pc *ᵥ (fun p => h' p.1 * h p.2)

variable (M sort) in
/-- A central element of the list algebra. -/
def ListCentral (y : G → ℂ) : Prop :=
  ∀ η, CodeFamily.frameProd (shoreFamily M) sort y η = CodeFamily.frameProd (shoreFamily M) sort η y

variable (M sort pc) in
/-- **`y ↦ ŷ` is an isomorphism of the centres** (Lemma 15.43, (L3)): it carries central elements of `𝒩`
to central elements of the host, is multiplicative, and is a bijection of the two centres. -/
def hostHat_centres : Prop :=
  (∀ y, ListCentral M sort y → HostCentral M sort pc (hostHat M sort pc y)) ∧
  (∀ y y', ListCentral M sort y → ListCentral M sort y' →
    hostHat M sort pc (CodeFamily.frameProd (shoreFamily M) sort y y') =
      hostMul M sort pc *ᵥ (fun p => hostHat M sort pc y p.1 * hostHat M sort pc y' p.2)) ∧
  (∀ h, HostCentral M sort pc h → ∃! y, ListCentral M sort y ∧ hostHat M sort pc y = h)

/-- The passage of an object of grade zero through a wire `T^c` that the fine classes pass, by the
passages `W` of the fine classes: those of the letters of its string, compressed to the range. -/
def GradeZeroRange.passAt (X : GradeZeroRange M d sort pc FP) {T : List Bool}
    (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    Matrix ((G × strType q T) × X.Xo) (X.Xo × (G × strType q T)) ℂ :=
  ((1 : Matrix (G × strType q T) _ ℂ) ⊗ₖ X.inclᴴ) * stringPass d (finePassOf W) X.word *
    (X.incl ⊗ₖ (1 : Matrix (G × strType q T) _ ℂ))

/-- **(L3) The own place**: `y ↦ ŷ` is an isomorphism of the centres; the two actions of a central element
`y` on `X^♮` agree if and only if `ŷ` is transparent for the passage of `X` through the host; for `y = p_c`
they agree, `p_c X^♮ = p_c 𝒩 ⊗ X` (by `W`), and the passage `R_{X,T}`, cut by `p_c` at both ends, is the
passage of `X` through the string `T^c` returning to the place, by the passages `FPc` of Lemma 15.39. -/
def rule_L3 (Y : Lifted X)
    (FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) : Prop :=
  hostHat_centres M sort pc ∧
  (∀ y : G → ℂ, ListCentral M sort y →
    (Y.Λ.bim.l y = Y.Λ.bim.r y ↔ Transparent (X.pass []) (hostHat M sort pc y))) ∧
  Y.Λ.bim.l pc = Y.Λ.bim.r pc ∧
  ∃ W : Matrix Y.Λ.L (G × X.Xo) ℂ, Wᴴ * W = listLeft Fo sort pc ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) ∧
    W * Wᴴ = Y.Λ.bim.l pc ∧ (∀ η, W * (listLeft Fo sort η ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) = Y.Λ.bim.l η * W) ∧
    -- the passage `R_{X,T}`, cut by `p_c` at both ends, is the passage of Lemma 15.39 through `T^c`
    ∀ T : List Bool,
      Y.R T * (balanceWith sort Y.Λ.bim.r (adjLeft (Y := strType q T) Fo sort) *
          ((W * Matrix.of fun (p : G × X.Xo) (x : X.Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0) ⊗ₖ
            (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) *
        ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T) =
      balanceWith sort (adjRight Fo sort ((shoreKindCharts M).strCarrier T)) Y.Λ.bim.l *
          ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
            (W * Matrix.of fun (p : G × X.Xo) (x : X.Xo) => pc p.1 * if p.2 = x then (1 : ℂ) else 0)) *
        X.passAt (FPc T) * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc T)

/-- **(15.relrule)**: the passage of the lift through `T` commutes with `E`. -/
def relRule (Y : PlaceLift (pc := pc) Xo cX) (T : List Bool) (E : Matrix (G × strType q T) (G × strType q T) ℂ) : Prop :=
  Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ E) = (E ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T

variable (M sort) in
/-- A map between strings with lists adjoined commutes with the two actions of `𝒩`. -/
def ActsCommute (T T' : List Bool) (f : Matrix (G × strType q T') (G × strType q T) ℂ) : Prop :=
  ∀ η, f * adjLeft Fo sort η = adjLeft Fo sort η * f ∧
    f * adjRight Fo sort ((shoreKindCharts M).strCarrier T) η =
      adjRight Fo sort ((shoreKindCharts M).strCarrier T') η * f

/-- **(L4) The projection rule**: for every realisable idempotent `E` of `𝒩 ⊗ T` that commutes with the
two actions, `R_{X,T} (1 ⊗ E) = (E ⊗ 1) R_{X,T}`. (The form for a string of wires, each the range of a
realisable projection on a string of legs that commutes with the two actions, is the case of the
concatenated string, by (L1).) -/
def rule_L4 (Y : PlaceLift (pc := pc) Xo cX) : Prop :=
  ∀ (T : List Bool) (E : Matrix (G × strType q T) (G × strType q T) ℂ),
    (shoreKindCharts M).Realisable sort T T E → E * E = E → ActsCommute M sort T T E → relRule Y T E

/-- **(15.anchor)**: `R_{X,T'} (1 ⊗ f) = (f ⊗ 1) R_{X,T}`. -/
def anchorRule (Y : PlaceLift (pc := pc) Xo cX) (T T' : List Bool) (f : Matrix (G × strType q T') (G × strType q T) ℂ) : Prop :=
  Y.R T' * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.R T

/-- **The lift passes `g : 𝒩 → 𝒩 ⊗ T` unchanged**: `R_{X,T} (1 ⊗ g) = g ⊗ 1` on `X^♮`, with
`X^♮ = X^♮ ⊗_𝒩 𝒩 = 𝒩 ⊗_𝒩 X^♮`. -/
def LiftPassesUnchanged (Y : PlaceLift (pc := pc) Xo cX) (T : List Bool) (g : Matrix (G × strType q T) G ℂ) : Prop :=
  Y.R T * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ g) * (Matrix.of fun (p : Y.Λ.L × G) (x : Y.Λ.L) =>
      if p.1 = x then (1 : ℂ) else 0) =
    (g ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort (listRight Fo sort) Y.Λ.bim.l *
      (Matrix.of fun (p : G × Y.Λ.L) (x : Y.Λ.L) => if p.2 = x then (1 : ℂ) else 0)

/-- **(L5) The anchor rule**: for a realisable map `f : 𝒩 ⊗ T → 𝒩 ⊗ T'` that commutes with the two
actions and a map `g : 𝒩 → 𝒩 ⊗ T` that commutes with the two actions, with `f g ≠ 0`, such that the
lift passes `g` and `f g` unchanged, `R_{X,T'} (1 ⊗ f) = (f ⊗ 1) R_{X,T}`, and the same for `f^*`. -/
def rule_L5 (Y : PlaceLift (pc := pc) Xo cX) : Prop :=
  ∀ (T T' : List Bool) (f : Matrix (G × strType q T') (G × strType q T) ℂ) (g : Matrix (G × strType q T) G ℂ),
    (shoreKindCharts M).Realisable sort T T' f → ActsCommute M sort T T' f →
    (∀ η, g * listLeft Fo sort η = adjLeft Fo sort η * g) →
    (∀ η, g * listRight Fo sort η = adjRight Fo sort ((shoreKindCharts M).strCarrier T) η * g) →
    f * g ≠ 0 → LiftPassesUnchanged Y T g → LiftPassesUnchanged Y T' (f * g) →
    anchorRule Y T T' f ∧ anchorRule Y T' T fᴴ

end SymPlGH.Paper.Section15Steps
