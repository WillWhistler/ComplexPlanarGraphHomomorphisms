module

public import SymPlGH.Paper.Section44PrintedRows
public import SymPlGH.Paper.Section44WrapDims
public import SymPlGH.Paper.OddMomentShapesLeaves
public import SymPlGH.Paper.OddMomentSharp.C.PairDims
public import SymPlGH.Paper.OddMomentSharp.C.StableIndex

/-!
# The listed data at the stable length of the build (Theorem 44.4, Step 5)

In Step 5 of the proof of Theorem 44.4 the stable interval is found first, for the function `G` of
row 25 (`gFun`), at an index at most `n_rk + β` (`printedIdx`, with `β` the height of the tree of
Lemma 43.8); the memberships are then those of maps with at most
`max {l_fix, l_cj (λ + 2 n_cmp + 6)}` plain wires, `λ` the stable length (Table 44.lengths).

`SkelSupplyTAt` is the listed data with the requests of the grading part (Section 44.2) at given declared
slots and generators. `SkelSupplyQW` is the listed data of a branch in this order: a stable index `ia` within
the bound, and at it generators with a property `Cov ia` of at most `max {l_fix, l_cj (len_ia + 2 n_cmp + 6)}`
wires, and declared slots, carrying `SkelSupplyTAt`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PrintedRows

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open SymPlGH.Decision.Compile.Bal SymPlGH.Algorithm.Language SymPlGH.Decision.Bounded
open SymPlGH.Paper.OddMomentSharp SymPlGH.Decision.Compile.Bal.Graded

/-- **The bound of the stable index of Step 5**: `n_rk + β`, with `β` the height of the tree of Lemma 43.8
formed with `n′_rk` and `n′_var` (the largest number of members of a sequence of the tree). -/
def printedIdx (n ℓ : ℕ) : ℕ :=
  nRk n + treeDepth (nVar n) (fun j => lenSeq n ℓ (nRk n + (j + 1)))

theorem printedIdx_eq (n ℓ : ℕ) : printedIdx n ℓ = nRk n + treeBeta n ℓ := rfl

/-- The stable length at an index within the bound is at most the length `len_{n_rk + β}` of row 26. -/
theorem lenSeq_le_lenListed {n ℓ ia : ℕ} (h : ia ≤ printedIdx n ℓ) : lenSeq n ℓ ia ≤ lenListed n ℓ :=
  sharpSeq_mono (gFun n ℓ) h

/-- The bound of the plain wires of the memberships at the stable length `m` (Table 44.lengths):
`max {l_fix, l_cj (m + 2 n_cmp + 6)}`. -/
def memWires (n ℓ m : ℕ) : ℕ := max (lFix n ℓ) (lCj n ℓ * (m + 2 * nCmp n + 6))

/-- The bound of the plain wires of the memberships is monotone in the stable length. -/
theorem memWires_mono (n ℓ : ℕ) {m m' : ℕ} (h : m ≤ m') : memWires n ℓ m ≤ memWires n ℓ m' :=
  max_le_max le_rfl (Nat.mul_le_mul_left _ (by omega))

universe u v

section Supply

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0)
  (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (dR : Option κ → C)
  (r : 𝟙_ C ⟶ D false ⊗ D true) (s : 𝟙_ C ⟶ D true ⊗ D false)

/-- **The listed data with requests at given declared slots `hs` and listed generators `Gs`, with a property
`Q` of the completed shapes** (Section 44.2): the generators and slots within the integers `prm`, and at every
skeleton with its facts, whose generators of the plain calculus are read by generators of the whole category and
whose queries contain those of the layouts with words of at most `dM` codes, a completion within the budget that is
valid, has the literals of `Env`, the further identities, the replica tests and the requests of the grading part
`gp`, and has the property `Q`, with the data of the recorded dimensions of its presented conjugates at its matrices
(`WrapDimData`, Section 41.4, (SH2) and (VB2)), at slots no larger than slots of the completion. -/
def SkelSupplyTAt (prm : PairInts) (dM : ℕ) (bnd : SkelInts → ℕ) (valid : Shape → Bool)
    (tests : Shape → List TestSpec) (gp : Shape → GPart) (Env : List ℝ → Prop) (Q : Shape → Prop)
    (hs : List DSlot) (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)) : Prop :=
  (∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ prm.2.2.2.1) ∧
    hs.length + Gs.length ≤ prm.2.2.2.2.1 ∧ (∀ h ∈ hs, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1) ∧
    ∀ (s₀ : Shape) (A₀ : ℕ → FM), SkelFacts G R D hz prm bnd hs Gs s₀ A₀ → SkelCover s₀ A₀ → QueriesUpTo s₀ dM →
      ∃ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) ∧
        tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ prm.2.2.2.2.2.2 ∧
        valid (s₀.extend tl extra).fillUniv = true ∧
        (∀ L, Env L → (s₀.extend tl extra).fillUniv.Lits L (s₀.extendA A₀ tl)) ∧
        (s₀.extend tl extra).fillUniv.Extra (s₀.extendA A₀ tl) ∧
        RepSem G R D hz (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) (tests (s₀.extend tl extra).fillUniv) ∧
        TabSem (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) (gp (s₀.extend tl extra).fillUniv) ∧
        Q (s₀.extend tl extra) ∧
        ∃ vs : List DSlot, WrapDimData (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl)
            (gp (s₀.extend tl extra).fillUniv) vs ∧
          ∀ v ∈ vs, v.2.1 ≤ v.1 ∧ ∃ h ∈ tl, v.1 ≤ h.2.1

variable {G R D hz} in
/-- The listed data with a property `Q` have every weaker property. -/
theorem SkelSupplyTAt.mono {prm : PairInts} {dM : ℕ} {bnd : SkelInts → ℕ} {valid : Shape → Bool}
    {tests : Shape → List TestSpec} {gp : Shape → GPart} {Env : List ℝ → Prop} {Q Q' : Shape → Prop}
    {hs : List DSlot} {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
    (h : SkelSupplyTAt G R D hz prm dM bnd valid tests gp Env Q hs Gs) (hQ : ∀ s, Q s → Q' s) :
    SkelSupplyTAt G R D hz prm dM bnd valid tests gp Env Q' hs Gs := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun s₀ A₀ hF hC hQ' => ?_⟩
  obtain ⟨tl, extra, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h4 s₀ A₀ hF hC hQ'
  exact ⟨tl, extra, a1, a2, a3, a4, a5, a6, a7, hQ _ a8, a9⟩

/-- **The listed data of a branch at the stable length of the build** (Theorem 44.4, Step 5; Section 44.2): an
index `ia ≤ printedIdx n ℓ` stable for `gFun n ℓ` on the products of the remainders `dR i ⊗ R j`, and at it
generators `Gs` with the property `Cov ia Gs` of at most `memWires n ℓ (len_ia)` wires, with declared slots `hs`
carrying the listed data with requests `SkelSupplyTAt` at the integers `prm ia` and the membership length `dM`. -/
def SkelSupplyQW (n ℓ : ℕ) (prm : ℕ → PairInts) (dM : ℕ) (bnd : SkelInts → ℕ) (valid : Shape → Bool)
    (tests : Shape → List TestSpec) (gp : Shape → GPart) (Env : List ℝ → Prop) (Q : Shape → Prop)
    (Cov : ℕ → List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y) → Prop) : Prop :=
  ∃ ia, ia ≤ printedIdx n ℓ ∧ StableIndexAt d fin dR R r s (gFun n ℓ) ia ∧
    ∃ (hs : List DSlot) (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)),
      Cov ia Gs ∧ (∀ g ∈ Gs, wlen g.1 + wlen g.2.1 ≤ memWires n ℓ (lenSeq n ℓ ia)) ∧
      SkelSupplyTAt G R D hz (prm ia) dM bnd valid tests gp Env Q hs Gs

end Supply

end SymPlGH.Paper.PrintedRows
