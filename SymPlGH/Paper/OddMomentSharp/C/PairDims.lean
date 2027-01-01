module

public import SymPlGH.Decision.Bounded.PairSkel
public import SymPlGH.Paper.OddMomentBounds.PaperBounds
public import SymPlGH.Paper.OddMomentSharp.C.Comparisons

/-!
# The bounded pair theorem at the dimensions of the letters (Theorem 43.9)

The bounded pair theorem `Decision.Bounded.pair_shapeDataC` bounds its skeleton through one integer `p` for both the
generators and the central letters (`p` and `p²` coordinates) and a reference with `k ≤ p` coordinates, and it
counts `2n + 2` letters in a comparison word. Here the same construction is bounded through the dimensions
themselves: at most `a` coordinates for a generator `P`, at most `z` for a central letter `Z`, at most `k` for the
reference, with no relation between them, and comparison words of at most `n + 2` letters
(`PairSetup.exists_decompositions_cmp`).

The length function of the shapes is `G(l) = 4 (l + n_cmp + 1) + n_cmp d_G + 2 l` with `n_cmp = n + 2` and `d_G` the
leaves of the given generators (`dGl`); at one generator it is the function `G` of Theorem 43.9 at `l_pre = d_G`
(`dGl_one`), so the lengths `sharpSeq (dGl 1 d_G)` are the lengths `len_j` of the theorem (`sharpSeq_dGl_one`).

The size depends on the index of the stable interval only through an upper bound `A` of it. The construction with
a given stable index is `pair_shapeData_coreDimsAt` (and `pair_shapeDataC_dimsAt` on the pair data), with size
`pairNormDimsAt A x` for the integers `x = (n, a, z, k, d_G, cnt, litN, extraN)`; the stability at an index is
`StableIndexAt`. The stable interval of the library (`exists_stable_interval`), at the rank count `dRQ` and a tree
on `dVars = 2 k² p₀²` variables with `p₀ = max 1 (dDl · k)`, gives the closed form `pair_shapeDataC_dims` with
size `pairNormDims x` and index bound `pairBndDims x`; both are computable.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces.Pair.PairSetup (blockBound)
open SymPlGH.Algorithm.Language SymPlGH.Decision.Bounded

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

/-! ### The numbers -/

/-- The integers `(n, a, z, k, d_G, cnt, litN, extraN)`: the bound `n` of the generators, the dimension bounds `a`
of a generator, `z` of a central letter and `k` of the reference, the leaves `d_G` and the number `cnt` of the
given generators and slots, and the literal and extension budgets. -/
abbrev DimsInts := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

section Params

variable (n a z k dG cnt A : ℕ)

/-- The bound `n_cmp = n + 2` of the letters of a comparison word: one central letter for each generator and the
two further wires. -/
def cmpLen : ℕ := n + 2

/-- The length function `G(l) = 4 (l + n_cmp + 1) + n_cmp d_G + 2 l` of the shapes. -/
def dGl (l : ℕ) : ℕ := 4 * (l + cmpLen n + 1) + cmpLen n * dG + 2 * l

/-- The bound `(n + n²) z²` of the two exchangeable letters. -/
def dDl : ℕ := (n + n * n) * (z * z)

/-- The bound `max k (n z) · a^n k` of a remainder and of its dual. -/
def dRm : ℕ := max k (n * z) * (a ^ n * k)

/-- The bound on all letter dimensions and the reference. -/
def dDm : ℕ := k + dDl n z + dRm n a z k + 1

/-- The bound on the number of maps `b` for a pair of remainders: the dimension of the endomorphisms of their
product. -/
def dNb : ℕ := (dRm n a z k * dRm n a z k) ^ 2

/-- The bound on the total dimension of the endomorphism spaces of the products of two remainders. -/
def dRQ : ℕ := pNl n * pNl n * dNb n a z k

/-- The bound `p₀ = max 1 (dDl · k)` of the states per letter. -/
def dP0 : ℕ := max 1 (dDl n z * k)

/-- The number `2 k² p₀²` of real coordinates of the tuples of unitaries of the jointly faithful readings. -/
def dVars : ℕ := 2 * (k * k) * dP0 n z k * dP0 n z k

/-- The index bound of the library's stable interval at these counts: `dRQ` rank increases and the height of the
tree of leading monomials on `dVars` variables. -/
def dIdx : ℕ := dRQ n a z k + SymPlGH.Decision.Bounds.treeHeight (dVars n z k)
  (fun j => sharpSeq (dGl n dG) (dRQ n a z k + (j + 1)))

/-- The stable length `len_A` at an index bound `A`. -/
def dM : ℕ := sharpSeq (dGl n dG) A

/-- The bound on the leaves of the words of the data. -/
def dLw : ℕ := dM n dG A + cmpLen n + dG + 4

/-- The bound on the number of symmetric generators. -/
def dNs : ℕ := 2 + (k * k + 1) * (2 ^ (dM n dG A + 1) * dP0 n z k ^ dM n dG A)

/-- The bound on the number of slots. -/
def dSlots : ℕ := cnt + 4 + 2 * pNl n + (pNl n + 1) * ((pNl n + 1) * dNb n a z k) +
  pNl n * (pNl n * blockBound n) + dNs n z k dG A + 2 * ((pNl n + 1) * k)

/-- The bound on the numbers of the shape without its queries. -/
def dB0 : ℕ := dDm n a z k ^ dLw n dG A + dSlots n a z k dG cnt A + 2 * dLw n dG A + 4 + pNl n + 2 + k +
  blockBound n + dDm n a z k

/-- The bound on the numbers of the shape with its queries. -/
def dBf : ℕ := dB0 n a z k dG cnt A + qBound 2 (hLeaves (dB0 n a z k dG cnt A))

end Params

/-- The integers of the skeleton facts: `(n, a, k, d_G, cnt, litN, extraN)`. -/
def DimsInts.pair (x : DimsInts) : PairInts :=
  (x.1, x.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2)

/-- **The index bound at a bound `A` of the stable index.** -/
def pairBndDimsAt (A : ℕ) (x : DimsInts) : ℕ :=
  dBf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 A

/-- **The size bound at a bound `A` of the stable index.** -/
def pairNormDimsAt (A : ℕ) (x : DimsInts) : ℕ :=
  shapeNorm ⟨pairBndDimsAt A x, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩

/-- The bound of the stable index from the library's stable interval. -/
def pairIdxDims (x : DimsInts) : ℕ := dIdx x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1

/-- **The index bound of the bounded pair theorem at the dimensions.** -/
def pairBndDims (x : DimsInts) : ℕ := pairBndDimsAt (pairIdxDims x) x

/-- **The size bound of the bounded pair theorem at the dimensions.** -/
def pairNormDims (x : DimsInts) : ℕ := pairNormDimsAt (pairIdxDims x) x

/-! ### At one generator -/

theorem cmpLen_one : cmpLen 1 = SymPlGH.Paper.OddMomentBounds.cmpWires := rfl

/-- At one generator the length function is the function `G` of Theorem 43.9 at `l_pre = d_G`. -/
theorem dGl_one (dG : ℕ) : dGl 1 dG = SymPlGH.Paper.OddMomentBounds.oddMomentG dG := by
  funext l
  unfold dGl cmpLen SymPlGH.Paper.OddMomentBounds.oddMomentG SymPlGH.Paper.OddMomentBounds.cmpWires
  rfl

/-- At one generator the lengths of the shapes are the lengths `len_j` of Theorem 43.9. -/
theorem sharpSeq_dGl_one (dG : ℕ) : sharpSeq (dGl 1 dG) = SymPlGH.Paper.OddMomentBounds.oddMomentLen dG := by
  rw [dGl_one]; rfl

theorem dM_one (dG A : ℕ) : dM 1 dG A = SymPlGH.Paper.OddMomentBounds.oddMomentLen dG A := by
  unfold dM; rw [sharpSeq_dGl_one]

/-- At one generator the exchangeable letters have dimension at most `2 z²`. -/
theorem dDl_one (z : ℕ) : dDl 1 z = 2 * (z * z) := by unfold dDl; ring

/-- At one generator and a reference of dimension one a remainder has dimension at most `z a`. -/
theorem dRm_one {a z : ℕ} (hz : 1 ≤ z) : dRm 1 a z 1 = z * a := by
  unfold dRm; rw [one_mul, max_eq_right hz, pow_one, mul_one]

/-! ### Stability at an index -/

section Stable

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {κ : Type} {D : Bool → C}

/-- **Stability at an index** (Lemma 43.8): along the lengths `m_a = sharpSeq Gl a`, the spans of the
maps through words of length at most `m_a` on the products `R̄_i R_j` do not grow up to length `2 (G(m_a) + m_a)`,
and the symmetric spaces at `m_{a+1}` lie in those at `m_a`. -/
def StableIndexAt (d : MonoidalDagger C) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (dR : Option κ → C)
    (R : κ → C) (r : 𝟙_ C ⟶ D false ⊗ D true) (s : 𝟙_ C ⟶ D true ⊗ D false) (Gl : ℕ → ℕ) (a : ℕ) : Prop :=
  (∀ t : Option κ × Option κ,
      throughSpan (real D) (fun w => wlen w ≤ 2 * (Gl (sharpSeq Gl a) + sharpSeq Gl a)) (dR t.1 ⊗ rem R t.2) =
        throughSpan (real D) (fun w => wlen w ≤ sharpSeq Gl a) (dR t.1 ⊗ rem R t.2)) ∧
    ∀ U V, (stSpaces (d := d) fin r s (sharpSeq Gl (a + 1))).S U V ≤ (stSpaces (d := d) fin r s (sharpSeq Gl a)).S U V

variable {R : κ → C} {d : MonoidalDagger C}

/-- **The library's stable interval** (Lemma 43.8): for jointly faithful ordinary readings whose coordinates fit
`K` real variables, some index at most the total dimension of the endomorphism spaces of the products of two
remainders plus the height of the tree of leading monomials is stable. -/
theorem exists_stableIndexAt_of_jointRead [Fintype κ] (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (dR : Option κ → C) (dw : Word Bool → Word Bool) (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V))
    (hdw : ∀ V, wlen (dw V) = wlen V)
    {Z : CentralLetters D d} {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false} {p : ℕ}
    (J : JointRead Z r s p) {K : ℕ} (hK : J.a * (2 * p * p) ≤ K) (Gl : ℕ → ℕ) :
    ∃ a ≤ (∑ t : Option κ × Option κ, Module.finrank ℂ (dR t.1 ⊗ rem R t.2 ⟶ dR t.1 ⊗ rem R t.2)) +
        SymPlGH.Decision.Bounds.treeHeight K (fun j => sharpSeq Gl
          ((∑ t : Option κ × Option κ, Module.finrank ℂ (dR t.1 ⊗ rem R t.2 ⟶ dR t.1 ⊗ rem R t.2)) + (j + 1))),
      StableIndexAt d fin dR R r s Gl a := by
  have hg : ∀ m, m ≤ 2 * (Gl m + m) := fun m => by omega
  obtain ⟨a, ha, hQ, hS⟩ := exists_stable_interval fin dR dw pairW hdw J
    SymPlGH.Tensor.Symmetry.fixedTensorsStatement (jcoordEmb J.n J.n_le hK) (fun m => 2 * (Gl m + m)) hg
    (le_refl 6)
  exact ⟨a, ha, hQ, hS⟩

/-- **Bounded sharp data at a stable index** (Lemma 43.8): the construction of `exists_boundedSharpData_card`
from the stability at a given index `a`, with at most `dim End(R̄_i R_j)` maps `b` for each pair. -/
theorem exists_boundedSharpData_of_stable [Fintype κ]
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (Z : CentralLetters D d) {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false}
    (dR : Option κ → C) (pairR : ∀ i, ExactPairing (dR i) (rem R i))
    (dw : Word Bool → Word Bool) (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V))
    (hdw : ∀ V, wlen (dw V) = wlen V) (E : Decompositions κ Bool R D) (hE : E.Isometric d) {e : ℕ}
    (hEl : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ e) (Gl : ℕ → ℕ) (hGl : ∀ m, 2 * m + 2 * e + 4 ≤ Gl m)
    {a : ℕ} (hst : StableIndexAt d fin dR R r s Gl a) :
    ∃ bs : RemainderMaps κ Bool R D, (∀ i j, Finite (bs.idx i j)) ∧
      (∀ i j, Nat.card (bs.idx i j) ≤ Module.finrank ℂ (dR i ⊗ rem R j ⟶ dR i ⊗ rem R j)) ∧
      (∀ i j (x : bs.idx i j), ∃ l : List Bool, bs.word x = canonL l ∧ l.length ≤ sharpSeq Gl a) ∧
      (∀ i j (x : bs.idx i j), wlen (bs.word x) ≤ sharpSeq Gl a) ∧
      AppendChecks (stSpaces (d := d) fin r s (sharpSeq Gl a)) bs (centralPassages R Z) E
        (listGens (stGens fin r s (sharpSeq Gl a))) ∧
      (∀ g ∈ stGens fin r s (sharpSeq Gl a), g.2.2 ∈ (stSpaces (d := d) fin r s (sharpSeq Gl a)).S g.1 g.2.1) ∧
      ∀ i U j V, wlen U + wlen V ≤ Gl (sharpSeq Gl a) →
        H (stSpaces (d := d) fin r s (sharpSeq Gl a)) bs i U j V = ⊤ := by
  obtain ⟨hQ, hS⟩ := hst
  set m := sharpSeq Gl a
  have hQ' : ∀ i j, throughSpan (real D) (fun w => wlen w ≤ Gl m) (dR i ⊗ rem R j) ≤
      throughSpan (real D) (fun w => wlen w ≤ m) (dR i ⊗ rem R j) := fun i j => by
    refine le_trans (throughSpan_mono (real D) (fun w hw => ?_) _) (hQ (i, j)).le
    omega
  obtain ⟨bs, hbs, hcard, hcan, hbw, hfac⟩ := exists_remainderMaps_at_card rows fin dR pairR dw pairW hdw hQ'
  have hS' : ∀ U V, (stSpaces (d := d) fin r s (2 * (Gl m + m))).S U V ≤ (stSpaces (d := d) fin r s m).S U V :=
    hS
  obtain ⟨hA, hsg, hH⟩ := passing_of_stable_core fin r s dw pairW hdw Z E hE hEl bs hbw hfac hS' (hGl m)
  exact ⟨bs, hbs, hcard, hcan, hbw, hA, hsg, hH⟩

end Stable

/-! ### The bounded pair theorem at the dimensions -/

universe u v

/-- **The bounded pair theorem from the data of the finite tests, at the dimensions and a stable index**
(Theorem 43.9, Lemmas 43.1, 43.2, 43.6 and 43.8): the skeleton of `pair_shapeData_coreN` for letters of dimension
at most `dDl n z`, remainders and their duals of dimension at most `dRm n a z k`, a reference with at most `k`
coordinates, comparison words of at most `n + 2` letters, and an index `≤ A` stable for the length function
`dGl n d_G`; its index bound is `pairBndDimsAt A x` and every extension within the budget has size at most
`pairNormDimsAt A x`. -/
theorem pair_shapeData_coreDimsAt {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    {Γ : Type} [Fintype Γ] {n a z k : ℕ} (hn : Fintype.card Γ ≤ n) (hk : F.k ≤ k)
    (D : Bool → TargetRanges d) (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))
    {r : 𝟙_ (TargetRanges d) ⟶ D false ⊗ D true} {s : 𝟙_ (TargetRanges d) ⟶ D true ⊗ D false}
    (hc : ConjugateCups (TargetRanges d) (DaggerKaroubi.monoidalDagger d) D r s)
    (hx : s ≫ Z.hb true (D false) = r)
    (R : Finset Γ × Bool → TargetRanges d) (dR : Option (Finset Γ × Bool) → TargetRanges d)
    (pairR : ∀ i, ExactPairing (dR i) (rem R i)) (pairW : ∀ V, ExactPairing (real D (dualD V)) (real D V))
    (E : Decompositions (Finset Γ × Bool) Bool R D) (hE : E.Isometric (DaggerKaroubi.monoidalDagger d))
    (hEw0 : ∀ i l, ∀ x ∈ E.blocks i l, wlen x.2.1 ≤ cmpLen n)
    (hEn0 : ∀ i l, (E.blocks i l).length ≤ blockBound n)
    (rows : ∀ X : TargetRanges d, (DaggerKaroubi.monoidalDagger d).toComplexDagger.RowState X)
    (fin : ∀ X Y : TargetRanges d, FiniteDimensional ℂ (X ⟶ Y))
    (hD : ∀ b, Fintype.card (G.ranges.obj (D b)).bim.ι ≤ dDl n z)
    (hR : ∀ i, Fintype.card (G.ranges.obj (rem R i)).bim.ι ≤ dRm n a z k)
    (hdR : ∀ i, Fintype.card (G.ranges.obj (dR i)).bim.ι ≤ dRm n a z k)
    (hunitk : Fintype.card (G.ranges.obj (𝟙_ (TargetRanges d))).bim.ι ≤ k)
    (dG cnt litN extraN : ℕ) (hs : List DSlot)
    (Gs : List (Σ X Y : Word (Bool ⊕ (Finset Γ × Bool)), real (gl R D) X ⟶ real (gl R D) Y))
    (hcw : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) (hcnt : hs.length + Gs.length ≤ cnt)
    (hhs : ∀ h ∈ hs, h.Within dG litN) (A : ℕ)
    (hst : ∃ ia ≤ A, StableIndexAt (DaggerKaroubi.monoidalDagger d) fin dR R r s (dGl n dG) ia) :
    ∃ (s₀ : Shape) (A₀ : ℕ → FM),
      SkelFacts G.ranges R D id_zeroRangeOf (DimsInts.pair (n, a, z, k, dG, cnt, litN, extraN))
        (fun _ => pairBndDimsAt A (n, a, z, k, dG, cnt, litN, extraN)) hs Gs s₀ A₀ ∧
      ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
        tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ extraN →
        tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pairNormDimsAt A (n, a, z, k, dG, cnt, litN, extraN) ∧
        SkelModel G.ranges R D id_zeroRangeOf (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) := by
  classical
  have hΓ : Fintype.card Γ ≤ n := hn
  have hsize := finrank_states_le_units G.ranges D hD hunitk
  -- the decomposition blocks
  have hEl : ∀ i l, ∀ x ∈ E.normal.blocks i l, wlen x.2.1 ≤ cmpLen n := fun i l x hx => by
    obtain ⟨y, hy, -, e⟩ := Decompositions.wlen_normal hx
    rw [e]; exact hEw0 i l y hy
  have hEw : ∀ i l, ∀ x ∈ E.normal.blocks i l, nlv x.2.1 + 1 ≤ cmpLen n + 2 := fun i l x hx => by
    obtain ⟨y, hy, e, -⟩ := Decompositions.wlen_normal hx
    rw [e]; have := nlv_canonL (wlistL y.2.1); rw [length_wlistL] at this
    have := hEw0 i l y hy; omega
  have hEn : ∀ i l, (E.normal.blocks i l).length ≤ blockBound n := fun i l => by
    rw [Decompositions.length_normal]; exact hEn0 i l
  -- the bounded sharp data at the stable index (Lemma 43.8)
  obtain ⟨ia, ha, hsti⟩ := hst
  obtain ⟨bs, hbs, hbn, hcan, hbw, hA, hsg, hH⟩ :=
    exists_boundedSharpData_of_stable rows fin Z dR pairR dualD pairW wlen_dualD E.normal
      (Decompositions.normal_isometric hE) hEl (dGl n dG) (fun m' => by unfold dGl; omega) hsti
  have hEnd : ∀ i j, Module.finrank ℂ (dR i ⊗ rem (R) j ⟶ dR i ⊗ rem (R) j) ≤ dNb n a z k := fun i j => by
    have h1 := card_tensor_obj_le G.ranges (dR i) (rem (R) j)
    have h2 : Fintype.card (G.ranges.obj (dR i ⊗ rem (R) j)).bim.ι ≤ dRm n a z k * dRm n a z k :=
      h1.trans (Nat.mul_le_mul (hdR i) (hR j))
    refine (finrank_hom_le G.ranges _ _).trans ?_
    unfold dNb; rw [pow_two]; exact Nat.mul_le_mul h2 h2
  have hm : sharpSeq (dGl n dG) ia ≤ dM n dG A := sharpSeq_mono _ ha
  -- the numbers of the skeleton
  have hzc : Fintype.card (G.ranges.obj (zeroRangeOf d)).bim.ι ≤ k :=
    (card_ranges_le G (zeroRangeOf d)).trans ((card_unit_obj G).le.trans (by
      change Fintype.card (Fin F.k) ≤ k; rw [Fintype.card_fin]; exact hk))
  have hDmD : dDl n z ≤ dDm n a z k := by unfold dDm; omega
  have hDmR : dRm n a z k ≤ dDm n a z k := by unfold dDm; omega
  have hDmk : k ≤ dDm n a z k := by unfold dDm; omega
  have hdimsB : ∀ x ∈ bimDims G.ranges (R) (D) (zeroRangeOf d), x ≤ dDm n a z k :=
    bimDims_le G.ranges (R) (D) (zeroRangeOf d) (fun b => (hD b).trans hDmD)
      (fun l => (hR (some l)).trans hDmR) (hzc.trans hDmk)
  have hDm := dimU_le (bimA G.ranges (R) (D) (zeroRangeOf d))
    (bim_hcard G.ranges id_zeroRangeOf) (hk.trans hDmk) hdimsB
  have hcardκ : Fintype.card (Finset Γ × Bool) + 2 ≤ pNl n := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_bool]
    unfold pNl
    have : 2 ^ Fintype.card Γ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hΓ
    rw [pow_succ]; omega
  have hdl : (bimDims G.ranges (R) (D) (zeroRangeOf d)).length ≤ pNl n := by
    simp only [bimDims, List.length_map, List.length_range]; omega
  have hp01 : 1 ≤ dP0 n z k := le_max_left _ _
  have hsgl : (stGens fin r s (sharpSeq (dGl n dG) ia)).length ≤ dNs n z k dG A := by
    have h1 := length_statesList_le fin hp01 hsize (sharpSeq (dGl n dG) ia)
    have h2 : (k * k + 1) * (2 ^ ((sharpSeq (dGl n dG) ia) + 1) * dP0 n z k ^ (sharpSeq (dGl n dG) ia)) ≤
        (k * k + 1) * (2 ^ (dM n dG A + 1) * dP0 n z k ^ dM n dG A) :=
      Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right hp01 hm))
    simp only [stGens, List.length_append, cupsList, List.length_cons, List.length_nil]
    unfold dNs; omega
  have hNb : ∀ i j, Nat.card (bs.idx i j) ≤ dNb n a z k := fun i j => (hbn i j).trans (hEnd i j)
  have hLw : dM n dG A + cmpLen n + dG + 4 = dLw n dG A := rfl
  have hbsw : ∀ i j (x : bs.idx i j), nlv (bs.word x) + 1 ≤ dLw n dG A := fun i j x => by
    obtain ⟨l, e, hl⟩ := hcan i j x
    rw [e]; have := nlv_canonL l; omega
  have hEw' : ∀ i l, ∀ x ∈ E.normal.blocks i l, nlv x.2.1 + 1 ≤ dLw n dG A := fun i l x hx => by
    have := hEw i l x hx; omega
  have hsgw : ∀ g ∈ stGens fin r s (sharpSeq (dGl n dG) ia),
      nlv g.1 ≤ dLw n dG A ∧ nlv g.2.1 ≤ dLw n dG A := fun g hg => by
    have := nlv_stGens fin hg; omega
  have hcw' : ∀ g ∈ declConsts (R) (D) hs ++ Gs,
      nlv g.1 + 1 ≤ dLw n dG A ∧ nlv g.2.1 + 1 ≤ dLw n dG A := fun g hg => by
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨h1, h2⟩ := nlv_declConsts (R) (D) hs g hg
      omega
    · have := hcw g hg
      rw [← nlv_eq_length_leaves, ← nlv_eq_length_leaves] at this; omega
  have hcl : (declConsts (R) (D) hs).length + Gs.length ≤ cnt := by
    rw [length_declConsts]; exact hcnt
  have hs1 : ((bimDims G.ranges (R) (D) (zeroRangeOf d)).length + 1) *
      (((bimDims G.ranges (R) (D) (zeroRangeOf d)).length + 1) * dNb n a z k) ≤
      (pNl n + 1) * ((pNl n + 1) * dNb n a z k) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  have hs2 : (bimDims G.ranges (R) (D) (zeroRangeOf d)).length *
      ((bimDims G.ranges (R) (D) (zeroRangeOf d)).length * blockBound n) ≤
      pNl n * (pNl n * blockBound n) := Nat.mul_le_mul hdl (Nat.mul_le_mul_right _ hdl)
  have hs3 : ((bimDims G.ranges (R) (D) (zeroRangeOf d)).length + 1) * F.k ≤
      (pNl n + 1) * k := Nat.mul_le_mul (by omega) hk
  have hW := balSkel_withinB (bimDims G.ranges (R) (D) (zeroRangeOf d))
    (bimE G.ranges (R) (D) (zeroRangeOf d))
    (bimA G.ranges (R) (D) (zeroRangeOf d)) (bim_hcard G.ranges id_zeroRangeOf)
    (bimΦ G.ranges (R) (D) (zeroRangeOf d)) (Z) bs hbs
    E.normal (stGens fin r s (sharpSeq (dGl n dG) ia))
    (declConsts (R) (D) hs) Gs (fun _ => none) []
    (Dm := dDm n a z k) (Lw := dLw n dG A) (Nb := dNb n a z k) (Ne := blockBound n)
    (B := dB0 n a z k dG cnt A)
    hDm (by unfold dDm; omega) (by omega) hNb hbsw hEn hEw' hsgw hcw'
    (by unfold dB0; omega) (by unfold dB0 dSlots; omega) (by unfold dB0; omega) (by unfold dB0; omega)
    (by unfold dB0; omega) (by unfold dB0; omega) (fun x hx => (hdimsB x hx).trans (by unfold dB0; omega))
  have hG : ∀ g ∈ Gs, cmpLen n * (wlen g.1 + wlen g.2.1) ≤ dGl n dG (sharpSeq (dGl n dG) ia) := fun g hg => by
    have h1 := hcw g hg
    have w1 : wlen g.1 ≤ (leaves g.1).length := by
      rw [← wlen_leaves]; exact List.length_filter_le _ _
    have w2 : wlen g.2.1 ≤ (leaves g.2.1).length := by
      rw [← wlen_leaves]; exact List.length_filter_le _ _
    have := Nat.mul_le_mul_left (cmpLen n) (show wlen g.1 + wlen g.2.1 ≤ dG by omega)
    unfold dGl; omega
  have hdB : dG ≤ dB0 n a z k dG cnt A := by unfold dB0 dLw; omega
  obtain ⟨s₀, A₀, hF, hM⟩ := bim_declFacts G.ranges (R) (D) id_zeroRangeOf
    (Z) bs hbs E.normal
    (stGens fin r s (sharpSeq (dGl n dG) ia)) hs Gs rfl hc hx
    (stSpaces (d := DaggerKaroubi.monoidalDagger d) fin r s
      (sharpSeq (dGl n dG) ia)) hA hsg (cmpLen n) (dGl n dG (sharpSeq (dGl n dG) ia))
    (by unfold cmpLen; omega) hEl hH hG
    (DimsInts.pair (n, a, z, k, dG, cnt, litN, extraN))
    (fun _ => pairBndDimsAt A (n, a, z, k, dG, cnt, litN, extraN)) hW hhs hdB le_rfl
  exact ⟨s₀, A₀, hF, fun tl extra htl hb => hM tl extra htl hb⟩

end SymPlGH.Paper.OddMomentSharp
