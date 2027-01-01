module

public import SymPlGH.Paper.OddMomentSharp.C.PairDims

/-!
# Bounded sharp shapes from pair data at the dimensions (Theorem 43.9)

The bounded pair theorem in the form `PairShapeDataC` that the branches consume, with the size computed from the
dimensions of the letters (`pair_shapeData_coreDimsAt`), comparison words of at most `n + 2` letters, and a bound
`idx` of the stable index given as a function of the integers `(n, p, k, d_G, cnt)`.

`PairStableBound idx` says that the pair data of every setup bounded by these integers has an index at most
`idx` that is stable for the length function `dGl n d_G` (`StableIndexAt`). From it, `pair_shapeDataC_of_stableBound`
gives `PairShapeDataC (pairNormAtIdx idx) (pairBndAtIdx idx)`: the shapes of `pairNormDimsAt` at the dimensions
`a = max 1 p` of a generator and `z = max 1 p²` of a central letter. The library's stable interval gives the bound
`libIdx` (`pairStableBound_libIdx`), hence `pair_shapeDataC_dims`; a sharper stable interval enters through its own
`PairStableBound`.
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

universe u v

/-- **Skeleton facts at other integers**: the facts `SkelFacts` depend on the integers only through the leaves `d_G`
of the queries and the index bound `bnd prm.skel`, so they pass to integers with the same `d_G` and a larger index
bound. -/
theorem SkelFacts.of_bnd_le {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
    {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {hz : 𝟙 z = 0}
    {prm prm' : PairInts} {bnd bnd' : SkelInts → ℕ} {hs : List DSlot}
    {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)} {s₀ : Shape} {A₀ : ℕ → FM}
    (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hd : prm'.2.2.2.1 = prm.2.2.2.1)
    (hb : bnd prm.skel ≤ bnd' prm'.skel) : SkelFacts G R D hz prm' bnd' hs Gs s₀ A₀ :=
  { hF with
    bound := hF.bound.trans hb
    queries := by rw [hd]; exact hF.queries }

/-! ### The library's stable interval at the dimensions -/

/-- **A stable index at the dimensions from the library's stable interval** (Lemma 43.8): for letters of
dimension at most `dDl n z`, remainders and duals of dimension at most `dRm n a z k` and a reference with at most
`k` coordinates, some index at most `dIdx n a z k d_G` is stable for `dGl n d_G`. -/
theorem exists_stableIndexAt_dims {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    {Γ : Type} [Fintype Γ] {n a z k : ℕ} (hn : Fintype.card Γ ≤ n)
    (D : Bool → TargetRanges d) (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))
    {r : 𝟙_ (TargetRanges d) ⟶ D false ⊗ D true} {s : 𝟙_ (TargetRanges d) ⟶ D true ⊗ D false}
    (hc : ConjugateCups (TargetRanges d) (DaggerKaroubi.monoidalDagger d) D r s)
    (hx : s ≫ Z.hb true (D false) = r)
    (R : Finset Γ × Bool → TargetRanges d) (dR : Option (Finset Γ × Bool) → TargetRanges d)
    (pairW : ∀ V, ExactPairing (real D (dualD V)) (real D V))
    (rows : ∀ X : TargetRanges d, (DaggerKaroubi.monoidalDagger d).toComplexDagger.RowState X)
    (fin : ∀ X Y : TargetRanges d, FiniteDimensional ℂ (X ⟶ Y))
    (hD : ∀ b, Fintype.card (G.ranges.obj (D b)).bim.ι ≤ dDl n z)
    (hR : ∀ i, Fintype.card (G.ranges.obj (rem R i)).bim.ι ≤ dRm n a z k)
    (hdR : ∀ i, Fintype.card (G.ranges.obj (dR i)).bim.ι ≤ dRm n a z k)
    (hunitk : Fintype.card (G.ranges.obj (𝟙_ (TargetRanges d))).bim.ι ≤ k) (dG : ℕ) :
    ∃ ia ≤ dIdx n a z k dG, StableIndexAt (DaggerKaroubi.monoidalDagger d) fin dR R r s (dGl n dG) ia := by
  classical
  obtain ⟨J, hJ⟩ := exists_jointRead Z rows fin hc hx (p := dP0 n z k)
    (finrank_states_le_pos G.ranges D hD hunitk)
  have hJk : J.a ≤ k * k := hJ.trans (finrank_unit_le G.ranges hunitk)
  have hK : J.a * (2 * dP0 n z k * dP0 n z k) ≤ dVars n z k := by
    unfold dVars
    calc J.a * (2 * dP0 n z k * dP0 n z k) ≤ (k * k) * (2 * dP0 n z k * dP0 n z k) :=
          Nat.mul_le_mul_right _ hJk
      _ = 2 * (k * k) * dP0 n z k * dP0 n z k := by ring
  obtain ⟨ia, ha, hst⟩ := exists_stableIndexAt_of_jointRead (R := R) fin dR dualD pairW wlen_dualD J hK (dGl n dG)
  have hEnd : ∀ i j, Module.finrank ℂ (dR i ⊗ rem (R) j ⟶ dR i ⊗ rem (R) j) ≤ dNb n a z k := fun i j => by
    have h1 := card_tensor_obj_le G.ranges (dR i) (rem (R) j)
    have h2 : Fintype.card (G.ranges.obj (dR i ⊗ rem (R) j)).bim.ι ≤ dRm n a z k * dRm n a z k :=
      h1.trans (Nat.mul_le_mul (hdR i) (hR j))
    refine (finrank_hom_le G.ranges _ _).trans ?_
    unfold dNb; rw [pow_two]; exact Nat.mul_le_mul h2 h2
  have hcardκ : Fintype.card (Finset Γ × Bool) + 2 ≤ pNl n := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_bool]
    unfold pNl
    have : 2 ^ Fintype.card Γ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    rw [pow_succ]; omega
  have hrQ : (∑ t : Option (Finset Γ × Bool) × Option (Finset Γ × Bool),
      Module.finrank ℂ (dR t.1 ⊗ rem (R) t.2 ⟶ dR t.1 ⊗ rem (R) t.2)) ≤ dRQ n a z k := by
    refine (Finset.sum_le_card_nsmul _ _ (dNb n a z k) fun t _ => hEnd t.1 t.2).trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_option, smul_eq_mul]
    unfold dRQ
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  refine ⟨ia, ha.trans (Nat.add_le_add hrQ (treeHeight_mono fun j => sharpSeq_mono _ (by omega))), hst⟩

/-- **The bounded pair theorem from the data of the finite tests, at the dimensions** (Theorem 43.9,
Lemmas 43.1, 43.2, 43.6 and 43.8): `pair_shapeData_coreDimsAt` at the library's stable interval,
with size `pairNormDims x`. -/
theorem pair_shapeData_coreDims {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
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
    (hhs : ∀ h ∈ hs, h.Within dG litN) :
    ∃ (s₀ : Shape) (A₀ : ℕ → FM),
      SkelFacts G.ranges R D id_zeroRangeOf (DimsInts.pair (n, a, z, k, dG, cnt, litN, extraN))
        (fun _ => pairBndDims (n, a, z, k, dG, cnt, litN, extraN)) hs Gs s₀ A₀ ∧
      ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
        tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ extraN →
        tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pairNormDims (n, a, z, k, dG, cnt, litN, extraN) ∧
        SkelModel G.ranges R D id_zeroRangeOf (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) :=
  pair_shapeData_coreDimsAt G hn hk D Z hc hx R dR pairR pairW E hE hEw0 hEn0 rows fin hD hR hdR hunitk
    dG cnt litN extraN hs Gs hcw hcnt hhs _
    (exists_stableIndexAt_dims G hn D Z hc hx R dR pairW rows fin hD hR hdR hunitk dG)

/-! ### The form `PairShapeDataC` -/

/-- The dimensions `(n, max 1 p, max 1 p², k, d_G, cnt, litN, extraN)` of the integers of a pair setup: generators
with at most `p` coordinates and central letters with at most `p²`. -/
def squareDims (x : PairInts) : DimsInts :=
  (x.1, max 1 x.2.1, max 1 (x.2.1 * x.2.1), x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2)

/-- **The index bound at a bound `idx` of the stable index.** -/
def pairBndAtIdx (idx : SkelInts → ℕ) (y : SkelInts) : ℕ :=
  pairBndDimsAt (idx y) (squareDims (y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2, 0, 0))

/-- **The size bound at a bound `idx` of the stable index.** -/
def pairNormAtIdx (idx : SkelInts → ℕ) (x : PairInts) : ℕ := pairNormDimsAt (idx x.skel) (squareDims x)

/-- The bound of the stable index from the library's stable interval, at the dimensions `max 1 p` and `max 1 p²`. -/
def libIdx (y : SkelInts) : ℕ := dIdx y.1 (max 1 y.2.1) (max 1 (y.2.1 * y.2.1)) y.2.2.1 y.2.2.2.1

/-- **A bound of the stable index** (Lemma 43.8): for every pair setup with at most `n` generators realized with
at most `p` coordinates, central letters with at most `p²` and a reference with `k ≤ p`, and all `d_G` and `cnt`,
the pair data have an index at most `idx (n, p, k, d_G, cnt)` stable for the length function `dGl n d_G`. -/
def PairStableBound (idx : SkelInts → ℕ) : Prop :=
  ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    (G : BimFunctor d F) {Λ : Type} {Zl : Λ → C} (U : PairSetup d Zl)
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ) (sums : HasOrthSums d) (Pc : Γ → C)
    (_ : PairData d Pc (fun p => Zl (lt p))) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))
    (n p k : ℕ), Fintype.card Γ ≤ n → F.k ≤ k → k ≤ p →
    (∀ q, Fintype.card (G.obj (Pc q)).bim.ι ≤ p) →
    (∀ l : Λ, Fintype.card (G.obj (Zl l)).bim.ι ≤ p * p) → ∀ dG cnt : ℕ,
    ∃ ia ≤ idx (n, p, k, dG, cnt),
      StableIndexAt (DaggerKaroubi.monoidalDagger d) (range_finiteDimensional d.toComplexDagger U.fin)
        (U.dualRem lt sums Pc selfDual) (U.remObj lt sums Pc) (U.letterPair lt sums).r (U.letterPair lt sums).s
        (dGl n dG) ia

section Setup

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {Λ : Type} {Zl : Λ → C} (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ)
  (sums : HasOrthSums d) (Pc : Γ → C) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))

/-- **The dimensions of the letters, the remainders and their duals of a pair setup** (Lemma 43.6): at most
`dDl n z` for the letters and `dRm n a z k` for a remainder and its dual, for generators with at most `a ≥ 1`
coordinates and central letters with at most `z ≥ 1`. -/
theorem pair_dims_le {n a z k : ℕ} (hn : Fintype.card Γ ≤ n) (hk : F.k ≤ k) (ha : 1 ≤ a) (hz : 1 ≤ z)
    (hp : ∀ q, Fintype.card (G.obj (Pc q)).bim.ι ≤ a) (hzl : ∀ l : Λ, Fintype.card (G.obj (Zl l)).bim.ι ≤ z) :
    (∀ b, Fintype.card (G.ranges.obj (U.letter lt sums b)).bim.ι ≤ dDl n z) ∧
      (∀ i, Fintype.card (G.ranges.obj (rem (U.remObj lt sums Pc) i)).bim.ι ≤ dRm n a z k) ∧
      (∀ i, Fintype.card (G.ranges.obj (U.dualRem lt sums Pc selfDual i)).bim.ι ≤ dRm n a z k) ∧
      Fintype.card (G.ranges.obj (𝟙_ (TargetRanges d))).bim.ι ≤ k := by
  have hm : (Fintype.card Γ + Fintype.card Γ * Fintype.card Γ) * (z * z) ≤ dDl n z :=
    Nat.mul_le_mul_right _ (Nat.add_le_add hn (Nat.mul_le_mul hn hn))
  have hRmono : max k (Fintype.card Γ * z) * (a ^ Fintype.card Γ * k) ≤ dRm n a z k :=
    Nat.mul_le_mul (max_le_max le_rfl (Nat.mul_le_mul_right _ hn))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha hn))
  refine ⟨fun b => ?_, fun i => (card_rem_le G U lt sums Pc hzl hp ha hk i).trans hRmono,
    fun i => (card_dualRem_le G U lt sums Pc selfDual hzl hp ha hk i).trans hRmono,
    (card_unit_ranges G).le.trans hk⟩
  cases b
  · exact (card_letter_false_le G U lt sums hz hzl).trans hm
  · exact (card_letter_true_le G U lt sums hz hzl).trans hm

end Setup

/-- **The library's stable interval bounds the stable index by `libIdx`.** -/
theorem pairStableBound_libIdx : PairStableBound.{u, v} libIdx := by
  intro C _ _ _ _ _ _ d K _ _ _ F G Λ Zl U Γ _ _ lt sums Pc hPD selfDual n p k hn hk hkp hp hz dG cnt
  classical
  obtain ⟨hD, hR, hdR, hunitk⟩ := pair_dims_le G U lt sums Pc selfDual (n := n) (a := max 1 p)
    (z := max 1 (p * p)) hn hk (le_max_left _ _) (le_max_left _ _)
    (fun q => (hp q).trans (le_max_right _ _)) (fun l => (hz l).trans (le_max_right _ _))
  exact exists_stableIndexAt_dims G hn (U.letter lt sums) (U.pairLetters lt sums) (U.letter_conjugateCups lt sums)
    (U.letter_exchanged lt sums) (U.remObj lt sums Pc) (U.dualRem lt sums Pc selfDual) (U.pairD lt sums)
    (fun X => rangeRowState X (U.rows X.obj.X)) (range_finiteDimensional d.toComplexDagger U.fin)
    hD hR hdR hunitk dG

/-- **The bounded pair theorem on skeletons at the dimensions, from a bound of the stable index**
(Theorems 43.9 and 45.2, Lemmas 43.1, 43.2, 43.6 and 43.8): `PairShapeDataC` with the size bound
`pairNormAtIdx idx` and the index bound `pairBndAtIdx idx`, the comparison words having at most `n + 2` letters. -/
theorem pair_shapeDataC_of_stableBound (idx : SkelInts → ℕ) (hidx : PairStableBound.{u, v} idx) :
    PairShapeDataC.{u, v} (pairNormAtIdx idx) (pairBndAtIdx idx) := by
  intro C _ _ _ _ _ _ d K _ _ _ F G Λ Zl U Γ _ _ lt sums Pc hPD selfDual n p k hn hk hkp hp hz
  classical
  obtain ⟨E0, hE0, hE0w, hE0n⟩ := U.exists_decompositions_cmp lt sums Pc hPD
  refine ⟨U.letter lt sums, Finset Γ × Bool, inferInstance, U.remObj lt sums Pc, fun q => ⟨({q}, false),
      (λ_ _).inv ≫ _ ◁ ((ρ_ _).inv ≫
        eqToHom (congrArg (listObj (fun p => incl d (Pc p))) (Finset.sort_singleton _ q).symm)),
      LetterPassages.isUnitary_comp (LetterPassages.isUnitary_leftUnitor_inv _)
        (LetterPassages.isUnitary_whiskerLeft _ (LetterPassages.isUnitary_comp
          (LetterPassages.isUnitary_rightUnitor_inv _) (isUnitary_eqToHom _)))⟩, ?_⟩
  intro dG cnt litN extraN hs Gs hcw hcnt hhs
  obtain ⟨hD, hR, hdR, hunitk⟩ := pair_dims_le G U lt sums Pc selfDual (n := n) (a := max 1 p)
    (z := max 1 (p * p)) hn hk (le_max_left _ _) (le_max_left _ _)
    (fun q => (hp q).trans (le_max_right _ _)) (fun l => (hz l).trans (le_max_right _ _))
  obtain ⟨s₀, A₀, hF, hM⟩ := pair_shapeData_coreDimsAt G hn hk (U.letter lt sums) (U.pairLetters lt sums)
    (U.letter_conjugateCups lt sums) (U.letter_exchanged lt sums) (U.remObj lt sums Pc)
    (U.dualRem lt sums Pc selfDual) (U.pairRem lt sums Pc selfDual) (U.pairD lt sums) E0 hE0
    (fun i l x hx => (hE0w i l x hx).trans (by unfold cmpLen; omega))
    (fun i l => (hE0n i l).trans (blockBound_mono hn))
    (fun X => rangeRowState X (U.rows X.obj.X)) (range_finiteDimensional d.toComplexDagger U.fin)
    hD hR hdR hunitk dG cnt litN extraN hs Gs hcw hcnt hhs (idx (n, p, k, dG, cnt))
    (hidx d G U lt sums Pc hPD selfDual n p k hn hk hkp hp hz dG cnt)
  refine ⟨s₀, A₀, SkelFacts.of_bnd_le hF rfl le_rfl, fun tl extra htl hb => ?_⟩
  exact hM tl extra htl hb

/-- **The bounded pair theorem on skeletons at the dimensions** (Theorems 43.9 and 45.2,
Lemmas 43.1, 43.2, 43.6 and 43.8): `PairShapeDataC` with comparison words of at most `n + 2`
letters, sizes computed from the dimensions
`max 1 p` of a generator, `max 1 p²` of a central letter and `k` of the reference, and the library's stable
interval. -/
theorem pair_shapeDataC_dims : PairShapeDataC.{u, v} (pairNormAtIdx libIdx) (pairBndAtIdx libIdx) :=
  pair_shapeDataC_of_stableBound libIdx pairStableBound_libIdx

end SymPlGH.Paper.OddMomentSharp
