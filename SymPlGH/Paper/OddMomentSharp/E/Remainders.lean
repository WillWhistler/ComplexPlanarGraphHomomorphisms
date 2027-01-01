module

public import SymPlGH.Paper.OddMomentSharp.C.PairShape
public import SymPlGH.Paper.OddMomentSharp.D.StableBound
public import SymPlGH.Paper.OddMomentSharp.E.CoreCount

/-!
# Four remainders and at most `ϱ` listed maps (Theorem 43.9)

The remainders of Lemma 43.6 are the empty string and the products `L^ε P_S` of the subsets `S` of the
generating wires in a fixed order, followed or not by the further wire `L`; the empty product without the further
wire is the empty string itself. At one generating wire there are four: the empty string, `P`, `L` and `L P`.

The remainders of `PairSetup.remObj` are indexed by `Finset Γ × Bool` and the empty string by `none`, so that the
empty string `L^false P_∅` appears twice. Here the index `(∅, false)` is removed (`RemIdx`): the blocks of the
decompositions that end at it are read at the empty string through the unitary `R_(∅, false) → 1`
(`restrictDecomp`), and the stability of Lemma 43.8 restricts to the remaining pairs
(`StableIndexAt.restrict`). The remainders are then indexed by `Option (RemIdx Γ)`, with `2 · 2^|Γ|` elements
(`card_option_remIdx`).

`PairShapeDataPaper pnorm bnd` is `PairShapeDataC pnorm bnd` with the counts of Theorem 43.9: exactly `2 · 2^|Γ|`
remainders, the empty string included, and a skeleton listing at most `(∑_i dim R_i)²` maps `b`, with the
dimension bound `dRm` of a remainder and its dual for each `dim R_i`. `pairShapeDataPaper_of_stableBound` proves
it at every bound of the stable index, with the same size and index bounds as `pair_shapeDataC_of_stableBound`; at
one generating wire and a reference of dimension one the counts are `remCount = 4` remainders and at most
`ϱ ≤ (4 p n_Z)² = rhoBound p` listed maps (`card_option_remIdx_one`, `listedBound_le_rhoBound`).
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
open SymPlGH.Paper.OddMomentBounds

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### Removing one remainder index -/

section Restrict

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κ Λ : Type} {R : κ → C} {D : Λ → C} (o : κ)

/-- The remainders other than `R_o`. -/
abbrev resR (R : κ → C) (o : κ) : {x // x ≠ o} → C := fun x => R x.1

/-- The remainder indices without `o` among all remainder indices. -/
def optEmb : Option {x // x ≠ o} → Option κ := Option.map Subtype.val

variable [DecidableEq κ]

/-- **A block read without the remainder `R_o`**: a block ending at `R_o B` ends at `1 B` through `u`. -/
def blockRes (u : R o ⟶ 𝟙_ C) {A : C} : Block R D A → Block (resR R o) D A
  | ⟨none, V, f⟩ => ⟨none, V, f⟩
  | ⟨some k, V, f⟩ =>
    if h : k = o then ⟨none, V, f ≫ (eqToHom (congrArg R h) ≫ u) ▷ real D V⟩ else ⟨some ⟨k, h⟩, V, f⟩

theorem blockRes_pos (u : R o ⟶ 𝟙_ C) {A : C} {k : κ} (h : k = o) (V : Word Λ) (f : A ⟶ normal R D (some k) V) :
    blockRes o u ⟨some k, V, f⟩ = ⟨none, V, f ≫ (eqToHom (congrArg R h) ≫ u) ▷ real D V⟩ := by
  simp only [blockRes]; exact dite_eq_left_of_eq_true (eq_true h)

theorem blockRes_neg (u : R o ⟶ 𝟙_ C) {A : C} {k : κ} (h : k ≠ o) (V : Word Λ) (f : A ⟶ normal R D (some k) V) :
    blockRes o u ⟨some k, V, f⟩ = ⟨some ⟨k, h⟩, V, f⟩ := by
  simp only [blockRes]; exact dite_eq_right_of_eq_false (eq_false h)

theorem blockRes_word (u : R o ⟶ 𝟙_ C) {A : C} (p : Block R D A) : (blockRes o u p).2.1 = p.2.1 := by
  rcases p with ⟨_ | k, V, f⟩
  · rfl
  · by_cases h : k = o
    · rw [blockRes_pos o u h]
    · rw [blockRes_neg o u h]

theorem blockRes_sq (u : R o ⟶ 𝟙_ C) (hu : u ≫ d.adjoint u = 𝟙 _) {A : C} (p : Block R D A) :
    (blockRes o u p).2.2 ≫ d.adjoint (blockRes o u p).2.2 = p.2.2 ≫ d.adjoint p.2.2 := by
  rcases p with ⟨_ | k, V, f⟩
  · rfl
  · by_cases h : k = o
    · rw [blockRes_pos o u h]
      subst h
      simp only [eqToHom_refl, Category.id_comp, d.adjoint_comp, d.adjoint_whiskerRight, Category.assoc]
      rw [← Category.assoc (u ▷ _), ← comp_whiskerRight, hu, id_whiskerRight, Category.id_comp]
    · rw [blockRes_neg o u h]

/-- **The decompositions without the remainder `R_o`**, read at the unit through `u`. -/
def restrictDecomp (u : R o ⟶ 𝟙_ C) (E : Decompositions κ Λ R D) :
    Decompositions {x // x ≠ o} Λ (resR R o) D where
  blocks i l := match i with
    | none => (E.blocks none l.1).map (blockRes o u)
    | some x => (E.blocks (some x.1) l.1).map (blockRes o u)

theorem restrictDecomp_isometric (u : R o ⟶ 𝟙_ C) (hu : u ≫ d.adjoint u = 𝟙 _)
    {E : Decompositions κ Λ R D} (hE : E.Isometric d) : (restrictDecomp o u E).Isometric d := by
  intro i l
  rcases i with _ | x
  · have h := hE none l.1
    unfold IsIsometryList at h ⊢
    rw [← h]
    simp only [restrictDecomp, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ => blockRes_sq o u hu p
  · have h := hE (some x.1) l.1
    unfold IsIsometryList at h ⊢
    rw [← h]
    simp only [restrictDecomp, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ => blockRes_sq o u hu p

theorem mem_restrictDecomp (u : R o ⟶ 𝟙_ C) {E : Decompositions κ Λ R D} {i : Option {x // x ≠ o}}
    {l : {x // x ≠ o}} {x : Block (resR R o) D (rem (resR R o) i ⊗ gl (resR R o) D (.inr l))}
    (hx : x ∈ (restrictDecomp o u E).blocks i l) : ∃ y ∈ E.blocks (optEmb o i) l.1, x.2.1 = y.2.1 := by
  rcases i with _ | i
  · simp only [restrictDecomp, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hy, blockRes_word o u y⟩
  · simp only [restrictDecomp, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hy, blockRes_word o u y⟩

theorem length_restrictDecomp (u : R o ⟶ 𝟙_ C) (E : Decompositions κ Λ R D)
    (i : Option {x // x ≠ o}) (l : {x // x ≠ o}) :
    ((restrictDecomp o u E).blocks i l).length = (E.blocks (optEmb o i) l.1).length := by
  rcases i with _ | i <;> exact List.length_map _

end Restrict

section RestrictStable

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {κ : Type} {R : κ → C} {D : Bool → C} (o : κ)

/-- **The stability of Lemma 43.8 restricts to the pairs of the remaining remainders.** -/
theorem StableIndexAt.restrict {d : MonoidalDagger C} {fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)}
    {dR : Option κ → C} {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false} {Gl : ℕ → ℕ} {a : ℕ}
    (h : StableIndexAt d fin dR R r s Gl a) :
    StableIndexAt d fin (fun i => dR (optEmb o i)) (resR R o) r s Gl a := by
  refine ⟨fun t => ?_, h.2⟩
  rcases t with ⟨_ | x, _ | y⟩
  · exact h.1 (none, none)
  · exact h.1 (none, some y.1)
  · exact h.1 (some x.1, none)
  · exact h.1 (some x.1, some y.1)

end RestrictStable

/-- The number of the remainders without the index `o`, the empty string included, is the number of indices. -/
theorem card_option_ne {κ : Type} [Fintype κ] [DecidableEq κ] (o : κ) :
    Fintype.card (Option {x // x ≠ o}) = Fintype.card κ := by
  rw [Fintype.card_option]
  have h1 : Fintype.card {x // x ≠ o} = Fintype.card κ - Fintype.card {x // x = o} :=
    Fintype.card_subtype_compl _
  have h2 : 0 < Fintype.card κ := Fintype.card_pos_iff.2 ⟨o⟩
  rw [h1, Fintype.card_subtype_eq]
  omega

/-! ### The remainders of a pair setup -/

/-- **The indices of the remainders other than the empty string**: the pairs `(S, ε)` other than `(∅, false)`. -/
abbrev RemIdx (Γ : Type) : Type := {x : Finset Γ × Bool // x ≠ (∅, false)}

/-- **There are `2 · 2^|Γ|` remainders**, the empty string included. -/
theorem card_option_remIdx (Γ : Type) [Fintype Γ] [DecidableEq Γ] :
    Fintype.card (Option (RemIdx Γ)) = 2 * 2 ^ Fintype.card Γ := by
  rw [card_option_ne, Fintype.card_prod, Fintype.card_finset, Fintype.card_bool, Nat.mul_comm]

/-- **Four remainders at one generating wire**: the empty string, `P`, `L` and `L P`. -/
theorem card_option_remIdx_one {Γ : Type} [Fintype Γ] [DecidableEq Γ] (hn : Fintype.card Γ = 1) :
    Fintype.card (Option (RemIdx Γ)) = remCount := by
  rw [card_option_remIdx, hn]; rfl

theorem card_remIdx_add_two_le {Γ : Type} [Fintype Γ] [DecidableEq Γ] {n : ℕ} (hn : Fintype.card Γ ≤ n) :
    Fintype.card (RemIdx Γ) + 2 ≤ pNl n := by
  have h := card_option_remIdx Γ
  rw [Fintype.card_option] at h
  have : 2 ^ Fintype.card Γ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  unfold pNl
  rw [pow_succ]
  omega

theorem singleton_false_ne {Γ : Type} [DecidableEq Γ] (q : Γ) : (({q}, false) : Finset Γ × Bool) ≠ (∅, false) :=
  fun h => Finset.singleton_ne_empty q (Prod.mk.inj h).1

section Setup

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Λ : Type} {Zl : Λ → C} (U : PairSetup d Zl) {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ)
  (sums : HasOrthSums d) (Pc : Γ → C) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))

/-- **The empty product without the further wire is the empty string**: the unitary `R_(∅, false) → 1`. -/
def emptyRemUnit : U.remObj lt sums Pc (∅, false) ⟶ 𝟙_ (TargetRanges d) :=
  (U.Lpow lt sums false ◁ eqToHom (congrArg (listObj (fun p => incl d (Pc p))) (Finset.sort_empty _))) ≫
    (λ_ (𝟙_ (TargetRanges d))).hom

theorem emptyRemUnit_isUnitary :
    IsUnitary (DaggerKaroubi.monoidalDagger d) (emptyRemUnit U lt sums Pc) :=
  LetterPassages.isUnitary_comp (LetterPassages.isUnitary_whiskerLeft _ (isUnitary_eqToHom _))
    (LetterPassages.isUnitary_leftUnitor_hom _)

/-- The remainders other than the empty string. -/
abbrev remObjP : RemIdx Γ → TargetRanges d := resR (U.remObj lt sums Pc) (∅, false)

/-- Their duals, the empty string at `none`. -/
abbrev dualRemP (i : Option (RemIdx Γ)) : TargetRanges d :=
  U.dualRem lt sums Pc selfDual (optEmb (∅, false) i)

/-- The exact pairings of the remainders with their duals. -/
@[instance_reducible]
def pairRemP : ∀ i : Option (RemIdx Γ),
    ExactPairing (dualRemP U lt sums Pc selfDual i) (rem (remObjP U lt sums Pc) i)
  | none => U.pairRem lt sums Pc selfDual none
  | some x => U.pairRem lt sums Pc selfDual (some x.1)

theorem rem_remObjP : ∀ i : Option (RemIdx Γ),
    rem (remObjP U lt sums Pc) i = rem (U.remObj lt sums Pc) (optEmb (∅, false) i)
  | none => rfl
  | some _ => rfl

end Setup

/-! ### The bounded pair theorem with the counts of Theorem 43.9 -/

/-- **Bounded sharp shapes from pair data with the counts of Theorem 43.9**: `PairShapeDataC pnorm bnd` with
exactly `2 · 2^|Γ|` remainders, the empty string included (four at one generating wire), and a skeleton listing
at most `(|remainders| · dRm n a z k)²` maps `b`, the square of the sum of the dimension bounds of the remainders,
at the dimensions `a = max 1 p` of a generator and `z = max 1 p²` of a central letter. -/
def PairShapeDataPaper (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) : Prop :=
  ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    (G : BimFunctor d F) {Λ : Type} {Zl : Λ → C} (_ : PairSetup d Zl)
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ) (_ : HasOrthSums d) (Pc : Γ → C)
    (_ : PairData d Pc (fun p => Zl (lt p))) (_ : ∀ p, ExactPairing (Pc p) (Pc p))
    (n p k : ℕ), Fintype.card Γ ≤ n → F.k ≤ k → k ≤ p →
    (∀ q, Fintype.card (G.obj (Pc q)).bim.ι ≤ p) →
    (∀ l : Λ, Fintype.card (G.obj (Zl l)).bim.ι ≤ p * p) →
    ∃ (D : Bool → TargetRanges d) (κ : Type) (_ : Fintype κ) (R : κ → TargetRanges d),
      Fintype.card (Option κ) = 2 * 2 ^ Fintype.card Γ ∧
      (∀ q, ∃ (i : κ) (w : incl d (Pc q) ⟶ R i), IsUnitary (DaggerKaroubi.monoidalDagger d) w) ∧
      ∀ (dG cnt litN extraN : ℕ) (hs : List DSlot)
        (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)),
        (∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) → hs.length + Gs.length ≤ cnt →
        (∀ h ∈ hs, h.Within dG litN) →
        ∃ (s₀ : Shape) (A₀ : ℕ → FM),
          SkelFacts G.ranges R D id_zeroRangeOf (n, p, k, dG, cnt, litN, extraN) bnd hs Gs s₀ A₀ ∧
          s₀.bmaps.length ≤ (Fintype.card (Option κ) * dRm n (max 1 p) (max 1 (p * p)) k) ^ 2 ∧
          ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
            tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ extraN →
            tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pnorm (n, p, k, dG, cnt, litN, extraN) ∧
            SkelModel G.ranges R D id_zeroRangeOf (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl)

/-- The counted form gives the bounded pair theorem `PairShapeDataC` that the branches consume. -/
theorem PairShapeDataPaper.toC {pnorm : PairInts → ℕ} {bnd : SkelInts → ℕ}
    (h : PairShapeDataPaper.{u, v} pnorm bnd) : PairShapeDataC.{u, v} pnorm bnd := by
  intro C _ _ _ _ _ _ d K _ _ _ F G Λ Zl U Γ _ _ lt sums Pc hPD selfDual n p k hn hk hkp hp hz
  obtain ⟨D, κ, hκ, R, -, hgen, hS⟩ := h d G U lt sums Pc hPD selfDual n p k hn hk hkp hp hz
  refine ⟨D, κ, hκ, R, hgen, fun dG cnt litN extraN hs Gs hcw hcnt hhs => ?_⟩
  obtain ⟨s₀, A₀, hF, -, hM⟩ := hS dG cnt litN extraN hs Gs hcw hcnt hhs
  exact ⟨s₀, A₀, hF, hM⟩

/-- **The bounded pair theorem with the counts of Theorem 43.9, from a bound of the stable index** (Theorems 43.9
and 45.2, Lemmas 43.1, 43.2, 43.6, 43.7 and 43.8): `2 · 2^|Γ|` remainders with the empty string once, the maps `b`
of each pair chosen by range, the size bound `pairNormAtIdx idx` and the index bound `pairBndAtIdx idx`. -/
theorem pairShapeDataPaper_of_stableBound (idx : SkelInts → ℕ) (hidx : PairStableBound.{u, v} idx) :
    PairShapeDataPaper.{u, v} (pairNormAtIdx idx) (pairBndAtIdx idx) := by
  intro C _ _ _ _ _ _ d K _ _ _ F G Λ Zl U Γ _ _ lt sums Pc hPD selfDual n p k hn hk hkp hp hz
  classical
  obtain ⟨E0, hE0, hE0w, hE0n⟩ := U.exists_decompositions_cmp lt sums Pc hPD
  have hu := (emptyRemUnit_isUnitary U lt sums Pc).1
  refine ⟨U.letter lt sums, RemIdx Γ, inferInstance, remObjP U lt sums Pc, card_option_remIdx Γ,
    fun q => ⟨⟨({q}, false), singleton_false_ne q⟩,
      (λ_ _).inv ≫ _ ◁ ((ρ_ _).inv ≫
        eqToHom (congrArg (listObj (fun p => incl d (Pc p))) (Finset.sort_singleton _ q).symm)),
      LetterPassages.isUnitary_comp (LetterPassages.isUnitary_leftUnitor_inv _)
        (LetterPassages.isUnitary_whiskerLeft _ (LetterPassages.isUnitary_comp
          (LetterPassages.isUnitary_rightUnitor_inv _) (isUnitary_eqToHom _)))⟩, ?_⟩
  intro dG cnt litN extraN hs Gs hcw hcnt hhs
  obtain ⟨hD, hR, hdR, hunitk⟩ := pair_dims_le G U lt sums Pc selfDual (n := n) (a := max 1 p)
    (z := max 1 (p * p)) hn hk (le_max_left _ _) (le_max_left _ _)
    (fun q => (hp q).trans (le_max_right _ _)) (fun l => (hz l).trans (le_max_right _ _))
  have hR' : ∀ i, Fintype.card (G.ranges.obj (rem (remObjP U lt sums Pc) i)).bim.ι ≤
      dRm n (max 1 p) (max 1 (p * p)) k := fun i => by
    rw [rem_remObjP]; exact hR _
  have hdR' : ∀ i, Fintype.card (G.ranges.obj (dualRemP U lt sums Pc selfDual i)).bim.ι ≤
      dRm n (max 1 p) (max 1 (p * p)) k := fun i => hdR _
  have hst := hidx d G U lt sums Pc hPD selfDual n p k hn hk hkp hp hz dG cnt
  obtain ⟨ia, hia, hsti⟩ := hst
  obtain ⟨s₀, A₀, hF, -, hcount, hM⟩ := pair_shapeData_coreCount G (card_remIdx_add_two_le hn) hk
    (U.letter lt sums) (U.pairLetters lt sums) (U.letter_conjugateCups lt sums) (U.letter_exchanged lt sums)
    (remObjP U lt sums Pc) (dualRemP U lt sums Pc selfDual) (pairRemP U lt sums Pc selfDual) (U.pairD lt sums)
    (restrictDecomp (∅, false) (emptyRemUnit U lt sums Pc) E0) (restrictDecomp_isometric _ _ hu hE0)
    (fun i l x hx => by
      obtain ⟨y, hy, e⟩ := mem_restrictDecomp _ _ hx
      rw [e]; exact (hE0w _ _ y hy).trans (by unfold cmpLen; omega))
    (fun i l => by
      rw [length_restrictDecomp]; exact (hE0n _ _).trans (blockBound_mono hn))
    (fun X => rangeRowState X (U.rows X.obj.X)) (range_finiteDimensional d.toComplexDagger U.fin)
    hD hR' hdR' hunitk dG cnt litN extraN hs Gs hcw hcnt hhs (idx (n, p, k, dG, cnt))
    ⟨ia, hia, hsti.restrict (∅, false)⟩
  refine ⟨s₀, A₀, SkelFacts.of_bnd_le hF rfl le_rfl, ?_, fun tl extra htl hb => hM tl extra htl hb⟩
  refine hcount.trans ?_
  calc ∑ t : Option (RemIdx Γ) × Option (RemIdx Γ),
        Fintype.card (G.ranges.obj (dualRemP U lt sums Pc selfDual t.1 ⊗ rem (remObjP U lt sums Pc) t.2)).bim.ι
      ≤ ∑ _t : Option (RemIdx Γ) × Option (RemIdx Γ),
          dRm n (max 1 p) (max 1 (p * p)) k * dRm n (max 1 p) (max 1 (p * p)) k :=
        Finset.sum_le_sum fun t _ =>
          (card_tensor_obj_le G.ranges _ _).trans (Nat.mul_le_mul (hdR' t.1) (hR' t.2))
    _ = (Fintype.card (Option (RemIdx Γ)) * dRm n (max 1 p) (max 1 (p * p)) k) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod]; ring

/-! ### At the numbers of Theorem 43.9 -/

/-- **At most `ϱ ≤ (4 p n_Z)²` listed maps** at one generating wire and a reference of dimension at most one: the
square of four remainder dimensions `p³ ≤ p n_Z`. -/
theorem listedBound_le_rhoBound {p k : ℕ} (hk : k ≤ 1) (hp : 1 ≤ p) :
    (remCount * dRm 1 (max 1 p) (max 1 (p * p)) k) ^ 2 ≤ rhoBound p := by
  have hp2 : 1 ≤ p * p := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h1 : dRm 1 (max 1 p) (max 1 (p * p)) k ≤ p * p * p := by
    unfold dRm
    rw [max_eq_right hp, max_eq_right hp2]
    have := dRm_le_cube (c := 1) (p := p) (k := k) le_rfl hk hp
    simpa only [one_mul] using this
  unfold rhoBound
  refine Nat.pow_le_pow_left ?_ 2
  have h5 := five_mul_cube_le p
  calc remCount * dRm 1 (max 1 p) (max 1 (p * p)) k ≤ remCount * (p * p * p) := Nat.mul_le_mul_left _ h1
    _ ≤ 5 * (p * p * p) := Nat.mul_le_mul_right _ (by unfold remCount; omega)
    _ ≤ remCount * remDim p := h5

/-- **The bounded pair theorem at the stable index of Theorem 43.9 with its counts**: `PairShapeDataPaper` at the
bound `paperIdx` (index `(4 p n_Z)² + β` at the paper's numbers). -/
theorem pairShapeDataPaper_paperIdx :
    PairShapeDataPaper.{u, v} (pairNormAtIdx paperIdx) (pairBndAtIdx paperIdx) :=
  pairShapeDataPaper_of_stableBound paperIdx pairStableBound_paperIdx

/-- `PairShapeDataPaper` at the bound `paperIdxβ` (index `(4 p n_Z)² + βpaper`). -/
theorem pairShapeDataPaper_paperIdxβ :
    PairShapeDataPaper.{u, v} (pairNormAtIdx paperIdxβ) (pairBndAtIdx paperIdxβ) :=
  pairShapeDataPaper_of_stableBound paperIdxβ pairStableBound_paperIdxβ

end SymPlGH.Paper.OddMomentSharp
