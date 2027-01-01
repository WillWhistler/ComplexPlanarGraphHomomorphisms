module

public import SymPlGH.Evaluation.Odd.Record.LegsX.PaletteWords
public import SymPlGH.Evaluation.Odd.Record.ChargedSeeds
public import SymPlGH.Evaluation.Odd.Record.Legs.Pairs

/-!
# The expansion maps of the charged letters are palette maps

Lemma 15.17 (`v ↦ (dual seed) ⊗ v` is an actual isometry `V → V^v ⊗ V`; by the signed equal-coordinate coproducts and
their adjoints (Theorem 15.11) a charge `r` is a word of `|r|` unit letters of one sign), Theorem 15.22.

At a support pair, every coupon of the charged datum (with the seeds of the pair and the root `1`) is a palette map
on its words (`pm_coupon`, from `chargedCoupon_isPaletteMap_support`); a palette map from one letter depends on it
only through its shore and charge (`PM.congr_in`), so the signed coordinate coproduct `l(s, c) → l(s, a) l(s, b)` is
one for all degrees with `c ≡ a + b` (`pm_node`). The expansion map of the letter `l(s, d)` into `legCount d`
pairs `V^v V = l(s, e) l(s, −e)` (`e = 1` on the shore `true`, `e = −1` on the shore `false`) is a composite of such
coupons and of the seeds of the pair, the seed `σ_s` a palette state on `l(s, 1)` and its conjugate on `l(s, −1)`:
* for `d < 0`, the copy of `l(s, d)` onto `|d|` letters `l(s, −1)` by the signed coordinate coproducts
  `l(s, d) → l(s, −1) l(s, d')` (`pm_copy`), followed by the seed `σ_s` on `l(s, 1)` next to every letter
  (`pm_legInAt`, `pm_legs`);
* for `d > 0`, the copy onto `d` letters `l(s, 1)` (`pm_copy`), followed by the conjugate seed on `l(s, −1)` next to
  every letter (`pm_legInReflAt`, `pm_legsRefl`);
* for `d = 0`, the coproduct `l(s, 0) → l(s, e) l(s, −e)`.
So it is a palette map (`pm_iso`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons ChargedFrame SymPlGH.Evaluation.Odd.Record.LegsX
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} (D : FramedProductData P Rp) (period : ℕ)
  [NeZero period] (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))

local notation "Rl" => FramedCyclicPresentation.localPalette D period
local notation "hLo" => localPalette_leftOrder_dvd D period
local notation "hRo" => localPalette_rightOrder_dvd D period
local notation "dq" => (fun _ : Fin (Charged.dLetters period) => qP)
local notation "PMc" => PM Rl period hLo hRo (frameEmb D)

namespace LegsX

/-- **Every coupon of the charged datum is a palette map on its words** (at a support pair). -/
theorem pm_coupon (C : FramedCyclicPresentation D period) {L : ExactFieldPresentation}
    (ι : D.presentation.field.K →ₐ[ℚ] L.K) (c : ChargedCoupon period (recordPresentation D ι)) :
    PMc (inWord period (recordPresentation D ι) (recordPalette D period ι) c)
      (outWord period (recordPresentation D ι) c)
      (couponMat period (recordPresentation D ι) (recordPalette D period ι) (recordFields D ι) (recordBlock D)
        (1 : ℂ)⁻¹ (supportSeed D period pair) c) :=
  chargedCoupon_isPaletteMap_support D period pair C ι 1 one_ne_zero c

theorem pm_one (w : List (Fin (Charged.dLetters period))) : PMc w w 1 := by
  unfold PM
  rw [Matrix.submatrix_one_equiv]
  exact isPaletteMap_one _

theorem pm_congr {u u' v v' : List (Fin (Charged.dLetters period))} (hu : u = u') (hv : v = v')
    {M : Matrix (WordIdx dq v) (WordIdx dq u) ℂ} (h : PMc u v M) (M' : Matrix (WordIdx dq v') (WordIdx dq u') ℂ)
    (hM : HEq M M') : PMc u' v' M' := by
  subst hu hv; cases hM; exact h

include pair in
/-- The signed coordinate coproduct `l(s, c) → l(s, a) l(s, b)` for degrees with `c ≡ a + b`: the coproduct at the
canonical degree of `a + b`, whose input has the shore and charge of `l(s, c)`. -/
theorem pm_node (C : FramedCyclicPresentation D period) (s : Bool) (a b c : Degree period)
    (h : c.charge = a.charge + b.charge) :
    PMc [l period s c] [l period s a, l period s b] (nodeMat qP) :=
  PM.congr_in (by rw [chargeLetter_letter, chargeLetter_letter, Degree.charge_canonOf, h])
    (pm_coupon D period pair C (AlgHom.id ℚ D.presentation.field.K) ⟨s, .inr (.inr (.inl (a, b, false)))⟩)

/-- The leg expansion `l(s, −1) → l(s, 1) l(s, −1)` by the seed of the pair. -/
theorem pm_legIn (C : FramedCyclicPresentation D period) (s : Bool) :
    PMc [l period s Degree.negOne] [l period s Degree.one, l period s Degree.negOne]
      (legInMat (supportSeed D period pair s)) :=
  pm_coupon D period pair C (AlgHom.id ℚ D.presentation.field.K)
    ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))⟩

include pair in
/-- The reflected leg expansion `l(s, 1) → l(s, 1) l(s, −1)` by the genuine dual of the seed of the pair, the
conjugate seed on the right. -/
theorem pm_legInRefl (C : FramedCyclicPresentation D period) (s : Bool) :
    PMc [l period s Degree.one] [l period s Degree.one, l period s Degree.negOne]
      (Matrix.of fun zy x => star (supportSeed D period pair s zy.2.1) * if zy.1 = x.1 then 1 else 0) :=
  pm_coupon D period pair C (AlgHom.id ℚ D.presentation.field.K)
    ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))⟩

variable {D period}

/-- The copy of a coordinate onto `m` letters `l(s, e)`. -/
def copyMat (s : Bool) (e d : Degree period) :
    ∀ m : ℕ, Matrix (WordIdx dq (List.replicate m (l period s e))) (WordIdx dq [l period s d]) ℂ
  | 0 => fun _ _ => 1
  | m + 1 => fun y x => (if y.1 = x.1 then 1 else 0) * copyMat s e d m y.2 x

theorem copyMat_indep (s : Bool) (e d d' : Degree period) :
    ∀ (m : ℕ) (y : WordIdx dq (List.replicate m (l period s e))) (xa : Fin qP),
      copyMat s e d m y (xa, ()) = copyMat s e d' m y (xa, ())
  | 0, _, _ => rfl
  | m + 1, y, xa => by
    simp only [copyMat]
    rw [copyMat_indep s e d d' m y.2 xa]

/-- The seed `σ` on `l(s, 1)` next to a letter `l(s, −1)`, in the pair of the shore `s`. -/
abbrev legInAtMat (σ : Fin qP → ℂ) (s : Bool) (x : Fin qP) (y₁ y₂ : Fin qP) : ℂ :=
  ExpansionTable.shoreOrder s (fun x' p r => σ p * if r = x' then 1 else 0) x y₁ y₂

/-- The conjugate seed `σ̄` on `l(s, −1)` next to a letter `l(s, 1)`, in the pair of the shore `s`. -/
abbrev legInReflAtMat (σ : Fin qP → ℂ) (s : Bool) (x : Fin qP) (y₁ y₂ : Fin qP) : ℂ :=
  ExpansionTable.shoreOrder s (fun x' p r => star (σ r) * if p = x' then 1 else 0) x y₁ y₂

/-- The seed on `l(s, 1)` next to each of `m` letters `l(s, −1)`. -/
def legsMat (σ : Fin qP → ℂ) (s : Bool) :
    ∀ m : ℕ, Matrix (WordIdx dq (Legs.pairs (l period s (ExpansionTable.pairDeg period s))
        (l period s (ExpansionTable.pairDegV period s)) m))
      (WordIdx dq (List.replicate m (l period s Degree.negOne))) ℂ
  | 0 => fun _ _ => 1
  | m + 1 => fun y x => legInAtMat σ s x.1 y.1 y.2.1 * legsMat σ s m y.2.2 x.2

/-- The conjugate seed on `l(s, −1)` next to each of `m` letters `l(s, 1)`. -/
def legsReflMat (σ : Fin qP → ℂ) (s : Bool) :
    ∀ m : ℕ, Matrix (WordIdx dq (Legs.pairs (l period s (ExpansionTable.pairDeg period s))
        (l period s (ExpansionTable.pairDegV period s)) m))
      (WordIdx dq (List.replicate m (l period s Degree.one))) ℂ
  | 0 => fun _ _ => 1
  | m + 1 => fun y x => legInReflAtMat σ s x.1 y.1 y.2.1 * legsReflMat σ s m y.2.2 x.2

variable (D period)

/-- **The seed of the pair next to a letter `l(s, −1)` is a palette map** `l(s, −1) → l(s, e) l(s, −e)`: the leg
coupon on the shore `true`, the seed on the second letter on the shore `false`. -/
theorem pm_legInAt (C : FramedCyclicPresentation D period) (s : Bool) :
    PMc [l period s Degree.negOne]
      [l period s (ExpansionTable.pairDeg period s), l period s (ExpansionTable.pairDegV period s)]
      (Matrix.of fun y x => legInAtMat (supportSeed D period pair s) s x.1 y.1 y.2.1) := by
  cases s
  · obtain ⟨Mi⟩ := exists_localComplexMirror C
    have hτ : IsPaletteMap (frameEmb D) (X := .empty)
        (Y := .letter (chargeLetter Rl period hLo hRo (l period false Degree.one)))
        (Matrix.of fun y _ => supportSeed D period pair false y) := by
      rw [chargeLetter_letter]
      exact supportSeed_state D period pair Mi false
    unfold PM
    show IsPaletteMap (frameEmb D)
      (X := .tensor (.letter (chargeLetter Rl period hLo hRo (l period false Degree.negOne))) .empty)
      (Y := .tensor (.letter (chargeLetter Rl period hLo hRo (l period false Degree.negOne)))
        (.tensor (.letter (chargeLetter Rl period hLo hRo (l period false Degree.one))) .empty)) _
    exact isPaletteMap_reflLegIn (emb := frameEmb D)
      (z := chargeLetter Rl period hLo hRo (l period false Degree.negOne)) rfl hτ
  · exact (pm_legIn D period pair C true).of_eq (by ext ⟨y₁, y₂, ⟨⟩⟩ ⟨x, ⟨⟩⟩; rfl)

/-- **The conjugate seed of the pair next to a letter `l(s, 1)` is a palette map** `l(s, 1) → l(s, e) l(s, −e)`: the
reflected leg coupon on the shore `true`, the conjugate seed on the first letter on the shore `false`. -/
theorem pm_legInReflAt (C : FramedCyclicPresentation D period) (s : Bool) :
    PMc [l period s Degree.one]
      [l period s (ExpansionTable.pairDeg period s), l period s (ExpansionTable.pairDegV period s)]
      (Matrix.of fun y x => legInReflAtMat (supportSeed D period pair s) s x.1 y.1 y.2.1) := by
  cases s
  · obtain ⟨Mi⟩ := exists_localComplexMirror C
    have hσ : IsPaletteMap (frameEmb D) (X := .empty)
        (Y := .letter (chargeLetter Rl period hLo hRo (l period false Degree.negOne)))
        (Matrix.of fun y _ => star (supportSeed D period pair false y)) := by
      rw [chargeLetter_letter]
      exact supportSeed_conjState D period pair Mi false
    unfold PM
    show IsPaletteMap (frameEmb D)
      (X := .tensor (.letter (chargeLetter Rl period hLo hRo (l period false Degree.one))) .empty)
      (Y := .tensor (.letter (chargeLetter Rl period hLo hRo (l period false Degree.negOne)))
        (.tensor (.letter (chargeLetter Rl period hLo hRo (l period false Degree.one))) .empty)) _
    exact (isPaletteMap_legIn (emb := frameEmb D)
      (y := chargeLetter Rl period hLo hRo (l period false Degree.one)) rfl hσ).of_eq
      (by ext ⟨y₁, y₂, ⟨⟩⟩ ⟨x, ⟨⟩⟩; rfl)
  · exact (pm_legInRefl D period pair C true).of_eq (by ext ⟨y₁, y₂, ⟨⟩⟩ ⟨x, ⟨⟩⟩; rfl)

include pair in
/-- **The copy of `l(s, d)` onto `m + 1` letters `l(s, e)` is a palette map** when the charges agree,
`d ≡ (m + 1) e` modulo the period: the signed coordinate coproducts `l(s, d) → l(s, e) l(s, d')`. -/
theorem pm_copy (C : FramedCyclicPresentation D period) (s : Bool) (e : Degree period) :
    ∀ (m : ℕ) (d : Degree period), d.charge = ((m + 1 : ℕ) : ZMod period) * e.charge →
      PMc [l period s d] (List.replicate (m + 1) (l period s e)) (copyMat s e d (m + 1))
  | 0, d, h => by
    refine PM.of_eq (PM.congr_in (x' := l period s d)
      (by rw [chargeLetter_letter, chargeLetter_letter, h]; simp)
      (pm_one D period [l period s e])) ?_
    ext ⟨y, ⟨⟩⟩ ⟨x, ⟨⟩⟩
    simp [copyMat, Matrix.one_apply]
  | m + 1, d, h => by
    have h' : (Degree.canon (d.charge - e.charge)).charge = ((m + 1 : ℕ) : ZMod period) * e.charge := by
      rw [Degree.charge_canon, h]
      push_cast
      ring
    have hIH := pm_copy C s e m (Degree.canon (d.charge - e.charge)) h'
    have hnode := pm_node D period pair C s e (Degree.canon (d.charge - e.charge)) d
      (by rw [Degree.charge_canon]; ring)
    have hT := hnode.comp ((pm_one D period [l period s e]).append hIH)
    refine hT.of_eq ?_
    ext ⟨y₁, y⟩ ⟨x, ⟨⟩⟩
    rw [Matrix.mul_apply]
    rw [← (Record.appendEquiv dq [l period s e]
      [l period s (Degree.canon (d.charge - e.charge))]).symm.sum_comp]
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply, Fintype.sum_prod_type]
    change ∑ x1 : Fin qP, ∑ x2 : Unit, ∑ x3 : Fin qP, ∑ x4 : Unit,
      (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ) (y₁, ()) (x1, x2) *
        copyMat s e (Degree.canon (d.charge - e.charge)) (m + 1) y (x3, x4) *
          nodeMat qP (x1, (x3, x4)) (x, ()) = copyMat s e d (m + 1 + 1) (y₁, y) (x, ())
    simp only [Fintype.sum_unique, Matrix.one_apply, Prod.mk.injEq, and_true, nodeMat, Matrix.of_apply,
      copyMat]
    rw [Finset.sum_eq_single y₁ (fun b _ hb => by simp [Ne.symm hb]) (by simp),
      Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
    by_cases hx : y₁ = x
    · subst hx; simp [copyMat_indep s e (Degree.canon (d.charge - e.charge)) d]
    · simp [hx]

/-- **The seed on `l(s, 1)` next to each of `m` letters `l(s, −1)` is a palette map.** -/
theorem pm_legs (C : FramedCyclicPresentation D period) (s : Bool) :
    ∀ m : ℕ, PMc (List.replicate m (l period s Degree.negOne))
      (Legs.pairs (l period s (ExpansionTable.pairDeg period s)) (l period s (ExpansionTable.pairDegV period s)) m)
      (legsMat (supportSeed D period pair s) s m)
  | 0 => (pm_one D period []).of_eq (by ext ⟨⟩ ⟨⟩; rfl)
  | m + 1 => by
    refine ((pm_legInAt D period pair C s).append (pm_legs C s m)).of_eq ?_
    ext ⟨y₁, y₂, y⟩ ⟨x, xs⟩
    rfl

/-- **The conjugate seed on `l(s, −1)` next to each of `m` letters `l(s, 1)` is a palette map.** -/
theorem pm_legsRefl (C : FramedCyclicPresentation D period) (s : Bool) :
    ∀ m : ℕ, PMc (List.replicate m (l period s Degree.one))
      (Legs.pairs (l period s (ExpansionTable.pairDeg period s)) (l period s (ExpansionTable.pairDegV period s)) m)
      (legsReflMat (supportSeed D period pair s) s m)
  | 0 => (pm_one D period []).of_eq (by ext ⟨⟩ ⟨⟩; rfl)
  | m + 1 => by
    refine ((pm_legInReflAt D period pair C s).append (pm_legsRefl C s m)).of_eq ?_
    ext ⟨y₁, y₂, y⟩ ⟨x, xs⟩
    rfl

end LegsX

end SymPlGH.Evaluation.Odd.Record
