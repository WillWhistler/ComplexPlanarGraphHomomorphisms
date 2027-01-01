module

public import SymPlGH.Evaluation.Odd.Record.HeightColumns
public import SymPlGH.Evaluation.Odd.Record.Renew

@[expose] public section

attribute [local simp] Function.swap

/-!
# The entries of the hatted keys

Theorem 15.20 and Lemma 15.24 (on returning to columns, `f^* N(Π X) = N(f^* Π X)` uses just the fixed reference block).

On the reference block the renewal is `N(M)(p, q) = ∑_s r_{e_q}(p, s) ∑_t 1_t M(s, t)` (`renew_nil_apply`), a fixed
linear operation with the constants of the multiplication and the unit of `R` (`regConsts`); it multiplies the
coordinate bound of a matrix by constants (`matBound_renew_nil`). Hence on a bounded right-linear family the hatted key
of a bounded matrix has entries of size `O((ℓ + 1)³)` (`keyEntries_hatKey`), and a right-linear matrix after a hatted
key has the tables of the hatted key of the product (`blocksOfC_mkey_mul_hatKey`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum VerificationData JoinCore JoinProg
open scoped BigOperators

namespace Height

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable (R) in
/-- **The constants of the renewal on the reference block**: the entries of the right multiplications by the basis
vectors of `R` and of the unit of `R`. -/
def regConsts : Finset L.K := by
  classical
  exact (Finset.univ.image fun x : R.Reg × R.Reg × R.Reg => R.rightMul (Pi.single x.2.1 1) x.1 x.2.2) ∪
    Finset.univ.image R.unit

variable (R) in
/-- The common denominator of the coordinates of the constants of the renewal. -/
abbrev regDen : ℕ := commonDenominator ((regConsts R).biUnion (recPres L).coordinateValues)

variable (R) in
/-- The common numerator bound of the coordinates of the constants of the renewal. -/
abbrev regNum : ℕ := commonNumeratorBound ((regConsts R).biUnion (recPres L).coordinateValues)

/-- The entries of right multiplication by a basis vector of the regular algebra satisfy the regular coordinate bound.
-/
theorem coordinateBound_rightMul (p q s : R.Reg) :
    (recPres L).CoordinateBound (regDen R) (regNum R) (R.rightMul (Pi.single q 1) p s) := by
  classical
  refine Summation.coordinateBound_of_mem_finset (P := recPres L) (regConsts R) ?_
  unfold regConsts
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, q, s), Finset.mem_univ _, rfl⟩)

/-- The entries of the unit of the regular algebra satisfy the regular coordinate bound. -/
theorem coordinateBound_unit (t : R.Reg) : (recPres L).CoordinateBound (regDen R) (regNum R) (R.unit t) := by
  classical
  refine Summation.coordinateBound_of_mem_finset (P := recPres L) (regConsts R) ?_
  unfold regConsts
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)

/-- **The renewal on the reference block**: `N(M)(p, q) = ∑_s r_{e_q}(p, s) ∑_t 1_t M(s, t)`. -/
theorem renew_nil_apply (laws : R.Laws) (M : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × Unit) L.K)
    (p q : R.Reg) :
    renew laws [] M (p, ()) (q, ()) = ∑ s, R.rightMul (Pi.single q 1) p s * ∑ t, R.unit t * M (s, ()) (t, ()) := by
  simp only [renew, RightLinVec.extend, RightLinVec.value, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact congrArg (· * _) (RightLinVec.passRightAct_trivial laws (Pi.single q 1) p s _ _)

/-- **The coordinate bound of a renewal on the reference block.** -/
theorem matBound_renew_nil (laws : R.Laws) {D B : ℕ} {M : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × Unit) L.K}
    (h : MatBound (recPres L) D B M) :
    MatBound (recPres L) (regDen R * (regDen R * D * sDen (recPres L)) * sDen (recPres L))
      (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * regNum R *
        (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * regNum R * B * sNum (recPres L))) *
          sNum (recPres L))) (renew laws [] M) := by
  have hD₁ : 0 < regDen R * D * sDen (recPres L) :=
    Nat.mul_pos (Nat.mul_pos (commonDenominator_pos _) h.1) (sDen_pos _)
  have hD₂ : 0 < regDen R * (regDen R * D * sDen (recPres L)) * sDen (recPres L) :=
    Nat.mul_pos (Nat.mul_pos (commonDenominator_pos _) hD₁) (sDen_pos _)
  refine ⟨hD₂, fun pp qq => ?_⟩
  obtain ⟨p, ⟨⟩⟩ := pp
  obtain ⟨q, ⟨⟩⟩ := qq
  rw [renew_nil_apply]
  have hin : ∀ s, (recPres L).CoordinateBound (regDen R * D * sDen (recPres L))
      (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * regNum R * B * sNum (recPres L)))
      (∑ t, R.unit t * M (s, ()) (t, ())) := fun s => by
    have hs := Presentation.CoordinateBound.finset_sum (recPres L) Finset.univ
      (fun t => R.unit t * M (s, ()) (t, ())) _ _ hD₁
      fun t _ => Presentation.CoordinateBound.mul (recPres L) (coordinateBound_unit t) (h.2 _ _)
    simpa only [Finset.card_univ] using hs
  have hs := Presentation.CoordinateBound.finset_sum (recPres L) Finset.univ
    (fun s => R.rightMul (Pi.single q 1) p s * ∑ t, R.unit t * M (s, ()) (t, ())) _ _ hD₂
    fun s _ => Presentation.CoordinateBound.mul (recPres L) (coordinateBound_rightMul p q s) (hin s)
  simpa only [Finset.card_univ] using hs

/-- **The coordinate bound of a block** `f_j^* X f_{j'}`. -/
theorem matBound_entry {m : Type} [Fintype m] {Df Bf DX BX : ℕ} {a b : Matrix m (R.Reg × Unit) L.K}
    {X : Matrix m m L.K} (ha : MatBound (recPres L) Df Bf a) (hb : MatBound (recPres L) Df Bf b)
    (hX : MatBound (recPres L) DX BX X) :
    MatBound (recPres L) (Df * conjDen L R * DX * sDen (recPres L) * Df * sDen (recPres L))
      (Fintype.card m * ((recPres L).dimension * (recPres L).dimension *
        (Fintype.card m * ((recPres L).dimension * (recPres L).dimension *
          ((recPres L).dimension * Bf * conjNum L R) * BX * sNum (recPres L))) * Bf * sNum (recPres L)))
      (R.adj a * X * b) :=
  ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha.1 (commonDenominator_pos _)) hX.1)
    (sDen_pos _)) ha.1) (sDen_pos _), fun p q => entry_coordinateBound ha hb hX p q⟩

variable (L R) in
/-- The base of the estimates of the hatted keys: the base of the entry estimates and the constants of the renewal. -/
def hatBase (dmax : ℕ) : ℕ := entryBase L R dmax + regDen R + regNum R

variable (L R) in
/-- The constant of the estimate of the entries of a hatted key. -/
def hatConst (dmax Kf Ko : ℕ) : ℕ :=
  2 * ((recPres L).dimension * (3 * (4 * Kf + 2 * Ko + 30 * Nat.size (hatBase L R dmax) + 3) + 4) + 1)

/-- **The hatted key of a bounded matrix on a bounded right-linear family has entries of size `O((ℓ + 1)³)`**:
its tables are the renewals on the reference block of the tables of the matrix. -/
theorem keyEntries_hatKey (laws : R.Laws) {dmax Kf Ko ℓ : ℕ} (hdmax : ∀ a, R.letterDim a ≤ dmax)
    {w : List (Fin R.letters)} (hw : w.length = ℓ) {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (hfr : ∀ i, R.RightLinVec laws (f i))
    (hf : FamBounded Kf ℓ f) {X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K}
    (hX : OpBounded Ko ℓ X) : KeyEntries (hatConst L R dmax Kf Ko * (ℓ + 1) ^ 3) f (hatKey R laws w X) := by
  intro j j' t t'
  rw [show blocksOfC R f (hatKey R laws w X) j j' t t' = renew laws [] (R.adj (f j) * X * f j')
      ((Fintype.equivFin R.Reg).symm t, ()) ((Fintype.equivFin R.Reg).symm t', ()) by
    rw [blocksOfC_hatKey laws f hfr X]]
  obtain ⟨Df, Bf, hfm, hDf0, hDf, hBf⟩ := hf
  obtain ⟨DX, BX, hXm, hDX, hBX⟩ := hX
  have hbound := (matBound_renew_nil laws (matBound_entry (R := R) (hfm j) (hfm j') hXm)).2
    ((Fintype.equivFin R.Reg).symm t, ()) ((Fintype.equivFin R.Reg).symm t', ())
  have hsize := Presentation.fieldSize_le_of_coordinateBound (recPres L) hbound
  set μ := Nat.size (hatBase L R dmax)
  set F := Kf * ℓ ^ 3
  set G := Ko * (ℓ + 1) ^ 3
  have hc : ∀ {x}, x ≤ hatBase L R dmax → x ≤ 2 ^ μ := fun hx => hx.trans (Nat.lt_size_self _).le
  have hδ : (recPres L).dimension ≤ 2 ^ μ := hc (by unfold hatBase entryBase; omega)
  have hs : sDen (recPres L) ≤ 2 ^ μ := hc (by unfold hatBase entryBase; omega)
  have hb : sNum (recPres L) ≤ 2 ^ μ := hc (by unfold hatBase entryBase; omega)
  have hEc : conjDen L R ≤ 2 ^ μ := hc (by unfold hatBase entryBase; omega)
  have hBc : conjNum L R ≤ 2 ^ μ := hc (by unfold hatBase entryBase; omega)
  have hrD : regDen R ≤ 2 ^ μ := hc (by unfold hatBase; omega)
  have hrN : regNum R ≤ 2 ^ μ := hc (by unfold hatBase; omega)
  have hcR : Fintype.card R.Reg ≤ 2 ^ μ := hc (by unfold hatBase entryBase; omega)
  have hcm : Fintype.card (R.Reg × WordIdx R.letterDim w) ≤ 2 ^ (μ * (ℓ + 1)) := by
    rw [Fintype.card_prod, pow_mul, ← hw, pow_succ, mul_comm]
    exact Nat.mul_le_mul ((card_wordIdx_le R.letterDim hdmax w).trans
      (Nat.pow_le_pow_left (hc (by unfold hatBase entryBase; omega)) _)) (hc (by unfold hatBase entryBase; omega))
  have hD : regDen R * (regDen R * (Df * conjDen L R * DX * sDen (recPres L) * Df * sDen (recPres L)) *
      sDen (recPres L)) * sDen (recPres L) ≤ 2 ^ (2 * F + G + 7 * μ) := by
    calc regDen R * (regDen R * (Df * conjDen L R * DX * sDen (recPres L) * Df * sDen (recPres L)) *
          sDen (recPres L)) * sDen (recPres L)
        ≤ 2 ^ μ * (2 ^ μ * (2 ^ F * 2 ^ μ * 2 ^ G * 2 ^ μ * 2 ^ F * 2 ^ μ) * 2 ^ μ) * 2 ^ μ := by gcongr
      _ = 2 ^ (2 * F + G + 7 * μ) := by simp only [← pow_add]; ring_nf
  have hB : Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * regNum R *
      (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * regNum R *
        (Fintype.card (R.Reg × WordIdx R.letterDim w) * ((recPres L).dimension * (recPres L).dimension *
          (Fintype.card (R.Reg × WordIdx R.letterDim w) * ((recPres L).dimension * (recPres L).dimension *
            ((recPres L).dimension * Bf * conjNum L R) * BX * sNum (recPres L))) * Bf * sNum (recPres L))) *
        sNum (recPres L))) * sNum (recPres L)) ≤
      2 ^ (2 * (μ * (ℓ + 1)) + 18 * μ + 2 * F + G) := by
    calc Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * regNum R *
          (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * regNum R *
            (Fintype.card (R.Reg × WordIdx R.letterDim w) * ((recPres L).dimension * (recPres L).dimension *
              (Fintype.card (R.Reg × WordIdx R.letterDim w) * ((recPres L).dimension * (recPres L).dimension *
                ((recPres L).dimension * Bf * conjNum L R) * BX * sNum (recPres L))) * Bf * sNum (recPres L))) *
            sNum (recPres L))) * sNum (recPres L))
        ≤ 2 ^ μ * (2 ^ μ * 2 ^ μ * 2 ^ μ * (2 ^ μ * (2 ^ μ * 2 ^ μ * 2 ^ μ *
            (2 ^ (μ * (ℓ + 1)) * (2 ^ μ * 2 ^ μ * (2 ^ (μ * (ℓ + 1)) * (2 ^ μ * 2 ^ μ *
              (2 ^ μ * 2 ^ F * 2 ^ μ) * 2 ^ G * 2 ^ μ)) * 2 ^ F * 2 ^ μ)) * 2 ^ μ)) * 2 ^ μ) := by gcongr
      _ = 2 ^ (2 * (μ * (ℓ + 1)) + 18 * μ + 2 * F + G) := by simp only [← pow_add]; ring_nf
  have hsD := size_le_of_le_two_pow hD
  have hsB := size_le_of_le_two_pow hB
  have hQ : 1 ≤ (ℓ + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos ℓ)
  have hF : F ≤ Kf * (ℓ + 1) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ ℓ) 3)
  have hl : ℓ + 1 ≤ (ℓ + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hμl : μ * (ℓ + 1) ≤ μ * (ℓ + 1) ^ 3 := Nat.mul_le_mul_left _ hl
  have hμQ : μ ≤ μ * (ℓ + 1) ^ 3 := Nat.le_mul_of_pos_right _ hQ
  have hG : G = Ko * (ℓ + 1) ^ 3 := rfl
  have hexp : (4 * Kf + 2 * Ko + 30 * μ + 3) * (ℓ + 1) ^ 3 =
      4 * (Kf * (ℓ + 1) ^ 3) + 2 * (Ko * (ℓ + 1) ^ 3) + 30 * (μ * (ℓ + 1) ^ 3) + 3 * (ℓ + 1) ^ 3 := by ring
  have hS : Nat.size (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * regNum R *
      (Fintype.card R.Reg * ((recPres L).dimension * (recPres L).dimension * regNum R *
        (Fintype.card (R.Reg × WordIdx R.letterDim w) * ((recPres L).dimension * (recPres L).dimension *
          (Fintype.card (R.Reg × WordIdx R.letterDim w) * ((recPres L).dimension * (recPres L).dimension *
            ((recPres L).dimension * Bf * conjNum L R) * BX * sNum (recPres L))) * Bf * sNum (recPres L))) *
        sNum (recPres L))) * sNum (recPres L))) +
      Nat.size (regDen R * (regDen R * (Df * conjDen L R * DX * sDen (recPres L) * Df * sDen (recPres L)) *
        sDen (recPres L)) * sDen (recPres L)) + 1 ≤ (4 * Kf + 2 * Ko + 30 * μ + 3) * (ℓ + 1) ^ 3 := by
    rw [hexp]
    omega
  calc (recPres L).bitEncoding.size (renew laws [] (R.adj (f j) * X * f j')
        ((Fintype.equivFin R.Reg).symm t, ()) ((Fintype.equivFin R.Reg).symm t', ()))
      ≤ 2 * ((recPres L).dimension * (3 * ((4 * Kf + 2 * Ko + 30 * μ + 3) * (ℓ + 1) ^ 3) + 4) + 1) := by
        refine hsize.trans ?_
        gcongr
    _ ≤ hatConst L R dmax Kf Ko * (ℓ + 1) ^ 3 := by
        unfold hatConst
        nlinarith

/-- **A right-linear matrix after a hatted key** has, on a right-linear family, the tables of the hatted key of the
product: `f_i^* Z N(X f_j) = N_[](f_i^* Z X f_j) = f_i^* N(Z X f_j)`. -/
theorem blocksOfC_mkey_mul_hatKey (laws : R.Laws) {w : List (Fin R.letters)} {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (hfr : ∀ i, R.RightLinVec laws (f i))
    {Z : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K}
    (hZ : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) w) (wordPassage (R.refPassage laws) w) Z)
    (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) :
    blocksOfC R f (mkey R Z * hatKey R laws w X) = blocksOfC R f (hatKey R laws w (Z * X)) := by
  funext i j t t'
  simp only [blocksOfC, Module.End.mul_apply, mkey_apply]
  rw [hatKey_apply, hatKey_apply, ← Matrix.mul_assoc,
    renew_mul laws ((R.rightLin_adj laws (u := []) (v := w) (hfr i)).mul hZ),
    adj_mul_renew laws (hfr i), Matrix.mul_assoc, Matrix.mul_assoc]

end Height

end SymPlGH.Evaluation.Odd.Record
