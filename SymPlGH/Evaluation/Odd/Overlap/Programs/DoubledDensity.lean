module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.DoubledCollection
public import SymPlGH.Evaluation.Odd.Overlap.GradedDensity

/-!
# The doubled spinors have actual densities

See Lemma 15.23.

The density of the doubled spinor `ρ = ψ ψ^*` (the density of `ψ` read as a vector of the word
algebra) transports to the graded shuffle of `ρ ⊗ ρ` (`transport_densityOf_dbl`). The sign
identity behind it is `τ(c,d) + τ'(ab, cd) = κ_shuffle + τ(d,c)` (`dbl_sign_identity`). The
density of a unit `∑ E_aa` transports to `1 ⊗ 1`. So every doubled spinor has an actual
density in the doubled collection (`doubled_spinorsActual`).

* `homogeneous_of_spinorsActual`: spinors with actual (even) densities are homogeneous.
* `ActualCollection.conj_conj`: the conjugation of a collection has order two.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Doubling

open Matrix Moves GradedDensity
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {S : SiteAlphabet} {L : ExactFieldPresentation} {conj : L.K →+* L.K}

/-! ### Letters as index tuples -/

/-- Every valid letter list of a word is the index list of a spin index. -/
theorem exists_idxList : ∀ (ts : List (Fin S.types)) (ℓ : List ℕ), ValidLetters ts ℓ →
    ∃ a : SpinIdx S ts, idxList a = ℓ
  | [], [], _ => ⟨(), rfl⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | t :: ts, x :: ℓ, h => by
    cases h with
    | cons hx hrest =>
      obtain ⟨a, ha⟩ := exists_idxList ts ℓ hrest
      exact ⟨(⟨x, hx⟩, a), by simp [idxList, ha]⟩

/-- The total of the letter parities of an index is its total parity. -/
theorem sum_letterParities : ∀ {ts : List (Fin S.types)} (a : SpinIdx S ts),
    (letterParities S ts (idxList a)).sum = tot a
  | [], _ => rfl
  | t :: ts, a => by
    have ih := sum_letterParities (ts := ts) a.2
    simp only [letterParities, idxList, List.zipWith_cons_cons, List.sum_cons, tot] at ih ⊢
    rw [ih]

/-- The parity of the density index of `(a, b)` is the sum of the total parities. -/
theorem wordParity_unitOf : ∀ {ts : List (Fin S.types)} (a b : SpinIdx S ts),
    wordParity S (unitOf a b) = tot a + tot b
  | [], _, _ => by simp [wordParity, tot]
  | t :: ts, a, b => by
    have ih := wordParity_unitOf (ts := ts) a.2 b.2
    change siteParity S ((a.1, b.1) : SiteIdx S t) + wordParity S (unitOf a.2 b.2) =
      S.parity t a.1.val + tot a.2 + (S.parity t b.1.val + tot b.2)
    rw [ih]
    simp only [siteParity]
    ring

/-! ### Conjugation and homogeneity -/

/-- The conjugation of an actual collection has order two. -/
theorem conj_conj (C : ActualCollection L S conj) (z : L.K) : conj (conj z) = z := by
  apply L.complexEmbedding.injective
  rw [C.conj_embedding, C.conj_embedding]
  simp

/-- Signs are nonzero. -/
theorem sgn_ne_zero (e : ZMod 2) : sgn L.K e ≠ 0 := by
  unfold sgn; split_ifs <;> simp

/-- **Spinors with actual densities are homogeneous**: the density is even. -/
theorem homogeneous_of_spinorsActual (C : ActualCollection L S conj) (spinors : SpinorList L S)
    (hsp : C.SpinorsActual spinors) : Homogeneous spinors := by
  intro k ℓ ℓ' hℓ hℓ' h1 h2
  obtain ⟨a, rfl⟩ := exists_idxList _ ℓ hℓ
  obtain ⟨b, rfl⟩ := exists_idxList _ ℓ' hℓ'
  rw [sum_letterParities, sum_letterParities]
  obtain ⟨c, hc, hmem⟩ := hsp k
  have hev := C.even _ hmem
  have entry := congrFun (congrFun hev (unitOf a b)) ()
  simp only [parityOp] at entry
  erw [Matrix.mul_diagonal, Matrix.diagonal_mul] at entry
  have w0 : ∀ u : WordSiteIdx S [], wordParity S u = 0 := fun _ => rfl
  rw [w0, Matrix.smul_apply, smul_eq_mul] at entry
  have nz : c * densityVector spinors conj k (unitOf a b) () ≠ 0 := by
    rw [densityVector_unitOf]
    refine mul_ne_zero hc (mul_ne_zero (mul_ne_zero h1 ((map_ne_zero conj).mpr h2)) ?_)
    unfold signOf; split_ifs <;> simp
  have key : sgn L.K (wordParity S (unitOf a b)) = 1 := by
    have e : 1 * (c * densityVector spinors conj k (unitOf a b) ()) =
        sgn L.K (wordParity S (unitOf a b)) * (c * densityVector spinors conj k (unitOf a b) ()) := by
      rw [one_mul]
      have : sgn L.K (0 : ZMod 2) = 1 := by simp [sgn]
      rw [this, mul_one] at entry
      exact entry
    exact (mul_right_cancel₀ nz e).symm
  rw [wordParity_unitOf] at key
  have two : (2 : L.K) ≠ 0 := by
    have := (algebraMap ℚ L.K).injective.ne (show (2 : ℚ) ≠ 0 by norm_num)
    simpa using this
  have : tot a + tot b = 0 := by
    by_contra hne
    unfold sgn at key
    simp only [hne, ↓reduceIte] at key
    exact two (by linear_combination -key)
  have h' : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  exact h' _ _ this

/-! ### Densities of single spinors -/

/-- The graded density of a coordinate function `f` on the word `ts` (`densityVector` of one
spinor). -/
def densityOf {S : SiteAlphabet} (ts : List (Fin S.types)) (f : List ℕ → L.K) (conj : L.K →+* L.K) :
    SiteTensor L S [] ts :=
  Matrix.of fun y _ => f (densityVector.left y) * conj (f (densityVector.right y)) *
    signOf L (densityExponent (letterParities S ts (densityVector.left y))
      (letterParities S ts (densityVector.right y)))

/-- The density at the index of `(a, b)` is `f a · conj (f b)` times the density sign. -/
theorem densityOf_unitOf {ts : List (Fin S.types)} (f : List ℕ → L.K) (a b : SpinIdx S ts) :
    densityOf ts f conj (unitOf a b) () = f (idxList a) * conj (f (idxList b)) * signOf L (tauI a b) := by
  simp only [densityOf, Matrix.of_apply, left_unitOf, right_unitOf, densityExponent_letterParities]

/-! ### The doubled coordinates of a matrix unit -/

/-- The doubled letters `E_{a_i b_i}` of two index tuples. -/
def encL : ∀ {X : List (Fin S.types)}, SpinIdx S X → SpinIdx S X → List ℕ
  | [], _, _ => []
  | t :: _, a, b => (finProdFinEquiv (m := S.spin t) (n := S.spin t) (a.1, b.1)).val :: encL a.2 b.2

/-- The doubled coordinate `((E_{a_i b_i}, E_{c_i d_i}))_i`. -/
def zDbl : ∀ {X : List (Fin S.types)}, SpinIdx S X → SpinIdx S X → SpinIdx S X → SpinIdx S X →
    WordSiteIdx (doubledAlphabet S) X
  | [], _, _, _, _ => ()
  | t :: _, a, b, c, d => ((finProdFinEquiv (m := S.spin t) (n := S.spin t) (a.1, b.1),
      finProdFinEquiv (m := S.spin t) (n := S.spin t) (c.1, d.1)), zDbl a.2 b.2 c.2 d.2)

/-- The coordinate `E_{a_1 b_1} E_{d_1 c_1} E_{a_2 b_2} …` of the doubled word of sites. -/
def sDbl : ∀ {X : List (Fin S.types)}, SpinIdx S X → SpinIdx S X → SpinIdx S X → SpinIdx S X →
    WordSiteIdx S (dbl X)
  | [], _, _, _, _ => ()
  | _ :: _, a, b, d, c => ((a.1, b.1), ((d.1, c.1), sDbl a.2 b.2 d.2 c.2))

/-- The exponent of the graded shuffle at `E_{ab} ⊗ E_{dc}`. -/
def shufI : ∀ {X : List (Fin S.types)}, SpinIdx S X → SpinIdx S X → SpinIdx S X → SpinIdx S X → ZMod 2
  | [], _, _, _, _ => 0
  | t :: _, a, b, d, c => (S.parity t d.1.val + S.parity t c.1.val) * (tot a.2 + tot b.2) +
      shufI a.2 b.2 d.2 c.2

/-- The exponent `τ` of the graded identification of the doubled sites at `((ab), (cd))`. -/
def tauDbl : ∀ {X : List (Fin S.types)}, SpinIdx S X → SpinIdx S X → SpinIdx S X → SpinIdx S X → ZMod 2
  | [], _, _, _, _ => 0
  | t :: _, a, b, c, d => (S.parity t c.1.val + S.parity t d.1.val) *
      (tot a.2 + tot b.2 + (tot c.2 + tot d.2)) + tauDbl a.2 b.2 c.2 d.2

/-- Every doubled site index is a doubled spin index of four spin indices. -/
theorem sDbl_surjective : ∀ {X : List (Fin S.types)} (z : WordSiteIdx S (dbl X)),
    ∃ a b d c : SpinIdx S X, sDbl a b d c = z
  | [], _ => ⟨(), (), (), (), rfl⟩
  | _ :: _, z => by
    obtain ⟨a, b, d, c, h⟩ := sDbl_surjective z.2.2
    exact ⟨(z.1.1, a), (z.1.2, b), (z.2.1.1, d), (z.2.1.2, c), by simp [sDbl, h]⟩

/-- Converting a doubled spin index to the doubled alphabet reorders its four components. -/
theorem toDoubled_sDbl : ∀ {X : List (Fin S.types)} (a b d c : SpinIdx S X),
    toDoubled X (sDbl a b d c) = zDbl a b c d
  | [], _, _, _, _ => rfl
  | _ :: _, a, b, d, c => by
    simp only [toDoubled, sDbl, zDbl, toDoubled_sDbl a.2 b.2 d.2 c.2]

/-- The left half of a doubled index encodes its first two spin indices. -/
theorem left_zDbl : ∀ {X : List (Fin S.types)} (a b c d : SpinIdx S X),
    densityVector.left (zDbl a b c d) = encL a b
  | [], _, _, _, _ => rfl
  | _ :: _, a, b, c, d => by
    simp only [zDbl, densityVector.left, encL, left_zDbl a.2 b.2 c.2 d.2]

/-- The right half of a doubled index encodes its last two spin indices. -/
theorem right_zDbl : ∀ {X : List (Fin S.types)} (a b c d : SpinIdx S X),
    densityVector.right (zDbl a b c d) = encL c d
  | [], _, _, _, _ => rfl
  | _ :: _, a, b, c, d => by
    simp only [zDbl, densityVector.right, encL, right_zDbl a.2 b.2 c.2 d.2]

/-- The rows of an encoded pair of spin indices are the index list of the first. -/
theorem rowsL_encL : ∀ {X : List (Fin S.types)} (a b : SpinIdx S X), rowsL X (encL a b) = idxList a
  | [], _, _ => rfl
  | _ :: _, a, b => by
    simp only [encL, rowsL, List.zipWith_cons_cons, idxList, enc_div]
    exact congrArg _ (rowsL_encL a.2 b.2)

/-- The columns of an encoded pair of spin indices are the index list of the second. -/
theorem colsL_encL : ∀ {X : List (Fin S.types)} (a b : SpinIdx S X), colsL X (encL a b) = idxList b
  | [], _, _ => rfl
  | _ :: _, a, b => by
    simp only [encL, colsL, List.zipWith_cons_cons, idxList, enc_mod]
    exact congrArg _ (colsL_encL a.2 b.2)

/-- Summing `k (r + r')` over the doubled letter parities of two encoded pairs gives `k` times the
    sum of the four total parities. -/
theorem zipWith_sum_encL (k : ZMod 2) : ∀ {X : List (Fin S.types)} (a b c d : SpinIdx S X),
    (List.zipWith (fun r r' => k * (r + r')) (letterParities (doubledAlphabet S) X (encL a b))
      (letterParities (doubledAlphabet S) X (encL c d))).sum =
      k * (tot a + tot b + (tot c + tot d))
  | [], _, _, _, _ => by simp [letterParities, encL, tot]
  | t :: _, a, b, c, d => by
    have ih := zipWith_sum_encL k a.2 b.2 c.2 d.2
    simp only [encL, letterParities, List.zipWith_cons_cons, List.sum_cons, doubledAlphabet,
      enc_div, enc_mod, tot] at ih ⊢
    rw [ih]
    ring

/-- The density exponent of two encoded pairs is the doubled parity exponent `tauDbl`. -/
theorem densityExponent_encL : ∀ {X : List (Fin S.types)} (a b c d : SpinIdx S X),
    densityExponent (letterParities (doubledAlphabet S) X (encL a b))
      (letterParities (doubledAlphabet S) X (encL c d)) = tauDbl a b c d
  | [], _, _, _, _ => rfl
  | t :: _, a, b, c, d => by
    have ih := densityExponent_encL a.2 b.2 c.2 d.2
    have hz := zipWith_sum_encL (S.parity t c.1.val + S.parity t d.1.val) a.2 b.2 c.2 d.2
    simp only [encL, letterParities, List.zipWith_cons_cons, densityExponent, doubledAlphabet,
      enc_div, enc_mod, tauDbl] at ih hz ⊢
    rw [ih, hz]

private theorem dbl_head : ∀ c1 d1 Ta Tb Tc Td : ZMod 2,
    d1 * (Tc + Td) + (c1 + d1) * (Ta + Tb + (Tc + Td)) = (d1 + c1) * (Ta + Tb) + c1 * (Td + Tc) := by
  decide

/-- **The sign identity of the doubled density.** -/
theorem dbl_sign_identity : ∀ {X : List (Fin S.types)} (a b c d : SpinIdx S X),
    tauI c d + tauDbl a b c d = shufI a b d c + tauI d c
  | [], _, _, _, _ => rfl
  | t :: _, a, b, c, d => by
    have ih := dbl_sign_identity a.2 b.2 c.2 d.2
    have hh := dbl_head (S.parity t c.1.val) (S.parity t d.1.val) (tot a.2) (tot b.2) (tot c.2)
      (tot d.2)
    change S.parity t d.1.val * (tot c.2 + tot d.2) + tauI c.2 d.2 +
        ((S.parity t c.1.val + S.parity t d.1.val) * (tot a.2 + tot b.2 + (tot c.2 + tot d.2)) +
          tauDbl a.2 b.2 c.2 d.2) =
      (S.parity t d.1.val + S.parity t c.1.val) * (tot a.2 + tot b.2) + shufI a.2 b.2 d.2 c.2 +
        (S.parity t c.1.val * (tot d.2 + tot c.2) + tauI d.2 c.2)
    linear_combination hh + ih

/-- Moving a letter of `t` to the front sends a joined index `(u, c, w)` to `(c, u, w)`. -/
theorem moveIdx_join (U : List (Fin S.types)) (t : Fin S.types) (W : List (Fin S.types))
    (u : WordSiteIdx S U) (c : SiteIdx S t) (w : WordSiteIdx S W) :
    moveIdx U t W ((siteAppendEquiv S U (t :: W)).symm (u, (c, w))) =
      (c, (siteAppendEquiv S U W).symm (u, w)) := by
  rw [moveIdx_eq, Equiv.apply_symm_apply]

/-- The sign exponent of moving a letter of `t` to the front of `(u, c, w)` is the parity of `c`
    times the parity of `u`. -/
theorem moveExp_join (U : List (Fin S.types)) (t : Fin S.types) (W : List (Fin S.types))
    (u : WordSiteIdx S U) (c : SiteIdx S t) (w : WordSiteIdx S W) :
    moveExp U t W ((siteAppendEquiv S U (t :: W)).symm (u, (c, w))) =
      siteParity S c * wordParity S u := by
  rw [moveExp_eq, Equiv.apply_symm_apply]

/-- Interleaving two unit indices gives their doubled spin index, with sign exponent the shuffle
    parity. -/
theorem ilv_unitOf : ∀ {X : List (Fin S.types)} (a b d c : SpinIdx S X),
    ilvIdx X ((siteAppendEquiv S X X).symm (unitOf a b, unitOf d c)) = sDbl a b d c ∧
      ilvExp X ((siteAppendEquiv S X X).symm (unitOf a b, unitOf d c)) = shufI a b d c
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | t :: X, a, b, d, c => by
    have ih := ilv_unitOf a.2 b.2 d.2 c.2
    have hx : (siteAppendEquiv S (t :: X) (t :: X)).symm (unitOf a b, unitOf d c) =
        ((a.1, b.1), (siteAppendEquiv S X (t :: X)).symm (unitOf a.2 b.2, ((d.1, c.1),
          unitOf d.2 c.2))) := rfl
    have hm := moveIdx_join X t X (unitOf a.2 b.2) (d.1, c.1) (unitOf d.2 c.2)
    have he := moveExp_join X t X (unitOf a.2 b.2) (d.1, c.1) (unitOf d.2 c.2)
    constructor
    · rw [hx]
      change ((a.1, b.1), ((moveIdx X t X _).1, ilvIdx X (moveIdx X t X _).2)) = _
      rw [hm, ih.1]
      rfl
    · rw [hx]
      change moveExp X t X _ + ilvExp X (moveIdx X t X _).2 = _
      rw [he, hm, ih.2, wordParity_unitOf]
      rfl

/-- The sign map of the field is the sign. -/
theorem signOf_eq_sgn (e : ZMod 2) : signOf L e = sgn L.K e := rfl

/-- The site Kronecker product of scalar multiples is the product of the scalars times the
    Kronecker product. -/
theorem siteKron_smul_smul {X Y X' Y' : List (Fin S.types)} (c d : L.K) (A : SiteTensor L S X Y)
    (B : SiteTensor L S X' Y') : siteKron (c • A) (d • B) = (c * d) • siteKron A B := by
  ext y x
  simp only [siteKron_apply', Matrix.smul_apply, smul_eq_mul]
  ring

/-- **The doubled density of a spinor transports to the graded shuffle of two copies of its
density.** -/
theorem transport_densityOf_dbl (C : ActualCollection L S conj) (X : List (Fin S.types))
    (ψ : List ℕ → L.K) :
    transport (densityOf (S := doubledAlphabet S) X (fun ℓ => ψ (rowsL X ℓ) * conj (ψ (colsL X ℓ)) *
        signOf L (densityExponent (letterParities S X (rowsL X ℓ))
          (letterParities S X (colsL X ℓ)))) conj) =
      mulM (B := WordSiteIdx S (X ++ X)) (interleave X)
        (siteKron (densityOf X ψ conj) (densityOf X ψ conj)) := by
  ext z u
  obtain ⟨a, b, d, c, rfl⟩ := sDbl_surjective z
  rw [transport_apply, toDoubled_sDbl]
  obtain ⟨hi, he⟩ := ilv_unitOf a b d c
  rw [← hi]
  unfold mulM interleave
  rw [signedPerm_mulVec_apply _ (ilvIdx_injective X), he, siteKron_apply',
    Equiv.apply_symm_apply, densityOf_unitOf, densityOf_unitOf]
  simp only [densityOf, Matrix.of_apply, left_zDbl, right_zDbl, rowsL_encL, colsL_encL,
    densityExponent_letterParities, densityExponent_encL, map_mul, conj_conj C, conj_signOf]
  have key := congrArg (signOf L) (dbl_sign_identity a b c d)
  rw [signOf_add, signOf_add] at key
  simp only [signOf_eq_sgn] at key ⊢
  linear_combination (ψ (idxList a) * conj (ψ (idxList b)) * sgn L.K (tauI a b) * conj (ψ (idxList c)) *
    ψ (idxList d)) * key

/-- The density of the unit of a doubled site transports to `1 ⊗ 1`. -/
theorem transport_densityOf_unit (t : Fin S.types) :
    transport (densityOf (S := doubledAlphabet S) [t]
        (fun ℓ => (if rowsL [t] ℓ = colsL [t] ℓ then (1 : L.K) else 0) *
          signOf L (densityExponent (letterParities S [t] (rowsL [t] ℓ))
            (letterParities S [t] (colsL [t] ℓ)))) conj) =
      siteKron (siteUnit t : SiteTensor L S [] [t]) (siteUnit t : SiteTensor L S [] [t]) := by
  ext ⟨⟨a, b⟩, ⟨⟨d, c⟩, ⟨⟩⟩⟩ ⟨⟩
  rw [transport_apply, siteKron_apply']
  change _ = (siteUnit t : SiteTensor L S [] [t]) ((a, b), ()) () *
    (siteUnit t : SiteTensor L S [] [t]) ((d, c), ()) ()
  simp only [toDoubled, densityOf, Matrix.of_apply, densityVector.left, densityVector.right,
    rowsL, colsL, List.zipWith_cons_cons, List.zipWith_nil_left, enc_div, enc_mod,
    letterParities, densityExponent, siteUnit, List.cons.injEq, and_true, Fin.val_inj]
  by_cases h1 : a = b <;> by_cases h2 : c = d <;> by_cases h3 : d = c <;> simp_all [signOf]

/-- **Every doubled spinor has an actual density in the doubled collection.** -/
theorem doubled_spinorsActual (C : ActualCollection L S conj) (spinors : SpinorList L S)
    (hsp : C.SpinorsActual spinors) :
    (doubledCollection C).SpinorsActual (doubledSpinors spinors conj) := by
  intro k
  induction k using Fin.addCases with
  | left k0 =>
    obtain ⟨c, hc, hmem⟩ := hsp k0
    refine ⟨c * c, mul_ne_zero hc hc, ?_⟩
    have hsites : (doubledSpinors spinors conj).sites (Fin.castAdd S.types k0) = spinors.sites k0 := by
      simp [doubledSpinors, doubledSites]
    have hcoeff : (doubledSpinors spinors conj).coeff (Fin.castAdd S.types k0) =
        fun ℓ => spinors.coeff k0 (rowsL (spinors.sites k0) ℓ) *
          conj (spinors.coeff k0 (colsL (spinors.sites k0) ℓ)) *
          signOf L (densityExponent (letterParities S (spinors.sites k0) (rowsL (spinors.sites k0) ℓ))
            (letterParities S (spinors.sites k0) (colsL (spinors.sites k0) ℓ))) := by
      funext ℓ
      simp [doubledSpinors, doubledCore, doubledSites]
    change (c * c) • densityOf (S := doubledAlphabet S)
      ((doubledSpinors spinors conj).sites (Fin.castAdd S.types k0))
      ((doubledSpinors spinors conj).coeff (Fin.castAdd S.types k0)) conj ∈ _
    rw [hcoeff, hsites]
    change transport _ ∈ C.actual _ _
    rw [transport_smul, transport_densityOf_dbl C]
    have hm := C.tensor_mem _ _ hmem hmem
    have hprod := C.comp_mem _ _ hm (C.interleave_mem (spinors.sites k0))
    have e : (c * c) • mulM (B := WordSiteIdx S (spinors.sites k0 ++ spinors.sites k0))
        (interleave (spinors.sites k0))
        (siteKron (densityOf (spinors.sites k0) (spinors.coeff k0) conj)
          (densityOf (spinors.sites k0) (spinors.coeff k0) conj)) =
        mulM (B := WordSiteIdx S (spinors.sites k0 ++ spinors.sites k0))
          (interleave (spinors.sites k0))
          (siteKron (c • densityOf (spinors.sites k0) (spinors.coeff k0) conj)
            (c • densityOf (spinors.sites k0) (spinors.coeff k0) conj)) := by
      rw [siteKron_smul_smul]
      unfold mulM
      rw [Matrix.mul_smul]
    rw [e]
    exact hprod
  | right t =>
    refine ⟨1, one_ne_zero, ?_⟩
    have hsites : (doubledSpinors spinors conj).sites (Fin.natAdd spinors.size t) = [t] := by
      simp [doubledSpinors, doubledSites]
    have hcoeff : (doubledSpinors spinors conj).coeff (Fin.natAdd spinors.size t) =
        fun ℓ => (if rowsL [t] ℓ = colsL [t] ℓ then (1 : L.K) else 0) *
          signOf L (densityExponent (letterParities S [t] (rowsL [t] ℓ))
            (letterParities S [t] (colsL [t] ℓ))) := by
      funext ℓ
      simp [doubledSpinors, doubledCore, doubledSites]
    change (1 : L.K) • densityOf (S := doubledAlphabet S)
      ((doubledSpinors spinors conj).sites (Fin.natAdd spinors.size t))
      ((doubledSpinors spinors conj).coeff (Fin.natAdd spinors.size t)) conj ∈ _
    rw [hcoeff, hsites, one_smul]
    change transport _ ∈ C.actual _ _
    rw [transport_densityOf_unit]
    exact C.tensor_mem _ _ (C.unit_mem t) (C.unit_mem t)

end Doubling

end SymPlGH.Evaluation.Odd.Overlap
