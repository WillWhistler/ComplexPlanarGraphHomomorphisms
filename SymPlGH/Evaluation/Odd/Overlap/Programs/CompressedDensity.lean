module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.CompressedSpinors
public import SymPlGH.Evaluation.Odd.Overlap.Programs.CornerCollection
public import SymPlGH.Evaluation.Odd.Overlap.Programs.DoubledDensity
public import SymPlGH.Evaluation.Odd.Overlap.Programs.WithZero

/-!
# The compressed spinors have actual densities

Theorem 15.22 (the two incident blocks are updated, their densities
staying actual by multiplication on both sides; at fixed values every block is a product
input from a bounded list).

The density of a compressed spinor `χ = (⊗ V_{c_j}^*) ψ` is the compression `Φ^* ρ` of the density of
`ψ` (`compress_densityOf`), the Koszul signs of the graded identification agreeing on the support
because the columns of `V` are homogeneous. Hence every compressed spinor has an actual density in the
corner collection with the zero tensor admitted (`compressed_spinorsActual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Compress

open Matrix Corner Factor GradedDensity Doubling
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S S' : SiteAlphabet} {D : CornerData L S S'}
  {conj : L.K →+* L.K}

/-- Sums over valid index lists are sums over index tuples. -/
theorem sum_validLists {K : Type} [AddCommMonoid K] : ∀ (ts : List (Fin S.types)) (g : List ℕ → K),
    ∑ ℓ ∈ validLists ts, g ℓ = ∑ s : SpinIdx S ts, g (idxList s)
  | [], g => by simp [validLists, blockMarginal.validLists, idxList]
  | t :: ts, g => by
    simp only [validLists, blockMarginal.validLists]
    rw [Finset.sum_image (fun p _ q _ h => by
      simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2)]
    rw [Finset.sum_product, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact sum_validLists ts (fun ℓ => g (a.val :: ℓ))

/-- The natural-number form of the compression isometry agrees with it on genuine indices. -/
theorem Vn_fin (c : Fin S'.types) (s : Fin (S.spin (D.base c))) (a : Fin (S'.spin c)) :
    Vn D c s.val a.val = D.V c s a := by
  simp [Vn, s.isLt, a.isLt]

/-- The embedding at matrix units of index tuples. -/
theorem Φ_unitOf : ∀ (X : List (Fin S'.types)) (s s' : SpinIdx S (baseWord D.base X))
    (a b : SpinIdx S' X),
    Φ D conj X (unitOf s s') (unitOf a b) = ∏ j : Fin X.length,
      Vn D X[j] ((idxList s).getD j 0) ((idxList a).getD j 0) *
        conj (Vn D X[j] ((idxList s').getD j 0) ((idxList b).getD j 0))
  | [], _, _, _, _ => by simp [Φ]
  | c :: X, s, s', a, b => by
    change φ D conj c (s.1, s'.1) (a.1, b.1) * Φ D conj X (unitOf s.2 s'.2) (unitOf a.2 b.2) =
      ∏ j : Fin (X.length + 1), Vn D (c :: X)[j] ((idxList s).getD j 0) ((idxList a).getD j 0) *
        conj (Vn D (c :: X)[j] ((idxList s').getD j 0) ((idxList b).getD j 0))
    rw [Fin.prod_univ_succ]
    rw [Φ_unitOf X s.2 s'.2 a.2 b.2]
    simp only [φ, Matrix.of_apply, idxList, Fin.val_zero, List.getD_cons_zero, Fin.val_succ,
      List.getD_cons_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, Vn_fin]

/-- On the support of the embedding the parities agree. -/
theorem parities_of_Φ (laws : CornerLaws D conj) : ∀ (X : List (Fin S'.types))
    (s s' : SpinIdx S (baseWord D.base X)) (a b : SpinIdx S' X),
    Φ D conj X (unitOf s s') (unitOf a b) ≠ 0 →
      tot s = tot a ∧ tot s' = tot b ∧ tauI s s' = tauI a b
  | [], _, _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | c :: X, s, s', a, b, h => by
    change φ D conj c (s.1, s'.1) (a.1, b.1) * Φ D conj X (unitOf s.2 s'.2) (unitOf a.2 b.2) ≠ 0 at h
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    obtain ⟨e1, e2, e3⟩ := parities_of_Φ laws X s.2 s'.2 a.2 b.2 h2
    simp only [φ, Matrix.of_apply] at h1
    have v1 : D.V c s.1 a.1 ≠ 0 := left_ne_zero_of_mul h1
    have v2 : D.V c s'.1 b.1 ≠ 0 := fun z => right_ne_zero_of_mul h1 (by rw [z, map_zero])
    have p1 := laws.homog c _ _ v1
    have p2 := laws.homog c _ _ v2
    refine ⟨?_, ?_, ?_⟩
    · change S.parity (D.base c) s.1.val + tot s.2 = S'.parity c a.1.val + tot a.2
      rw [p1, e1]
    · change S.parity (D.base c) s'.1.val + tot s'.2 = S'.parity c b.1.val + tot b.2
      rw [p2, e2]
    · change S.parity (D.base c) s'.1.val * (tot s.2 + tot s'.2) + tauI s.2 s'.2 =
        S'.parity c b.1.val * (tot a.2 + tot b.2) + tauI a.2 b.2
      rw [p2, e1, e2, e3]

variable (D conj) in
/-- The compression `(⊗ V_{X_j}^*) ψ` of a coordinate function on the base word of `X`. -/
def chiX (X : List (Fin S'.types)) (ψ : List ℕ → L.K) (ℓ' : List ℕ) : L.K :=
  ∑ ℓ ∈ validLists (baseWord D.base X),
    (∏ j : Fin X.length, conj (Vn D X[j] (ℓ.getD j 0) (ℓ'.getD j 0))) * ψ ℓ

/-- The matrix units of a word as pairs of index tuples. -/
def unitEquiv (w : List (Fin S.types)) : SpinIdx S w × SpinIdx S w ≃ WordSiteIdx S w where
  toFun p := unitOf p.1 p.2
  invFun y := (rowsOf y, colsOf y)
  left_inv p := by simp [rowsOf_unitOf, colsOf_unitOf]
  right_inv y := unitOf_rowsOf_colsOf y

/-- **The density of a compression is the compression of the density.** -/
theorem compress_densityOf (laws : CornerLaws D conj) (X : List (Fin S'.types)) (ψ : List ℕ → L.K) :
    compress D conj (X := []) (Y := X) (densityOf (S := S) (baseWord D.base X) ψ conj) =
      densityOf (S := S') X (chiX D conj X ψ) conj := by
  ext y' u
  rw [← unitOf_rowsOf_colsOf y']
  generalize rowsOf y' = a
  generalize colsOf y' = b
  have lhs : compress D conj (X := []) (Y := X) (densityOf (S := S) (baseWord D.base X) ψ conj)
      (unitOf a b) u = ∑ w, conj (Φ D conj X w (unitOf a b)) *
        densityOf (S := S) (baseWord D.base X) ψ conj w () := by
    obtain ⟨⟩ := u
    unfold compress
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply]
    simp [adjM, toM, Φ]
  rw [lhs, densityOf_unitOf, ← (unitEquiv _).sum_comp, Fintype.sum_prod_type]
  simp only [chiX, sum_validLists, Finset.sum_mul, map_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  simp only [unitEquiv, Equiv.coe_fn_mk, densityOf_unitOf, Φ_unitOf, map_prod, map_mul,
    laws.involutive]
  have hP : (∏ x : Fin X.length, conj (Vn D X[x] ((idxList s).getD x 0) ((idxList a).getD x 0)) *
        Vn D X[x] ((idxList s').getD x 0) ((idxList b).getD x 0)) * signOf L (tauI s s') =
      (∏ x : Fin X.length, conj (Vn D X[x] ((idxList s).getD x 0) ((idxList a).getD x 0)) *
        Vn D X[x] ((idxList s').getD x 0) ((idxList b).getD x 0)) * signOf L (tauI a b) := by
    by_cases hΦ : Φ D conj X (unitOf s s') (unitOf a b) = 0
    · rw [Φ_unitOf] at hΦ
      have : (∏ j : Fin X.length, conj (Vn D X[j] ((idxList s).getD j 0) ((idxList a).getD j 0)) *
          Vn D X[j] ((idxList s').getD j 0) ((idxList b).getD j 0)) = 0 := by
        have := congrArg conj hΦ
        simpa [map_prod, laws.involutive] using this
      rw [this, zero_mul, zero_mul]
    · rw [(parities_of_Φ laws X s s' a b hΦ).2.2]
  rw [Finset.prod_mul_distrib] at hP ⊢
  linear_combination (ψ (idxList s) * conj (ψ (idxList s'))) * hP

/-- For a compatible relabelling, the base word of the relabelled word is the spinor's site word. -/
theorem baseWord_ofFn_of_compat (spinors : SpinorList L S) (k : Fin spinors.size)
    (ζ : Fin (spinors.sites k).length → Fin S'.types) (h : Compat D spinors k ζ) :
    baseWord D.base (List.ofFn ζ) = spinors.sites k := by
  have e : ∀ l : List (Fin S'.types), baseWord D.base l = l.map D.base := by
    intro l; induction l with
    | nil => rfl
    | cons c l ih => simp [ih]
  rw [e, List.map_ofFn]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_ofFn, Function.comp_apply]
    exact h ⟨j, h2⟩

/-- For a compatible relabelling, the coefficient `chi` equals the word-level coefficient `chiX`. -/
theorem chi_eq_chiX (spinors : SpinorList L S) (k : Fin spinors.size)
    (ζ : Fin (spinors.sites k).length → Fin S'.types) (h : Compat D spinors k ζ) (ℓ' : List ℕ) :
    chi D conj spinors k ζ ℓ' = chiX D conj (List.ofFn ζ) (spinors.coeff k) ℓ' := by
  unfold chi chiX
  rw [baseWord_ofFn_of_compat spinors k ζ h]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Fintype.prod_equiv (finCongr List.length_ofFn.symm) _ _ (fun j => ?_)
  simp [List.getElem_ofFn]

/-- **The compressed spinors have actual densities** in the corner collection with zero admitted. -/
theorem compressed_spinorsActual (C : ActualCollection L S conj) (laws : CornerLaws D conj)
    (hP : ProjActual C D) (spinors : SpinorList L S) (hsp : C.SpinorsActual spinors) :
    (ActualCollection.withZero (cornerCollection C laws hP)).SpinorsActual
      (compressedSpinors D conj spinors) := by
  classical
  intro n
  change ∃ c : L.K, c ≠ 0 ∧ c • densityOf (S := S') (List.ofFn ((cEnum spinors).symm n).2)
    (fun ℓ' => if Compat D spinors ((cEnum spinors).symm n).1 ((cEnum spinors).symm n).2 then
      chi D conj spinors ((cEnum spinors).symm n).1 ((cEnum spinors).symm n).2 ℓ' else 0) conj ∈
      (ActualCollection.withZero (cornerCollection C laws hP)).actual [] (List.ofFn ((cEnum spinors).symm n).2)
  generalize (cEnum spinors).symm n = p
  obtain ⟨k, ζ⟩ := p
  by_cases hc : Compat D spinors k ζ
  · obtain ⟨c, hc0, hmem⟩ := hsp k
    have hcoeff : (fun ℓ' => if Compat D spinors k ζ then chi D conj spinors k ζ ℓ' else 0) =
        chiX D conj (List.ofFn ζ) (spinors.coeff k) := by
      funext ℓ'
      simp only [hc, ↓reduceIte]
      exact chi_eq_chiX spinors k ζ hc ℓ'
    refine ⟨c, hc0, Or.inl ?_⟩
    simp only
    rw [hcoeff, ← compress_densityOf laws, ← compress_smul]
    refine ⟨_, ?_, rfl⟩
    have e := baseWord_ofFn_of_compat spinors k ζ hc
    have hm : c • densityOf (S := S) (spinors.sites k) (spinors.coeff k) conj ∈
        C.actual [] (spinors.sites k) := hmem
    rw [← e] at hm
    exact hm
  · refine ⟨1, one_ne_zero, Or.inr ?_⟩
    simp only [hc, ↓reduceIte, one_smul]
    ext y u
    simp [densityOf]

end Compress

end SymPlGH.Evaluation.Odd.Overlap
