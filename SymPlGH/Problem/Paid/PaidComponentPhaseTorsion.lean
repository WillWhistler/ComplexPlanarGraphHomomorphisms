module

public import SymPlGH.Problem.OverfieldSameShoreCaps
public import SymPlGH.Problem.SchurRatioSeparation

/-!
# The phase ratio of a paid Gram component is torsion

Use a Schur feature that separates an infinite-order ratio
from the diagonal. Its positive realization still has rank
one on that component. The positive cap forces its row ratio
to be one, a contradiction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.ProductCompatibility
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Bridge
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d b u : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

private theorem mapped_pairProduct {A K : Type} [Field K] {a b : A → K}
    (maps : HasProductMaps a b) (i j k h : A)
    (hi : a i ≠ 0) (hj : a j ≠ 0) (hk : a k ≠ 0) (hh : a h ≠ 0)
    (mulRead : a i * a j = a k * a h) :
    b i * b j = b k * b h := by
  have left : ∀ x ∈ [i,j], a x ≠ 0 := by
    intro x hx
    rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx : x = i ∨ x = j) with rfl | rfl
    · exact hi
    · exact hj
  have right : ∀ x ∈ [k,h], a x ≠ 0 := by
    intro x hx
    rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx : x = k ∨ x = h) with rfl | rfl
    · exact hk
    · exact hh
  have compare := compatible_of_hasProductMaps a b maps [i,j] [k,h] rfl left right
    (by simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using mulRead)
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using compare

set_option backward.isDefEq.respectTransparency false in
/-- For a reduced zero-free core that is not Turing hard, if a paid same-shore label reads as a
    component indicator times phase ratios and native twins have torsion phase ratios, then any two
    colours in the same component have torsion phase ratio. -/
theorem finiteOrder_ratio_of_paidComponentPhase
    [Nonempty (Dom 0)] [Nonempty (Dom 1)] {I : Type}
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    (E : ExactFieldPresentation) (lift : F.K →+* E.K)
    (fieldRead : ∀ z, E.intoQbar (lift z) = F.intoQbar z)
    (M : Fin b → Matrix (Fin (l+r)) (Fin (l+r)) E.K) (U : Fin u → Fin (l+r) → E.K)
    (B : Fin b → Fin 2 → Fin 2 → Prop) (T : Fin u → Fin 2 → Prop)
    (original : Fin b) (originalRead : M original = Matrix.of (fun i j => lift (D.nativeTable i j)))
    (originalPlaced : B original 0 1)
    (paid : DomainProductQuery E.planarHomBasis M U (fun _ => 1) Dom B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding (value D.originalPresentation.symmetricBlockPresentation))
    (label : Fin b) (tag : Fin 2) (placed : B label tag tag)
    (component : Dom tag → I) (phase : Dom tag → Qbarˣ)
    (read : ∀ i j : Dom tag, E.intoQbar (M label i.val j.val) =
      if component i = component j then ((phase i / phase j : Qbarˣ) : Qbar) else 0)
    (twins : ∀ i j : Dom tag, D.NativeTwins tag i j →
      component i = component j ∧ IsOfFinOrder (phase i / phase j))
    (x y : Dom tag) (same : component x = component y) : IsOfFinOrder (phase x / phase y) := by
  let : CharZero E.K := E.charZero
  let A (p : Fin (l+r) × Fin (l+r)) := M label p.1 p.2
  let pos (i j : Dom tag) := (i.val,j.val)
  have live (i j : Dom tag) : A (pos i j) ≠ 0 ↔ component i = component j := by
    rw [← map_ne_zero E.intoQbar]
    change E.intoQbar (M label i.val j.val) ≠ 0 ↔ _
    by_cases h : component i = component j <;> simp [read,h]
  have ratio (i j k : Dom tag) (ik : component i = component k) (jk : component j = component k) :
      E.intoQbar (A (pos i k) / A (pos j k)) = ((phase i / phase j : Qbarˣ) : Qbar) := by
    change E.intoQbar (M label i.val k.val / M label j.val k.val) = _
    rw [map_div₀,read i k,read j k,ite_eq_left ik,ite_eq_left jk, ← Units.val_div_eq_div_val]
    exact congrArg Units.val (div_div_div_cancel_right (phase i) (phase j) (phase k))
  by_contra infinite
  have xy := (live x y).mpr same
  have yy := (live y y).mpr rfl
  have nonTorsion : ¬ IsOfFinOrder (A (pos x y) / A (pos y y)) := by
    intro finite
    have image := E.intoQbar.toMonoidHom.isOfFinOrder finite
    change IsOfFinOrder (E.intoQbar (A (pos x y) / A (pos y y))) at image
    rw [ratio x y y same rfl] at image
    exact infinite (Units.isOfFinOrder_val.mp image)
  obtain ⟨feature,separates⟩ := exists_supportedSchurFeature_of_nontorsionRatio A xy yy nonTorsion
  let base := Units.mk0 (2 : E.K) (by norm_num)
  let real (i j : Dom tag) : ℝ := if A (pos i j) = 0 then 0
    else (2 : ℝ) ^ (feature.exponent (feature.entry (pos i j))).toAdd
  let S : Matrix (Fin (l+r)) (Fin (l+r)) E.K := fun i j => feature.specialize base (i,j)
  have embedding (i j : Dom tag) : E.complexEmbedding (S i.val j.val) = (real i j : ℂ) := by
    change E.complexEmbedding (feature.specialize base (pos i j)) = _
    by_cases h : A (pos i j) = 0
    · rw [(feature.specialize_zero_iff base _).mpr h, map_zero, show real i j = 0 from ite_eq_left h,
        Complex.ofReal_zero]
    · rw [feature.specialize_of_ne_zero base h, map_zpow₀, show (base : E.K) = 2 from rfl,
        show real i j = _ from ite_eq_right h, Complex.ofReal_zpow]
      rw [map_ofNat,Complex.ofReal_ofNat]
  have realNonnegative (i j : Dom tag) : 0 ≤ real i j := by
    by_cases h : A (pos i j) = 0
    · rw [show real i j = 0 from ite_eq_left h]
    · rw [show real i j = _ from ite_eq_right h]
      exact zpow_nonneg (by norm_num) _
  have diagPos (i : Dom tag) : 0 < real i i := by
    rw [show real i i = _ from ite_eq_right ((live i i).mpr rfl)]
    exact zpow_pos (by norm_num) _
  have rowPos (i : Dom tag) : 0 < ∑ j, real i j :=
    Finset.sum_pos' (fun j _ => realNonnegative i j) ⟨i,Finset.mem_univ _,diagPos i⟩
  have neutral (i j : Dom tag) (sameTwin : D.NativeTwins tag i j) :
      (∑ k, real i k) = ∑ k, real j k := by
    obtain ⟨sameClass,torsion⟩ := twins i j sameTwin
    apply Finset.sum_congr rfl
    intro k _
    by_cases ik : component i = component k
    · have jk := sameClass.symm.trans ik
      have mapped : IsOfFinOrder (E.intoQbar (A (pos i k) / A (pos j k))) := by
        rw [ratio i j k ik jk]
        exact Units.isOfFinOrder_val.mpr torsion
      have v : IsOfFinOrder (A (pos i k) / A (pos j k)) :=
        (Function.Injective.isOfFinOrder_iff (f := E.intoQbar.toMonoidHom)
          E.intoQbar.injective).mp mapped
      apply Complex.ofReal_injective
      rw [← embedding i k, ← embedding j k]
      exact congrArg E.complexEmbedding (feature.specialize_eq_of_finiteOrder_multiple base v
        (by rw [div_mul_cancel₀ _ ((live j k).mpr jk)]))
    · have jk : component j ≠ component k := fun eq => ik (sameClass.trans eq)
      rw [show real i k = 0 from ite_eq_left (not_ne_iff.mp (fun h => ik ((live i k).mp h))),
        show real j k = 0 from ite_eq_left (not_ne_iff.mp (fun h => jk ((live j k).mp h)))]
  let policy (s t : Fin 2) := s = tag ∧ t = tag
  let M₁ := appendOne M S
  let B₁ := appendOne B policy
  let extra := Fin.last b
  have sourcePlaced : ∀ s t, policy s t → B label s t := by
    rintro s t ⟨rfl,rfl⟩
    exact placed
  let query := paid.comp (domainBinaryAppendProductStructuredFiniteQuery E.planarHomBasis M U
    (fun _ => 1) Dom B T policy S label sourcePlaced
    (fun i j zero => (feature.specialize_zero_iff base (i,j)).mpr zero)
    (feature.has_product_maps base))
  have equalCaps := D.eq_of_overfieldPaidSameShoreCap_positive reduced zeroFree notHard E lift fieldRead
    M₁ U B₁ T (original.castAdd 1) ((appendOne_old _ _ _).trans originalRead)
    (by rw [show B₁ (original.castAdd 1) = B original from appendOne_old _ _ _]; exact originalPlaced)
    query extra tag (by rw [show B₁ extra = policy from appendOne_aux _ _]; exact ⟨rfl,rfl⟩)
    real (fun i j => by rw [show M₁ extra = S from appendOne_aux _ _]; exact embedding i j)
    realNonnegative neutral x y (rowPos x) (rowPos y)
  have minor (k : Dom tag) : real x k * real y y = real x y * real y k := by
    by_cases xk : component x = component k
    · have yk := same.symm.trans xk
      have raw : A (pos x k) * A (pos y y) = A (pos x y) * A (pos y k) := by
        apply E.intoQbar.injective
        change E.intoQbar (M label x.val k.val * M label y.val y.val) =
          E.intoQbar (M label x.val y.val * M label y.val k.val)
        simp only [map_mul,read,ite_eq_left xk,ite_eq_left same,ite_eq_left yk,ite_true]
        rw [← Units.val_mul, ← Units.val_mul]
        congr 1
        rw [div_self',mul_one,div_mul_div_cancel]
      have mapped := mapped_pairProduct (feature.has_product_maps base) (pos x k) (pos y y)
        (pos x y) (pos y k) ((live x k).mpr xk) yy xy ((live y k).mpr yk) raw
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul,Complex.ofReal_mul,← embedding x k,← embedding y y,← embedding x y,← embedding y k]
      rw [← map_mul,← map_mul]
      exact congrArg E.complexEmbedding mapped
    · have yk : component y ≠ component k := fun eq => xk (same.trans eq)
      rw [show real x k = 0 from ite_eq_left (not_ne_iff.mp (fun h => xk ((live x k).mp h))),
        show real y k = 0 from ite_eq_left (not_ne_iff.mp (fun h => yk ((live y k).mp h))), zero_mul, mul_zero]
  have caps : (∑ k, real x k * real y y) = ∑ k, real x y * real y k :=
    Finset.sum_congr rfl (fun k _ => minor k)
  rw [← Finset.sum_mul, ← Finset.mul_sum, equalCaps, mul_comm (real x y)] at caps
  have valueEq := mul_left_cancel₀ (rowPos y).ne' caps
  have powers : (2 : ℝ) ^ (feature.exponent (feature.entry (pos y y))).toAdd =
      (2 : ℝ) ^ (feature.exponent (feature.entry (pos x y))).toAdd := by
    simpa only [real,ite_eq_right yy,ite_eq_right xy] using valueEq
  exact separates (congrArg Multiplicative.ofAdd
    ((zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) powers).symm))

end SymPlGH.TwoSorted.TwinPhaseCompletionData
