module

public import SymPlGH.Problem.Directed.DirectedConjugateBridge
public import SymPlGH.Problem.Directed.DirectedSignedMomentValue

/-!
# Signed moments in the directed conjugate bridge

The four outer edges leave an endpoint factor with signed degrees
minus two and two. The central edge leaves opposite powers at the
two private vertices. Grouping by their cube sites gives the two
signed twin moments of the same degree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open PlanarHom.PrescribedDomains
open PlanarHom.FixedRealRootRestrictions
open SymPlGH.TypedIncidence
open scoped BigOperators Classical

variable {d l r : ℕ} {A K : Type} [Fintype A] [Field K]

private theorem sum_indicator_left (f : Fin (l + r) → K) :
    (∑ v : Fin (l + r), indicator (crossDomains l r 0) v * f v) =
      ∑ j : Fin l, f (Fin.castAdd r j) := by
  let g (v : Fin (l + r)) := indicator (crossDomains l r 0) v * f v
  change (∑ v, g v) = _
  rw [Fintype.sum_equiv (finSumFinEquiv (m := l) (n := r)).symm
    g (g ∘ finSumFinEquiv) (by simp), Fintype.sum_sum_type]
  simp [g, indicator, crossDomains, Bipartite.domains]

private theorem sum_two_left_indicators (f : Fin (l + r) → Fin (l + r) → K) :
    (∑ p : Fin (l + r), ∑ q : Fin (l + r),
      (indicator (crossDomains l r 0) p * indicator (crossDomains l r 0) q) * f p q) =
        ∑ p : Fin l, ∑ q : Fin l, f (Fin.castAdd r p) (Fin.castAdd r q) := by
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_indicator_left]

private theorem sum_signedTwinMoment_mul (left : Fin l ≃ Cube d × A) (a : Fin l → K)
    (n : ℤ) (f : Cube d → K) :
    (∑ i : Fin l, a i ^ n * f (left i).1) = ∑ s : Cube d, signedTwinMoment left a n s * f s := by
  rw [Fintype.sum_equiv left _ (fun p => a (left.symm p) ^ n * f p.1) (by simp),
    Fintype.sum_prod_type]
  simp only [signedTwinMoment, Finset.sum_mul]

/-- The bridge with opposite signed moments at its two private
vertices, and a symmetric interaction on each of its five edges. -/
def signedMomentBridgeKernel (T : Cube d → Cube d → K)
    (positive negative : Cube d → K) (s t : Cube d) : K :=
  ∑ u : Cube d, ∑ v : Cube d, positive u * negative v *
    (T s u * T t u * T s v * T t v * T u v)

/-- Exact opposite signed degrees for a paid directed Wheatstone
table with a phase-ratio gauge. -/
theorem directedConjugateBridgeTable_signedMoments
    (left : Fin l ≃ Cube d × A) (a : Fin l → K) (live : ∀ i, a i ≠ 0)
    (C : K) (T : Cube d → Cube d → K) (symmetric : ∀ s t, T s t = T t s)
    (n : ℕ) (M : Matrix (Fin (l + r)) (Fin (l + r)) K)
    (read : ∀ i j : Fin l, M (Fin.castAdd r i) (Fin.castAdd r j) =
      C * a i ^ n / a j ^ n * T (left i).1 (left j).1)
    (i j : Fin l) :
    directedConjugateBridgeTable M (crossDomains l r 0) (Fin.castAdd r i) (Fin.castAdd r j) =
      C^5 * (a j ^ n / a i ^ n)^2 *
        signedMomentBridgeKernel T (signedTwinMoment left a (n : ℤ)) (signedTwinMoment left a (-(n : ℤ)))
          (left i).1 (left j).1 := by
  let site := fun i => (left i).1
  let factor := C^5 * (a j ^ n / a i ^ n)^2
  let kernel (u v : Cube d) := T (site i) u * T (site j) u * T (site i) v * T (site j) v * T u v
  let w (p q : Fin (l + r)) :=
    M p (Fin.castAdd r i) * M (Fin.castAdd r j) p * M q (Fin.castAdd r i) *
      M (Fin.castAdd r j) q * M p q
  change (∑ p : Fin (l + r), ∑ q : Fin (l + r),
      (indicator (crossDomains l r 0) p * indicator (crossDomains l r 0) q) * w p q) = _
  rw [sum_two_left_indicators]
  calc
    _ = ∑ p : Fin l, ∑ q : Fin l,
        factor * (a p ^ (n : ℤ) * a q ^ (-(n : ℤ)) * kernel (site p) (site q)) := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      unfold w factor kernel
      simp only [read, zpow_natCast, zpow_neg]
      rw [symmetric (site p) (site i), symmetric (site q) (site i)]
      field_simp [pow_ne_zero n (live i), pow_ne_zero n (live p), pow_ne_zero n (live q)]
      ring
    _ = factor * (∑ p : Fin l, a p ^ (n : ℤ) *
        ∑ q : Fin l, a q ^ (-(n : ℤ)) * kernel (site p) (site q)) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = factor * (∑ p : Fin l, a p ^ (n : ℤ) *
        ∑ v : Cube d, signedTwinMoment left a (-(n : ℤ)) v * kernel (site p) v) := by
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      apply Finset.sum_congr rfl
      intro p _
      rw [sum_signedTwinMoment_mul left a _ (kernel (site p))]
    _ = _ := by
      rw [sum_signedTwinMoment_mul left a _ (fun u =>
        ∑ v : Cube d, signedTwinMoment left a (-(n : ℤ)) v * kernel u v)]
      simp only [signedMomentBridgeKernel, ← mul_assoc, kernel, site]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      simp only [mul_assoc]

/-- Conjugate twin phases give the opposite moment in the bridge. -/
theorem directedConjugateBridgeTable_conjugateMoments
    (left : Fin l ≃ Cube d × A) (a : Fin l → K) (live : ∀ i, a i ≠ 0)
    (C : K) (T : Cube d → Cube d → K) (symmetric : ∀ s t, T s t = T t s)
    (conj : K →+* K) (inverse : ∀ i, conj (a i) = (a i)⁻¹)
    (n : ℕ) (M : Matrix (Fin (l + r)) (Fin (l + r)) K)
    (read : ∀ i j : Fin l, M (Fin.castAdd r i) (Fin.castAdd r j) =
      C * a i ^ n / a j ^ n * T (left i).1 (left j).1)
    (i j : Fin l) :
    let E := signedTwinMoment left a (n : ℤ)
    directedConjugateBridgeTable M (crossDomains l r 0) (Fin.castAdd r i) (Fin.castAdd r j) =
      C^5 * (a j ^ n / a i ^ n)^2 * signedMomentBridgeKernel T E (conj ∘ E) (left i).1 (left j).1 := by
  dsimp only
  rw [directedConjugateBridgeTable_signedMoments left a live C T symmetric n M read]
  rw [show signedTwinMoment left a (-(n : ℤ)) = conj ∘ signedTwinMoment left a (n : ℤ)
    from funext (signedTwinMoment_neg_eq_conj left a conj inverse (n : ℤ))]

end SymPlGH.TwoSorted
