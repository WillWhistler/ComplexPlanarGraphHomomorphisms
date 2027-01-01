module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SiteFrames

@[expose] public section

attribute [local simp] Function.swap

/-!
# The turn of an endomorphism of the site and the Gram operator of (Lemma 15.21)

Lemma 15.21 (`Pbar`, the projection onto `U^dag:= {x^dag: x in U}`, is
the turn of `P` by the Frobenius cup, actual since that cup is the trace duality, and
`T:= m (P ⊗ Pbar) m^*`).

* `cupC`, `capC`: the actual cup `m^*(1) = ∑ E_{ab} ⊗ E_{ba}` and its adjoint, the trace pairing
  `E_{ij} ⊗ E_{kl} ↦ [j = k][i = l]`.
* `turnOp P`: the transpose of `P` for the trace pairing, `turnOp P (E_{ij}, E_{kl}) = P(E_{lk}, E_{ji})`;
  it is the actual diagram `(cap ⊗ 1)(1 ⊗ P ⊗ 1)(1 ⊗ cup)` (`turnOp_eq`, `turnOp_mem`), and it is a
  self-adjoint idempotent when `P` is (`turnOp_idem`, `turnOp_herm`).
* `frame2 P P'`: `m (P ⊗ P') m^*`, acting on `x` by `∑_{a b c} x_{ac} P(E_{ab}) P'(E_{bc})`
  (`toEnd_frame2`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open scoped BigOperators

variable {S : SiteAlphabet}

/-- The matrix of the image of the matrix unit `E_{pq}` under an endomorphism of the site. -/
def colEnd {t : Fin S.types} (P : SiteMatrix ℂ S [t] [t]) (p q : Fin (S.spin t)) : SiteMat S t :=
  Matrix.of fun a b => P ((a, b), ()) ((p, q), ())

/-- The turn of an endomorphism of the site: its transpose for the trace pairing. -/
def turnOp {t : Fin S.types} (P : SiteMatrix ℂ S [t] [t]) : SiteMatrix ℂ S [t] [t] :=
  Matrix.of fun y x => P ((x.1.2, x.1.1), ()) ((y.1.2, y.1.1), ())

/-- The turn of a self-adjoint site map is self-adjoint. -/
theorem turnOp_herm {t : Fin S.types} {P : SiteMatrix ℂ S [t] [t]} (h : Pᴴ = P) :
    (turnOp P)ᴴ = turnOp P := by
  ext y x
  have := congrFun (congrFun h ((y.1.2, y.1.1), ())) ((x.1.2, x.1.1), ())
  simp only [conjTranspose_apply] at this
  simp only [turnOp, conjTranspose_apply, Matrix.of_apply]
  rw [← this, star_star]

/-- The turn of an idempotent site map is idempotent. -/
theorem turnOp_idem {t : Fin S.types} {P : SiteMatrix ℂ S [t] [t]} (h : P * P = P) :
    turnOp P * turnOp P = turnOp P := by
  ext y x
  have := congrFun (congrFun h ((x.1.2, x.1.1), ())) ((y.1.2, y.1.1), ())
  rw [Matrix.mul_apply] at this
  rw [Matrix.mul_apply]
  simp only [turnOp, Matrix.of_apply]
  rw [← this, sum_word1, sum_word1]
  rw [← (Equiv.prodComm (Fin (S.spin t)) (Fin (S.spin t))).sum_comp]
  apply Finset.sum_congr rfl
  intro w _
  simp [mul_comm]

/-- The actual cup `m^*(1) = ∑_{ab} E_{ab} ⊗ E_{ba}`. -/
def cupC (t : Fin S.types) : SiteMatrix ℂ S [] [t, t] :=
  mulW (B := WordSiteIdx S [t]) (siteMul (𝕜 := ℂ) t)ᴴ (siteUnit t)

/-- The trace pairing `E_{ij} ⊗ E_{kl} ↦ [j = k][i = l]`, the adjoint of the cup. -/
def capC (t : Fin S.types) : SiteMatrix ℂ S [t, t] [] := (cupC t)ᴴ

/-- The entry of the complex cup of a site at `((i, j), ((k, l), ()))` is `1` when `j = k` and `i =
    l`, and `0` otherwise. -/
theorem cupC_apply (t : Fin S.types) (i j k l : Fin (S.spin t)) :
    cupC t ((i, j), ((k, l), ())) () = if j = k ∧ i = l then 1 else 0 := by
  unfold cupC
  rw [mulAdj_apply]
  by_cases h : j = k
  · by_cases h' : i = l <;> simp [siteUnit, h, h']
  · simp [h]

/-- Entries of the site cap: the indicator of the matched index pairs. -/
theorem capC_apply (t : Fin S.types) (i j k l : Fin (S.spin t)) :
    capC t () ((i, j), ((k, l), ())) = if j = k ∧ i = l then 1 else 0 := by
  unfold capC
  rw [conjTranspose_apply, cupC_apply]
  split_ifs <;> simp

/-- The complex cup of a site is actual. -/
theorem cupC_mem {L : PlanarCounting.Statement.ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) (t : Fin S.types) : cupC t ∈ CActual C [] [t, t] :=
  CActual.mul_mem C (CActual.adj_mem C (CActual.siteMul_mem C t)) (CActual.siteUnit_mem C t)

/-- The site cap is actual. -/
theorem capC_mem {L : PlanarCounting.Statement.ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) (t : Fin S.types) : capC t ∈ CActual C [t, t] [] :=
  CActual.adj_mem C (cupC_mem C t)

/-- The turn as a diagram: `(cap ⊗ 1)(1 ⊗ P ⊗ 1)(1 ⊗ cup)`. -/
def turnDiagram {t : Fin S.types} (P : SiteMatrix ℂ S [t] [t]) : SiteMatrix ℂ S [t] [t] :=
  mulW (B := WordSiteIdx S [t, t, t])
    (mulW (B := WordSiteIdx S [t, t, t])
      (siteKron (capC t) (1 : SiteMatrix ℂ S [t] [t]))
      (siteKron (siteKron (1 : SiteMatrix ℂ S [t] [t]) P) (1 : SiteMatrix ℂ S [t] [t])))
    (siteKron (1 : SiteMatrix ℂ S [t] [t]) (cupC t))

/-- The turn of an actual endomorphism of a site is actual. -/
theorem turnDiagram_mem {L : PlanarCounting.Statement.ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} {P : SiteMatrix ℂ S [t] [t]}
    (hP : P ∈ CActual C [t] [t]) : turnDiagram P ∈ CActual C [t] [t] :=
  CActual.mul_mem C (CActual.mul_mem C (CActual.kron_mem C (capC_mem C t) (CActual.one_mem C [t]))
    (CActual.kron_mem C (CActual.kron_mem C (CActual.one_mem C [t]) hP) (CActual.one_mem C [t])))
    (CActual.kron_mem C (CActual.one_mem C [t]) (cupC_mem C t))

set_option linter.unusedSimpArgs false in
/-- The turn diagram of `P` is the turn operator of `P`. -/
theorem turnDiagram_eq {t : Fin S.types} (P : SiteMatrix ℂ S [t] [t]) : turnDiagram P = turnOp P := by
  ext ⟨⟨i, j⟩, u⟩ ⟨⟨k, l⟩, v⟩
  cases u; cases v
  simp only [turnDiagram, turnOp, mulW, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Fintype.sum_unique]
  simp [siteKron, siteAppendEquiv, Matrix.kroneckerMap_apply, Matrix.one_apply, capC_apply,
    cupC_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Fintype.sum_prod_type,
    Fintype.sum_unique, Prod.mk.injEq]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single l, Finset.sum_eq_single k]
    · have h1 := capC_apply t k l l k
      have h2 := cupC_apply t j i i j
      simp only [and_self, ite_true] at h1 h2
      rw [h1, h2]; ring
    · intro y _ hy
      rw [capC_apply]; simp [Ne.symm hy]
    · simp
    · intro x _ hx
      apply Finset.sum_eq_zero; intro y _
      rw [capC_apply]; simp [Ne.symm hx]
    · simp
  · intro x1 _ hx1
    rw [cupC_apply]; simp [hx1]
  · simp
  · intro x _ hx
    apply Finset.sum_eq_zero; intro x1 _
    rw [cupC_apply]; simp [hx]
  · simp


/-- The turn of an actual site map is actual. -/
theorem turnOp_mem {L : PlanarCounting.Statement.ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} {P : SiteMatrix ℂ S [t] [t]}
    (hP : P ∈ CActual C [t] [t]) : turnOp P ∈ CActual C [t] [t] := by
  rw [← turnDiagram_eq]; exact turnDiagram_mem C hP

/-- `m (P ⊗ P') m^*`. -/
def frame2 {t : Fin S.types} (P P' : SiteMatrix ℂ S [t] [t]) : SiteMatrix ℂ S [t] [t] :=
  mulW (B := WordSiteIdx S [t, t]) (mulW (B := WordSiteIdx S [t, t]) (siteMul t) (siteKron P P'))
    (siteMul (𝕜 := ℂ) t)ᴴ

/-- The two-sided frame of actual site maps is actual. -/
theorem frame2_mem {L : PlanarCounting.Statement.ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) {t : Fin S.types} {P P' : SiteMatrix ℂ S [t] [t]}
    (hP : P ∈ CActual C [t] [t]) (hP' : P' ∈ CActual C [t] [t]) : frame2 P P' ∈ CActual C [t] [t] :=
  CActual.mul_mem C (CActual.mul_mem C (CActual.siteMul_mem C t) (CActual.kron_mem C hP hP'))
    (CActual.adj_mem C (CActual.siteMul_mem C t))

end Structure

end SymPlGH.Evaluation.Odd.Overlap
