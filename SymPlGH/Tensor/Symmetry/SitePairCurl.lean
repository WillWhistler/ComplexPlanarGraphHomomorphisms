module

public import SymPlGH.Tensor.Symmetry.SitePairConj

/-!
# The neutral curl of a site is its parity

Lemma 15.24 (theta, the parity of `H`, is the neutral curl) and Theorem 15.22 (the
sites `H = End(S)` with their product `μ`, unit `η` and graded exchange).

For a site `H = End(S)` with the cup `μ^* η = ∑_{p} E_p ⊗ E_{p̄}` (`SitePair.cupMat`; `p̄ = (q, p)` for
`p = (p, q)`), the curl `(1 ⊗ cup^*)(c ⊗ 1)(1 ⊗ cup)`, `c` the graded exchange of two copies of the site, is the
parity operator of the site (`SitePair.curlMat_eq`): on `E_i` the exchange of `E_i` with the first leg of the cup
carries the sign `(-1)^{|i||p|}`, and the cap selects `p = i`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Tensor.Symmetry.SitePair

open SymPlGH.Evaluation.Odd.Overlap
open Matrix
open scoped BigOperators

variable {S : SiteAlphabet}

/-- **The cup of a site**: `μ^* η`, `∑_p E_p ⊗ E_{p̄}`. -/
def cupMat (a : Fin S.types) : SiteMatrix ℂ S [] [a, a] := (siteMul (𝕜 := ℂ) (S := S) a)ᴴ * siteUnit (𝕜 := ℂ) a

/-- The cup tensored on the right of a site. -/
def leftCup (a : Fin S.types) : SiteMatrix ℂ S [a] [a, a, a] := siteKron (1 : SiteMatrix ℂ S [a] [a]) (cupMat a)

/-- The graded exchange of the first two of three copies of a site. -/
def midSwap (a : Fin S.types) : SiteMatrix ℂ S [a, a, a] [a, a, a] :=
  siteKron (siteSwap (𝕜 := ℂ) (S := S) a a) (1 : SiteMatrix ℂ S [a] [a])

/-- The cap tensored on the right of a site. -/
def leftCap (a : Fin S.types) : SiteMatrix ℂ S [a, a, a] [a] := siteKron (1 : SiteMatrix ℂ S [a] [a]) (cupMat a)ᴴ

/-- **The neutral curl of a site**: `(1 ⊗ cup^*)(c ⊗ 1)(1 ⊗ cup)`. -/
def curlMat (a : Fin S.types) : SiteMatrix ℂ S [a] [a] := leftCap a * (midSwap a * leftCup a)

/-- The exchanged coordinate `E_{qp}` of `E_{pq}`. -/
abbrev swapC {a : Fin S.types} (p : SiteIdx S a) : SiteIdx S a := (p.2, p.1)

/-- A sum over the coordinates of three letters. -/
theorem sum_triple (a b c : Fin S.types) (f : WordSiteIdx S [a, b, c] → ℂ) :
    ∑ z, f z = ∑ r : SiteIdx S a, ∑ p : SiteIdx S b, ∑ q : SiteIdx S c, f (r, (p, (q, ()))) := by
  rw [Fintype.sum_prod_type (α₁ := SiteIdx S a) (α₂ := WordSiteIdx S [b, c])]
  exact Finset.sum_congr rfl fun r _ => sum_pair b c _

/-- The cup matrix pairs each site with its swap. -/
theorem cupMat_apply (a : Fin S.types) (p q : SiteIdx S a) :
    cupMat a (p, (q, ())) () = if q = swapC p then 1 else 0 := by
  have hiff : q = swapC p ↔ p.2 = q.1 ∧ p.1 = q.2 :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => Prod.ext h.1.symm h.2.symm⟩
  rw [cupMat, Matrix.mul_apply, sum_letter]
  simp only [Matrix.conjTranspose_apply, siteMul, siteUnit, Matrix.of_apply]
  rw [Finset.sum_eq_single (p.1, q.2)]
  · simp only [hiff]
    by_cases h1 : p.2 = q.1 <;> by_cases h2 : p.1 = q.2 <;> simp [h1, h2]
  · rintro ⟨s, t⟩ _ hst
    by_cases h : p.2 = q.1 ∧ s = p.1 ∧ t = q.2
    · exact absurd (by rw [h.2.1, h.2.2]) hst
    · simp only [h, ite_false, star_zero, zero_mul]
  · simp

/-- The left cup is the identity tensored with the cup. -/
theorem leftCup_apply (a : Fin S.types) (r p q i : SiteIdx S a) :
    leftCup a (r, (p, (q, ()))) (i, ()) = if r = i ∧ q = swapC p then 1 else 0 := by
  rw [leftCup, kron_single_apply, cupMat_apply, Matrix.one_apply]
  by_cases h1 : r = i <;> by_cases h2 : q = swapC p <;> simp [h1, h2]

/-- The left cap is the identity tensored with the cap. -/
theorem leftCap_apply (a : Fin S.types) (j r p q : SiteIdx S a) :
    leftCap a (j, ()) (r, (p, (q, ()))) = if j = r ∧ q = swapC p then 1 else 0 := by
  rw [leftCap, kron_single_apply, Matrix.conjTranspose_apply, cupMat_apply, Matrix.one_apply]
  by_cases h1 : j = r <;> by_cases h2 : q = swapC p <;> simp [h1, h2]

/-- The middle swap exchanges two factors with the parity sign. -/
theorem midSwap_apply (a : Fin S.types) (r' p' q' r p q : SiteIdx S a) :
    midSwap a (r', (p', (q', ()))) (r, (p, (q, ()))) =
      (if r' = p ∧ p' = r then sgn ℂ (siteParity S r * siteParity S p) else 0) * (if q' = q then 1 else 0) := by
  have h := kron_cat_apply (siteSwap (𝕜 := ℂ) (S := S) a a) (1 : SiteMatrix ℂ S [a] [a]) (r', (p', ())) (q', ())
    (r, (p, ())) (q, ())
  rw [midSwap]
  refine h.trans ?_
  simp only [siteSwap, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true]

/-- The graded exchange applied to the cup on the right of a site. -/
theorem midSwap_mul_leftCup_apply (a : Fin S.types) (r' p' q' i : SiteIdx S a) :
    (midSwap a * leftCup a) (r', (p', (q', ()))) (i, ()) =
      if p' = i ∧ q' = swapC r' then sgn ℂ (siteParity S i * siteParity S r') else 0 := by
  have hterm : ∀ r p q : SiteIdx S a, midSwap a (r', (p', (q', ()))) (r, (p, (q, ()))) *
      leftCup a (r, (p, (q, ()))) (i, ()) =
        (if r' = p ∧ p' = r then sgn ℂ (siteParity S r * siteParity S p) else 0) * (if q' = q then 1 else 0) *
          (if r = i ∧ q = swapC p then 1 else 0) := fun r p q => by
    rw [midSwap_apply, leftCup_apply]
  rw [Matrix.mul_apply, sum_triple, Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => hterm r p q]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single r']
    · rw [Finset.sum_eq_single q']
      · by_cases h1 : p' = i <;> by_cases h2 : q' = swapC r' <;> simp [h1, h2]
      · intro q _ hq
        simp [Ne.symm hq]
      · simp
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [Ne.symm hp]
    · simp
  · intro r _ hr
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    simp [hr]
  · simp

/-- **The neutral curl of a site is its parity.** -/
theorem curlMat_eq (a : Fin S.types) : curlMat (S := S) a = parityOp (𝕜 := ℂ) [a] := by
  ext ⟨j, ⟨⟩⟩ ⟨i, ⟨⟩⟩
  have hterm : ∀ r p q : SiteIdx S a, leftCap a (j, ()) (r, (p, (q, ()))) *
      (midSwap a * leftCup a) (r, (p, (q, ()))) (i, ()) =
        (if j = r ∧ q = swapC p then 1 else 0) *
          (if p = i ∧ q = swapC r then sgn ℂ (siteParity S i * siteParity S r) else 0) := fun r p q => by
    rw [leftCap_apply, midSwap_mul_leftCup_apply]
  rw [curlMat, Matrix.mul_apply, sum_triple, Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => hterm r p q]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single (swapC i)]
      · rw [parityOp_apply]
        by_cases hij : j = i
        · subst hij
          have hsq : siteParity S j * siteParity S j = siteParity S j := by
            rcases zmod_two_cases (siteParity S j) with h | h <;> rw [h] <;> rfl
          simp [hsq, wordParity]
        · have hne : swapC i ≠ swapC j := fun h => hij (by
            have h1 := congrArg Prod.fst h
            have h2 := congrArg Prod.snd h
            exact (Prod.ext h2 h1).symm)
          have hne' : ((j, ()) : WordSiteIdx S [a]) ≠ (i, ()) := fun h => hij (congrArg Prod.fst h)
          simp [hne, hne']
      · intro q _ hq
        simp [hq]
      · simp
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ => ?_
      simp [hp]
    · simp
  · intro r _ hr
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    simp [Ne.symm hr]
  · simp

end SymPlGH.Tensor.Symmetry.SitePair
