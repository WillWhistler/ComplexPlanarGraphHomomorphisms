module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.GradedMoves
public import SymPlGH.Evaluation.Odd.Overlap.Programs.DoubledDensity
public import SymPlGH.Evaluation.Odd.Overlap.Programs.CompressedDensity

/-!
# The algebra of a word of sites

Theorem 15.22 and its proof: opposite legs of the same site are contracted by the positive
pairing, one pair at a time, in the order fixed by successively bringing the next dual and primal
together by graded permutations and evaluating dual on primal; f(z) conj f(z') = Tr(b b^* r_z a a^* r_{z'});
a site is a matrix superalgebra `H = End(S)` with its positive standard trace and actual product.

The product of the graded tensor algebra `⊗ H_i` of a word is the graded shuffle bringing the two
copies of each site together followed by the products of the sites (`mulW`); the trace is the
product of the site traces (`trW`). Both are members of every actual collection. On coordinates the
product is `GradedDensity.gradedMul` (`mulW_apply`); the graded identification `⊗ End(S_i) ≅ End(⊗
S_i)`, `vecOf X (E_{s s'}) = (-1)^{τ(s,s')} X(s, s')`, carries the matrix product to it
(`gradedMul_vecOf`) and the trace to the matrix trace (`trW_vecOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace WordAlgebra

open Moves GradedDensity Doubling
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The products of the sites of a word, on the doubled word. -/
def prodMul : (w : List (Fin S.types)) → SiteTensor L S (dbl w) w
  | [] => 1
  | t :: w => siteKron (siteMul t) (prodMul w)

/-- **The product of the word algebra** `⊗ H_i`: graded shuffle, then the site products. -/
def mulW (w : List (Fin S.types)) : SiteTensor L S (w ++ w) w :=
  mulM (B := WordSiteIdx S (dbl w)) (prodMul w) (interleave w)

/-- **The trace of the word algebra**: the product of the site traces. -/
def trW : (w : List (Fin S.types)) → SiteTensor L S w []
  | [] => 1
  | t :: w => siteKron (siteTrace t) (trW w)

variable {conj : L.K →+* L.K}

/-- The product map of the word algebra is actual. -/
theorem prodMul_mem (P : ActualCollection L S conj) : ∀ w : List (Fin S.types),
    (prodMul w : SiteTensor L S _ _) ∈ P.actual (dbl w) w
  | [] => P.id_mem []
  | t :: w => P.tensor_mem _ _ (P.mul_mem t) (prodMul_mem P w)

/-- The multiplication of a word algebra is actual. -/
theorem mulW_mem (P : ActualCollection L S conj) (w : List (Fin S.types)) :
    (mulW w : SiteTensor L S _ _) ∈ P.actual (w ++ w) w :=
  P.comp_mem _ _ (P.interleave_mem w) (prodMul_mem P w)

/-- The trace of a word algebra is actual. -/
theorem trW_mem (P : ActualCollection L S conj) : ∀ w : List (Fin S.types),
    (trW w : SiteTensor L S _ _) ∈ P.actual w []
  | [] => P.id_mem []
  | t :: w => P.tensor_mem _ _ (P.trace_mem t) (trW_mem P w)

/-! ### Coordinates -/

/-- The doubled coordinate of two coordinates of a word: the two sites at each position side by side. -/
def zipI : {w : List (Fin S.types)} → WordSiteIdx S w → WordSiteIdx S w → WordSiteIdx S (dbl w)
  | [], _, _ => ()
  | _ :: _, x₁, x₂ => (x₁.1, (x₂.1, zipI x₁.2 x₂.2))

/-- The exponent of the graded shuffle of two coordinates. -/
def ilvE : {w : List (Fin S.types)} → WordSiteIdx S w → WordSiteIdx S w → ZMod 2
  | [], _, _ => 0
  | _ :: _, x₁, x₂ => siteParity S x₂.1 * wordParity S x₁.2 + ilvE x₁.2 x₂.2

/-- Interleaving the indices of a doubled word. -/
theorem ilv_append : ∀ (w : List (Fin S.types)) (x₁ x₂ : WordSiteIdx S w),
    ilvIdx w ((siteAppendEquiv S w w).symm (x₁, x₂)) = zipI x₁ x₂ ∧
      ilvExp w ((siteAppendEquiv S w w).symm (x₁, x₂)) = ilvE x₁ x₂
  | [], _, _ => ⟨rfl, rfl⟩
  | t :: w, x₁, x₂ => by
    have hm := moveIdx_eq w t w ((siteAppendEquiv S w (t :: w)).symm (x₁.2, x₂))
    have he := moveExp_eq w t w ((siteAppendEquiv S w (t :: w)).symm (x₁.2, x₂))
    simp only [Equiv.apply_symm_apply] at hm he
    have ih := ilv_append w x₁.2 x₂.2
    have hx : (siteAppendEquiv S (t :: w) (t :: w)).symm (x₁, x₂) =
        (x₁.1, (siteAppendEquiv S w (t :: w)).symm (x₁.2, x₂)) := by
      apply (siteAppendEquiv S (t :: w) (t :: w)).injective
      rw [Equiv.apply_symm_apply, Doubling.siteAppendEquiv_cons_apply]
      simp
    rw [hx]
    refine ⟨?_, ?_⟩
    · change (x₁.1, ((moveIdx w t w _).1, ilvIdx w (moveIdx w t w _).2)) = _
      rw [hm, ih.1]
      rfl
    · change moveExp w t w _ + ilvExp w (moveIdx w t w _).2 = _
      rw [hm, he, ih.2]
      rfl

/-- The interleaving exponent of two matrix units is `κ`. -/
theorem ilvE_unitOf : ∀ {w : List (Fin S.types)} (a b d : SpinIdx S w),
    ilvE (unitOf a b) (unitOf b d) = kappaI a b d
  | [], _, _, _ => rfl
  | t :: w, a, b, d => by
    change siteParity S ((b.1, d.1) : SiteIdx S t) * wordParity S (unitOf a.2 b.2) +
        ilvE (unitOf a.2 b.2) (unitOf b.2 d.2) = _
    rw [ilvE_unitOf a.2 b.2 d.2, wordParity_unitOf]
    rfl

/-- The entry of the product map of the word algebra at `(unitOf a d, u)` is the number of spin
    indices `b` with `u = zipI (unitOf a b) (unitOf b d)`. -/
theorem prodMul_apply : ∀ {w : List (Fin S.types)} (a d : SpinIdx S w) (u : WordSiteIdx S (dbl w)),
    (prodMul w : SiteTensor L S _ _) (unitOf a d) u =
      ∑ b : SpinIdx S w, if u = zipI (unitOf a b) (unitOf b d) then 1 else 0
  | [], _, _, u => by simp; rfl
  | t :: w, a, d, u => by
    have ih : (prodMul w : SiteTensor L S _ _) (unitOf a.2 d.2) u.2.2 = _ := prodMul_apply a.2 d.2 u.2.2
    change (siteMul t : SiteTensor L S [t, t] [t]) ((a.1, d.1), ()) (u.1, (u.2.1, ())) *
        (prodMul w : SiteTensor L S _ _) (unitOf a.2 d.2) u.2.2 = _
    rw [ih, Finset.mul_sum]
    change _ = ∑ b : Fin (S.spin t) × SpinIdx S w, _
    rw [Fintype.sum_prod_type]
    simp only [siteMul, Matrix.of_apply]
    obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩, u5⟩ := u
    simp only [zipI, unitOf, Prod.mk.injEq]
    by_cases hC : u2 = u3 ∧ a.1 = u1 ∧ d.1 = u4
    · obtain ⟨rfl, rfl, rfl⟩ := hC
      simp only [and_self, ↓reduceIte, one_mul, true_and]
      rw [Finset.sum_eq_single u2]
      · simp
      · intro b _ hb
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [Ne.symm hb]
      · simp
    · simp only [hC, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [ite_eq_right_iff]
      rintro ⟨⟨h1, rfl⟩, ⟨rfl, h4⟩, -⟩
      exact absurd ⟨rfl, h1.symm, h4.symm⟩ hC

/-- **The product of the word algebra on coordinates** is the graded product `gradedMul`. -/
theorem mulW_apply {w : List (Fin S.types)} (X Y : SiteTensor L S [] w) (y : WordSiteIdx S w) :
    (mulM (B := WordSiteIdx S (w ++ w)) (mulW w) (siteKron X Y) : SiteTensor L S [] w) y () =
      gradedMul (sgn L.K) (fun z => X z ()) (fun z => Y z ()) y := by
  rw [← unitOf_rowsOf_colsOf y]
  generalize rowsOf y = a
  generalize colsOf y = d
  unfold gradedMul mulW mulM
  rw [rowsOf_unitOf, colsOf_unitOf, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [prodMul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have h := ilv_append w (unitOf a b) (unitOf b d)
  rw [← h.1]
  unfold interleave
  rw [signedPerm_mulVec_apply _ (ilvIdx_injective w), h.2, ilvE_unitOf]
  change _ * (X (siteAppendEquiv S w w ((siteAppendEquiv S w w).symm (unitOf a b, unitOf b d))).1 () *
    Y (siteAppendEquiv S w w ((siteAppendEquiv S w w).symm (unitOf a b, unitOf b d))).2 ()) = _
  rw [Equiv.apply_symm_apply]
  ring

open Classical in
/-- The entry of the trace of a word algebra at `x` is `1` when the rows of `x` equal its columns,
    and `0` otherwise. -/
theorem trW_apply : ∀ {w : List (Fin S.types)} (x : WordSiteIdx S w),
    (trW w : SiteTensor L S _ _) () x = if rowsOf x = colsOf x then 1 else 0
  | [], _ => by simp; rfl
  | t :: w, x => by
    change (siteTrace t : SiteTensor L S [t] []) () (x.1, ()) * (trW w : SiteTensor L S _ _) () x.2 = _
    rw [trW_apply x.2]
    simp only [siteTrace, Matrix.of_apply, rowsOf, colsOf, Prod.mk.injEq]
    split_ifs <;> simp_all

open Classical in
/-- **The trace of the word algebra on coordinates.** -/
theorem trW_mul_apply {w : List (Fin S.types)} (V : SiteTensor L S [] w) :
    (mulM (B := WordSiteIdx S w) (trW w) V : SiteTensor L S [] []) () () =
      ∑ s : SpinIdx S w, V (unitOf s s) () := by
  unfold mulM
  rw [Matrix.mul_apply]
  simp only [trW_apply, ite_mul, one_mul, zero_mul]
  rw [← (Compress.unitEquiv w).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Compress.unitEquiv, Equiv.coe_fn_mk, rowsOf_unitOf, colsOf_unitOf]
  rw [Finset.sum_ite_eq]
  simp

/-! ### The graded identification -/

/-- The vector of `⊗ H_i` of a matrix `X` of `End(⊗ S_i)` under the graded identification. -/
def vecOf {w : List (Fin S.types)} (X : SpinIdx S w → SpinIdx S w → L.K) : WordSiteIdx S w → L.K :=
  fun y => sgn L.K (tauI (rowsOf y) (colsOf y)) * X (rowsOf y) (colsOf y)

/-- The vectorization at the density index of `(a, b)` carries the density sign. -/
theorem vecOf_unitOf {w : List (Fin S.types)} (X : SpinIdx S w → SpinIdx S w → L.K) (a b : SpinIdx S w) :
    vecOf X (unitOf a b) = sgn L.K (tauI a b) * X a b := by
  simp [vecOf, rowsOf_unitOf, colsOf_unitOf]

/-- The matrix product of `End(⊗ S_i)`. -/
def matMul {w : List (Fin S.types)} (X Y : SpinIdx S w → SpinIdx S w → L.K) :
    SpinIdx S w → SpinIdx S w → L.K :=
  fun a d => ∑ b, X a b * Y b d

/-- **The graded identification is multiplicative.** -/
theorem gradedMul_vecOf {w : List (Fin S.types)} (X Y : SpinIdx S w → SpinIdx S w → L.K) :
    gradedMul (sgn L.K) (vecOf X) (vecOf Y) = vecOf (matMul X Y) := by
  funext z
  rw [← unitOf_rowsOf_colsOf z]
  generalize rowsOf z = a
  generalize colsOf z = d
  unfold gradedMul
  rw [rowsOf_unitOf, colsOf_unitOf, vecOf_unitOf]
  unfold matMul
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [vecOf_unitOf, vecOf_unitOf, ← tauI_add_tauI_add_kappaI a b d, sgn_add, sgn_add]
  ring

/-- The density sign of an index with itself is zero. -/
theorem tauI_self : ∀ {w : List (Fin S.types)} (s : SpinIdx S w), tauI s s = 0
  | [], _ => rfl
  | t :: _, s => by
    change S.parity t s.1.val * (tot s.2 + tot s.2) + tauI s.2 s.2 = 0
    rw [tauI_self s.2]
    have : ∀ x : ZMod 2, x + x = 0 := by decide
    rw [this]; ring

/-- **The trace of the graded identification is the matrix trace.** -/
theorem sum_vecOf_diag {w : List (Fin S.types)} (X : SpinIdx S w → SpinIdx S w → L.K) :
    ∑ s : SpinIdx S w, vecOf X (unitOf s s) = ∑ s, X s s := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [vecOf_unitOf, tauI_self]
  simp [sgn]

end WordAlgebra

end SymPlGH.Evaluation.Odd.Overlap
