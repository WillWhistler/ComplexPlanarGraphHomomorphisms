module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.Dichotomy
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SiteTurn

@[expose] public section

attribute [local simp] Function.swap

/-!
# Splitting off one factor of a block word

Lemma 15.21 and Theorem 15.22.

For a factor `A` of the site at position `p` of a word `w`, with the actual projection `Q` onto `A`
and the actual expectation `P_C` onto the algebra of the other factors, the actual tensor

  `isoM = (Q ⊗ P_C) (1 ⊗ m (ι_p ⊗ 1)) (m^*(1) ⊗ 1) : w → [w_p] ++ w`

(the cup of the site, one leg inserted at `p` and multiplied into the word) reads, on the graded
identification of an operator `Z`, as `y ↦ (P_C · (ι_p(M_{y₁}) Z))(y₂)` with `M_{y₁}` the row of
`Q` at `y₁` turned into a site matrix (`isoM_mulVec`). On a product `ι_p(x) z`, `x ∈ A` and `z`
in the algebra of the other factors, it is `x ⊗ z / n_t` (`isoM_prod`): the factor `A` becomes a
tensor leg of its own.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure

attribute [local instance high] SymPlGH.Evaluation.Odd.Overlap.Structure.instDecidableEqSpinIdx

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The tensor product of two coordinate vectors. -/
def kronV {X Y : List (Fin S.types)} (f : WordSiteIdx S X → ℂ) (g : WordSiteIdx S Y → ℂ) :
    WordSiteIdx S (X ++ Y) → ℂ :=
  fun z => f (siteAppendEquiv S X Y z).1 * g (siteAppendEquiv S X Y z).2

/-- The site Kronecker product acts factorwise on Kronecker vectors. -/
theorem kron_mulVec_kronV {X Y X' Y' : List (Fin S.types)} (A : SiteMatrix ℂ S X Y)
    (B : SiteMatrix ℂ S X' Y') (f : WordSiteIdx S X → ℂ) (g : WordSiteIdx S X' → ℂ) :
    siteKron A B *ᵥ kronV f g = kronV (A *ᵥ f) (B *ᵥ g) := by
  funext y
  rw [kron_mulVec]
  simp only [kronV, Equiv.apply_symm_apply, mulVec, dotProduct, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  ring

/-- The insertion at `p` followed by the product of the word. -/
def insMul (w : List (Fin S.types)) (p : Fin w.length) :
    Matrix (WordSiteIdx S w) (WordSiteIdx S ([w[p]] ++ w)) ℂ :=
  cread (WordAlgebra.mulW w : SiteTensor L S (w ++ w) w) *
    siteKron (insertM w p) (1 : SiteMatrix ℂ S w w)

/-- Inserting multiplication at slot `p` is an actual map. -/
theorem insMul_mem {conj : L.K →+* L.K} (C : ActualCollection L S conj) (w : List (Fin S.types))
    (p : Fin w.length) : insMul (L := L) w p ∈ CActual C ([w[p]] ++ w) w :=
  CActual.mul_mem C (CActual.of_actual C (WordAlgebra.mulW_mem C w))
    (CActual.kron_mem C (insertM_mem C w p) (CActual.one_mem C w))

/-- The insertion multiplication applied to a Kronecker vector. -/
theorem insMul_kronV (w : List (Fin S.types)) (p : Fin w.length) (f : WordSiteIdx S [w[p]] → ℂ)
    (v : WordSiteIdx S w → ℂ) :
    insMul (L := L) w p *ᵥ kronV f v = vecOfC (embedAt w p (matOf f) * opOf v) := by
  rw [insMul, ← mulVec_mulVec, kron_mulVec_kronV, one_mulVec]
  have hf : insertM w p *ᵥ f = vecOfC (embedAt w p (matOf f)) := by
    rw [← opOf_insertM w p (matOf f), vecOfC_opOf, vecOf_matOf]
  rw [hf]
  funext y
  have h := mulW_read (L := L) w (vecOfC (embedAt w p (matOf f))) v y
  rw [opOf_vecOfC] at h
  rw [← h]
  rfl

/-- The basis vector of a coordinate of a site. -/
def siteE {t : Fin S.types} (a b : Fin (S.spin t)) : WordSiteIdx S [t] → ℂ := Pi.single ((a, b), ()) 1

/-- The cup of a site as a sum of tensor products of basis vectors. -/
theorem cup_kron (t : Fin S.types) (w : List (Fin S.types)) (v : WordSiteIdx S w → ℂ) :
    siteKron (cupC t) (1 : SiteMatrix ℂ S w w) *ᵥ v =
      ∑ a : Fin (S.spin t), ∑ b : Fin (S.spin t), kronV (siteE a b) (kronV (siteE b a) v) := by
  classical
  have hv : v = kronV (X := []) (fun _ => 1) v := by
    funext z; simp [kronV]; rfl
  conv_lhs => rw [hv]
  rw [kron_mulVec_kronV, one_mulVec]
  funext z
  obtain ⟨⟨i, j⟩, ⟨⟨k, l⟩, y⟩⟩ := z
  simp only [kronV, Finset.sum_apply]
  change (cupC t *ᵥ fun _ => (1 : ℂ)) ((i, j), ((k, l), ())) * v y = ∑ a : Fin (S.spin t), ∑ b : Fin (S.spin t),
    siteE a b (((i, j), ()) : WordSiteIdx S [t]) * (siteE b a (((k, l), ()) : WordSiteIdx S [t]) * v y)
  have hc : (cupC t *ᵥ fun _ => (1 : ℂ)) ((i, j), ((k, l), ())) = cupC t ((i, j), ((k, l), ())) () := by
    simp [mulVec, dotProduct]
  rw [hc, cupC_apply]
  simp only [siteE, Pi.single_apply, Prod.mk.injEq, and_true]
  by_cases h : j = k ∧ i = l
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ↓reduceIte, one_mul]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
    · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_; simp [Ne.symm ha]
    · simp
  · simp only [h, ↓reduceIte, zero_mul]
    symm
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h1
      have : ¬ (k = j ∧ l = i) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      simp [this]
    · simp [h1]

/-- The cup of the site at `p` tensored with the word. -/
def cupL (w : List (Fin S.types)) (p : Fin w.length) :
    Matrix (WordSiteIdx S ([w[p]] ++ ([w[p]] ++ w))) (WordSiteIdx S w) ℂ :=
  (siteKron (cupC w[p]) (1 : SiteMatrix ℂ S w w)).submatrix
    (fun x : WordSiteIdx S ([w[p]] ++ ([w[p]] ++ w)) => x) (fun x : WordSiteIdx S w => x)

/-- Inserting a cup at slot `p` is an actual map. -/
theorem cupL_mem {conj : L.K →+* L.K} (C : ActualCollection L S conj) (w : List (Fin S.types))
    (p : Fin w.length) : cupL w p ∈ CActual C w ([w[p]] ++ ([w[p]] ++ w)) :=
  CActual.kron_mem C (cupC_mem C w[p]) (CActual.one_mem C w)

/-- **The splitting tensor of a factor.** -/
def isoM (w : List (Fin S.types)) (p : Fin w.length) (Q : SiteMatrix ℂ S [w[p]] [w[p]])
    (PC : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ) :
    Matrix (WordSiteIdx S ([w[p]] ++ w)) (WordSiteIdx S w) ℂ :=
  mulW (B := WordSiteIdx S ([w[p]] ++ ([w[p]] ++ w)))
    (mulW (B := WordSiteIdx S ([w[p]] ++ w)) (siteKron Q PC)
      (siteKron (1 : SiteMatrix ℂ S [w[p]] [w[p]]) (insMul (L := L) w p))) (cupL w p)

/-- The split isometry of an actual site projection and an actual word projection is actual. -/
theorem isoM_mem {conj : L.K →+* L.K} (C : ActualCollection L S conj) (w : List (Fin S.types))
    (p : Fin w.length) {Q : SiteMatrix ℂ S [w[p]] [w[p]]} (hQ : Q ∈ CActual C [w[p]] [w[p]])
    {PC : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ} (hPC : PC ∈ CActual C w w) :
    isoM (L := L) w p Q PC ∈ CActual C w ([w[p]] ++ w) :=
  CActual.mul_mem C (CActual.mul_mem C (CActual.kron_mem C hQ hPC)
    (CActual.kron_mem C (CActual.one_mem C [w[p]]) (insMul_mem C w p))) (cupL_mem C w p)

/-- A function of the two parts of the coordinates of a concatenated word. -/
def splitApp {X Y : List (Fin S.types)} (f : WordSiteIdx S X → WordSiteIdx S Y → ℂ) :
    WordSiteIdx S (X ++ Y) → ℂ :=
  fun z => f (siteAppendEquiv S X Y z).1 (siteAppendEquiv S X Y z).2

/-- Split application depends only on the values of its function. -/
theorem splitApp_congr {X Y : List (Fin S.types)} {f g : WordSiteIdx S X → WordSiteIdx S Y → ℂ}
    (h : ∀ a b, f a b = g a b) : splitApp f = splitApp g := by
  funext z; exact h _ _

/-- The Kronecker product of word vectors is the split application of the product of their entries. -/
theorem kronV_eq_splitApp {X Y : List (Fin S.types)} (f : WordSiteIdx S X → ℂ)
    (g : WordSiteIdx S Y → ℂ) : kronV f g = splitApp fun a b => f a * g b := rfl

/-- The row of a site endomorphism at a coordinate, as a site matrix (transposed). -/
def rowM {t : Fin S.types} (Q : SiteMatrix ℂ S [t] [t]) (y : WordSiteIdx S [t]) : SiteMat S t :=
  Matrix.of fun k l => Q y ((l, k), ())

/-- The row matrix of `Q` at `y` expands in matrix units with coefficients from `Q`. -/
theorem rowM_eq_sum {t : Fin S.types} (Q : SiteMatrix ℂ S [t] [t]) (y : WordSiteIdx S [t]) :
    rowM Q y = ∑ a : Fin (S.spin t), ∑ b : Fin (S.spin t), Q y ((a, b), ()) • matOf (siteE b a) := by
  classical
  ext k l
  simp only [rowM, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matOf, siteE,
    Pi.single_apply, Prod.mk.injEq, and_true, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Ne.symm ha]
  · simp

/-- **The reading of the splitting tensor.** -/
theorem isoM_mulVec (w : List (Fin S.types)) (p : Fin w.length) (Q : SiteMatrix ℂ S [w[p]] [w[p]])
    (PC : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ) (Z : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) :
    isoM (L := L) w p Q PC *ᵥ vecOfC Z = splitApp (X := [w[p]]) (Y := w) fun y1 y2 =>
      (PC *ᵥ vecOfC (embedAt w p (rowM Q y1) * Z)) y2 := by
  let Φ : SiteMat S w[p] →ₗ[ℂ] (WordSiteIdx S w → ℂ) :=
    (PC.mulVecLin.comp (opEquiv w).symm.toLinearMap).comp
      ((LinearMap.mulRight ℂ Z).comp (embedAlg w p).toLinearMap)
  have hΦ : ∀ m, Φ m = PC *ᵥ vecOfC (embedAt w p m * Z) := fun m => rfl
  have hcup : cupL w p *ᵥ vecOfC Z = siteKron (cupC w[p]) (1 : SiteMatrix ℂ S w w) *ᵥ vecOfC Z := rfl
  rw [isoM]
  unfold mulW
  rw [← mulVec_mulVec, ← mulVec_mulVec, hcup, cup_kron, mulVec_sum]
  simp_rw [mulVec_sum, kron_mulVec_kronV, one_mulVec, insMul_kronV, opOf_vecOfC]
  funext y
  simp only [Finset.sum_apply, kronV, splitApp]
  rw [rowM_eq_sum, ← hΦ, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, hΦ]
  congr 1
  simp [siteE, mulVec, dotProduct, Pi.single_apply]

/-- The row matrix of a self-adjoint `Q` is the adjoint of its action on a matrix unit. -/
theorem rowM_eq_adj {t : Fin S.types} {Q : SiteMatrix ℂ S [t] [t]} (hQh : Qᴴ = Q)
    (y : WordSiteIdx S [t]) : rowM Q y = (actOn Q (matOf (Pi.single y 1)))ᴴ := by
  classical
  ext k l
  rw [conjTranspose_apply]
  simp only [rowM, of_apply, actOn, matOf, Pi.single_apply]
  rw [Finset.sum_eq_single y]
  · simp only [ite_true, mul_one]
    have := congrArg (fun M => M y ((l, k), ())) hQh
    simp only [conjTranspose_apply] at this
    rw [← this]
  · intro b _ hb
    have : ¬ ((b.1, b.2) = y) := by
      intro h; apply hb; rw [← h]
    simp [this]
  · simp

/-- The trace of the row matrix times `x` is an entry of `Q` applied to `x`. -/
theorem trace_rowM_mul {t : Fin S.types} (Q : SiteMatrix ℂ S [t] [t]) (y : WordSiteIdx S [t])
    (x : SiteMat S t) : (rowM Q y * x).trace = (Q *ᵥ vecOf x) y := by
  simp only [trace, diag, Matrix.mul_apply, rowM, of_apply, mulVec, dotProduct]
  rw [sum_word1 (t := t), Fintype.sum_prod_type, Finset.sum_comm]
  rfl

variable {conj : L.K →+* L.K} {C : ActualCollection L S conj} (F : ∀ t, SiteFactorization C t)

/-- **The splitting tensor on a product**: `ι_p(x) z ↦ x ⊗ z / n_t`. -/
theorem isoM_prod (w : List (Fin S.types)) [Nonempty (SpinIdx S w)] (s : Fin (wordFact F w).m)
    {p : Fin w.length} {i : Fin (F w[p]).m} (hs : slotEquiv F w s = ⟨p, i⟩)
    {Q : SiteMatrix ℂ S [w[p]] [w[p]]}
    (hQ : ProjectsOnto Q (Subalgebra.toSubmodule ((F w[p]).factor i).carrier))
    {Cs : Finset (Fin (wordFact F w).m)} (hCs : s ∉ Cs) {PC : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ}
    (hPC : ∀ v, PC *ᵥ v = vecOfC ((wordFact F w).expect Cs (opOf v)))
    {x : SiteMat S w[p]} (hx : x ∈ ((F w[p]).factor i).carrier)
    {z : Matrix (SpinIdx S w) (SpinIdx S w) ℂ} (hz : z ∈ (wordFact F w).alg Cs) :
    isoM (L := L) w p Q PC *ᵥ vecOfC (embedAt w p x * z) =
      kronV (fun y1 => vecOf x y1 / Fintype.card (Fin (S.spin w[p]))) (vecOfC z) := by
  obtain ⟨-, hQh, hQin, hQfix⟩ := hQ
  rw [isoM_mulVec, kronV_eq_splitApp]
  refine splitApp_congr fun y1 y2 => ?_
  rw [hPC, opOf_vecOfC, ← Matrix.mul_assoc, ← embedAt_mul,
    (wordFact F w).expect_mul_right Cs hz]
  have hrow : rowM Q y1 * x ∈ ((F w[p]).factor i).carrier := by
    refine Subalgebra.mul_mem _ ?_ hx
    rw [rowM_eq_adj hQh]
    exact ((F w[p]).factor i).star_mem _ (hQin _)
  have hmem : embedAt w p (rowM Q y1 * x) ∈ (wordFact F w).alg {s} := by
    rw [Algebra.Super.Factorization.alg_singleton]
    exact (mem_factor_iff F w s hs _).2 ⟨_, hrow, rfl⟩
  rw [(wordFact F w).expect_of_disjoint (Finset.disjoint_singleton_right.2 hCs) hmem, ntr_embedAt,
    Matrix.smul_mul, Matrix.one_mul, vecOfC_smul, Pi.smul_apply, smul_eq_mul, Algebra.Super.ntr,
    trace_rowM_mul]
  have hfx : Q *ᵥ vecOf x = vecOf x := by
    have := hQfix x hx
    rw [actOn_eq_matOf'] at this
    rw [← vecOf_matOf (Q *ᵥ vecOf x), this]
  rw [hfx]

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
