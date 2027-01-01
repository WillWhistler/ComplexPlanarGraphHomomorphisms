module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.ResolutionPins

/-!
# The code of a word of resolved sites and its COPY

See Lemma 12.7.

Fix a resolution `r t` of every site type `t`. For a word `v` of sites:

* `CodeIdx m v`: the tuples of points, one point of the resolution of each site of `v`;
* `codePt r v ζ = r_{t_1}(ζ_1) ⊗ ⋯ ⊗ r_{t_n}(ζ_n)`, the product of the points;
* `codeAdj_mul`: the products of points are orthogonal, `⟨e_ζ, e_ζ'⟩ = [ζ = ζ'] N_ζ`, with
  `N_ζ = codeNorm r v ζ = ∏ tr r(ζ_j)`;
* `copyW r v = ∑_ζ (e_ζ ⊗ e_ζ) e_ζ^*`, the COPY of the product code, is actual
  (`copyW_mem`): it is the tensor product of the COPY tensors of the resolutions, with the second
  copies carried right by graded moves, which carry no sign on the even points.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Refine

open Matrix Moves KronLaws Pins
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

section Linear

variable {X Y X' Y' : List (Fin S.types)}

/-- The site Kronecker product distributes over sums in the first factor. -/
theorem kron_sum_left {ι : Type} (s : Finset ι) (A : ι → SiteTensor L S X Y) (B : SiteTensor L S X' Y') :
    siteKron (∑ i ∈ s, A i) B = ∑ i ∈ s, siteKron (A i) B := by
  ext y x
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Finset.sum_mul]

/-- The site Kronecker product distributes over sums in the second factor. -/
theorem kron_sum_right {ι : Type} (s : Finset ι) (A : SiteTensor L S X Y) (B : ι → SiteTensor L S X' Y') :
    siteKron A (∑ i ∈ s, B i) = ∑ i ∈ s, siteKron A (B i) := by
  ext y x
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Finset.mul_sum]

/-- The site Kronecker product is homogeneous in the second factor. -/
theorem kron_smul_right (c : L.K) (A : SiteTensor L S X Y) (B : SiteTensor L S X' Y') :
    siteKron A (c • B) = c • siteKron A B := by
  ext y x
  change A _ _ * (c * B _ _) = c * (A _ _ * B _ _)
  ring

/-- The site Kronecker product is homogeneous in the first factor. -/
theorem kron_smul_left (c : L.K) (A : SiteTensor L S X Y) (B : SiteTensor L S X' Y') :
    siteKron (c • A) B = c • siteKron A B := by
  ext y x
  change (c * A _ _) * B _ _ = c * (A _ _ * B _ _)
  ring

/-- The site Kronecker product of two scalars is their product. -/
theorem kron_scalar_scalar (a b : L.K) :
    siteKron (a • (1 : SiteTensor L S [] [])) (b • (1 : SiteTensor L S [] [])) =
      (a * b) • (1 : SiteTensor L S [] []) := by
  ext y x
  change (a * (1 : Matrix Unit Unit L.K) () ()) * (b * (1 : Matrix Unit Unit L.K) () ()) =
    (a * b) * (1 : Matrix Unit Unit L.K) () ()
  simp

end Linear

/-- Tuples of points of the resolutions, one per site of a word. -/
@[reducible] def CodeIdx (m : Fin S.types → ℕ) : List (Fin S.types) → Type
  | [] => Unit
  | t :: v => Fin (m t) × CodeIdx m v

/-- The tuples of points are finite. -/
@[instance_reducible]
def codeIdxFintype (m : Fin S.types → ℕ) : ∀ v, Fintype (CodeIdx m v)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: v => @instFintypeProd _ _ _ (codeIdxFintype m v)

/-- The tuples of points have decidable equality. -/
@[instance_reducible]
def codeIdxDecEq (m : Fin S.types → ℕ) : ∀ v, DecidableEq (CodeIdx m v)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _ :: v => @instDecidableEqProd _ _ _ (codeIdxDecEq m v)

instance (m : Fin S.types → ℕ) (v : List (Fin S.types)) : Fintype (CodeIdx m v) :=
  codeIdxFintype m v

instance (m : Fin S.types → ℕ) (v : List (Fin S.types)) : DecidableEq (CodeIdx m v) :=
  codeIdxDecEq m v

variable {m : Fin S.types → ℕ}

/-- The product of the points of a tuple. -/
def codePt (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) :
    ∀ v : List (Fin S.types), CodeIdx m v → SiteTensor L S [] v
  | [], _ => 1
  | t :: v, ζ => siteKron (r t ζ.1) (codePt r v ζ.2)

/-- The squared norm `∏ tr r(ζ_j)` of a product of points. -/
def codeNorm (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) :
    ∀ v : List (Fin S.types), CodeIdx m v → L.K
  | [], _ => 1
  | t :: v, ζ => tr (r t ζ.1) * codeNorm r v ζ.2

/-- The COPY of the product code: `∑_ζ (e_ζ ⊗ e_ζ) e_ζ^*`. -/
def copyW (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) (conj : L.K →+* L.K)
    (v : List (Fin S.types)) : SiteTensor L S v (v ++ v) :=
  ∑ ζ : CodeIdx m v,
    mulT (B := Unit) (siteKron (codePt r v ζ) (codePt r v ζ)) (siteAdj conj (codePt r v ζ))

/-- The code point of `t :: v` is the tensor of the resolution point of `t` and the code point of
    `v`. -/
theorem codePt_cons (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) (t : Fin S.types)
    (v : List (Fin S.types)) (ζ : CodeIdx m (t :: v)) :
    codePt r (t :: v) ζ = siteKron (r t ζ.1) (codePt r v ζ.2) := rfl

variable {C : ActualCollection L S conj} {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}

/-- The code norms of a word of resolved sites are nonzero. -/
theorem codeNorm_ne_zero (hr : ∀ t, IsResolution C t (m t) (r t)) :
    ∀ (v : List (Fin S.types)) (ζ : CodeIdx m v), codeNorm r v ζ ≠ 0
  | [], _ => one_ne_zero
  | t :: v, ζ => by
    rw [codeNorm]
    exact mul_ne_zero (tr_ne_zero (hr t) ζ.1) (codeNorm_ne_zero hr v ζ.2)

/-- **Orthogonality of the products of points.** -/
theorem codeAdj_mul (hr : ∀ t, IsResolution C t (m t) (r t)) :
    ∀ (v : List (Fin S.types)) (ζ ζ' : CodeIdx m v),
      siteAdj conj (codePt r v ζ) * codePt r v ζ' =
        (if ζ = ζ' then codeNorm r v ζ else 0) • (1 : SiteTensor L S [] [])
  | [], _, _ => by
    simp only [codePt, codeNorm, siteAdj_one, ↓reduceIte, one_smul]
    exact Matrix.one_mul _
  | t :: v, ζ, ζ' => by
    rw [codePt_cons, codePt_cons, codeNorm]
    rw [siteAdj_siteKron, siteKron_mul_siteKron]
    have h1 := adj_mul_pin (conj := conj) (hr t) ζ.1 ζ'.1
    unfold mulT at h1
    rw [h1, codeAdj_mul hr v ζ.2 ζ'.2]
    erw [kron_scalar_scalar]
    congr 1
    by_cases h : ζ = ζ'
    · subst h; simp
    · simp only [h, ↓reduceIte]
      by_cases h1 : ζ.1 = ζ'.1
      · have h2 : ζ.2 ≠ ζ'.2 := fun h2 => h (Prod.ext h1 h2)
        simp only [h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]

/-- The products of points are even. -/
theorem codePt_even (hr : ∀ t, IsResolution C t (m t) (r t)) :
    ∀ (v : List (Fin S.types)) (ζ : CodeIdx m v), EvenVec (codePt r v ζ)
  | [], _ => fun _ _ => rfl
  | t :: v, ζ => by
    intro y hy
    rw [codePt_cons] at hy
    have h1 : r t ζ.1 (y.1, ()) () ≠ 0 := fun h0 => hy (by
      change r t ζ.1 (y.1, ()) () * codePt r v ζ.2 y.2 () = 0
      rw [h0, zero_mul])
    have h2 : codePt r v ζ.2 y.2 () ≠ 0 := fun h0 => hy (by
      change r t ζ.1 (y.1, ()) () * codePt r v ζ.2 y.2 () = 0
      rw [h0, mul_zero])
    change siteParity S y.1 + wordParity S y.2 = 0
    rw [entry_even (hr t) ζ.1 y.1 h1, codePt_even hr v ζ.2 _ h2, add_zero]

/-- Given resolutions at every type, the copy tensor at `t` is actual. -/
theorem copyTensor_mem (hr : ∀ t, IsResolution C t (m t) (r t)) (t : Fin S.types) :
    copyTensor conj (r t) ∈ C.actual [t] [t, t] := by
  obtain ⟨c, hc, hmem⟩ := (hr t).spider
  have := C.smul_mem _ _ (inv_ne_zero hc) hmem
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  exact this

/-- The COPY of the product code of `t v`, from the COPY of `t` and of `v`. -/
def copyStep (conj : L.K →+* L.K) (t : Fin S.types) (v : List (Fin S.types))
    (A : SiteTensor L S [t] [t, t]) (B : SiteTensor L S v (v ++ v)) :
    SiteTensor L S (t :: v) ((t :: v) ++ (t :: v)) :=
  mulM (B := WordSiteIdx S (t :: t :: (v ++ v)))
    (siteKron (1 : SiteTensor L S [t] [t]) (moveRight conj t v v)) (siteKron A B)

/-- Recursion for the word copy tensor over the first letter. -/
theorem copyW_cons (hr : ∀ t, IsResolution C t (m t) (r t)) (t : Fin S.types) (v : List (Fin S.types)) :
    copyW r conj (t :: v) = copyStep conj t v (copyTensor conj (r t)) (copyW r conj v) := by
  unfold copyW copyTensor copyStep mulM
  rw [kron_sum_left, Matrix.mul_sum]
  simp_rw [kron_sum_right, Matrix.mul_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun ζ _ => ?_
  unfold mulT
  rw [← siteKron_mul_siteKron, ← siteAdj_siteKron, ← Matrix.mul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  change siteKron (siteKron (r t d) (codePt r v ζ)) (siteKron (r t d) (codePt r v ζ)) =
    mulM (B := WordSiteIdx S (t :: t :: (v ++ v))) (siteKron (1 : SiteTensor L S [t] [t]) (moveRight conj t v v))
      (siteKron (siteKron (r t d) (r t d)) (siteKron (codePt r v ζ) (codePt r v ζ)))
  unfold mulM
  rw [kron_assoc_single (r t d) (codePt r v ζ) (siteKron (r t d) (codePt r v ζ)),
    kron_assoc_single (r t d) (r t d) (siteKron (codePt r v ζ) (codePt r v ζ)),
    ← iota_mul (r t d) (siteKron (codePt r v ζ) (codePt r v ζ)), siteKron_mul_siteKron, Matrix.one_mul]
  have hmv := moveRight_even conj t v v (r t d) (entry_even (hr t) d)
  unfold mulM at hmv
  rw [← Matrix.mul_assoc]
  erw [hmv, siteKron_mul_siteKron, Matrix.one_mul, iota_mul]

/-- **The COPY of the product code is actual.** -/
theorem copyW_mem (hr : ∀ t, IsResolution C t (m t) (r t)) :
    ∀ v : List (Fin S.types), copyW r conj v ∈ C.actual v (v ++ v)
  | [] => by
    have : copyW r conj [] = (1 : SiteTensor L S [] []) := by
      unfold copyW mulT
      simp only [Fintype.univ_unit, Finset.sum_singleton]
      ext y x
      change ∑ u : Unit, ((1 : Matrix Unit Unit L.K) () () * (1 : Matrix Unit Unit L.K) () ()) *
        conj ((1 : Matrix Unit Unit L.K) () ()) = (1 : Matrix Unit Unit L.K) () ()
      simp
    rw [this]
    exact C.id_mem []
  | t :: v => by
    rw [copyW_cons hr]
    exact C.comp_mem _ _ (C.tensor_mem _ _ (copyTensor_mem hr t) (copyW_mem hr v))
      (C.tensor_mem _ _ (C.id_mem [t]) (moveRight_mem C t v v))

/-- The COPY on a product of points: `copyW e_ζ = N_ζ e_ζ ⊗ e_ζ`. -/
theorem copyW_mul_codePt (hr : ∀ t, IsResolution C t (m t) (r t)) (v : List (Fin S.types))
    (ζ : CodeIdx m v) :
    copyW r conj v * codePt r v ζ = codeNorm r v ζ • siteKron (codePt r v ζ) (codePt r v ζ) := by
  have term : ∀ ζ' : CodeIdx m v,
      mulT (B := Unit) (siteKron (codePt r v ζ') (codePt r v ζ')) (siteAdj conj (codePt r v ζ')) *
        codePt r v ζ = (if ζ' = ζ then codeNorm r v ζ' else 0) •
          siteKron (codePt r v ζ') (codePt r v ζ') := by
    intro ζ'
    unfold mulT
    rw [Matrix.mul_assoc, codeAdj_mul hr v ζ' ζ]
    erw [Matrix.mul_smul, Matrix.mul_one]
  unfold copyW
  rw [Matrix.sum_mul]
  simp_rw [term, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

end Refine

end SymPlGH.Evaluation.Odd.Overlap
