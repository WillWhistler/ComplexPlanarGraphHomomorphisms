module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.FieldChange

/-!
# Corner sites: transporting an actual collection to the ranges of actual projections

Theorem 15.22 (orthogonal ranges of actual projections are admitted
with their supported maps; the site is replaced by `r H r`, a matrix superalgebra on the graded
subspace `r S`, with the actual projection `x ↦ r x r` and the restricted operations; all resulting
densities, marginal supports and corner embeddings can be kept in the original site coordinates, with
projection on both sides).

A corner site `c` of a site `H_t = End(S_t)` is given by a matrix `V_c : S_t ← ℂ^{n_c}` with
orthonormal homogeneous columns (`CornerData`, `CornerLaws`); its algebra `End(ℂ^{n_c})` embeds by
`φ_c(X) = V_c X V_c^*` with image the corner `r_c H r_c`, `r_c = V_c V_c^*`. A word of corner sites
embeds by the tensor product `Φ` of the `φ_c`. When the projections `x ↦ r_c x r_c` are actual, the
compressions `Φ^* f Φ` of the members `f` form an actual collection over the corner alphabet
(`cornerCollection`): `Φ^* Φ = 1`, `Φ Φ^* = ⊗ (x ↦ r_c x r_c)`, and the site structure, the graded
exchange and evenness are compatible with `Φ` because the columns are orthonormal and homogeneous.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Corner

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S S' : SiteAlphabet}

/-- The word of base sites of a word of corner sites. -/
@[reducible] def baseWord (base : Fin S'.types → Fin S.types) : List (Fin S'.types) → List (Fin S.types)
  | [] => []
  | c :: X => base c :: baseWord base X

/-- **Corner data**: the base site of each corner site and the columns `V_c` of its embedding. -/
structure CornerData (L : ExactFieldPresentation) (S S' : SiteAlphabet) where
  base : Fin S'.types → Fin S.types
  V : (c : Fin S'.types) → Fin (S.spin (base c)) → Fin (S'.spin c) → L.K

variable (D : CornerData L S S') (conj : L.K →+* L.K)

/-- The embedding of one corner site, in matrix units: `E'_{ab} ↦ v_a v_b^*`. -/
def φ (c : Fin S'.types) : Matrix (SiteIdx S (D.base c)) (SiteIdx S' c) L.K :=
  Matrix.of fun y x => D.V c y.1 x.1 * conj (D.V c y.2 x.2)

/-- The embedding of a word of corner sites. -/
def Φ : ∀ X : List (Fin S'.types),
    Matrix (WordSiteIdx S (baseWord D.base X)) (WordSiteIdx S' X) L.K
  | [] => 1
  | c :: X => Matrix.of fun y x => φ D conj c y.1 x.1 * Φ X y.2 x.2

/-- The conjugate transpose of a matrix. -/
def adjM {m n : Type} (M : Matrix m n L.K) : Matrix n m L.K := M.transpose.map conj

/-- A tensor read as a plain matrix. -/
def toM {X Y : List (Fin S.types)} (f : SiteTensor L S X Y) :
    Matrix (WordSiteIdx S Y) (WordSiteIdx S X) L.K := f

/-- The compression `Φ^* f Φ`. -/
def compress {X Y : List (Fin S'.types)} (f : SiteTensor L S (baseWord D.base X) (baseWord D.base Y)) :
    SiteTensor L S' X Y :=
  adjM conj (Φ D conj Y) * toM f * Φ D conj X

/-- **The laws of corner data**: orthonormal homogeneous columns, and conj an involution. -/
structure CornerLaws : Prop where
  involutive : ∀ z, conj (conj z) = z
  orth : ∀ c a b, ∑ s, conj (D.V c s a) * D.V c s b = if a = b then 1 else 0
  homog : ∀ c s a, D.V c s a ≠ 0 → S.parity (D.base c) s.val = S'.parity c a.val

variable {D conj}

/-- The conjugate transpose of a product is the reversed product. -/
theorem adjM_mul {l m n : Type} [Fintype m] (M : Matrix l m L.K) (N : Matrix m n L.K) :
    adjM conj (M * N) = adjM conj N * adjM conj M := by
  ext i k
  simp [adjM, Matrix.mul_apply, map_sum, mul_comm]

/-- Under the corner laws, each site corner map is an isometry. -/
theorem φ_orth (laws : CornerLaws D conj) (c : Fin S'.types) :
    adjM conj (φ D conj c) * φ D conj c = 1 := by
  ext x' x
  simp only [adjM, φ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply,
    map_mul, laws.involutive, Fintype.sum_prod_type]
  have : ∀ s s' : Fin (S.spin (D.base c)),
      conj (D.V c s x'.1) * D.V c s' x'.2 * (D.V c s x.1 * conj (D.V c s' x.2)) =
        (conj (D.V c s x'.1) * D.V c s x.1) * conj (conj (D.V c s' x'.2) * D.V c s' x.2) := by
    intro s s'
    rw [map_mul, laws.involutive]
    ring
  simp only [this, ← Finset.sum_mul_sum, ← map_sum, laws.orth]
  rw [Matrix.one_apply]
  obtain ⟨a', b'⟩ := x'
  obtain ⟨a, b⟩ := x
  by_cases h1 : a' = a <;> by_cases h2 : b' = b <;> simp [h1, h2]

/-- The corner isometry of every word is an isometry. -/
theorem Φ_orth (laws : CornerLaws D conj) : ∀ X : List (Fin S'.types),
    adjM conj (Φ D conj X) * Φ D conj X = 1
  | [] => by ext; simp [adjM, Φ]
  | c :: X => by
    have ih := Φ_orth laws X
    have hc := φ_orth laws c
    ext x' x
    have e1 := congrFun (congrFun hc x'.1) x.1
    have e2 := congrFun (congrFun ih x'.2) x.2
    rw [Matrix.mul_apply] at e1 e2
    simp only [adjM, Matrix.transpose_apply, Matrix.map_apply] at e1 e2
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [adjM, Φ, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply, map_mul]
    have : ∀ (y1 : SiteIdx S (D.base c)) (y2 : WordSiteIdx S (baseWord D.base X)),
        conj (φ D conj c y1 x'.1) * conj (Φ D conj X y2 x'.2) * (φ D conj c y1 x.1 * Φ D conj X y2 x.2) =
          (conj (φ D conj c y1 x'.1) * φ D conj c y1 x.1) * (conj (Φ D conj X y2 x'.2) * Φ D conj X y2 x.2) := by
      intro y1 y2; ring
    simp only [this, ← Finset.sum_mul_sum, e1, e2]
    rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
    obtain ⟨u', v'⟩ := x'
    obtain ⟨u, v⟩ := x
    by_cases h1 : u' = u <;> by_cases h2 : v' = v <;> simp [h1, h2]

/-! ### The projection `Φ Φ^*` -/

/-- A plain matrix read as a tensor. -/
def toS {X Y : List (Fin S.types)} (M : Matrix (WordSiteIdx S Y) (WordSiteIdx S X) L.K) :
    SiteTensor L S X Y := M

/-- The projections `x ↦ r_c x r_c` of the corner sites are actual. -/
def ProjActual (C : ActualCollection L S conj) (D : CornerData L S S') : Prop :=
  ∀ c, ∃ k : L.K, k ≠ 0 ∧
    k • toS (Φ D conj [c] * adjM conj (Φ D conj [c])) ∈ C.actual [D.base c] [D.base c]

/-- Entries of the corner projection of a one-letter word. -/
theorem Φ_single_mul_adj (c : Fin S'.types) (y y' : SiteIdx S (D.base c)) :
    (Φ D conj [c] * adjM conj (Φ D conj [c])) (y, ()) (y', ()) =
      ∑ x, φ D conj c y x * conj (φ D conj c y' x) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Φ, adjM]

/-- The range projection of the corner map of `c :: X` is the Kronecker product of the range
    projections for `c` and for `X`. -/
theorem Φ_cons_mul_adj (c : Fin S'.types) (X : List (Fin S'.types)) :
    Φ D conj (c :: X) * adjM conj (Φ D conj (c :: X)) =
      toM (siteKron (toS (Φ D conj [c] * adjM conj (Φ D conj [c])))
        (toS (Φ D conj X * adjM conj (Φ D conj X)))) := by
  ext y y'
  change ∑ x, Φ D conj (c :: X) y x * adjM conj (Φ D conj (c :: X)) x y' =
    (Φ D conj [c] * adjM conj (Φ D conj [c])) (y.1, ()) (y'.1, ()) *
      ∑ x, Φ D conj X y.2 x * adjM conj (Φ D conj X) x y'.2
  rw [Φ_single_mul_adj, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
  simp only [Φ, adjM, Matrix.of_apply, Matrix.transpose_apply, Matrix.map_apply, map_mul]
  ring

/-- The site Kronecker product of scalar multiples is the product of the scalars times the
    Kronecker product. -/
theorem siteKron_smul_smul' {X Y X' Y' : List (Fin S.types)} (a b : L.K) (A : SiteTensor L S X Y)
    (B : SiteTensor L S X' Y') : siteKron (a • A) (b • B) = (a * b) • siteKron A B := by
  ext y x
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- The corner projection of every word is a nonzero multiple of an actual map. -/
theorem Pi_mem (C : ActualCollection L S conj) (hP : ProjActual C D) : ∀ X : List (Fin S'.types),
    ∃ k : L.K, k ≠ 0 ∧
      k • toS (Φ D conj X * adjM conj (Φ D conj X)) ∈ C.actual (baseWord D.base X) (baseWord D.base X)
  | [] => ⟨1, one_ne_zero, by
      have : toS (Φ D conj ([] : List (Fin S'.types)) * adjM conj (Φ D conj [])) =
          (1 : SiteTensor L S [] []) := by
        ext; simp [toS, Φ, adjM, Matrix.mul_apply]
      rw [this, one_smul]
      exact C.id_mem []⟩
  | c :: X => by
    obtain ⟨k1, hk1, h1⟩ := hP c
    obtain ⟨k2, hk2, h2⟩ := Pi_mem C hP X
    refine ⟨k1 * k2, mul_ne_zero hk1 hk2, ?_⟩
    have e : toS (Φ D conj (c :: X) * adjM conj (Φ D conj (c :: X))) =
        siteKron (toS (Φ D conj [c] * adjM conj (Φ D conj [c])))
          (toS (Φ D conj X * adjM conj (Φ D conj X))) := Φ_cons_mul_adj c X
    rw [e, ← siteKron_smul_smul']
    exact C.tensor_mem _ _ h1 h2

end Corner

end SymPlGH.Evaluation.Odd.Overlap
