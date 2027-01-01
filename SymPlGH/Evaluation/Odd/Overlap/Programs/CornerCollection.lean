module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.CornerSites

@[expose] public section

attribute [local simp] Function.swap

/-!
# The actual collection of corner sites

Theorem 15.22 (orthogonal ranges of actual projections are admitted
with their supported maps; the site is replaced by `r H r`, with the actual projection
`x ↦ r x r` and the restricted operations).

`cornerCollection C laws hP`: the compressions `Φ^* f Φ` of the members of `C` form an actual
collection over the corner alphabet, when the corner data have orthonormal homogeneous columns and the
projections `x ↦ r_c x r_c` are actual (`ProjActual`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Corner

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S S' : SiteAlphabet} {D : CornerData L S S'}
  {conj : L.K →+* L.K}

/-! ### Concatenation -/

/-- The base word of a concatenation, letter by letter. -/
def bwAppend (base : Fin S'.types → Fin S.types) : ∀ X X' : List (Fin S'.types),
    WordSiteIdx S (baseWord base (X ++ X')) → WordSiteIdx S (baseWord base X ++ baseWord base X')
  | [], _, z => z
  | _ :: X, X', z => (z.1, bwAppend base X X' z.2)

/-- The base word of a concatenation is the concatenation of base words. -/
theorem baseWord_append (base : Fin S'.types → Fin S.types) :
    ∀ X X' : List (Fin S'.types), baseWord base (X ++ X') = baseWord base X ++ baseWord base X'
  | [], _ => rfl
  | c :: X, X' => by simp [baseWord_append base X X']

/-- The base word append map is a cast along the equality of base words. -/
theorem bwAppend_eq_cast (base : Fin S'.types → Fin S.types) :
    ∀ (X X' : List (Fin S'.types)) (h : baseWord base (X ++ X') = baseWord base X ++ baseWord base X')
    (z : WordSiteIdx S (baseWord base (X ++ X'))), bwAppend base X X' z = cast (congrArg (WordSiteIdx S) h) z
  | [], _, _, _ => rfl
  | c :: X, X', h, z => by
    have h' : baseWord base (X ++ X') = baseWord base X ++ baseWord base X' := baseWord_append base X X'
    change (z.1, bwAppend base X X' z.2) = _
    rw [bwAppend_eq_cast base X X' h' z.2]
    have key : ∀ (A B : List (Fin S.types)) (e : A = B) (e' : base c :: A = base c :: B)
        (w : WordSiteIdx S (base c :: A)),
        cast (congrArg (WordSiteIdx S) e') w = (w.1, cast (congrArg (WordSiteIdx S) e) w.2) := by
      intro A B e e' w
      subst e
      rfl
    exact (key _ _ h' h z).symm

/-- The base word append map is bijective. -/
theorem bwAppend_bijective (base : Fin S'.types → Fin S.types) (X X' : List (Fin S'.types)) :
    Function.Bijective (bwAppend base X X') := by
  rw [funext (bwAppend_eq_cast base X X' (baseWord_append base X X'))]
  exact (Equiv.cast (congrArg (WordSiteIdx S) (baseWord_append base X X'))).bijective

/-- The word corner map of a concatenation factors into the corner maps of the two parts. -/
theorem Φ_append : ∀ (X X' : List (Fin S'.types)) (y : WordSiteIdx S (baseWord D.base (X ++ X')))
    (x : WordSiteIdx S' (X ++ X')),
    Φ D conj (X ++ X') y x =
      Φ D conj X (siteAppendEquiv S (baseWord D.base X) (baseWord D.base X') (bwAppend D.base X X' y)).1 (siteAppendEquiv S' X X' x).1 *
        Φ D conj X' (siteAppendEquiv S (baseWord D.base X) (baseWord D.base X') (bwAppend D.base X X' y)).2 (siteAppendEquiv S' X X' x).2
  | [], X', y, x => by
    change Φ D conj X' y x = (1 : Matrix Unit Unit L.K) () () * Φ D conj X' y x
    simp
  | c :: X, X', y, x => by
    change φ D conj c y.1 x.1 * Φ D conj (X ++ X') y.2 x.2 =
      (φ D conj c y.1 x.1 * Φ D conj X (siteAppendEquiv S (baseWord D.base X) (baseWord D.base X') (bwAppend D.base X X' y.2)).1
        (siteAppendEquiv S' X X' x.2).1) *
        Φ D conj X' (siteAppendEquiv S (baseWord D.base X) (baseWord D.base X') (bwAppend D.base X X' y.2)).2 (siteAppendEquiv S' X X' x.2).2
    rw [Φ_append X X' y.2 x.2]
    ring

/-- The coordinates of the base word of a concatenation as pairs. -/
def bwEquiv (base : Fin S'.types → Fin S.types) (X X' : List (Fin S'.types)) :
    WordSiteIdx S (baseWord base (X ++ X')) ≃ WordSiteIdx S (baseWord base X) × WordSiteIdx S (baseWord base X') :=
  (Equiv.ofBijective _ (bwAppend_bijective base X X')).trans
    (siteAppendEquiv S (baseWord base X) (baseWord base X'))

/-- The base word equivalence splits a base word index of a concatenation. -/
theorem bwEquiv_apply (base : Fin S'.types → Fin S.types) (X X' : List (Fin S'.types))
    (z : WordSiteIdx S (baseWord base (X ++ X'))) :
    bwEquiv base X X' z = siteAppendEquiv S (baseWord base X) (baseWord base X') (bwAppend base X X' z) := rfl

/-- Compression commutes with site Kronecker products. -/
theorem compress_siteKron {X Y X' Y' : List (Fin S'.types)}
    (f : SiteTensor L S (baseWord D.base X) (baseWord D.base Y))
    (g : SiteTensor L S (baseWord D.base X') (baseWord D.base Y')) :
    siteKron (compress D conj f) (compress D conj g) =
      compress D conj (X := X ++ X') (Y := Y ++ Y')
        ((siteKron f g).submatrix (bwAppend D.base Y Y') (bwAppend D.base X X')) := by
  ext y' x'
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  simp only [compress, toM, Matrix.mul_apply, adjM, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [← (bwEquiv D.base X X').symm.sum_comp]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun v _ => by
    rw [← (bwEquiv D.base Y Y').symm.sum_comp])
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type, Φ_append, ← bwEquiv_apply, Equiv.apply_symm_apply, map_mul]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl
    fun i _ => ?_
  ring

/-- Actual maps are preserved by casting along equalities of words. -/
theorem actual_cast' (C : ActualCollection L S conj) {A A' B B' : List (Fin S.types)}
    (hA : A = A') (hB : B = B') (M : SiteTensor L S A B) (hM : M ∈ C.actual A B) :
    M.submatrix (cast (congrArg (WordSiteIdx S) hB.symm)) (cast (congrArg (WordSiteIdx S) hA.symm)) ∈
      C.actual A' B' := by
  subst hA hB
  exact hM

/-- Compression as a linear map. -/
def compressLin (X Y : List (Fin S'.types)) :
    SiteTensor L S (baseWord D.base X) (baseWord D.base Y) →ₗ[L.K] SiteTensor L S' X Y where
  toFun := compress D conj
  map_add' f g := by
    unfold compress
    change adjM conj (Φ D conj Y) * (toM f + toM g) * Φ D conj X = _
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' k f := compress_smul k f

/-- Under the corner laws, the adjoint corner map intertwines the parity operators. -/
theorem adjM_parity (laws : CornerLaws D conj) (X : List (Fin S'.types)) :
    adjM conj (Φ D conj X) * toM (parityOp (baseWord D.base X) : SiteTensor L S _ _) =
      toM (parityOp X : SiteTensor L S' X X) * adjM conj (Φ D conj X) := by
  have h := congrArg (adjM conj) (parity_intertwine laws X)
  rw [adjM_mul, adjM_mul] at h
  have e1 : adjM conj (toM (parityOp (baseWord D.base X) : SiteTensor L S _ _)) =
      toM (parityOp (baseWord D.base X) : SiteTensor L S _ _) := by
    ext y x
    simp only [adjM, toM, parityOp, Matrix.transpose_apply, Matrix.map_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp [sgn]; split_ifs <;> simp
    · simp [hxy, Ne.symm hxy]
  have e2 : adjM conj (toM (parityOp X : SiteTensor L S' X X)) = toM (parityOp X : SiteTensor L S' X X) := by
    ext y x
    simp only [adjM, toM, parityOp, Matrix.transpose_apply, Matrix.map_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp [sgn]; split_ifs <;> simp
    · simp [hxy, Ne.symm hxy]
  rw [e1, e2] at h
  exact h

/-- **The actual collection of corner sites.** -/
def cornerCollection (C : ActualCollection L S conj) (laws : CornerLaws D conj) (hP : ProjActual C D) :
    ActualCollection L S' conj where
  actual X Y := {M | ∃ f ∈ C.actual (baseWord D.base X) (baseWord D.base Y), M = compress D conj f}
  conj_embedding := C.conj_embedding
  id_mem X := ⟨1, C.id_mem _, (compress_one laws X).symm⟩
  comp_mem {X Y Z} f g := by
    rintro ⟨f0, hf0, rfl⟩ ⟨g0, hg0, rfl⟩
    obtain ⟨k, hk, hPi⟩ := Pi_mem C hP Y
    refine ⟨k⁻¹ • (g0 * (k • toS (Φ D conj Y * adjM conj (Φ D conj Y))) * f0),
      C.smul_mem _ _ (inv_ne_zero hk) (C.comp_mem _ _ hf0 (C.comp_mem _ _ hPi hg0)), ?_⟩
    rw [compress_mul, compress_smul]
    unfold compress
    change adjM conj (Φ D conj Z) * (toM g0 * (Φ D conj Y * adjM conj (Φ D conj Y)) * toM f0) *
        Φ D conj X =
      k⁻¹ • (adjM conj (Φ D conj Z) * (toM g0 * (k • (Φ D conj Y * adjM conj (Φ D conj Y))) * toM f0) *
        Φ D conj X)
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      inv_mul_cancel₀ hk, one_smul]
  tensor_mem {X Y X' Y'} f g := by
    rintro ⟨f0, hf0, rfl⟩ ⟨g0, hg0, rfl⟩
    have h := actual_cast' C (baseWord_append D.base X X').symm (baseWord_append D.base Y Y').symm _
      (C.tensor_mem _ _ hf0 hg0)
    have eX : (bwAppend D.base X X' : WordSiteIdx S (baseWord D.base (X ++ X')) → _) =
        cast (congrArg (WordSiteIdx S) (baseWord_append D.base X X').symm.symm) :=
      funext (bwAppend_eq_cast D.base X X' (baseWord_append D.base X X'))
    have eY : (bwAppend D.base Y Y' : WordSiteIdx S (baseWord D.base (Y ++ Y')) → _) =
        cast (congrArg (WordSiteIdx S) (baseWord_append D.base Y Y').symm.symm) :=
      funext (bwAppend_eq_cast D.base Y Y' (baseWord_append D.base Y Y'))
    refine ⟨_, ?_, compress_siteKron f0 g0⟩
    rw [eX, eY]
    exact h
  adj_mem f := by
    rintro ⟨f0, hf0, rfl⟩
    exact ⟨siteAdj conj f0, C.adj_mem _ hf0, (compress_adj laws f0).symm⟩
  smul_mem c f hc := by
    rintro ⟨f0, hf0, rfl⟩
    exact ⟨c • f0, C.smul_mem _ _ hc hf0, (compress_smul c f0).symm⟩
  swap_mem c c' := ⟨siteSwap (D.base c) (D.base c'), C.swap_mem _ _,
    (compress_of_intertwine laws _ _ (swap_intertwine laws c c')).symm⟩
  mul_mem c := ⟨siteMul (D.base c), C.mul_mem _,
    (compress_of_intertwine laws _ _ (mul_intertwine laws c)).symm⟩
  unit_mem c := ⟨siteUnit (D.base c), C.unit_mem _, (compress_unit laws c).symm⟩
  trace_mem c := ⟨siteTrace (D.base c), C.trace_mem _, (compress_trace laws c).symm⟩
  even {X Y} f := by
    rintro ⟨f0, hf0, rfl⟩
    have hev := C.even _ hf0
    have hev' : toM f0 * toM (parityOp (baseWord D.base X) : SiteTensor L S _ _) =
        toM (parityOp (baseWord D.base Y) : SiteTensor L S _ _) * toM f0 := hev
    change adjM conj (Φ D conj Y) * toM f0 * Φ D conj X * toM (parityOp X : SiteTensor L S' X X) =
      toM (parityOp Y : SiteTensor L S' Y Y) * (adjM conj (Φ D conj Y) * toM f0 * Φ D conj X)
    rw [Matrix.mul_assoc, ← parity_intertwine laws X, ← Matrix.mul_assoc, Matrix.mul_assoc _ (toM f0),
      hev', ← Matrix.mul_assoc, adjM_parity laws Y]
    simp only [Matrix.mul_assoc]
  finite X Y := by
    have hfin := C.finite (baseWord D.base X) (baseWord D.base Y)
    have himg : (Submodule.map (compressLin (D := D) (conj := conj) X Y) ''
        (SymPlGH.projectiveRay L.K '' C.actual (baseWord D.base X) (baseWord D.base Y))).Finite :=
      Set.Finite.image _ (by convert hfin)
    refine himg.subset ?_
    rintro _ ⟨M, ⟨f0, hf0, rfl⟩, rfl⟩
    refine ⟨SymPlGH.projectiveRay L.K f0, ⟨f0, hf0, rfl⟩, ?_⟩
    simp only [SymPlGH.projectiveRay, Submodule.map_span, Set.image_singleton]
    rfl

end Corner

end SymPlGH.Evaluation.Odd.Overlap
