module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.MoveWord

/-!
# Pinned collections

See Section 15.

A *pin* is an even vector `V : [] → P`. The pinned collection `C[V]` consists of the tensors
`h ∘ ι_X` with `h ∈ C(P X, Y)` and `ι_X = V ⊗ 1_X`. It is again an actual collection, containing `C`
and `V`, as soon as `V` can be copied, counted, paired and moved by members of `C` (`PinData`):

* copy: `K ι_X = c ι_{P X} ι_X`;
* count: `T ι_X = c 1_X`;
* pair: `E ι_{P X} = c ι_X^†`;
* move: `M ι_{X W} = 1_X ⊗ ι_W`.

The finitely many rays of `C[V](X, Y)` are the images of the rays of `C(P X, Y)` under `h ↦ h ι_X`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Pins

open Matrix Moves KronLaws
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- The pin map `ι_X = V ⊗ 1_X : X → P X`. -/
def iota {P : List (Fin S.types)} (V : SiteTensor L S [] P) (X : List (Fin S.types)) :
    SiteTensor L S X (P ++ X) :=
  siteKron V (1 : SiteTensor L S X X)

/-- The pin inclusion of `V` followed by `f` is `V ⊗ f`. -/
theorem iota_mul {P : List (Fin S.types)} (V : SiteTensor L S [] P) {X Y : List (Fin S.types)}
    (f : SiteTensor L S X Y) : iota V Y * f = siteKron V f := by
  unfold iota
  conv_lhs => rw [show f = siteKron (1 : SiteTensor L S [] []) f from (siteKron_nil_left f).symm]
  rw [siteKron_mul_siteKron]
  congr 1
  · exact Matrix.mul_one V
  · exact Matrix.one_mul f

/-- Inserting the pin vector and then applying `1 ⊗ f` is the Kronecker product of the pin vector
    and `f`. -/
theorem kron_one_mul_iota {P : List (Fin S.types)} (V : SiteTensor L S [] P) {X Y : List (Fin S.types)}
    (f : SiteTensor L S X Y) : siteKron (1 : SiteTensor L S P P) f * iota V X = siteKron V f := by
  unfold iota
  rw [siteKron_mul_siteKron]
  congr 1
  · exact Matrix.one_mul V
  · exact Matrix.mul_one f

/-- **Naturality of the pin map**: `ι_Y f = (1_P ⊗ f) ι_X`. -/
theorem iota_nat {P : List (Fin S.types)} (V : SiteTensor L S [] P) {X Y : List (Fin S.types)}
    (f : SiteTensor L S X Y) : iota V Y * f = siteKron (1 : SiteTensor L S P P) f * iota V X := by
  rw [iota_mul, kron_one_mul_iota]

/-- Applying `1 ⊗ f` after inserting the pin vector into `G` is inserting the pin vector into `f
    G`. -/
theorem kron_iota_assoc {P : List (Fin S.types)} (V : SiteTensor L S [] P) {A X Y : List (Fin S.types)}
    (f : SiteTensor L S X Y) (G : SiteTensor L S A X) :
    siteKron (1 : SiteTensor L S P P) f * (iota V X * G) = iota V Y * (f * G) := by
  rw [← Matrix.mul_assoc, ← iota_nat, Matrix.mul_assoc]

/-- The parity of a concatenated coordinate. -/
theorem wordParity_split : ∀ (A B : List (Fin S.types)) (y : WordSiteIdx S (A ++ B)),
    wordParity S y = wordParity S (siteAppendEquiv S A B y).1 + wordParity S (siteAppendEquiv S A B y).2
  | [], _, y => by
    change wordParity S y = wordParity S (w := []) () + wordParity S y
    simp [wordParity]
  | t :: A, B, y => by
    have ih := wordParity_split A B y.2
    change siteParity S y.1 + wordParity S y.2 =
      (siteParity S y.1 + wordParity S (siteAppendEquiv S A B y.2).1) +
        wordParity S (siteAppendEquiv S A B y.2).2
    rw [ih, add_assoc]

/-- An even vector: nonzero only at coordinates of even total parity. -/
def EvenVec {P : List (Fin S.types)} (V : SiteTensor L S [] P) : Prop :=
  ∀ y, V y () ≠ 0 → wordParity S y = 0

/-- Inserting an even pin vector commutes with the parity operators. -/
theorem iota_even {P : List (Fin S.types)} {V : SiteTensor L S [] P} (hV : EvenVec V)
    (X : List (Fin S.types)) :
    iota V X * parityOp X = parityOp (P ++ X) * iota V X := by
  ext y x
  change ∑ z, iota V X y z * parityOp X z x = ∑ z, parityOp (P ++ X) y z * iota V X z x
  simp only [parityOp, Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases h : iota V X y x = 0
  · rw [h, zero_mul, mul_zero]
  · rw [mul_comm]
    congr 1
    change V (siteAppendEquiv S P X y).1 (siteAppendEquiv S [] X x).1 *
      (1 : SiteTensor L S X X) (siteAppendEquiv S P X y).2 (siteAppendEquiv S [] X x).2 ≠ 0 at h
    have h1 : V (siteAppendEquiv S P X y).1 () ≠ 0 := fun h0 => h (by
      change V (siteAppendEquiv S P X y).1 () * _ = 0
      rw [h0, zero_mul])
    have h2 : (siteAppendEquiv S P X y).2 = x := by
      by_contra hne
      apply h
      change _ * (1 : SiteTensor L S X X) (siteAppendEquiv S P X y).2 x = 0
      rw [Matrix.one_apply_ne hne, mul_zero]
    rw [wordParity_split P X y, hV _ h1, zero_add, h2]

/-- Actual maps stay actual under transport along equalities of words. -/
theorem actual_cast {C : ActualCollection L S conj} {A A' B B' : List (Fin S.types)}
    (hA : A = A') (hB : B = B') (M : SiteTensor L S A B) (hM : M ∈ C.actual A B) :
    M.submatrix (cast (congrArg (WordSiteIdx S) hB.symm)) (cast (congrArg (WordSiteIdx S) hA.symm)) ∈
      C.actual A' B' := by
  subst hA hB
  exact hM

/-- **Pin data**: the pin is even and can be copied, counted, paired and moved by members of `C`. -/
structure PinData (C : ActualCollection L S conj) (P : List (Fin S.types)) (V : SiteTensor L S [] P) :
    Prop where
  even : EvenVec V
  copy : ∀ X, ∃ K ∈ C.actual (P ++ X) (P ++ (P ++ X)), ∃ c : L.K, c ≠ 0 ∧
    K * iota V X = c • (iota V (P ++ X) * iota V X)
  count : ∀ X, ∃ T ∈ C.actual (P ++ X) X, ∃ c : L.K, c ≠ 0 ∧
    T * iota V X = c • (1 : SiteTensor L S X X)
  pair : ∀ X, ∃ E ∈ C.actual (P ++ (P ++ X)) X, ∃ c : L.K, c ≠ 0 ∧
    E * iota V (P ++ X) = c • siteAdj conj (iota V X)
  move : ∀ X W, ∃ M ∈ C.actual (P ++ (X ++ W)) (X ++ (P ++ W)),
    M * iota V (X ++ W) = siteKron (1 : SiteTensor L S X X) (iota V W)

section Algebra

variable {X Y Z W : List (Fin S.types)}

/-- Products of site tensors are associative. -/
theorem t_assoc (h : SiteTensor L S Z W) (g : SiteTensor L S Y Z) (f : SiteTensor L S X Y) :
    h * g * f = h * (g * f) := Matrix.mul_assoc h g f

/-- Scalars factor out of products on the left. -/
theorem t_smul_mul (c : L.K) (g : SiteTensor L S Y Z) (f : SiteTensor L S X Y) :
    (c • g) * f = c • (g * f) := Matrix.smul_mul c g f

/-- Scalars factor out of products on the right. -/
theorem t_mul_smul (c : L.K) (g : SiteTensor L S Y Z) (f : SiteTensor L S X Y) :
    g * (c • f) = c • (g * f) := Matrix.mul_smul g c f

/-- The identity is a right unit for site tensors. -/
theorem t_mul_one (f : SiteTensor L S X Y) : f * (1 : SiteTensor L S X X) = f := Matrix.mul_one f

/-- The identity is a left unit for site tensors. -/
theorem t_one_mul (f : SiteTensor L S X Y) : (1 : SiteTensor L S Y Y) * f = f := Matrix.one_mul f

/-- The adjoint of a product of site tensors is the reversed product. -/
theorem siteAdj_mul (g : SiteTensor L S Y Z) (f : SiteTensor L S X Y) :
    siteAdj conj (g * f) = siteAdj conj f * siteAdj conj g := by
  ext x z
  change conj (∑ y, g z y * f y x) = ∑ y, conj (f y x) * conj (g z y)
  rw [map_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [map_mul, mul_comm]

/-- The adjoint is conjugate-linear. -/
theorem siteAdj_smul (c : L.K) (f : SiteTensor L S X Y) :
    siteAdj conj (c • f) = conj c • siteAdj conj f := by
  ext x y
  change conj (c * f y x) = conj c * conj (f y x)
  rw [map_mul]

end Algebra

variable {C : ActualCollection L S conj} {P : List (Fin S.types)} {V : SiteTensor L S [] P}

/-- Every actual tensor factors through the insertion of the pin vector by an actual tensor on the
    pinned word. -/
theorem mem_pinned_of_mem (hV : PinData C P V) {X Y : List (Fin S.types)} {f : SiteTensor L S X Y}
    (hf : f ∈ C.actual X Y) : ∃ h ∈ C.actual (P ++ X) Y, f = h * iota V X := by
  obtain ⟨T, hT, c, hc, hTι⟩ := hV.count X
  refine ⟨c⁻¹ • (f * T), C.smul_mem _ _ (inv_ne_zero hc) (C.comp_mem _ _ hT hf), ?_⟩
  rw [t_smul_mul, t_assoc, hTι, t_mul_smul, t_mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **The tensor product of two pin maps** factors through one pin map. -/
theorem kron_iota (hV : PinData C P V) (X X' : List (Fin S.types)) :
    ∃ Q ∈ C.actual (P ++ (X ++ X')) ((P ++ X) ++ (P ++ X')),
      siteKron (iota V X) (iota V X') = Q * iota V (X ++ X') := by
  obtain ⟨M, hM, hMι⟩ := hV.move X X'
  obtain ⟨K, hK, c, hc, hKι⟩ := hV.copy (X ++ X')
  set Q0 : SiteTensor L S (P ++ (X ++ X')) (P ++ (X ++ (P ++ X'))) :=
    c⁻¹ • (siteKron (1 : SiteTensor L S P P) M * K) with hQ0
  have hQ0mem : Q0 ∈ C.actual _ _ :=
    C.smul_mem _ _ (inv_ne_zero hc) (C.comp_mem _ _ hK (C.tensor_mem _ _ (C.id_mem P) hM))
  have hQ0ι : Q0 * iota V (X ++ X') = siteKron V (siteKron (1 : SiteTensor L S X X) (iota V X')) := by
    rw [hQ0, t_smul_mul, t_assoc, hKι, t_mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      ← t_assoc, ← iota_nat, t_assoc, hMι, iota_mul]
  have hB : P ++ (X ++ (P ++ X')) = (P ++ X) ++ (P ++ X') := (List.append_assoc P X (P ++ X')).symm
  refine ⟨Q0.submatrix (cast (congrArg (WordSiteIdx S) hB.symm)) id,
    actual_cast (C := C) rfl hB Q0 hQ0mem, ?_⟩
  have hassoc := siteKron_assoc V (1 : SiteTensor L S X X) (iota V X')
  rw [← hQ0ι] at hassoc
  ext y x
  have e := congrFun (congrFun hassoc (cast (congrArg (WordSiteIdx S) hB.symm) y)) x
  rw [Matrix.submatrix_apply, reassoc_eq_cast, reassoc_eq_cast, cast_cast, cast_eq] at e
  exact e

/-- Right multiplication by the pin map, as a linear map. -/
def mulIota (V : SiteTensor L S [] P) (X Y : List (Fin S.types)) :
    SiteTensor L S (P ++ X) Y →ₗ[L.K] SiteTensor L S X Y where
  toFun h := h * iota V X
  map_add' a b := Matrix.add_mul a b (iota V X)
  map_smul' c a := Matrix.smul_mul c a (iota V X)

/-- **The pinned collection** `C[V]`: the tensors `h ι_X` with `h` actual. -/
def pinned (C : ActualCollection L S conj) (hV : PinData C P V) : ActualCollection L S conj where
  actual X Y := {g | ∃ h ∈ C.actual (P ++ X) Y, g = h * iota V X}
  conj_embedding := C.conj_embedding
  id_mem X := mem_pinned_of_mem hV (C.id_mem X)
  comp_mem {X Y Z} f g := by
    rintro ⟨h, hh, rfl⟩ ⟨h', hh', rfl⟩
    obtain ⟨K, hK, c, hc, hKι⟩ := hV.copy X
    refine ⟨c⁻¹ • (h' * siteKron (1 : SiteTensor L S P P) h * K),
      C.smul_mem _ _ (inv_ne_zero hc)
        (C.comp_mem _ _ hK (C.comp_mem _ _ (C.tensor_mem _ _ (C.id_mem P) hh) hh')), ?_⟩
    rw [t_smul_mul, t_assoc (h' * _) K, hKι, t_mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      ← t_assoc (h' * siteKron _ h), t_assoc h' (siteKron _ h), ← iota_nat]
    simp only [t_assoc]
  tensor_mem {X Y X' Y'} f g := by
    rintro ⟨h, hh, rfl⟩ ⟨h', hh', rfl⟩
    obtain ⟨Q, hQ, hQι⟩ := kron_iota hV X X'
    refine ⟨siteKron h h' * Q, C.comp_mem _ _ hQ (C.tensor_mem _ _ hh hh'), ?_⟩
    rw [← siteKron_mul_siteKron, hQι, t_assoc]
  adj_mem {X Y} f := by
    rintro ⟨h, hh, rfl⟩
    obtain ⟨E, hE, c, hc, hEι⟩ := hV.pair X
    refine ⟨c⁻¹ • (E * siteKron (1 : SiteTensor L S P P) (siteAdj conj h)),
      C.smul_mem _ _ (inv_ne_zero hc)
        (C.comp_mem _ _ (C.tensor_mem _ _ (C.id_mem P) (C.adj_mem _ hh)) hE), ?_⟩
    have hadj : siteAdj conj (iota V X) = c⁻¹ • (E * iota V (P ++ X)) := by
      rw [hEι, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [siteAdj_mul, hadj, t_smul_mul, t_smul_mul, t_assoc, t_assoc, iota_nat]
  smul_mem {X Y} c f hc := by
    rintro ⟨h, hh, rfl⟩
    exact ⟨c • h, C.smul_mem _ _ hc hh, (t_smul_mul c h (iota V X)).symm⟩
  swap_mem t t' := mem_pinned_of_mem hV (C.swap_mem t t')
  mul_mem t := mem_pinned_of_mem hV (C.mul_mem t)
  unit_mem t := mem_pinned_of_mem hV (C.unit_mem t)
  trace_mem t := mem_pinned_of_mem hV (C.trace_mem t)
  even {X Y} f := by
    rintro ⟨h, hh, rfl⟩
    have e1 := iota_even hV.even X
    have e2 := C.even h hh
    exact (Matrix.mul_assoc _ _ _).trans ((congrArg (fun A : SiteTensor L S X (P ++ X) => h * A) e1).trans
      ((Matrix.mul_assoc _ _ _).symm.trans ((congrArg (fun A : SiteTensor L S (P ++ X) Y => A * iota V X) e2).trans
        (Matrix.mul_assoc _ _ _))))
  finite X Y := by
    have hfin := C.finite (P ++ X) Y
    have himg : (Submodule.map (mulIota V X Y) ''
        (SymPlGH.projectiveRay L.K '' C.actual (P ++ X) Y)).Finite :=
      Set.Finite.image _ (by convert hfin)
    refine himg.subset ?_
    rintro _ ⟨M, ⟨h, hh, rfl⟩, rfl⟩
    refine ⟨SymPlGH.projectiveRay L.K h, ⟨h, hh, rfl⟩, ?_⟩
    simp only [SymPlGH.projectiveRay, Submodule.map_span, Set.image_singleton]
    rfl

/-- Actual maps are actual in the pinned collection. -/
theorem pinned_of_mem (hV : PinData C P V) {X Y : List (Fin S.types)} {f : SiteTensor L S X Y}
    (hf : f ∈ C.actual X Y) : f ∈ (pinned C hV).actual X Y :=
  mem_pinned_of_mem hV hf

/-! ### Building pins one site at a time -/

section Build

variable {X Y Z X' Y' Z' : List (Fin S.types)}

/-- The adjoint of a site Kronecker product is the site Kronecker product of the adjoints. -/
theorem siteAdj_siteKron (A : SiteTensor L S X Y) (B : SiteTensor L S X' Y') :
    siteAdj conj (siteKron A B) = siteKron (siteAdj conj A) (siteAdj conj B) := by
  ext y x
  change conj (A _ _ * B _ _) = conj (A _ _) * conj (B _ _)
  rw [map_mul]

/-- The adjoint of the identity is the identity. -/
theorem siteAdj_one : siteAdj conj (1 : SiteTensor L S X X) = 1 := by
  ext y x
  change conj ((1 : SiteTensor L S X X) x y) = (1 : SiteTensor L S X X) y x
  by_cases h : x = y
  · subst h; simp
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), map_zero]

/-- The site Kronecker product of identities is the identity. -/
theorem siteKron_one_one : siteKron (1 : SiteTensor L S X X) (1 : SiteTensor L S Y Y) = 1 := by
  ext y x
  change (1 : SiteTensor L S X X) (siteAppendEquiv S X Y y).1 (siteAppendEquiv S X Y x).1 *
    (1 : SiteTensor L S Y Y) (siteAppendEquiv S X Y y).2 (siteAppendEquiv S X Y x).2 = _
  by_cases h : y = x
  · subst h; simp
  · have h' : siteAppendEquiv S X Y y ≠ siteAppendEquiv S X Y x := fun e => h ((siteAppendEquiv S X Y).injective e)
    rw [Matrix.one_apply_ne h]
    by_cases h1 : (siteAppendEquiv S X Y y).1 = (siteAppendEquiv S X Y x).1
    · rw [Matrix.one_apply_ne (fun h2 => h' (Prod.ext h1 h2)), mul_zero]
    · rw [Matrix.one_apply_ne h1, zero_mul]

/-- Associativity of the tensor product when the first factor is a vector of one site. -/
theorem kron_assoc_single {t : Fin S.types} (A : SiteTensor L S [] [t]) (B : SiteTensor L S Y Y')
    (C' : SiteTensor L S Z Z') :
    siteKron (siteKron A B) C' = siteKron A (siteKron B C') := by
  have h := siteKron_assoc A B C'
  have e1 : reassoc (S := S) [t] Y' Z' = id := funext fun w => (reassoc_eq_cast _ _ _ w).trans (cast_eq _ _)
  have e2 : reassoc (S := S) [] Y Z = id := funext fun w => (reassoc_eq_cast _ _ _ w).trans (cast_eq _ _)
  rw [e1, e2, Matrix.submatrix_id_id] at h
  exact h

/-- The pin inclusion of `r ⊗ V` is the pin inclusion of `r` after the pin inclusion of `V`. -/
theorem iota_cons {t : Fin S.types} {P : List (Fin S.types)} (r : SiteTensor L S [] [t])
    (V : SiteTensor L S [] P) (X : List (Fin S.types)) :
    iota (P := t :: P) (siteKron r V) X = iota r (P ++ X) * iota V X := by
  rw [iota_mul]
  exact kron_assoc_single r V (1 : SiteTensor L S X X)

end Build

/-- The empty pin. -/
theorem pinData_nil (C : ActualCollection L S conj) : PinData C [] (1 : SiteTensor L S [] []) where
  even y _ := rfl
  copy X := ⟨(1 : SiteTensor L S X X), C.id_mem X, 1, one_ne_zero, by
    simp only [iota, siteKron_nil_left, one_smul]⟩
  count X := ⟨(1 : SiteTensor L S X X), C.id_mem X, 1, one_ne_zero, by
    simp only [iota, siteKron_nil_left, one_smul]
    exact Matrix.one_mul _⟩
  pair X := ⟨(1 : SiteTensor L S X X), C.id_mem X, 1, one_ne_zero, by
    simp only [iota, siteKron_nil_left, one_smul, siteAdj_one]
    exact Matrix.one_mul _⟩
  move X W := ⟨(1 : SiteTensor L S (X ++ W) (X ++ W)), C.id_mem _, by
    simp only [iota, siteKron_nil_left, siteKron_one_one]
    exact Matrix.one_mul _⟩

/-- **Adding one pin site**: pin data for `r` and for `V` give pin data for `r ⊗ V`. -/
theorem pinData_cons {C : ActualCollection L S conj} {t : Fin S.types} {P : List (Fin S.types)}
    {r : SiteTensor L S [] [t]} {V : SiteTensor L S [] P} (hr : PinData C [t] r) (hV : PinData C P V) :
    PinData C (t :: P) (siteKron r V) where
  even y hy := by
    have h1 : r (y.1, ()) () ≠ 0 := fun h0 => hy (by
      change r (y.1, ()) () * V y.2 () = 0
      rw [h0, zero_mul])
    have h2 : V y.2 () ≠ 0 := fun h0 => hy (by
      change r (y.1, ()) () * V y.2 () = 0
      rw [h0, mul_zero])
    have e1 := hr.even _ h1
    change siteParity S y.1 + wordParity S (w := []) () = 0 at e1
    change siteParity S y.1 + wordParity S y.2 = 0
    rw [hV.even _ h2]
    simpa [wordParity] using e1
  copy X := by
    obtain ⟨Kr, hKr, cr, hcr, hKrι⟩ := hr.copy (P ++ X)
    obtain ⟨KV, hKV, cV, hcV, hKVι⟩ := hV.copy X
    obtain ⟨M, hM, hMι⟩ := hr.move P (P ++ X)
    refine ⟨siteKron (1 : SiteTensor L S [t] [t]) M *
        siteKron (1 : SiteTensor L S [t] [t]) (siteKron (1 : SiteTensor L S [t] [t]) KV) * Kr,
      C.comp_mem _ _ hKr (C.comp_mem _ _ (C.tensor_mem (1 : SiteTensor L S [t] [t]) _ (C.id_mem [t]) (C.tensor_mem (1 : SiteTensor L S [t] [t]) _ (C.id_mem [t]) hKV))
        (C.tensor_mem (1 : SiteTensor L S [t] [t]) _ (C.id_mem [t]) hM)), cr * cV, mul_ne_zero hcr hcV, ?_⟩
    rw [iota_cons, iota_cons]
    calc siteKron (1 : SiteTensor L S [t] [t]) M *
          siteKron (1 : SiteTensor L S [t] [t]) (siteKron (1 : SiteTensor L S [t] [t]) KV) * Kr *
          (iota r (P ++ X) * iota V X)
        = siteKron (1 : SiteTensor L S [t] [t]) M *
          (siteKron (1 : SiteTensor L S [t] [t]) (siteKron (1 : SiteTensor L S [t] [t]) KV) *
            (Kr * iota r (P ++ X))) * iota V X := by simp only [t_assoc]
      _ = cr • (siteKron (1 : SiteTensor L S [t] [t]) M *
          (iota r ([t] ++ (P ++ (P ++ X))) * (iota r (P ++ (P ++ X)) * (KV * iota V X)))) := by
            rw [hKrι]
            simp only [t_mul_smul, t_smul_mul]
            congr 1
            simp only [t_assoc, kron_iota_assoc]
      _ = (cr * cV) • (siteKron (1 : SiteTensor L S [t] [t]) M * iota r ([t] ++ (P ++ (P ++ X))) *
          iota r (P ++ (P ++ X)) * iota V (P ++ X) * iota V X) := by
            rw [hKVι, t_mul_smul, t_mul_smul, t_mul_smul, smul_smul]
            simp only [t_assoc]
      _ = (cr * cV) • (iota r (P ++ ([t] ++ (P ++ X))) * (M * iota r (P ++ (P ++ X))) *
          iota V (P ++ X) * iota V X) := by
            rw [← iota_nat]
            simp only [t_assoc]
      _ = (cr * cV) • (iota r (P ++ ([t] ++ (P ++ X))) * iota V ([t] ++ (P ++ X)) *
          (iota r (P ++ X) * iota V X)) := by
            rw [hMι, t_assoc _ (siteKron _ _), ← iota_nat]
            simp only [t_assoc]
  count X := by
    obtain ⟨Tr, hTr, cr, hcr, hTrι⟩ := hr.count (P ++ X)
    obtain ⟨TV, hTV, cV, hcV, hTVι⟩ := hV.count X
    refine ⟨TV * Tr, C.comp_mem _ _ hTr hTV, cr * cV, mul_ne_zero hcr hcV, ?_⟩
    rw [iota_cons, t_assoc, ← t_assoc Tr, hTrι, t_smul_mul, t_one_mul, t_mul_smul, hTVι, smul_smul]
  pair X := by
    obtain ⟨Er, hEr, cr, hcr, hErι⟩ := hr.pair X
    obtain ⟨EV, hEV, cV, hcV, hEVι⟩ := hV.pair X
    obtain ⟨M, hM, hMι⟩ := hV.move [t] (P ++ X)
    refine ⟨Er * siteKron (1 : SiteTensor L S [t] [t]) (siteKron (1 : SiteTensor L S [t] [t]) EV) *
        siteKron (1 : SiteTensor L S [t] [t]) M,
      C.comp_mem _ _ (C.tensor_mem (1 : SiteTensor L S [t] [t]) _ (C.id_mem [t]) hM)
        (C.comp_mem _ _ (C.tensor_mem (1 : SiteTensor L S [t] [t]) _ (C.id_mem [t]) (C.tensor_mem (1 : SiteTensor L S [t] [t]) _ (C.id_mem [t]) hEV)) hEr),
      cr * cV, mul_ne_zero hcr hcV, ?_⟩
    rw [iota_cons, iota_cons]
    calc Er * siteKron (1 : SiteTensor L S [t] [t]) (siteKron (1 : SiteTensor L S [t] [t]) EV) *
          siteKron (1 : SiteTensor L S [t] [t]) M *
          (iota r (P ++ ([t] ++ (P ++ X))) * iota V ([t] ++ (P ++ X)))
        = Er * siteKron (1 : SiteTensor L S [t] [t]) (siteKron (1 : SiteTensor L S [t] [t]) EV) *
          (iota r ([t] ++ (P ++ (P ++ X))) * (M * iota V ([t] ++ (P ++ X)))) := by
            rw [t_assoc _ (siteKron _ M), ← t_assoc (siteKron _ M), ← iota_nat]
            simp only [t_assoc]
      _ = Er * (siteKron (1 : SiteTensor L S [t] [t]) (siteKron (1 : SiteTensor L S [t] [t]) EV) *
          siteKron (1 : SiteTensor L S [t] [t]) (siteKron (1 : SiteTensor L S [t] [t]) (iota V (P ++ X))))
          * iota r ([t] ++ (P ++ X)) := by
            rw [hMι, iota_nat]
            simp only [t_assoc]
      _ = cV • (Er * (siteKron (1 : SiteTensor L S [t] [t])
          (siteKron (1 : SiteTensor L S [t] [t]) (siteAdj conj (iota V X))) * iota r ([t] ++ (P ++ X)))) := by
            rw [siteKron_mul_siteKron, siteKron_mul_siteKron, hEVι]
            simp only [Matrix.one_mul]
            have e : ∀ (A : SiteTensor L S (P ++ X) X),
                siteKron (1 : SiteTensor L S [t] [t]) (siteKron (1 : SiteTensor L S [t] [t]) (cV • A)) =
                  cV • siteKron (1 : SiteTensor L S [t] [t]) (siteKron (1 : SiteTensor L S [t] [t]) A) := by
              intro A
              ext y x
              change (1 : SiteTensor L S [t] [t]) _ _ * ((1 : SiteTensor L S [t] [t]) _ _ * (cV * A _ _)) =
                cV * ((1 : SiteTensor L S [t] [t]) _ _ * ((1 : SiteTensor L S [t] [t]) _ _ * A _ _))
              ring
            rw [e, t_mul_smul, t_smul_mul, t_assoc]
      _ = (cr * cV) • siteAdj conj (iota r (P ++ X) * iota V X) := by
            rw [← iota_nat, ← t_assoc, hErι, t_smul_mul, smul_smul, mul_comm cV cr,
              iota_nat r (iota V X), siteAdj_mul, siteAdj_siteKron, siteAdj_one]
  move X W := by
    obtain ⟨Mr, hMr, hMrι⟩ := hr.move X (P ++ W)
    obtain ⟨MV, hMV, hMVι⟩ := hV.move X W
    refine ⟨Mr * siteKron (1 : SiteTensor L S [t] [t]) MV,
      C.comp_mem _ _ (C.tensor_mem (1 : SiteTensor L S [t] [t]) _ (C.id_mem [t]) hMV) hMr, ?_⟩
    rw [iota_cons, iota_cons]
    calc Mr * siteKron (1 : SiteTensor L S [t] [t]) MV * (iota r (P ++ (X ++ W)) * iota V (X ++ W))
        = (Mr * iota r (X ++ (P ++ W))) * (MV * iota V (X ++ W)) := by
          simp only [t_assoc, kron_iota_assoc]
      _ = siteKron (1 : SiteTensor L S X X) (iota r (P ++ W) * iota V W) := by
          rw [hMrι, hMVι, siteKron_mul_siteKron, t_one_mul]

end Pins

end SymPlGH.Evaluation.Odd.Overlap
