module

public import SymPlGH.Paper.Section15PiecesT2_1572Coords

/-!
# Lemma 15.76 (T3): the matrix at a cut of an inserted map, in signed coordinates

For a calculus `K` at a cut with signed coordinates `ω` (Theorem 13.32), objects `U₁`, `U_I`, `U₂`, a map `a` of the
calculus from `I₀` into `U_I` (at the printed family: the vector of `E_arc` from the unit, in the coordinates carried
along `T₁`) and a map `x` into `U₁ ⊗ (I₀ ⊗ U₂)` (the vector of `X`):

* `insMapC a`: **the insertion** `1_{U₁} ⊗ a ⊗ 1_{U₂}` of `a` at the junction of `U₁` and `U₂`;
* `omega_insMapC`: its matrix is `1 ⊗ ω(a) ⊗ 1`, through the splittings;
* `signedInsert Φ Ω`: **`Φ ⊗ Ω` carried to the order of the points by the signed exchange** of `S_{U_I}` past
  `S_{U₁}`: the entry at `s₁ ⊗ s_I ⊗ s₂` is `(-1)^{|s_I||s₁|} ∑_{t} Φ(s_I, t) Ω(s₁ ⊗ t ⊗ s₂)`;
* `omega_insert`, `omega_insert_signed`: **the matrix of `ϰ (1 ⊗ a ⊗ 1) x` is `ϰ` times `ω(a) ⊗ ω(x)`, carried to the
  order of the points by the signed exchanges** (Lemma 15.76), `ω(a)` being even and `S_{I₀}` even.

Paper: Lemma 15.76 (T3); Lemma 15.75 (T2e); Theorem 13.32.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

universe u

open Matrix
open scoped Kronecker BigOperators

variable {F : MatFrame.{u}} {K : CutCalc F}

/-- **The insertion of a map `a : I₀ → U_I` at the junction of `U₁` and `U₂`**: `1_{U₁} ⊗ (a ⊗ 1_{U₂})`, from
`U₁ ⊗ (I₀ ⊗ U₂)` to `U₁ ⊗ (U_I ⊗ U₂)`. -/
def insMapC (K : CutCalc F) (U₁ I₀ UI U₂ : F.Obj) (a : Matrix (F.L UI) (F.L I₀) ℂ) :
    Matrix (F.L (F.prod U₁ (F.prod UI U₂))) (F.L (F.prod U₁ (F.prod I₀ U₂))) ℂ :=
  F.prodMap (K.idm U₁) (F.prodMap a (K.idm U₂))

/-- **`Φ ⊗ Ω` carried to the order of the points by the signed exchange** of `S_{U_I}` past `S_{U₁}`: the entry at
`s₁ ⊗ s_I ⊗ s₂` (through the splittings) is `(-1)^{|s_I||s₁|} ∑_{t ∈ S_{I₀}} Φ(s_I, t) Ω(s₁ ⊗ t ⊗ s₂)`. -/
def signedInsert (ω : CutSignedCoords K) {I : F.Obj} (U₁ I₀ UI U₂ : F.Obj) (Φ : Matrix (ω.S UI) (ω.S I₀) ℂ)
    (Ω : Matrix (ω.S (F.prod U₁ (F.prod I₀ U₂))) (ω.S I) ℂ) :
    Matrix (ω.S (F.prod U₁ (F.prod UI U₂))) (ω.S I) ℂ :=
  Matrix.of fun r c =>
    (-1 : ℂ) ^ (ω.par UI (ω.split UI U₂ (ω.split U₁ _ r).2).1 * ω.par U₁ (ω.split U₁ _ r).1).val *
      ∑ t, Φ (ω.split UI U₂ (ω.split U₁ _ r).2).1 t *
        Ω ((ω.split U₁ (F.prod I₀ U₂)).symm ((ω.split U₁ _ r).1,
          (ω.split I₀ U₂).symm (t, (ω.split UI U₂ (ω.split U₁ _ r).2).2))) c

variable (ω : CutSignedCoords K)

/-- **The matrix of the insertion** `1 ⊗ a ⊗ 1` is `1 ⊗ ω(a) ⊗ 1`, through the splittings, when the identities of the
calculus are maps and the products of maps are maps. -/
theorem omega_insMapC (hid : ∀ X, K.idm X ∈ K.maps X X)
    (hprod : ∀ {X X' Y Y' : F.Obj} (f : Matrix (F.L X') (F.L X) ℂ) (g : Matrix (F.L Y') (F.L Y) ℂ),
      f ∈ K.maps X X' → g ∈ K.maps Y Y' → F.prodMap f g ∈ K.maps (F.prod X Y) (F.prod X' Y'))
    {U₁ I₀ UI U₂ : F.Obj} {a : Matrix (F.L UI) (F.L I₀) ℂ} (ha : a ∈ K.maps I₀ UI) :
    ω.ω _ _ (insMapC K U₁ I₀ UI U₂ a) =
      ((1 : Matrix (ω.S U₁) (ω.S U₁) ℂ) ⊗ₖ
          ((ω.ω I₀ UI a ⊗ₖ (1 : Matrix (ω.S U₂) (ω.S U₂) ℂ)).submatrix (ω.split UI U₂) (ω.split I₀ U₂))).submatrix
        (ω.split U₁ (F.prod UI U₂)) (ω.split U₁ (F.prod I₀ U₂)) := by
  unfold insMapC
  rw [ω.prod _ _ (hid U₁) (hprod _ _ ha (hid U₂)), ω.id, ω.prod _ _ ha (hid U₂), ω.id]

/-- The insertion of a map is a map of the calculus. -/
theorem insMapC_mem (hid : ∀ X, K.idm X ∈ K.maps X X)
    (hprod : ∀ {X X' Y Y' : F.Obj} (f : Matrix (F.L X') (F.L X) ℂ) (g : Matrix (F.L Y') (F.L Y) ℂ),
      f ∈ K.maps X X' → g ∈ K.maps Y Y' → F.prodMap f g ∈ K.maps (F.prod X Y) (F.prod X' Y'))
    {U₁ I₀ UI U₂ : F.Obj} {a : Matrix (F.L UI) (F.L I₀) ℂ} (ha : a ∈ K.maps I₀ UI) :
    insMapC K U₁ I₀ UI U₂ a ∈ K.maps _ _ :=
  hprod _ _ (hid U₁) (hprod _ _ ha (hid U₂))

/-- **The matrix of `ϰ (1 ⊗ a ⊗ 1) x`** is `ϰ (1 ⊗ ω(a) ⊗ 1) ω(x)`. -/
theorem omega_insert (hid : ∀ X, K.idm X ∈ K.maps X X)
    (hprod : ∀ {X X' Y Y' : F.Obj} (f : Matrix (F.L X') (F.L X) ℂ) (g : Matrix (F.L Y') (F.L Y) ℂ),
      f ∈ K.maps X X' → g ∈ K.maps Y Y' → F.prodMap f g ∈ K.maps (F.prod X Y) (F.prod X' Y'))
    {I U₁ I₀ UI U₂ : F.Obj} {a : Matrix (F.L UI) (F.L I₀) ℂ} (ha : a ∈ K.maps I₀ UI)
    {x : Matrix (F.L (F.prod U₁ (F.prod I₀ U₂))) (F.L I) ℂ} (hx : x ∈ K.maps I _) (κ : ℂ) :
    ω.ω I _ (κ • (insMapC K U₁ I₀ UI U₂ a * x)) =
      κ • (((1 : Matrix (ω.S U₁) (ω.S U₁) ℂ) ⊗ₖ
          ((ω.ω I₀ UI a ⊗ₖ (1 : Matrix (ω.S U₂) (ω.S U₂) ℂ)).submatrix (ω.split UI U₂) (ω.split I₀ U₂))).submatrix
        (ω.split U₁ (F.prod UI U₂)) (ω.split U₁ (F.prod I₀ U₂)) * ω.ω I _ x) := by
  rw [LinearMap.map_smul, ω.comp _ _ hx (insMapC_mem hid hprod ha), omega_insMapC ω hid hprod ha]

/-- An even matrix from an even space vanishes at odd rows. -/
theorem even_entry_eq_zero {X X' : F.Obj} {f : Matrix (F.L X') (F.L X) ℂ} (hf : f ∈ K.maps X X')
    (hX : ∀ t, ω.par X t = 0) (s : ω.S X') (t : ω.S X) (hs : ω.par X' s ≠ 0) : ω.ω X X' f s t = 0 := by
  have h := congrFun (congrFun (ω.even f hf) s) t
  simp only [parityOpS, Matrix.mul_diagonal, Matrix.diagonal_mul, hX t, ZMod.val_zero, pow_zero, mul_one] at h
  have h1 : ω.par X' s = 1 := by
    have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact this _ hs
  rw [h1, ZMod.val_one, pow_one] at h
  have h2 : (2 : ℂ) * ω.ω X X' f s t = 0 := by linear_combination h
  simpa using h2

/-- **The unit is even**: an object `I` whose space splits as `S_I ≃ S_I × S_I`, the parities adding (at the
printed family the empty word, `S_{[] ++ []} = S_{[]}`), has a space with at most one point, of parity zero. -/
theorem par_eq_zero_of_split {I : F.Obj} (e : ω.S I ≃ ω.S I × ω.S I)
    (hpar : ∀ s, ω.par I s = ω.par I (e s).1 + ω.par I (e s).2) (t : ω.S I) : ω.par I t = 0 := by
  have hc : Fintype.card (ω.S I) = Fintype.card (ω.S I) * Fintype.card (ω.S I) := by
    have h := Fintype.card_congr e
    rwa [Fintype.card_prod] at h
  have hle : Fintype.card (ω.S I) ≤ 1 := by
    rcases Nat.lt_or_ge (Fintype.card (ω.S I)) 2 with h | h
    · omega
    · nlinarith
  have hs : Subsingleton (ω.S I) := Fintype.card_le_one_iff_subsingleton.mp hle
  have h1 : (e t).1 = t := Subsingleton.elim _ _
  have h2 : (e t).2 = t := Subsingleton.elim _ _
  have h := hpar t
  rw [h1, h2] at h
  have : ∀ z : ZMod 2, z = z + z → z = 0 := by decide
  exact this _ h

/-- **The matrix of an inserted map** (Lemma 15.76): for a map `a` of the calculus from an even object `I₀` into
`U_I` and a map `x` into `U₁ ⊗ (I₀ ⊗ U₂)`, the matrix of `ϰ (1 ⊗ a ⊗ 1) x` is `ϰ` times `ω(a) ⊗ ω(x)`, carried to the
order of the points by the signed exchange of `S_{U_I}` past `S_{U₁}`. -/
theorem omega_insert_signed (hid : ∀ X, K.idm X ∈ K.maps X X)
    (hprod : ∀ {X X' Y Y' : F.Obj} (f : Matrix (F.L X') (F.L X) ℂ) (g : Matrix (F.L Y') (F.L Y) ℂ),
      f ∈ K.maps X X' → g ∈ K.maps Y Y' → F.prodMap f g ∈ K.maps (F.prod X Y) (F.prod X' Y'))
    {I U₁ I₀ UI U₂ : F.Obj} (hI₀ : ∀ t, ω.par I₀ t = 0) {a : Matrix (F.L UI) (F.L I₀) ℂ} (ha : a ∈ K.maps I₀ UI)
    {x : Matrix (F.L (F.prod U₁ (F.prod I₀ U₂))) (F.L I) ℂ} (hx : x ∈ K.maps I _) (κ : ℂ) :
    ω.ω I _ (κ • (insMapC K U₁ I₀ UI U₂ a * x)) =
      κ • signedInsert ω U₁ I₀ UI U₂ (ω.ω I₀ UI a) (ω.ω I _ x) := by
  rw [omega_insert ω hid hprod ha hx κ]
  congr 1
  ext r c
  rw [Matrix.mul_apply, ← (ω.split U₁ (F.prod I₀ U₂)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, signedInsert, Matrix.of_apply]
  rw [← (ω.split I₀ U₂).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  by_cases hs : ω.par UI (ω.split UI U₂ (ω.split U₁ _ r).2).1 = 0
  · rw [hs, zero_mul, ZMod.val_zero, pow_zero, one_mul]
  · simp only [even_entry_eq_zero ω ha hI₀ _ _ hs, zero_mul, Finset.sum_const_zero, mul_zero]

/-- **The inserted operator** `J X J^*`, `J = 1 ⊗ a ⊗ 1`: its matrix is `ω(J) ω(X) ω(J)^*`, when the composites and
the adjoints of maps are maps. -/
theorem omega_conj_insMapC (hid : ∀ X, K.idm X ∈ K.maps X X)
    (hprod : ∀ {X X' Y Y' : F.Obj} (f : Matrix (F.L X') (F.L X) ℂ) (g : Matrix (F.L Y') (F.L Y) ℂ),
      f ∈ K.maps X X' → g ∈ K.maps Y Y' → F.prodMap f g ∈ K.maps (F.prod X Y) (F.prod X' Y'))
    (hcomp : ∀ {X X' X'' : F.Obj} (f : Matrix (F.L X') (F.L X) ℂ) (g : Matrix (F.L X'') (F.L X') ℂ),
      f ∈ K.maps X X' → g ∈ K.maps X' X'' → g * f ∈ K.maps X X'')
    (hadj : ∀ {X X' : F.Obj} (f : Matrix (F.L X') (F.L X) ℂ), f ∈ K.maps X X' → fᴴ ∈ K.maps X' X)
    {U₁ I₀ UI U₂ : F.Obj} {a : Matrix (F.L UI) (F.L I₀) ℂ} (ha : a ∈ K.maps I₀ UI)
    {X : Matrix (F.L (F.prod U₁ (F.prod I₀ U₂))) (F.L (F.prod U₁ (F.prod I₀ U₂))) ℂ} (hX : X ∈ K.maps _ _) :
    ω.ω _ _ (insMapC K U₁ I₀ UI U₂ a * X * (insMapC K U₁ I₀ UI U₂ a)ᴴ) =
      ω.ω _ _ (insMapC K U₁ I₀ UI U₂ a) * ω.ω _ _ X * (ω.ω _ _ (insMapC K U₁ I₀ UI U₂ a))ᴴ := by
  have hJ := insMapC_mem hid hprod ha (U₁ := U₁) (U₂ := U₂)
  rw [ω.comp _ _ (hadj _ hJ) (hcomp _ _ hX hJ), ω.comp _ _ hX hJ, ω.adj _ hJ]

/-- **The Gram law of an arc in signed coordinates**: if `a^* a = ϰ 1_{I₀}`, then `ω(a)^* ω(a) = ϰ`. -/
theorem omega_arcGram {I₀ UI : F.Obj} {a : Matrix (F.L UI) (F.L I₀) ℂ} (ha : a ∈ K.maps I₀ UI)
    (hadj : aᴴ ∈ K.maps UI I₀) {κ : ℂ} (haa : aᴴ * a = κ • K.idm I₀) :
    (ω.ω I₀ UI a)ᴴ * ω.ω I₀ UI a = κ • (1 : Matrix (ω.S I₀) (ω.S I₀) ℂ) := by
  rw [← ω.adj _ ha, ← ω.comp _ _ ha hadj, haa, LinearMap.map_smul, ω.id]

/-- **The projection of an arc in signed coordinates**: the matrix of `E = ϰ⁻¹ a a^*` is `ϰ⁻¹ ω(a) ω(a)^*`, a
projection when `a^* a = ϰ 1_{I₀}`, `ϰ ≠ 0`. -/
theorem omega_arcProj {I₀ UI : F.Obj} {a : Matrix (F.L UI) (F.L I₀) ℂ} (ha : a ∈ K.maps I₀ UI)
    (hadj : aᴴ ∈ K.maps UI I₀) (κ : ℂ) :
    ω.ω UI UI (κ⁻¹ • (a * aᴴ)) = κ⁻¹ • (ω.ω I₀ UI a * (ω.ω I₀ UI a)ᴴ) := by
  rw [LinearMap.map_smul, ω.comp _ _ hadj ha, ω.adj _ ha]

theorem omega_arcProj_mul_self {I₀ UI : F.Obj} {a : Matrix (F.L UI) (F.L I₀) ℂ} (ha : a ∈ K.maps I₀ UI)
    (hadj : aᴴ ∈ K.maps UI I₀) {κ : ℂ} (hκ : κ ≠ 0) (haa : aᴴ * a = κ • K.idm I₀) :
    ω.ω UI UI (κ⁻¹ • (a * aᴴ)) * ω.ω UI UI (κ⁻¹ • (a * aᴴ)) = ω.ω UI UI (κ⁻¹ • (a * aᴴ)) := by
  rw [omega_arcProj ω ha hadj κ, smul_mul_smul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc (ω.ω I₀ UI a)ᴴ,
    omega_arcGram ω ha hadj haa, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
  congr 1
  field_simp

/-- **Signed coordinates along an equality of objects**: the matrix of a map read along equalities `X = X′`,
`Y = Y′` of its objects is its matrix, read along the same equalities. -/
theorem omega_cast {X X' Y Y' : F.Obj} (hX : X = X') (hY : Y = Y') (f : Matrix (F.L Y) (F.L X) ℂ) :
    ω.ω X' Y' (f.submatrix (Equiv.cast (congrArg F.L hY.symm)) (Equiv.cast (congrArg F.L hX.symm))) =
      (ω.ω X Y f).submatrix (Equiv.cast (congrArg ω.S hY.symm)) (Equiv.cast (congrArg ω.S hX.symm)) := by
  subst hX hY
  rfl

/-- The maps of a calculus along an equality of objects. -/
theorem maps_cast {X X' Y Y' : F.Obj} (hX : X = X') (hY : Y = Y') {f : Matrix (F.L Y) (F.L X) ℂ}
    (hf : f ∈ K.maps X Y) :
    f.submatrix (Equiv.cast (congrArg F.L hY.symm)) (Equiv.cast (congrArg F.L hX.symm)) ∈ K.maps X' Y' := by
  subst hX hY
  exact hf

end SymPlGH.Paper.Section15Steps
