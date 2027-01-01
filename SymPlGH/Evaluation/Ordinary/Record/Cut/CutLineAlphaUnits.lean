module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineAlphaAlg
public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitImplCoeffs

/-!
# The implementer of the neutral isomorphism of a field line at a label

See Lemma 17.19.

The closed scalars of a reading need not be numbers: at the pointed cut category they are the functions on the orbit.
A state in the range of the projection onto orthonormal points is a combination of the points with closed scalars as
coefficients, hence of matrix units with coordinates inverse to those of the points (`expand_of_range`,
`stateCoeff`). A map of the states that preserves the range, is additive, multiplicative, unital, preserves the
involution, is semilinear over the closed scalars and has a right inverse preserving the range has coefficients on
the matrix units (`autCoeff`) satisfying the relations of a unital system of matrix units closed under the adjoint,
with a left inverse (`autCoeff_mul`, `autCoeff_sum`, `autCoeff_star`, `autCoeff_inv`). Read at a label, through the
scalar a closed scalar acts by on the label from the left (`evL`), they are a coefficient system of an automorphism of
the blocks, with an implementer (`autImpl`, `autImpl_spec`). The neutral isomorphism of a field line is such a map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped BigOperators

universe u v

section Scalars

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

/-- **A closed scalar on the unit factor of a map out of the unit acts by precomposition.** -/
theorem comp_scalar_whiskerRight {X : Q} (w : 𝟙_ Q ⟶ 𝟙_ Q ⊗ X) (κ : 𝟙_ Q ⟶ 𝟙_ Q) :
    w ≫ (κ ▷ X) = κ ≫ w := by
  have hw : w = (w ≫ (λ_ X).hom) ≫ (λ_ X).inv := by simp
  rw [hw]
  generalize w ≫ (λ_ X).hom = y
  calc (y ≫ (λ_ X).inv) ≫ (κ ▷ X) = ((λ_ (𝟙_ Q)).inv ≫ (κ ▷ 𝟙_ Q)) ≫ (𝟙_ Q ◁ y) := by
        rw [leftUnitor_inv_naturality, Category.assoc, whisker_exchange, Category.assoc]
    _ = κ ≫ (y ≫ (λ_ X).inv) := by
        rw [unitors_inv_equal, ← rightUnitor_inv_naturality, ← unitors_inv_equal, Category.assoc,
          ← leftUnitor_inv_naturality]

/-- **Two closed scalars tensored together are their composite.** -/
theorem unit_scalar_tensor (κ κ' : 𝟙_ Q ⟶ 𝟙_ Q) :
    (λ_ (𝟙_ Q)).inv ≫ (κ ⊗ₘ κ') = (κ ≫ κ') ≫ (λ_ (𝟙_ Q)).inv := by
  rw [MonoidalCategory.tensorHom_def, ← Category.assoc, unitors_inv_equal, ← rightUnitor_inv_naturality,
    ← unitors_inv_equal,
    Category.assoc, ← leftUnitor_inv_naturality, Category.assoc]

end Scalars

section Evaluation

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] (d : MonoidalDagger Q) {Lab : Type} (Pl : PointedLabels d Lab)

/-- **The value of a closed scalar at a label**: the scalar by which it acts on the label from the left. -/
def evL (a : Lab) (κ : 𝟙_ Q ⟶ 𝟙_ Q) : ℂ :=
  Pl.coeff a ((λ_ (Pl.obj a)).inv ≫ (κ ▷ Pl.obj a) ≫ (λ_ (Pl.obj a)).hom)

/-- A scalar endomorphism of the unit acts on each object of the palette as `evL` times the
    identity. -/
theorem evL_spec (a : Lab) (κ : 𝟙_ Q ⟶ 𝟙_ Q) :
    (λ_ (Pl.obj a)).inv ≫ (κ ▷ Pl.obj a) ≫ (λ_ (Pl.obj a)).hom = evL d Pl a κ • 𝟙 _ :=
  Pl.coeff_spec a _

/-- `evL` is multiplicative. -/
theorem evL_comp (a : Lab) (κ κ' : 𝟙_ Q ⟶ 𝟙_ Q) : evL d Pl a (κ ≫ κ') = evL d Pl a κ * evL d Pl a κ' := by
  refine Pl.coeff_eq a ?_
  calc (λ_ (Pl.obj a)).inv ≫ ((κ ≫ κ') ▷ Pl.obj a) ≫ (λ_ (Pl.obj a)).hom
      = ((λ_ (Pl.obj a)).inv ≫ (κ ▷ Pl.obj a) ≫ (λ_ (Pl.obj a)).hom) ≫
          ((λ_ (Pl.obj a)).inv ≫ (κ' ▷ Pl.obj a) ≫ (λ_ (Pl.obj a)).hom) := by
        simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by
        rw [evL_spec, evL_spec, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]

/-- `evL` is additive. -/
theorem evL_add (a : Lab) (κ κ' : 𝟙_ Q ⟶ 𝟙_ Q) : evL d Pl a (κ + κ') = evL d Pl a κ + evL d Pl a κ' := by
  refine Pl.coeff_eq a ?_
  rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add, evL_spec, evL_spec,
    add_smul]

/-- `evL` sends the identity to `1`. -/
theorem evL_id (a : Lab) : evL d Pl a (𝟙 _) = 1 := by
  refine Pl.coeff_eq a ?_
  rw [id_whiskerRight, Category.id_comp, Iso.inv_hom_id, one_smul]

/-- `evL` sends zero to zero. -/
theorem evL_zero (a : Lab) : evL d Pl a 0 = 0 := by
  refine Pl.coeff_eq a ?_
  rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero, zero_smul]

/-- The value at a label as an additive map. -/
def evLAdd (a : Lab) : (𝟙_ Q ⟶ 𝟙_ Q) →+ ℂ where
  toFun := evL d Pl a
  map_zero' := evL_zero d Pl a
  map_add' := evL_add d Pl a

/-- `evL` sends adjoints to conjugates. -/
theorem evL_adjoint (a : Lab) (κ : 𝟙_ Q ⟶ 𝟙_ Q) : evL d Pl a (d.adjoint κ) = star (evL d Pl a κ) := by
  refine Pl.coeff_eq a ?_
  have hl : d.adjoint (λ_ (Pl.obj a)).inv = (λ_ (Pl.obj a)).hom := by
    rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  have h := congrArg d.adjoint (evL_spec d Pl a κ)
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_leftUnitor, d.adjoint_whiskerRight, hl,
    PointedLabels.adjoint_smul_id, Category.assoc] at h
  exact h

end Evaluation

section Coeffs

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))
  {k : ℕ} (u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))
  {T : Type} [Fintype T] [DecidableEq T] (cc : T → Fin k → ℂ) (D : Fin k → T → ℂ)

/-- **The coefficients of a state on the states with coordinates `cc`**, read through the inverse coordinates `D`:
closed scalars. -/
def stateCoeff (z : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) (t : T) :
    𝟙_ Q ⟶ 𝟙_ Q :=
  ∑ m, D m t • (z ≫ d.adjoint (u m))

/-- State coefficients of zero vanish. -/
theorem stateCoeff_zero (t : T) : stateCoeff R u D 0 t = 0 := by
  simp only [stateCoeff, Limits.zero_comp, smul_zero, Finset.sum_const_zero]

/-- State coefficients are linear over scalar endomorphisms of the unit. -/
theorem stateCoeff_scalar (κ : 𝟙_ Q ⟶ 𝟙_ Q)
    (z : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) (t : T) :
    stateCoeff R u D (κ ≫ z) t = κ ≫ stateCoeff R u D z t := by
  simp only [stateCoeff, Category.assoc, Preadditive.comp_sum, Linear.comp_smul]

/-- State coefficients are additive over finite sums. -/
theorem stateCoeff_sum {ι' : Type*} (s : Finset ι')
    (z : ι' → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))) (t : T) :
    stateCoeff R u D (∑ i ∈ s, z i) t = ∑ i ∈ s, stateCoeff R u D (z i) t := by
  simp only [stateCoeff, Preadditive.sum_comp, Finset.smul_sum]
  rw [Finset.sum_comm]

/-- State coefficients of a combination of matrix units. -/
theorem stateCoeff_comb (a : T → (𝟙_ Q ⟶ 𝟙_ Q))
    (z : T → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))) (t : T) :
    stateCoeff R u D (∑ v, a v ≫ z v) t = ∑ v, a v ≫ stateCoeff R u D (z v) t := by
  rw [stateCoeff_sum]
  exact Finset.sum_congr rfl fun v _ => stateCoeff_scalar R u D (a v) (z v) t

variable {R u}

/-- **The coefficients of a state with coordinates `cc t` are those of `t`**, for orthonormal points and coordinates
inverse on this side. -/
theorem stateCoeff_coord (horth : PointsOrth R u) (hMD : ∀ t w, ∑ m, cc t m * D m w = if t = w then 1 else 0)
    (t w : T) : stateCoeff R u D (coordPt u (cc t)) w = if t = w then 𝟙 _ else 0 := by
  simp only [stateCoeff, coordPt_comp_adjoint horth, smul_smul]
  rw [← Finset.sum_smul]
  simp_rw [_root_.mul_comm (D _ w)]
  rw [hMD t w]
  split_ifs
  · exact one_smul _ _
  · exact zero_smul _ _

/-- **A state in the range of the projection onto the points is the combination of the states with coordinates `cc`
by its coefficients**, for coordinates inverse on this side. -/
theorem expand_of_range (hDM : ∀ l m, ∑ t, D l t * cc t m = if l = m then 1 else 0)
    {z : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))} (hz : z ≫ pointsProj d u = z) :
    z = ∑ t, stateCoeff R u D z t ≫ coordPt u (cc t) := by
  have h : ∀ t, stateCoeff R u D z t ≫ coordPt u (cc t) =
      ∑ m, ∑ l, (D m t * cc t l) • ((z ≫ d.adjoint (u m)) ≫ u l) := by
    intro t
    simp only [stateCoeff, coordPt_apply, Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp,
      Linear.comp_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [_root_.mul_comm (cc t _)]
  simp only [h]
  rw [Finset.sum_comm]
  conv_rhs => arg 2; ext m; rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hDM, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv_lhs => rw [← hz]
  rw [pointsProj, Preadditive.comp_sum]
  simp only [Category.assoc]

end Coeffs

section States

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **A state followed by a left multiplication is the product.** -/
theorem comp_lmulA (a b : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) :
    b ≫ lmulA P words R a = prodStates P words R a b := by
  unfold lmulA prodStates
  rw [MonoidalCategory.tensorHom_def, ← Category.assoc b, leftUnitor_inv_naturality, Category.assoc,
    whisker_exchange_assoc]
  simp only [Category.assoc]

/-- **The product of combinations of states with closed scalars.** -/
theorem prodStates_comb {T : Type} [Fintype T] (a b : T → (𝟙_ Q ⟶ 𝟙_ Q))
    (x y : T → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))) :
    prodStates P words R (∑ v, a v ≫ x v) (∑ v, b v ≫ y v) =
      ∑ v, ∑ v', (a v ≫ b v') ≫ prodStates P words R (x v) (y v') := by
  unfold prodStates
  simp only [sum_tensor, tensor_sum, Preadditive.comp_sum, Preadditive.sum_comp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
  simp only [← tensorHom_comp_tensorHom, Category.assoc]
  rw [reassoc_of% (unit_scalar_tensor (a v) (b v'))]

/-- **The involution of a combination of states with closed scalars.** -/
theorem starState_comb {T : Type} [Fintype T] (a : T → (𝟙_ Q ⟶ 𝟙_ Q))
    (x : T → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))) :
    starState P words R (∑ v, a v ≫ x v) = ∑ v, d.adjoint (a v) ≫ starState P words R (x v) := by
  unfold starState
  rw [map_sum, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d.adjoint_comp, comp_whiskerRight]
  calc unitReadA P words R ≫ d.adjoint (mulReadA P words R) ≫
        ((d.adjoint (x v) ▷ _) ≫ (d.adjoint (a v) ▷ _)) ≫ (λ_ _).hom
      = ((unitReadA P words R ≫ d.adjoint (mulReadA P words R) ≫ (d.adjoint (x v) ▷ _)) ≫
          (d.adjoint (a v) ▷ _)) ≫ (λ_ _).hom := by simp only [Category.assoc]
    _ = _ := by rw [comp_scalar_whiskerRight]; simp only [Category.assoc]

end States

section Aut

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)}
  {k : ℕ} {u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {cc : Blk × Fin B × Fin B → Fin k → ℂ} {D : Fin k → Blk × Fin B × Fin B → ℂ}
  (φ ψ : (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) →
    (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))
  (θ : (𝟙_ Q ⟶ 𝟙_ Q) → (𝟙_ Q ⟶ 𝟙_ Q))

variable (R u cc D) in
/-- **The coefficients of the image of a matrix unit** on the matrix units. -/
def autCoeff (t w : Blk × Fin B × Fin B) : 𝟙_ Q ⟶ 𝟙_ Q :=
  stateCoeff R u D (φ (coordPt u (cc t))) w

variable (horth : PointsOrth R u) (hMD : ∀ t w, ∑ m, cc t m * D m w = if t = w then 1 else 0)
  (hDM : ∀ l m, ∑ t, D l t * cc t m = if l = m then 1 else 0)
  (hf : StateMatrixUnits P words R fun i p q => coordPt u (cc (i, p, q)))
  (hφN : ∀ z, z ≫ pointsProj d u = z → φ z ≫ pointsProj d u = φ z)
  (hψN : ∀ z, z ≫ pointsProj d u = z → ψ z ≫ pointsProj d u = ψ z)
  (hφadd : ∀ a b, φ (a + b) = φ a + φ b)

include hφadd in
/-- The automorphism sends zero to zero. -/
theorem aut_zero : φ 0 = 0 := by
  have h := hφadd 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero (φ 0)).symm)

include hφadd in
/-- The automorphism is additive over finite sums. -/
theorem aut_sum {ι' : Type*} (s : Finset ι')
    (z : ι' → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))) :
    φ (∑ i ∈ s, z i) = ∑ i ∈ s, φ (z i) :=
  map_sum (AddMonoidHom.mk' φ hφadd) z s

include horth hDM hφN in
/-- The image of a coordinate point under `φ` expands in the coordinate points with the
    automorphism coefficients. -/
theorem autCoeff_expand (t : Blk × Fin B × Fin B) :
    φ (coordPt u (cc t)) = ∑ w, autCoeff R u cc D φ t w ≫ coordPt u (cc w) :=
  expand_of_range cc D hDM (hφN _ (coordPt_comp_pointsProj horth _))

include horth hMD in
/-- State coefficients of a product of matrix units. -/
theorem stateCoeff_prod (hf : StateMatrixUnits P words R fun i p q => coordPt u (cc (i, p, q)))
    (v v' w : Blk × Fin B × Fin B) :
    stateCoeff R u D (prodStates P words R (coordPt u (cc v)) (coordPt u (cc v'))) w =
      if v.1 = v'.1 ∧ v.2.2 = v'.2.1 then (if (v.1, v.2.1, v'.2.2) = w then 𝟙 _ else 0) else 0 := by
  obtain ⟨i, p, q⟩ := v
  obtain ⟨i', p', q'⟩ := v'
  rw [hf.mul i p q i' p' q']
  dsimp only
  by_cases h1 : i = i' ∧ q = p'
  · rw [ite_eq_left h1, ite_eq_left h1]
    exact stateCoeff_coord cc D horth hMD _ w
  · rw [ite_eq_right h1, ite_eq_right h1]
    exact stateCoeff_zero R u D w

include horth hMD hDM hf hφN hφadd in
/-- **The coefficients of the images of the matrix units multiply as matrix units** (Lemmas 17.19 and 17.8 for the
product), as closed scalars. -/
theorem autCoeff_mul
    (hφmul : ∀ a b, φ (prodStates P words R a b) = prodStates P words R (φ a) (φ b))
    (t t' w : Blk × Fin B × Fin B) :
    ∑ v, ∑ v', (autCoeff R u cc D φ t v ≫ autCoeff R u cc D φ t' v') ≫
        (if v.1 = v'.1 ∧ v.2.2 = v'.2.1 then (if (v.1, v.2.1, v'.2.2) = w then 𝟙 _ else 0) else 0) =
      if t.1 = t'.1 ∧ t.2.2 = t'.2.1 then autCoeff R u cc D φ (t.1, t.2.1, t'.2.2) w else 0 := by
  have lhs : stateCoeff R u D (φ (prodStates P words R (coordPt u (cc t)) (coordPt u (cc t')))) w =
      if t.1 = t'.1 ∧ t.2.2 = t'.2.1 then autCoeff R u cc D φ (t.1, t.2.1, t'.2.2) w else 0 := by
    obtain ⟨i, p, q⟩ := t
    obtain ⟨i', p', q'⟩ := t'
    rw [hf.mul i p q i' p' q']
    split_ifs
    · rfl
    · rw [aut_zero φ hφadd, stateCoeff_zero]
  rw [← lhs, hφmul, autCoeff_expand φ horth hDM hφN t, autCoeff_expand φ horth hDM hφN t', prodStates_comb,
    stateCoeff_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [stateCoeff_sum]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [stateCoeff_scalar, stateCoeff_prod horth hMD hf]

include horth hMD hf hφadd in
/-- **The coefficients of the images of the diagonal matrix units resolve the unit** (the naturality of the exchange
for the unit). -/
theorem autCoeff_sum (hφunit : φ (unitReadA P words R) = unitReadA P words R) (w : Blk × Fin B × Fin B) :
    ∑ i, ∑ p, autCoeff R u cc D φ (i, p, p) w = if w.2.1 = w.2.2 then 𝟙 _ else 0 := by
  have hsum := hf.sum
  have h1 : stateCoeff R u D (φ (unitReadA P words R)) w = ∑ i, ∑ p, autCoeff R u cc D φ (i, p, p) w := by
    rw [← hsum, aut_sum φ hφadd, stateCoeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aut_sum φ hφadd, stateCoeff_sum]
    rfl
  rw [← h1, hφunit, ← hsum, stateCoeff_sum]
  simp only [stateCoeff_sum, stateCoeff_coord cc D horth hMD]
  obtain ⟨j, r, s⟩ := w
  simp only [Prod.mk.injEq]
  rw [Finset.sum_eq_single j (fun b _ hb => Finset.sum_eq_zero fun p _ => by simp [hb]) (by simp)]
  by_cases hrs : r = s
  · subst hrs
    rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero fun p _ => ?_]
    · simp [hrs]
    · by_cases hp : p = r
      · subst hp
        simp [hrs]
      · simp [hp]

include horth hMD hDM hf hφN in
/-- **The coefficients of the images of the matrix units are reversed by the adjoint** (Lemma 17.19: the neutral
isomorphism preserves the involution). -/
theorem autCoeff_star (hφstar : ∀ a, φ (starState P words R a) = starState P words R (φ a))
    (i : Blk) (p q : Fin B) (j : Blk) (r s : Fin B) :
    autCoeff R u cc D φ (i, q, p) (j, s, r) = d.adjoint (autCoeff R u cc D φ (i, p, q) (j, r, s)) := by
  have hs := hf.star i p q
  show stateCoeff R u D (φ (coordPt u (cc (i, q, p)))) (j, s, r) = _
  conv_lhs => rw [← hs, hφstar, autCoeff_expand φ horth hDM hφN, starState_comb, stateCoeff_comb]
  have hw : ∀ w : Blk × Fin B × Fin B, starState P words R (coordPt u (cc w)) = coordPt u (cc (w.1, w.2.2, w.2.1)) :=
    fun w => hf.star w.1 w.2.1 w.2.2
  simp only [hw, stateCoeff_coord cc D horth hMD]
  rw [Finset.sum_eq_single (j, r, s)]
  · simp only [ite_true, Category.comp_id]
  · intro b _ hb
    obtain ⟨b1, b2, b3⟩ := b
    have : ¬ (b1, b3, b2) = (j, s, r) := fun h => hb (by
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1, h.2.2, h.2.1⟩)
    simp [this]
  · simp

include horth hMD hψN hφadd hDM in
/-- **The coefficients of the images of the matrix units have a left inverse**, from a right inverse of the map that
preserves the range, through the transport of the closed scalars. -/
theorem autCoeff_inv (hφθ : ∀ κ a, φ (κ ≫ a) = θ κ ≫ φ a) (hφψ : ∀ b, φ (ψ b) = b) (t w : Blk × Fin B × Fin B) :
    ∑ v, θ (autCoeff R u cc D ψ t v) ≫ autCoeff R u cc D φ v w = if t = w then 𝟙 _ else 0 := by
  have e := expand_of_range cc D hDM (hψN _ (coordPt_comp_pointsProj horth (cc t)))
  have h1 := congrArg φ e
  rw [hφψ, aut_sum φ hφadd] at h1
  simp only [hφθ] at h1
  have h2 := congrArg (fun z => stateCoeff R u D z w) h1
  simp only [stateCoeff_coord cc D horth hMD] at h2
  rw [h2, stateCoeff_comb]
  rfl

end Aut

section Reduce

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

/-- The products of matrix units recombined: only the pairs `(j, r, s)`, `(j, s, s')` contribute to `(j, r, s')`. -/
theorem pair_sum_reduce (F : Blk × Fin B × Fin B → Blk × Fin B × Fin B → ℂ) (j : Blk) (r s' : Fin B) :
    ∑ v, ∑ v', F v v' * (if v.1 = v'.1 ∧ v.2.2 = v'.2.1 then
      (if (v.1, v.2.1, v'.2.2) = (j, r, s') then 1 else 0) else 0) = ∑ s, F (j, r, s) (j, s, s') := by
  simp only [Fintype.sum_prod_type, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single s']
          · simp
          · intro b _ hb
            simp [hb]
          · simp
        · intro b _ hb
          refine Finset.sum_eq_zero fun c _ => ?_
          simp [Ne.symm hb]
        · simp
      · intro b _ hb
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => ?_
        simp [Ne.symm hb]
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun e' _ =>
        Finset.sum_eq_zero fun e'' _ => ?_
      simp [hb]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun e _ =>
      Finset.sum_eq_zero fun e' _ => Finset.sum_eq_zero fun e'' _ => ?_
    simp [hb]
  · simp

end Reduce

section Impl

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)}
  {k : ℕ} {u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {cc : Blk × Fin B × Fin B → Fin k → ℂ} {D : Fin k → Blk × Fin B × Fin B → ℂ}
  (φ ψ : (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) →
    (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))
  (θ : (𝟙_ Q ⟶ 𝟙_ Q) → (𝟙_ Q ⟶ 𝟙_ Q)) (ev : (𝟙_ Q ⟶ 𝟙_ Q) →+ ℂ)

variable (R u cc D) in
/-- **The coefficients of the images of the matrix units under an evaluation of the closed scalars.** -/
def autC (i : Blk) (p q : Fin B) (j : Blk) (r s : Fin B) : ℂ :=
  ev (autCoeff R u cc D φ (i, p, q) (j, r, s))

variable (hev_comp : ∀ κ κ', ev (κ ≫ κ') = ev κ * ev κ') (hev_id : ev (𝟙 _) = 1)
  (hev_adj : ∀ κ, ev (d.adjoint κ) = star (ev κ))
  (horth : PointsOrth R u) (hMD : ∀ t w, ∑ m, cc t m * D m w = if t = w then 1 else 0)
  (hDM : ∀ l m, ∑ t, D l t * cc t m = if l = m then 1 else 0)
  (hf : StateMatrixUnits P words R fun i p q => coordPt u (cc (i, p, q)))
  (hφN : ∀ z, z ≫ pointsProj d u = z → φ z ≫ pointsProj d u = φ z)
  (hψN : ∀ z, z ≫ pointsProj d u = z → ψ z ≫ pointsProj d u = ψ z)
  (hφadd : ∀ a b, φ (a + b) = φ a + φ b)
  (hφmul : ∀ a b, φ (prodStates P words R a b) = prodStates P words R (φ a) (φ b))
  (hφunit : φ (unitReadA P words R) = unitReadA P words R)
  (hφstar : ∀ a, φ (starState P words R a) = starState P words R (φ a))
  (hφθ : ∀ κ a, φ (κ ≫ a) = θ κ ≫ φ a) (hφψ : ∀ b, φ (ψ b) = b)

include hev_id in
/-- The evaluation of an indicator scalar is the indicator. -/
theorem ev_ite (P' : Prop) [Decidable P'] : ev (if P' then 𝟙 _ else 0) = if P' then 1 else 0 := by
  split_ifs
  · exact hev_id
  · exact map_zero ev

include hev_comp hev_id horth hMD hDM hf hφN hφadd hφmul in
/-- The automorphism coefficients are multiplicative on matrix units. -/
theorem autC_mul (i : Blk) (p q : Fin B) (i' : Blk) (p' q' : Fin B) (j : Blk) (r s' : Fin B) :
    ∑ s, autC R u cc D φ ev i p q j r s * autC R u cc D φ ev i' p' q' j s s' =
      if i = i' ∧ q = p' then autC R u cc D φ ev i p q' j r s' else 0 := by
  have h := congrArg ev (autCoeff_mul φ horth hMD hDM hf hφN hφadd hφmul (i, p, q) (i', p', q') (j, r, s'))
  have e2 : ∀ (P₁ P₂ : Prop) [Decidable P₁] [Decidable P₂],
      ev (if P₁ then (if P₂ then 𝟙 _ else 0) else 0) = if P₁ then (if P₂ then 1 else 0) else 0 := by
    intro P₁ P₂ _ _
    split_ifs
    · exact hev_id
    · exact map_zero ev
    · exact map_zero ev
  simp only [map_sum, hev_comp, e2] at h
  rw [pair_sum_reduce (fun v v' => ev (autCoeff R u cc D φ (i, p, q) v) *
    ev (autCoeff R u cc D φ (i', p', q') v'))] at h
  unfold autC
  rw [h]
  split_ifs
  · rfl
  · exact map_zero ev

include hev_id horth hMD hf hφadd hφunit in
/-- The automorphism coefficients of the diagonal units sum to the identity. -/
theorem autC_sum (j : Blk) (r s : Fin B) :
    ∑ i, ∑ p, autC R u cc D φ ev i p p j r s = if r = s then 1 else 0 := by
  have h := congrArg ev (autCoeff_sum φ horth hMD hf hφadd hφunit (j, r, s))
  simp only [map_sum, ev_ite ev hev_id] at h
  exact h

include hev_adj horth hMD hDM hf hφN hφstar in
/-- The automorphism coefficients respect the star. -/
theorem autC_star (i : Blk) (p q : Fin B) (j : Blk) (r s : Fin B) :
    autC R u cc D φ ev i q p j s r = star (autC R u cc D φ ev i p q j r s) := by
  unfold autC
  rw [autCoeff_star φ horth hMD hDM hf hφN hφstar, hev_adj]

include hev_comp hev_id horth hMD hDM hψN hφadd hφθ hφψ in
/-- The coefficient matrices of an automorphism and its inverse are inverse. -/
theorem autC_inv :
    (Matrix.of fun t v => ev (θ (autCoeff R u cc D ψ t v))) * TypedRecord.coeffMat (autC R u cc D φ ev) = 1 := by
  ext t w
  rw [Matrix.mul_apply]
  have h := congrArg ev (autCoeff_inv φ ψ θ horth hMD hDM hψN hφadd hφθ hφψ t w)
  simp only [map_sum, hev_comp, ev_ite ev hev_id] at h
  simp only [Matrix.of_apply, TypedRecord.coeffMat, autC, Matrix.one_apply]
  exact h

variable (hB : 0 < B)

/-- **The implementer of a map of the states under an evaluation of the closed scalars** (Section 17). -/
def autImpl : TypedRecord.UnitImpl Blk B :=
  TypedRecord.coeffImpl (autC_mul φ ev hev_comp hev_id horth hMD hDM hf hφN hφadd hφmul)
    (autC_sum φ ev hev_id horth hMD hf hφadd hφunit) (autC_star φ ev hev_adj horth hMD hDM hf hφN hφstar)
    (autC_inv φ ψ θ ev hev_comp hev_id horth hMD hDM hψN hφadd hφθ hφψ) hB

/-- **Combining a family by the evaluated coefficients is conjugating it by the implementer.** -/
theorem autImpl_spec {N : Type} [AddCommMonoid N] [Module ℂ N] (m : Blk → Fin B → Fin B → N) (i : Blk)
    (p q : Fin B) :
    ∑ j, ∑ r, ∑ s, autC R u cc D φ ev i p q j r s • m j r s =
      (autImpl φ ψ θ ev hev_comp hev_id hev_adj horth hMD hDM hf hφN hψN hφadd hφmul hφunit hφstar hφθ hφψ
        hB).conj m i p q :=
  TypedRecord.coeffImpl_spec _ _ _ _ hB m i p q

end Impl

section Fibre

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

/-- **The action of a closed scalar from the left of an object.** -/
abbrev lact (κ : 𝟙_ Q ⟶ 𝟙_ Q) (X : Q) : X ⟶ X := (λ_ X).inv ≫ (κ ▷ X) ≫ (λ_ X).hom

/-- **The action of a closed scalar from the left commutes with every map.** -/
theorem lact_natural (κ : 𝟙_ Q ⟶ 𝟙_ Q) {X Y : Q} (v : X ⟶ Y) : v ≫ lact κ Y = lact κ X ≫ v := by
  simp only [lact, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- Whiskering the scalar action on `X` by `Y` is the scalar action on `X ⊗ Y`. -/
theorem lact_whiskerRight (κ : 𝟙_ Q ⟶ 𝟙_ Q) (X Y : Q) : lact κ X ▷ Y = lact κ (X ⊗ Y) := by
  simp only [lact]
  monoidal

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab]
  [DecidableEq Lab] (Pl : PointedLabels d Lab) {L' : Type} {F : Alphabet L'} (R' : GeneratedReading d F)

/-- **A closed scalar acting on the target of a map reads on the fibre as its value at the left label.** -/
theorem fibreMor_comp_lact {X Y : Word L'} (w : R'.w X ⟶ R'.w Y) (κ : 𝟙_ Q ⟶ 𝟙_ Q) (a b : Lab) :
    R'.fibreMor Pl (w ≫ lact κ (R'.w Y)) a b = evL d Pl a κ • R'.fibreMor Pl w a b := by
  have h : (Pl.rowState a).right ((w ≫ lact κ (R'.w Y)) ▷ Pl.obj b) =
      evL d Pl a κ • (Pl.rowState a).right (w ▷ Pl.obj b) := by
    ext x
    obtain ⟨x', rfl⟩ := ((Pl.rowState a).vector _).surjective x
    rw [LinearMap.smul_apply, ComplexDagger.RowState.right_vector, ComplexDagger.RowState.right_vector,
      comp_whiskerRight, lact_whiskerRight, ← Category.assoc, lact_natural,
      show lact κ (Pl.obj a) = evL d Pl a κ • 𝟙 _ from evL_spec d Pl a κ, Linear.smul_comp, Category.id_comp,
      map_smul]
  unfold GeneratedReading.fibreMor
  rw [h, GeneratedReading.basisMat_smul]

end Fibre

section Line

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **A left multiplication by a state with a closed scalar is the action of the scalar after it.** -/
theorem lmulA_scalar (κ : 𝟙_ Q ⟶ 𝟙_ Q) (z : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) :
    lmulA P words R (κ ≫ z) = lact κ _ ≫ lmulA P words R z := by
  simp only [lmulA, lact, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

/-- **A left action on an odd strand by a state with a closed scalar is the action of the scalar after it.** -/
theorem leftActX_scalar (o : Bool) (κ : 𝟙_ Q ⟶ 𝟙_ Q)
    (z : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) :
    leftActX P words R o (κ ≫ z) = lact κ _ ≫ leftActX P words R o z := by
  simp only [leftActX, lact, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

/-- **The neutral image is multiplicative.** -/
theorem lineAlpha_prodStates (r : Fin L.period) (dd o : Bool)
    (a b : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) :
    lineAlpha R r dd o (prodStates P words R a b) =
      prodStates P words R (lineAlpha R r dd o a) (lineAlpha R r dd o b) := by
  rw [← comp_lmulA, lineAlpha_comp_lmulA, comp_lmulA]

variable {R} {k : ℕ} {u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {cc : Blk × Fin B × Fin B → Fin k → ℂ} {D : Fin k → Blk × Fin B × Fin B → ℂ}
  (horth : PointsOrth R u) (hMD : ∀ t w, ∑ m, cc t m * D m w = if t = w then 1 else 0)
  (hDM : ∀ l m, ∑ t, D l t * cc t m = if l = m then 1 else 0)
  (hf : StateMatrixUnits P words R fun i p q => coordPt u (cc (i, p, q)))
  {x : (statePalette P words).homSpan (.letter (some CompiledLetter.even)) (.letter (some CompiledLetter.even))}
  {c : ℂ} (hc : c ≠ 0) (hx : ∀ a : 𝟙_ Q ⟶ R.w (.letter (some CompiledLetter.even)),
    a ≫ R.G x = c • (a ≫ pointsProj d u))
  (ev : (𝟙_ Q ⟶ 𝟙_ Q) →+ ℂ) (hev_comp : ∀ κ κ', ev (κ ≫ κ') = ev κ * ev κ') (hev_id : ev (𝟙 _) = 1)
  (hev_adj : ∀ κ, ev (d.adjoint κ) = star (ev κ)) (hB : 0 < B)

/-- **The implementer of the neutral isomorphism of a field line under an evaluation of the closed scalars**
(Lemma 17.19). -/
def lineImpl (r : Fin L.period) (dd o : Bool) : TypedRecord.UnitImpl Blk B :=
  autImpl (lineAlpha R r dd o) (lineAlphaInv R r dd o) (lineTheta R r dd) ev hev_comp hev_id hev_adj horth hMD hDM hf
    (fun _ hz => lineAlpha_mem_range R u hc hx r dd o hz) (fun _ hz => lineAlphaInv_mem_range R u hc hx r dd o hz)
    (lineAlpha_add R r dd o) (lineAlpha_prodStates R r dd o) (lineAlpha_unit R r dd o) (lineAlpha_star R r dd o)
    (lineAlpha_scalar R r dd o) (lineAlpha_lineAlphaInv R r dd o) hB

include horth hDM hc hx in
/-- **The neutral image of a matrix unit is the combination of the units by its coefficients.** -/
theorem lineAlpha_expand (r : Fin L.period) (dd o : Bool) (t : Blk × Fin B × Fin B) :
    lineAlpha R r dd o (coordPt u (cc t)) =
      ∑ w, autCoeff R u cc D (lineAlpha R r dd o) t w ≫ coordPt u (cc w) :=
  autCoeff_expand (lineAlpha R r dd o) horth hDM (fun _ hz => lineAlpha_mem_range R u hc hx r dd o hz) t

/-- **Combining a family by the evaluated coefficients of the neutral image is conjugating it by the line
implementer.** -/
theorem lineImpl_spec (r : Fin L.period) (dd o : Bool) {N : Type} [AddCommMonoid N] [Module ℂ N]
    (m : Blk → Fin B → Fin B → N) (i : Blk) (p q : Fin B) :
    ∑ j, ∑ r', ∑ s, ev (autCoeff R u cc D (lineAlpha R r dd o) (i, p, q) (j, r', s)) • m j r' s =
      (lineImpl horth hMD hDM hf hc hx ev hev_comp hev_id hev_adj hB r dd o).conj m i p q :=
  autImpl_spec _ _ _ ev hev_comp hev_id hev_adj horth hMD hDM hf _ _ _ _ _ _ _ _ hB m i p q

end Line

end SymPlGH.Evaluation.Ordinary.Palette
