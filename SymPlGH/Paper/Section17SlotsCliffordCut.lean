module

public import SymPlGH.Paper.Section17SlotsOddWire

/-!
# Lemma 17.21 (i) at the fermionic cut: the halves of a Clifford summand, and the inner product of a summand

In the fibre over the pairs at the cut, let `x_{ipq}(a)` be matrix-unit vectors of the algebra of grade zero at every
face label `a` (`VecUnits`), and let the parity of the algebra carry the units of each half `i` of a Clifford summand
to the units of the other half `θ i` (`G x_{ipq}(a) = x_{θ i, p, q}(a)`, `θ` an involution of the blocks fixing the
matrix summands). Then:

* `vecL_conj_of_parity`, `vecR_conj_of_parity`: for an even action, the parity of the letter carries the left
  (right) multiplication by `u` to the multiplication by the parity of `u`;
* `cutF_parity_unitL`, `cutF_parity_unitR`: **the parity of the colour wire exchanges the two indices of a Clifford
  summand on both sides**: it carries the left and the right units of the block `i` to those of the block `θ i`;
* `cutF_perm_halves`: **so the bijection `ρ` of the multiplicity spaces of the colour wire between `a` and `b`
  carries the two halves of a summand to the two halves of one summand**: `ρ (θ j) = θ (ρ j)`, the halves `j ≠ θ j`
  go to halves `ρ j ≠ θ (ρ j)`, and a summand fixed by `θ` to a summand fixed by `θ`;
* `cutF_summand_inner`: **on the summand `j`, the matrices from `S_{b,ρ(j)}` to `S_{a,j}`, the inner product of the
  coordinates is `c_j tr(x* y)` for a number `c_j > 0`.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open Module Matrix
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Algebra.Super (gradingOp sgn sgn_zero sgn_one gradingOp_mul_self)

section Conj

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFibre F J₀)
  (par : ∀ W a b, R.Idx W a b → ZMod 2)
  (hparJ : ∀ (X Y : Word L) (a c b : J₀) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))

/-- The even and the odd part of a vector, for a parity carrying `u` to `u'`. -/
theorem parity_parts {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ZMod 2) (u u' : ι → ℂ)
    (hu : gradingOp p *ᵥ u = u') :
    gradingOp p *ᵥ ((1 / 2 : ℂ) • (u + u')) = sgn 0 • ((1 / 2 : ℂ) • (u + u')) ∧
      gradingOp p *ᵥ ((1 / 2 : ℂ) • (u - u')) = sgn 1 • ((1 / 2 : ℂ) • (u - u')) ∧
      u = (1 / 2 : ℂ) • (u + u') + (1 / 2 : ℂ) • (u - u') ∧
      u' = (1 / 2 : ℂ) • (u + u') + (-1 : ℂ) • ((1 / 2 : ℂ) • (u - u')) := by
  have hu' : gradingOp p *ᵥ u' = u := by rw [← hu, mulVec_mulVec, gradingOp_mul_self, one_mulVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mulVec_smul, mulVec_add, hu, hu', sgn_zero, one_smul, add_comm]
  · rw [mulVec_smul, mulVec_sub, hu, hu', sgn_one]
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

include hparJ in
/-- **The parity carries a left multiplication by `u` to the left multiplication by the parity of `u`**, for an even
action. -/
theorem vecL_conj_of_parity {A X : Word L} (act : R.Fam (.tensor A X) X)
    (hact : ∀ a c, act a c * gradingOp (par (.tensor A X) a c) = gradingOp (par X a c) * act a c)
    {a : J₀} (u u' : R.Idx A a a → ℂ) (hu : gradingOp (par A a a) *ᵥ u = u') (c : J₀) :
    gradingOp (par X a c) * R.vecL act u c * gradingOp (par X a c) = R.vecL act u' c := by
  obtain ⟨hp, hm, e, e'⟩ := parity_parts (par A a a) u u' hu
  generalize (1 / 2 : ℂ) • (u + u') = wp at hp hm e e'
  generalize (1 / 2 : ℂ) • (u - u') = wm at hp hm e e'
  subst e e'
  rw [R.vecL_add, R.vecL_add, R.vecL_smul, Matrix.mul_add, Matrix.add_mul,
    R.vecL_grading par hparJ act hact _ _ hp, R.vecL_grading par hparJ act hact _ _ hm, sgn_zero, sgn_one, one_smul]

include hparJ in
/-- **The parity carries a right multiplication by `u` to the right multiplication by the parity of `u`**, for an
even action. -/
theorem vecR_conj_of_parity {X A : Word L} (act : R.Fam (.tensor X A) X)
    (hact : ∀ a c, act a c * gradingOp (par (.tensor X A) a c) = gradingOp (par X a c) * act a c)
    {b : J₀} (u u' : R.Idx A b b → ℂ) (hu : gradingOp (par A b b) *ᵥ u = u') (a : J₀) :
    gradingOp (par X a b) * R.vecR act u a * gradingOp (par X a b) = R.vecR act u' a := by
  obtain ⟨hp, hm, e, e'⟩ := parity_parts (par A b b) u u' hu
  generalize (1 / 2 : ℂ) • (u + u') = wp at hp hm e e'
  generalize (1 / 2 : ℂ) • (u - u') = wm at hp hm e e'
  subst e e'
  rw [R.vecR_add, R.vecR_add, R.vecR_smul, Matrix.mul_add, Matrix.add_mul,
    R.vecR_grading par hparJ act hact _ _ hp, R.vecR_grading par hparJ act hact _ _ hm, sgn_zero, sgn_one, one_smul]

end Conj

/-- A matrix conjugated by an involutive parity into `N` intertwines the parity. -/
theorem conj_intertwine {ι : Type} [Fintype ι] [DecidableEq ι] (G M N : Matrix ι ι ℂ) (hG : G * G = 1)
    (h : G * M * G = N) (v : ι → ℂ) : G *ᵥ (M *ᵥ v) = N *ᵥ (G *ᵥ v) := by
  rw [← h, mulVec_mulVec, mulVec_mulVec]
  simp only [Matrix.mul_assoc, hG, Matrix.mul_one]

/-! ## At the fermionic cut -/

section Cut

open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural Word
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Symmetric SymPlGH.IdempotentCompletion SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ}
  (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd)) ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
    ((cutFibreF pd R Mv).unitVec (unitF pd)) x)
  {θ : Blk → Blk}
  (hxθ : ∀ i p q a, gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter qStrandL) a a) *ᵥ x i p q a = x (θ i) p q a)

include hxθ in
/-- The parity of the colour wire carries the left multiplication by `x_{ipq}(a)` to that by `x_{θ i, p, q}(a)`. -/
theorem cutF_parity_vecL (i : Blk) (p q : Fin B) (a b : J₀) :
    gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL .even)) a b) *
        cutUnitLF pd R Mv x (cutL .even) i p q a b *
        gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL .even)) a b) =
      cutUnitLF pd R Mv x (cutL .even) (θ i) p q a b := by
  rw [cutUnitLF_even, cutUnitLF_even]
  exact vecL_conj_of_parity (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar
    (cutFermionFibre pd R Mv).pair_hparJ _ (fun a c => (cutFermionFibre pd R Mv).pair_hparMap _ a c) _ _
    (hxθ i p q a) b

include hxθ in
/-- The parity of the colour wire carries the right multiplication by `x_{ipq}(b)` to that by `x_{θ i, p, q}(b)`. -/
theorem cutF_parity_vecR (i : Blk) (p q : Fin B) (a b : J₀) :
    gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL .even)) a b) *
        cutUnitRF pd R Mv x (cutL .even) i p q a b *
        gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL .even)) a b) =
      cutUnitRF pd R Mv x (cutL .even) (θ i) p q a b := by
  rw [cutUnitRF_even, cutUnitRF_even]
  exact vecR_conj_of_parity (cutFibreF pd R Mv) (cutFermionFibre pd R Mv).pairPar
    (cutFermionFibre pd R Mv).pair_hparJ _ (fun a c => (cutFermionFibre pd R Mv).pair_hparMap _ a c) _ _
    (hxθ i p q b) a

/-- The parity of the colour wire between `a` and `b`, as a linear map of its coordinates. -/
abbrev cutF_parity (a b : J₀) :
    ((cutFibreF pd R Mv).Idx (.letter (cutL .even)) a b → ℂ) →ₗ[ℂ]
      ((cutFibreF pd R Mv).Idx (.letter (cutL .even)) a b → ℂ) :=
  Matrix.toLin' (gradingOp ((cutFermionFibre pd R Mv).pairPar (.letter (cutL .even)) a b))

theorem cutF_parity_parity (a b : J₀) (v : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a b → ℂ) :
    cutF_parity pd R Mv a b (cutF_parity pd R Mv a b v) = v := by
  simp only [cutF_parity, Matrix.toLin'_apply, mulVec_mulVec, gradingOp_mul_self, one_mulVec]

variable (hθ : ∀ i, θ (θ i) = i)

include hxθ hθ in
/-- **The parity of the colour wire exchanges the two indices of a Clifford summand, on the left.** -/
theorem cutF_parity_unitL (a b : J₀) (s t : Blk × Fin B)
    (v : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a b → ℂ) :
    cutF_parity pd R Mv a b ((actsUnitsL (cutF_matrixUnitActsA pd R Mv hx) a b).E s t v) =
      (actsUnitsL (cutF_matrixUnitActsA pd R Mv hx) a b).E (θ s.1, s.2) (θ t.1, t.2)
        (cutF_parity pd R Mv a b v) := by
  change cutF_parity pd R Mv a b (unitL _ _ a b s t v) = unitL _ _ a b (θ s.1, s.2) (θ t.1, t.2) _
  unfold unitL
  by_cases h : s.1 = t.1
  · rw [ite_eq_left h, ite_eq_left (show θ s.1 = θ t.1 by rw [h])]
    simp only [cutF_parity, Matrix.toLin'_apply]
    exact conj_intertwine _ _ _ gradingOp_mul_self (cutF_parity_vecL pd R Mv hxθ s.1 s.2 t.2 a b) v
  · rw [ite_eq_right h, ite_eq_right (fun e => h (by simpa [hθ] using congrArg θ e))]
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

include hxθ hθ in
/-- **The parity of the colour wire exchanges the two indices of a Clifford summand, on the right.** -/
theorem cutF_parity_unitR (a b : J₀) (s t : Blk × Fin B)
    (v : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a b → ℂ) :
    cutF_parity pd R Mv a b ((actsUnitsR (cutF_matrixUnitActsA pd R Mv hx) a b).E s t v) =
      (actsUnitsR (cutF_matrixUnitActsA pd R Mv hx) a b).E (θ s.1, s.2) (θ t.1, t.2)
        (cutF_parity pd R Mv a b v) := by
  change cutF_parity pd R Mv a b (unitR _ _ a b s t v) = unitR _ _ a b (θ s.1, s.2) (θ t.1, t.2) _
  unfold unitR
  by_cases h : s.1 = t.1
  · rw [ite_eq_left h, ite_eq_left (show θ s.1 = θ t.1 by rw [h])]
    simp only [cutF_parity, Matrix.toLin'_apply]
    exact conj_intertwine _ _ _ gradingOp_mul_self (cutF_parity_vecR pd R Mv hxθ s.1 t.2 s.2 a b) v
  · rw [ite_eq_right h, ite_eq_right (fun e => h (by simpa [hθ] using congrArg θ e))]
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

variable [NeZero B]

include hxθ hθ in
/-- **Lemma 17.21 (i), the halves of a Clifford summand, at the fermionic cut**: if the multiplicity spaces of the
colour wire between `a` and `b` have the dimensions `dim Q_{jj'} = [ρ j = j']` for an injective `ρ`, then
`ρ (θ j) = θ (ρ j)`; the two halves `j ≠ θ j` of a Clifford summand go to the two halves `ρ j ≠ θ (ρ j)` of one
summand, and a summand fixed by `θ` goes to a summand fixed by `θ`. -/
theorem cutF_perm_halves (a b : J₀) {ρ : Blk → Blk} (hinj : Function.Injective ρ)
    (hρ : ∀ j j', finrank ℂ (corner (actsUnitsL (cutF_matrixUnitActsA pd R Mv hx) a b)
      (actsUnitsR (cutF_matrixUnitActsA pd R Mv hx) a b) blkBase blkBase j j') = if ρ j = j' then 1 else 0)
    (j : Blk) :
    ρ (θ j) = θ (ρ j) ∧ (θ j ≠ j → θ (ρ j) ≠ ρ j) ∧ (θ j = j → θ (ρ j) = ρ j) :=
  ⟨perm_halves (cutF_parity_parity pd R Mv a b) hθ hθ (cutF_parity_unitL pd R Mv hx hxθ hθ a b)
      (cutF_parity_unitR pd R Mv hx hxθ hθ a b) hρ j,
    perm_halves_ne (cutF_parity_parity pd R Mv a b) hθ hθ (cutF_parity_unitL pd R Mv hx hxθ hθ a b)
      (cutF_parity_unitR pd R Mv hx hxθ hθ a b) hinj hρ,
    perm_halves_eq (cutF_parity_parity pd R Mv a b) hθ hθ (cutF_parity_unitL pd R Mv hx hxθ hθ a b)
      (cutF_parity_unitR pd R Mv hx hxθ hθ a b) hρ⟩

include hx in
/-- **Lemma 17.21 (i), the inner product of a summand, at the fermionic cut**: when the multiplicity space
`Q_{j, j'}` of the colour wire between `a` and `b` has dimension one (`j' = ρ j`), there are a vector `q` of it and a
number `c_j > 0` such that the matrices `X` from `S_{b,j'}` to `S_{a,j}` are carried injectively onto the summand
`(j, j')` of the coordinates by `Φ = slotSummandMap j j' q`, with `⟨Φ X, Φ Y⟩ = c_j tr(X* Y)`. -/
theorem cutF_summand_inner (a b : J₀) {j j' : Blk}
    (h1 : finrank ℂ (corner (actsUnitsL (cutF_matrixUnitActsA pd R Mv hx) a b)
      (actsUnitsR (cutF_matrixUnitActsA pd R Mv hx) a b) blkBase blkBase j j') = 1) :
    ∃ (q : (cutFibreF pd R Mv).Idx (.letter (cutL .even)) a b → ℂ) (c : ℝ),
      q ∈ corner (actsUnitsL (cutF_matrixUnitActsA pd R Mv hx) a b)
        (actsUnitsR (cutF_matrixUnitActsA pd R Mv hx) a b) blkBase blkBase j j' ∧ 0 < c ∧
      Function.Injective (slotSummandMap (actsUnitsL (cutF_matrixUnitActsA pd R Mv hx) a b)
        (actsUnitsR (cutF_matrixUnitActsA pd R Mv hx) a b) j j' q) ∧
      (∀ v, (∑ p, (actsUnitsL (cutF_matrixUnitActsA pd R Mv hx) a b).E (j, p) (j, p)
          (∑ p', (actsUnitsR (cutF_matrixUnitActsA pd R Mv hx) a b).E (j', p') (j', p') v) = v) ↔
        ∃ X, slotSummandMap (actsUnitsL (cutF_matrixUnitActsA pd R Mv hx) a b)
          (actsUnitsR (cutF_matrixUnitActsA pd R Mv hx) a b) j j' q X = v) ∧
      (∀ X Y, star (slotSummandMap (actsUnitsL (cutF_matrixUnitActsA pd R Mv hx) a b)
          (actsUnitsR (cutF_matrixUnitActsA pd R Mv hx) a b) j j' q X) ⬝ᵥ
        slotSummandMap (actsUnitsL (cutF_matrixUnitActsA pd R Mv hx) a b)
          (actsUnitsR (cutF_matrixUnitActsA pd R Mv hx) a b) j j' q Y = (c : ℂ) * trace (Xᴴ * Y)) :=
  summand_inner (actsUnitsL_respectsAdjoints _ a b) (actsUnitsR_respectsAdjoints _ a b) (actsUnits_comm _ a b) h1

end Cut

end SymPlGH.Paper.Section17
