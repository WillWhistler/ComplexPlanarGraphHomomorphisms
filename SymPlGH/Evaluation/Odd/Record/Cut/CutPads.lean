module

public import SymPlGH.Evaluation.Odd.Chains.ShoreRealize
public import SymPlGH.Evaluation.Odd.Chains.BimSplitDual
public import SymPlGH.Evaluation.Odd.Chains.BimImageRange
public import SymPlGH.Evaluation.Odd.Chains.BimHostIso

@[expose] public section

attribute [local simp] Function.swap

/-!
# Cut wires inside larger cut wires (Section 15)

Section 15 (at the matching cut `e`: `S:= eF_A(V)` and `Sᵛ = F_A(V)ᵛ e`) and Lemma 15.16 (the
passage through `eW`, faithful tensoring with `eW`), Section 15 (the cut wire `M = pW` of a shore).

The pads `eW` and `Wᵛe` of the matching cut lie inside the pads `pW` and `Wᵛp` of each shore, `e ≤ p`:

* `unitLeft_pad_comm`, `unitRight_pad_comm`: a Morita factor `χ : D M → M X` (a mate `χ' : H D → X H`) commutes with
  the left (right) action on its pad of a position commuting with `D`;
* `unitLeft_eq_id_of_iso`, `unitRight_eq_id_of_iso`: a position acting trivially on an object does so on its isometric
  sub-objects;
* `BimCat.cutIncl` (`_iso`, `_range`): **the cut wire `zW` inside the cut wire `z'W'`** for `z ≤ z'` and a unitary
  `u : W' → W`, an isometry with range projection the left action of `z`;
* `BimCat.conjIncl` (`_iso`, `_range`): its conjugate on the duals, read through a unitary `v`, with range projection
  the right action of `z`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

section Pads

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A Morita factor commutes with the left action on its pad of a position commuting with the probe algebra**:
`χ (l(z) ⊗ 1) = (1 ⊗ l(z)) χ` on `D M`. -/
theorem unitLeft_pad_comm {D M X : C} (χ : D ⊗ M ⟶ M ⊗ X) {z : 𝟙_ C ⟶ 𝟙_ C} (hD : UnitCommutes z D) :
    χ ≫ (unitLeft z M ▷ X) = (D ◁ unitLeft z M) ≫ χ := by
  have hD' : unitLeft z D = unitRight z D := hD
  have a : unitLeft z M ▷ X = unitLeft z (M ⊗ X) := by unfold unitLeft; monoidal
  have b : D ◁ unitLeft z M = unitLeft z (D ⊗ M) := by
    have e : unitLeft z (D ⊗ M) = unitLeft z D ▷ M := by unfold unitLeft; monoidal
    rw [e, hD']
    unfold unitRight unitLeft
    monoidal
  rw [a, b, unitLeft_natural]

/-- **A mate commutes with the right action on its pad of a position commuting with the probe algebra**. -/
theorem unitRight_pad_comm {D H X : C} (χ' : H ⊗ D ⟶ X ⊗ H) {z : 𝟙_ C ⟶ 𝟙_ C} (hD : UnitCommutes z D) :
    χ' ≫ (X ◁ unitRight z H) = (unitRight z H ▷ D) ≫ χ' := by
  have hD' : unitLeft z D = unitRight z D := hD
  have a : X ◁ unitRight z H = unitRight z (X ⊗ H) := by unfold unitRight; monoidal
  have b : unitRight z H ▷ D = unitRight z (H ⊗ D) := by
    have e : unitRight z (H ⊗ D) = H ◁ unitRight z D := by unfold unitRight; monoidal
    rw [e, ← hD']
    unfold unitRight unitLeft
    monoidal
  rw [a, b, unitRight_natural]

/-- The left action of a position on an isometric sub-object is the compression of its action on the object. -/
theorem unitLeft_iso_comp {X Y : C} {i : X ⟶ Y} (hi : i ≫ d.adjoint i = 𝟙 X) (z : 𝟙_ C ⟶ 𝟙_ C) :
    unitLeft z X = i ≫ unitLeft z Y ≫ d.adjoint i := by
  rw [← Category.assoc, ← unitLeft_natural, Category.assoc, hi, Category.comp_id]

/-- The right action of a position on an isometric sub-object is the compression of its action on the object. -/
theorem unitRight_iso_comp {X Y : C} {i : X ⟶ Y} (hi : i ≫ d.adjoint i = 𝟙 X) (z : 𝟙_ C ⟶ 𝟙_ C) :
    unitRight z X = i ≫ unitRight z Y ≫ d.adjoint i := by
  rw [← Category.assoc, ← unitRight_natural, Category.assoc, hi, Category.comp_id]

/-- **A position acting trivially on the left of an object does so on its isometric sub-objects.** -/
theorem unitLeft_eq_id_of_iso {X Y : C} {i : X ⟶ Y} (hi : i ≫ d.adjoint i = 𝟙 X) {z : 𝟙_ C ⟶ 𝟙_ C}
    (hY : unitLeft z Y = 𝟙 Y) : unitLeft z X = 𝟙 X := by
  rw [unitLeft_iso_comp hi, hY, Category.id_comp, hi]

/-- **A position acting trivially on the right of an object does so on its isometric sub-objects.** -/
theorem unitRight_eq_id_of_iso {X Y : C} {i : X ⟶ Y} (hi : i ≫ d.adjoint i = 𝟙 X) {z : 𝟙_ C ⟶ 𝟙_ C}
    (hY : unitRight z Y = 𝟙 Y) : unitRight z X = 𝟙 X := by
  rw [unitRight_iso_comp hi, hY, Category.id_comp, hi]

end Pads

namespace BimCat

open MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **An isometry followed by the adjoint of an isometry with the same range is unitary.** -/
theorem unitary_of_ranges {X Y Z : BimCat F} {j : X ⟶ Y} {c : Z ⟶ Y} (hj : j ≫ adj j = 𝟙 X)
    (hc : c ≫ adj c = 𝟙 Z) (hr : adj j ≫ j = adj c ≫ c) :
    (j ≫ adj c) ≫ adj (j ≫ adj c) = 𝟙 X ∧ adj (j ≫ adj c) ≫ (j ≫ adj c) = 𝟙 Z := by
  rw [adj_comp_bim', adj_adj_bim]
  constructor
  · simp only [Category.assoc]
    rw [reassoc_of% hr.symm, reassoc_of% hj, hj]
  · simp only [Category.assoc]
    rw [reassoc_of% hr, reassoc_of% hc, hc]

/-- **A normalised evaluation read through a coisometry on its first leg is normalised.** -/
theorem evNorm_of_coiso {X Y Z : BimCat F} {ev : Y ⊗ Z ⟶ 𝟙_ (BimCat F)} (hev : adj ev ≫ ev = 𝟙 _)
    {v : X ⟶ Y} (hv' : adj v ≫ v = 𝟙 Y) : adj ((v ▷ Z) ≫ ev) ≫ ((v ▷ Z) ≫ ev) = 𝟙 _ := by
  rw [adj_comp_bim', adj_whiskerRight_bim, Category.assoc, ← Category.assoc (adj v ▷ Z), ← comp_whiskerRight, hv',
    id_whiskerRight, Category.id_comp, hev]

/-- **A central projection below `z` acts trivially on the left of the cut wire `zW`.** -/
theorem unitLeft_cutObj_of_le {z z' : K} (hz : ∀ a, z * a = a * z) (hz' : ∀ a, z' * a = a * z') (W : BimCat F)
    (hidem : z * z = z) (hstar : star z = z) (hle : z * z' = z) :
    unitLeft (centralUnit (F := F) z' hz') (cutObj z hz W hidem hstar) = 𝟙 _ := by
  have hc : centralUnit (F := F) z' hz' ≫ centralUnit z hz = centralUnit z hz := by
    rw [centralUnit_comp]
    apply mat_injective
    rw [mat_centralUnit, mat_centralUnit, hle]
  rw [← Category.comp_id (unitLeft (centralUnit (F := F) z' hz') (cutObj z hz W hidem hstar)),
    ← unitLeft_cutObj z hz W hidem hstar, unitLeft_comp, hc]

variable {z z' : K} (hz : ∀ a, z * a = a * z) (hz' : ∀ a, z' * a = a * z') {W W' : BimCat F}
  (hidem : z * z = z) (hidem' : z' * z' = z') (hstar : star z = z) (hstar' : star z' = z')

/-- **The cut wire `zW` inside the cut wire `z'W'`**, through a unitary `u : W' → W`: `ι_z u^* ι_(z')^*`. -/
def cutIncl (u : W' ⟶ W) : cutObj z hz W hidem hstar ⟶ cutObj z' hz' W' hidem' hstar' :=
  cutι z hz W hidem hstar ≫ adj u ≫ adj (cutι z' hz' W' hidem' hstar')

/-- The adjoint of the cut inclusion of `u` is the cut inclusion at `z'`, then `u`, then the
    adjoint cut inclusion at `z`. -/
theorem adj_cutIncl (u : W' ⟶ W) :
    adj (cutIncl hz hz' hidem hidem' hstar hstar' u) =
      cutι z' hz' W' hidem' hstar' ≫ u ≫ adj (cutι z hz W hidem hstar) := by
  unfold cutIncl
  rw [adj_comp_bim', adj_comp_bim', adj_adj_bim, adj_adj_bim, Category.assoc]

/-- **The inclusion of the smaller cut wire is an isometry** (`z ≤ z'`, `u` unitary). -/
theorem cutIncl_iso (hle : z * z' = z) {u : W' ⟶ W} (hu' : adj u ≫ u = 𝟙 W) :
    cutIncl hz hz' hidem hidem' hstar hstar' u ≫ adj (cutIncl hz hz' hidem hidem' hstar hstar' u) = 𝟙 _ := by
  have r' : adj (cutι z' hz' W' hidem' hstar') ≫ cutι z' hz' W' hidem' hstar' =
      unitLeft (centralUnit (F := F) z' hz') W' := cutι_range z' hz' W' hidem' hstar'
  rw [adj_cutIncl]
  unfold cutIncl
  simp only [Category.assoc]
  rw [← Category.assoc (adj (cutι z' hz' W' hidem' hstar')), r', ← Category.assoc (adj u),
    ← unitLeft_natural, Category.assoc, ← Category.assoc (adj u), hu', Category.id_comp,
    ← Category.assoc (cutι z hz W hidem hstar), ← unitLeft_natural, Category.assoc, cutι_iso, Category.comp_id,
    unitLeft_cutObj_of_le hz hz' W hidem hstar hle]

/-- **The range projection of the inclusion of the smaller cut wire is the left action of `z`.** -/
theorem cutIncl_range {u : W' ⟶ W} (hu : u ≫ adj u = 𝟙 W') :
    adj (cutIncl hz hz' hidem hidem' hstar hstar' u) ≫ cutIncl hz hz' hidem hidem' hstar hstar' u =
      unitLeft (centralUnit (F := F) z hz) (cutObj z' hz' W' hidem' hstar') := by
  have r : adj (cutι z hz W hidem hstar) ≫ cutι z hz W hidem hstar =
      unitLeft (centralUnit (F := F) z hz) W := cutι_range z hz W hidem hstar
  rw [adj_cutIncl]
  unfold cutIncl
  simp only [Category.assoc]
  rw [← Category.assoc (adj (cutι z hz W hidem hstar)), r, ← Category.assoc u, ← unitLeft_natural,
    Category.assoc, ← Category.assoc u, hu, Category.id_comp, ← Category.assoc (cutι z' hz' W' hidem' hstar'),
    ← unitLeft_natural, Category.assoc, cutι_iso, Category.comp_id]

/-- **The dual of the smaller cut wire inside the dual of the larger one**, read through a unitary
`v : X → (zW)ᵛ`: `v ι̅`. -/
def conjIncl {X : BimCat F} (v : X ⟶ dualObj (cutObj z hz W hidem hstar)) (u : W' ⟶ W) :
    X ⟶ dualObj (cutObj z' hz' W' hidem' hstar') :=
  v ≫ conjHom (cutIncl hz hz' hidem hidem' hstar hstar' u)

/-- **The inclusion of the dual of the smaller cut wire is an isometry.** -/
theorem conjIncl_iso (hle : z * z' = z) {X : BimCat F} {v : X ⟶ dualObj (cutObj z hz W hidem hstar)}
    (hv : v ≫ adj v = 𝟙 X) {u : W' ⟶ W} (hu' : adj u ≫ u = 𝟙 W) :
    conjIncl hz hz' hidem hidem' hstar hstar' v u ≫ adj (conjIncl hz hz' hidem hidem' hstar hstar' v u) = 𝟙 X := by
  unfold conjIncl
  rw [adj_comp_bim', adj_conjHom, Category.assoc, ← Category.assoc (conjHom _), ← conjHom_comp,
    cutIncl_iso hz hz' hidem hidem' hstar hstar' hle hu', conjHom_id, Category.id_comp, hv]

/-- **The range projection of the inclusion of the dual of the smaller cut wire is the right action of `z`.** -/
theorem conjIncl_range {X : BimCat F} {v : X ⟶ dualObj (cutObj z hz W hidem hstar)} (hv' : adj v ≫ v = 𝟙 _)
    {u : W' ⟶ W} (hu : u ≫ adj u = 𝟙 W') :
    adj (conjIncl hz hz' hidem hidem' hstar hstar' v u) ≫ conjIncl hz hz' hidem hidem' hstar hstar' v u =
      unitRight (centralUnit (F := F) z hz) (dualObj (cutObj z' hz' W' hidem' hstar')) := by
  unfold conjIncl
  rw [adj_comp_bim', adj_conjHom, Category.assoc, ← Category.assoc (adj v), hv', Category.id_comp,
    ← conjHom_comp, cutIncl_range hz hz' hidem hidem' hstar hstar' hu, conjHom_unitLeft z hz hstar]

end BimCat

end SymPlGH.Evaluation.Odd.Chains
