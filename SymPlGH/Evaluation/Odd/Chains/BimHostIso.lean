module

public import SymPlGH.Evaluation.Odd.Chains.PositionCorner
public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal
public import SymPlGH.Evaluation.Odd.Chains.BimImageRange

@[expose] public section

attribute [local simp] Function.swap

/-!
# The isometry of the cut endomorphisms onto the corner of the host (Lemma 15.16)

See Lemma 15.16.

In `BimCat`, let `ι : M → W` and `j : Mᵛ → Wᵛ` be isometries with ranges the left, resp. right,
action of a position `p`, let `Φ : W ⊗ Wᵛ ≅ E` be unitary and `G : Z → E` an isometry. Then
`τ := (ι ⊗ j) Φ` is an isometry with range `p E p` (`hostTau_iso`, `hostTau_range`), and
`s := τ G*`:

* has range `p Z` when `p` acts equally on both sides of `Z` (`hostS_range`);
* is an isometry as soon as `p E p` lies in the range of `G` (`hostS_iso`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat

/-- The adjoint of a tensor product of bimodule maps is the tensor product of the adjoints. -/
alias adj_tensorHom_bim := SymPlGH.Decision.Spaces.Pair.BimWordRealization.adj_tensorHom

/-- The adjoint of a composite of bimodule maps is the reversed composite of the adjoints. -/
theorem adj_comp_bim' {A B C : BimCat F} (f : A ⟶ B) (g : B ⟶ C) : adj (f ≫ g) = adj g ≫ adj f := by
  apply mat_injective
  rw [mat_adj, mat_comp, mat_comp, mat_adj, mat_adj, conjTranspose_mul]

/-- Acting by a unit endomorphism on the right of `X ⊗ Y` is whiskering by `X` of the action on
    `Y`. -/
theorem unitRight_tensor_bim (p : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) (X Y : BimCat F) :
    unitRight p (X ⊗ Y) = X ◁ unitRight p Y := by
  unfold unitRight; monoidal

variable {M Md W Wv E Z : BimCat F} (ι : M ⟶ W) (j : Md ⟶ Wv) (Φ : W ⊗ Wv ≅ E) (G : Z ⟶ E)
  (p : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))

/-- `τ = (ι ⊗ j) Φ : M ⊗ Mᵛ → E`. -/
def hostTau : M ⊗ Md ⟶ E := (ι ⊗ₘ j) ≫ Φ.hom

/-- `s = τ G* : M ⊗ Mᵛ → Z`. -/
def hostS : M ⊗ Md ⟶ Z := hostTau ι j Φ ≫ adj G

variable {ι j Φ G p}

/-- The map `hostTau` of the cut endomorphisms into the host is an isometry when `ι`, `j` are
    isometries and `Φ` is unitary. -/
theorem hostTau_iso (hι : ι ≫ adj ι = 𝟙 M) (hj : j ≫ adj j = 𝟙 Md) (hΦ : adj Φ.hom = Φ.inv) :
    hostTau ι j Φ ≫ adj (hostTau ι j Φ) = 𝟙 _ := by
  unfold hostTau
  rw [adj_comp_bim', hΦ, adj_tensorHom_bim]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, hι, hj,
    id_tensorHom_id]

/-- The range projection of `hostTau` is the product of the left and right unit projections on `E`. -/
theorem hostTau_range (hιr : adj ι ≫ ι = unitLeft p W) (hjr : adj j ≫ j = unitRight p Wv)
    (hΦ : adj Φ.hom = Φ.inv) :
    adj (hostTau ι j Φ) ≫ hostTau ι j Φ = unitLeft p E ≫ unitRight p E := by
  unfold hostTau
  rw [adj_comp_bim', hΦ, adj_tensorHom_bim]
  simp only [Category.assoc]
  rw [reassoc_of% (tensorHom_comp_tensorHom (adj ι) (adj j) ι j), hιr, hjr, MonoidalCategory.tensorHom_def,
    unitLeft_whiskerRight, ← unitRight_tensor_bim, Category.assoc,
    unitRight_natural, ← reassoc_of% (unitLeft_natural p Φ.inv), Iso.inv_hom_id_assoc]

/-- The adjoint of the adjoint of a bimodule map is the map. -/
theorem adj_adj_host {X Y : BimCat F} (f : X ⟶ Y) : adj (adj f) = f := by
  apply mat_injective; rw [mat_adj, mat_adj, conjTranspose_conjTranspose]

/-- **The range of `s` is the corner `p Z`.** -/
theorem hostS_range (hιr : adj ι ≫ ι = unitLeft p W) (hjr : adj j ≫ j = unitRight p Wv)
    (hΦ : adj Φ.hom = Φ.inv) (hG : G ≫ adj G = 𝟙 Z) (hpZ : UnitCommutes p Z) (hpp : p ≫ p = p) :
    adj (hostS ι j Φ G) ≫ hostS ι j Φ G = unitLeft p Z := by
  unfold hostS
  rw [adj_comp_bim', adj_adj_host]
  simp only [Category.assoc]
  rw [reassoc_of% (hostTau_range hιr hjr hΦ), unitRight_natural, ← reassoc_of% (unitLeft_natural p G),
    reassoc_of% hG, ← unitLeft_eq_unitRight hpZ, unitLeft_idem' hpp]

/-- **`s` is an isometry when the corner `p E p` lies in the range of `G`.** -/
theorem hostS_iso (hι : ι ≫ adj ι = 𝟙 M) (hj : j ≫ adj j = 𝟙 Md) (hιr : adj ι ≫ ι = unitLeft p W)
    (hjr : adj j ≫ j = unitRight p Wv) (hΦ : adj Φ.hom = Φ.inv)
    (hZ : unitLeft p E ≫ unitRight p E ≫ adj G ≫ G = unitLeft p E ≫ unitRight p E) :
    hostS ι j Φ G ≫ adj (hostS ι j Φ G) = 𝟙 _ := by
  have hτ : hostTau ι j Φ ≫ adj G ≫ G = hostTau ι j Φ := by
    have e : hostTau ι j Φ = hostTau ι j Φ ≫ unitLeft p E ≫ unitRight p E := by
      rw [← hostTau_range hιr hjr hΦ, ← Category.assoc, hostTau_iso hι hj hΦ, Category.id_comp]
    rw [e]
    simp only [Category.assoc]
    rw [hZ]
  unfold hostS
  rw [adj_comp_bim', adj_adj_host]
  simp only [Category.assoc]
  rw [reassoc_of% hτ, hostTau_iso hι hj hΦ]

end BimCat

end SymPlGH.Evaluation.Odd.Chains
