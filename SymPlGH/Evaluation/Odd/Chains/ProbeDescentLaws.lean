module

public import SymPlGH.Evaluation.Odd.Chains.ProbeDescent
public import SymPlGH.Evaluation.Odd.Chains.PositionCorner

/-!
# The cut and the descent of a probe map keep the unit and the product rows (Lemmas 15.16 and 15.17)

See Lemma 15.16 and its proof (`P_B` passes the S-host and the seed cables, so in the representative of the
descended probe it induces a projection by acting on the probe in the middle), Lemma 15.17 (the vacuum `C_0` of the
cut with the rows of Lemma 17.15) and Lemma 15.16 (the corner `p calA` and the unitary Morita factor
`χ : D M → M P`).

At a corner of a Frobenius algebra at a central projection (`CentralSplit`), for an endomorphism `f`
commuting with the corner projection (`CentralSplit.Keeps`), the cut `j f j^*` (`CentralSplit.cut`):

* `cut_comp`, `cut_adjoint`: the cut is multiplicative on such maps and preserves adjoints;
* `cut_unit`, `cut_row`, `cut_exposed`: a map fixing the unit, a vacuum row `μ^* (f ⊗ f) μ = c f` and
  an exposed row `μ^* (f ⊗ 1) μ = c 1` hold for the cut in the corner algebra.

At a descended probe `X` (`FrobeniusProbe`) with `d d^* = 1`, for maps `g` of the probe `D` commuting
with the host passage (`HostComm`), read through the dictionary of `χ` (`MoritaDict.Rel`):

* `rel_descend`: `g` corresponds to `descend g` across `χ`;
* `hostComm_smul`, `descend_smul`: the descent is linear;
* `unitP_descend`: a map fixing the unit of `D` descends to a map fixing the unit of `P`;
* `rel_tensor_descend`, `descend_mulRow`: the product row `μ_P^* (descend g ⊗ descend g') μ_P` is the
  descent of `μ_D^* (g ⊗ g') μ_D`;
* `descend_vacuumRow`, `descend_exposed`: a vacuum row `μ^* (g ⊗ g) μ = c g` and an exposed row
  `μ^* (g ⊗ 1) μ = c 1` of `D` hold on `P` for `descend g`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace CentralSplit

variable {Z : FrobeniusAlgebra d} (S : CentralSplit Z)

/-- **The cut of an endomorphism of `Z` to the corner**: `j f j^*`. -/
def cut (f : Z.obj ⟶ Z.obj) : S.E ⟶ S.E := S.j ≫ f ≫ d.adjoint S.j

/-- An endomorphism of `Z` commuting with the corner projection `j^* j`. -/
def Keeps (f : Z.obj ⟶ Z.obj) : Prop := f ≫ (d.adjoint S.j ≫ S.j) = (d.adjoint S.j ≫ S.j) ≫ f

/-- For a map kept by the corner, its cut conjugated back by `j` is the map followed by the corner
    projection. -/
theorem j_cut (f : Z.obj ⟶ Z.obj) (hf : S.Keeps f) :
    d.adjoint S.j ≫ S.cut f ≫ S.j = f ≫ (d.adjoint S.j ≫ S.j) := by
  unfold cut
  calc d.adjoint S.j ≫ (S.j ≫ f ≫ d.adjoint S.j) ≫ S.j = ((d.adjoint S.j ≫ S.j) ≫ f) ≫
        (d.adjoint S.j ≫ S.j) := by simp only [Category.assoc]
    _ = f ≫ (d.adjoint S.j ≫ S.j) := by rw [← hf, Category.assoc, S.π_idem]

/-- The cut is multiplicative when the first map is kept by the corner. -/
theorem cut_comp {f g : Z.obj ⟶ Z.obj} (hf : S.Keeps f) : S.cut f ≫ S.cut g = S.cut (f ≫ g) := by
  unfold cut
  calc (S.j ≫ f ≫ d.adjoint S.j) ≫ S.j ≫ g ≫ d.adjoint S.j
      = S.j ≫ (f ≫ (d.adjoint S.j ≫ S.j)) ≫ g ≫ d.adjoint S.j := by simp only [Category.assoc]
    _ = (S.j ≫ d.adjoint S.j) ≫ S.j ≫ (f ≫ g) ≫ d.adjoint S.j := by
        rw [hf]; simp only [Category.assoc]
    _ = S.j ≫ (f ≫ g) ≫ d.adjoint S.j := by rw [S.iso, Category.id_comp]

/-- The cut commutes with adjoints. -/
theorem cut_adjoint (f : Z.obj ⟶ Z.obj) : d.adjoint (S.cut f) = S.cut (d.adjoint f) := by
  unfold cut
  simp only [d.adjoint_comp, d.adjoint_adjoint, Category.assoc]

/-- **A map fixing the unit cuts to a map fixing the unit of the corner.** -/
theorem cut_unit {f : Z.obj ⟶ Z.obj} (hf : S.Keeps f) (hu : Z.unit ≫ f = Z.unit) :
    S.unit ≫ S.cut f = S.unit := by
  unfold cut CentralSplit.unit
  calc (Z.unit ≫ d.adjoint S.j) ≫ S.j ≫ f ≫ d.adjoint S.j
      = Z.unit ≫ ((d.adjoint S.j ≫ S.j) ≫ f) ≫ d.adjoint S.j := by simp only [Category.assoc]
    _ = (Z.unit ≫ f) ≫ (d.adjoint S.j ≫ S.j) ≫ d.adjoint S.j := by
        rw [← hf]; simp only [Category.assoc]
    _ = Z.unit ≫ d.adjoint S.j := by rw [hu, S.π_adj]

/-- The adjoint of the corner multiplication, written through `j` and the comultiplication of `Z`. -/
theorem adjoint_mul : d.adjoint S.mul =
    S.j ≫ d.adjoint Z.mul ≫ (Z.obj ◁ d.adjoint S.j) ≫ (d.adjoint S.j ▷ S.E) := by
  unfold CentralSplit.mul
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint, Category.assoc]

/-- The middle of a cut row: `(j^* ⊗ j^*)(g ⊗ g')(j ⊗ j)` read through the corner projections. -/
theorem middle_cut (g g' : S.E ⟶ S.E) :
    (Z.obj ◁ d.adjoint S.j) ≫ (d.adjoint S.j ▷ S.E) ≫ (g ⊗ₘ g') ≫ (S.j ▷ S.E) ≫ (Z.obj ◁ S.j) =
      (d.adjoint S.j ≫ g ≫ S.j) ⊗ₘ (d.adjoint S.j ≫ g' ≫ S.j) := by
  have e1 : (Z.obj ◁ d.adjoint S.j) ≫ (d.adjoint S.j ▷ S.E) = d.adjoint S.j ⊗ₘ d.adjoint S.j :=
    (MonoidalCategory.tensorHom_def' _ _).symm
  have e2 : (S.j ▷ S.E) ≫ (Z.obj ◁ S.j) = S.j ⊗ₘ S.j := (MonoidalCategory.tensorHom_def _ _).symm
  rw [← Category.assoc, e1, e2, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom]

/-- The multiplication of `Z` maps the product of two corners into the corner. -/
theorem pp_tensor_mul : ((d.adjoint S.j ≫ S.j) ⊗ₘ (d.adjoint S.j ≫ S.j)) ≫ Z.mul =
    Z.mul ≫ (d.adjoint S.j ≫ S.j) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, S.pp_mul]

/-- **A vacuum row cuts to a vacuum row of the corner.** -/
theorem cut_row {f : Z.obj ⟶ Z.obj} (c : ℂ) (hf : S.Keeps f)
    (h : d.adjoint Z.mul ≫ (f ⊗ₘ f) ≫ Z.mul = c • f) :
    d.adjoint S.mul ≫ (S.cut f ⊗ₘ S.cut f) ≫ S.mul = c • S.cut f := by
  have m := S.middle_cut (S.cut f) (S.cut f)
  rw [S.j_cut f hf] at m
  have e : (f ≫ (d.adjoint S.j ≫ S.j)) ⊗ₘ (f ≫ (d.adjoint S.j ≫ S.j)) =
      (f ⊗ₘ f) ≫ ((d.adjoint S.j ≫ S.j) ⊗ₘ (d.adjoint S.j ≫ S.j)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
  rw [S.adjoint_mul]
  unfold CentralSplit.mul
  calc (S.j ≫ d.adjoint Z.mul ≫ (Z.obj ◁ d.adjoint S.j) ≫ (d.adjoint S.j ▷ S.E)) ≫
        (S.cut f ⊗ₘ S.cut f) ≫ (S.j ▷ S.E) ≫ (Z.obj ◁ S.j) ≫ Z.mul ≫ d.adjoint S.j
      = S.j ≫ d.adjoint Z.mul ≫ ((Z.obj ◁ d.adjoint S.j) ≫ (d.adjoint S.j ▷ S.E) ≫
          (S.cut f ⊗ₘ S.cut f) ≫ (S.j ▷ S.E) ≫ (Z.obj ◁ S.j)) ≫ Z.mul ≫ d.adjoint S.j := by
        simp only [Category.assoc]
    _ = S.j ≫ (d.adjoint Z.mul ≫ (f ⊗ₘ f) ≫ Z.mul) ≫ (d.adjoint S.j ≫ S.j) ≫ d.adjoint S.j := by
        rw [m, e]; simp only [Category.assoc]; rw [reassoc_of% S.pp_tensor_mul]
    _ = c • S.cut f := by
        rw [h, S.π_adj, Linear.smul_comp, Linear.comp_smul]; rfl

/-- **An exposed row cuts to an exposed row of the corner.** -/
theorem cut_exposed {f : Z.obj ⟶ Z.obj} (c : ℂ) (hf : S.Keeps f)
    (h : d.adjoint Z.mul ≫ (f ▷ Z.obj) ≫ Z.mul = c • 𝟙 Z.obj) :
    d.adjoint S.mul ≫ (S.cut f ▷ S.E) ≫ S.mul = c • 𝟙 S.E := by
  have m := S.middle_cut (S.cut f) (𝟙 S.E)
  rw [S.j_cut f hf, Category.id_comp] at m
  have e : (f ≫ (d.adjoint S.j ≫ S.j)) ⊗ₘ (d.adjoint S.j ≫ S.j) =
      (f ▷ Z.obj) ≫ ((d.adjoint S.j ≫ S.j) ⊗ₘ (d.adjoint S.j ≫ S.j)) := by
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  rw [show S.cut f ▷ S.E = S.cut f ⊗ₘ 𝟙 S.E by rw [MonoidalCategory.tensorHom_id], S.adjoint_mul]
  unfold CentralSplit.mul
  calc (S.j ≫ d.adjoint Z.mul ≫ (Z.obj ◁ d.adjoint S.j) ≫ (d.adjoint S.j ▷ S.E)) ≫
        (S.cut f ⊗ₘ 𝟙 S.E) ≫ (S.j ▷ S.E) ≫ (Z.obj ◁ S.j) ≫ Z.mul ≫ d.adjoint S.j
      = S.j ≫ d.adjoint Z.mul ≫ ((Z.obj ◁ d.adjoint S.j) ≫ (d.adjoint S.j ▷ S.E) ≫
          (S.cut f ⊗ₘ 𝟙 S.E) ≫ (S.j ▷ S.E) ≫ (Z.obj ◁ S.j)) ≫ Z.mul ≫ d.adjoint S.j := by
        simp only [Category.assoc]
    _ = S.j ≫ (d.adjoint Z.mul ≫ (f ▷ Z.obj) ≫ Z.mul) ≫ (d.adjoint S.j ≫ S.j) ≫ d.adjoint S.j := by
        rw [m, e]; simp only [Category.assoc]; rw [reassoc_of% S.pp_tensor_mul]
    _ = c • 𝟙 S.E := by
        rw [h, S.π_adj, Linear.smul_comp, Linear.comp_smul, Category.id_comp, S.iso]

end CentralSplit

namespace EndAlgebra

namespace FrobeniusProbe

open MoritaDict

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- **A probe map commuting with the host corresponds to its descent** across `χ`. -/
theorem rel_descend (he : A.EvNorm) {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) :
    Rel X.chiL X.chiL g (X.descend g) :=
  X.chi_descend he hg

/-- Commutation with the host is preserved by scalar multiplication. -/
theorem hostComm_smul (c : ℂ) {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) : X.HostComm (c • g) := by
  unfold HostComm at *
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, hg, MonoidalLinear.smul_whiskerRight,
    Linear.comp_smul]

/-- **The descent is linear.** -/
theorem descend_smul (he : A.EvNorm) (c : ℂ) {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) :
    X.descend (c • g) = c • X.descend g := by
  apply A.whiskerLeft_injective he
  rw [X.whiskerLeft_descend he (X.hostComm_smul c hg), MonoidalLinear.whiskerLeft_smul,
    X.whiskerLeft_descend he hg, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- **A map fixing the unit of `D` descends to a map fixing the unit of `P`.** -/
theorem unitP_descend (he : A.EvNorm) {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g)
    (hu : X.DF.unit ≫ g = X.DF.unit) : X.unitP ≫ X.descend g = X.unitP :=
  Rel.eq_of_eq (unitDict_unitary (d := d)) (A.whiskerLeft_injective he)
    ((X.rel_unit he).comp (X.rel_descend he hg)) (X.rel_unit he) hu

/-- The tensor product of two probe maps corresponds to the tensor product of their descents. -/
theorem rel_tensor_descend (he : A.EvNorm) {g g' : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g)
    (hg' : X.HostComm g') :
    Rel (tens X.chiL X.chiL) (tens X.chiL X.chiL) (g ⊗ₘ g') (X.descend g ⊗ₘ X.descend g') := by
  have h := ((X.rel_descend he hg).whiskerRight X.chiL).comp ((X.rel_descend he hg').whiskerLeft X.chiL)
  rwa [← MonoidalCategory.tensorHom_def, ← MonoidalCategory.tensorHom_def] at h

/-- **The product row of the descents is the descent of the product row.** -/
theorem descend_mulRow (he : A.EvNorm) {g g' k : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g)
    (hg' : X.HostComm g') (hk : X.HostComm k)
    (h : d.adjoint X.DF.mul ≫ (g ⊗ₘ g') ≫ X.DF.mul = k) :
    d.adjoint X.mulP ≫ (X.descend g ⊗ₘ X.descend g') ≫ X.mulP = X.descend k := by
  have U2 := tens_unitary X.chiL_dictUnitary X.chiL_dictUnitary
  have Hc := (X.rel_mul he).adjoint U2 X.chiL_dictUnitary
  have H := (Hc.comp (X.rel_tensor_descend he hg hg')).comp (X.rel_mul he)
  simp only [Category.assoc] at H
  exact Rel.eq_of_eq X.chiL_dictUnitary (A.whiskerLeft_injective he) H (X.rel_descend he hk) h

/-- **A vacuum row of `D` holds for the descent**: `μ^* (g ⊗ g) μ = c g` on `D` gives the same on `P`. -/
theorem descend_vacuumRow (he : A.EvNorm) (c : ℂ) {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g)
    (h : d.adjoint X.DF.mul ≫ (g ⊗ₘ g) ≫ X.DF.mul = c • g) :
    d.adjoint X.mulP ≫ (X.descend g ⊗ₘ X.descend g) ≫ X.mulP = c • X.descend g := by
  rw [X.descend_mulRow he hg hg (X.hostComm_smul c hg) h, X.descend_smul he c hg]

/-- **An exposed row of `D` holds for the descent**: `μ^* (g ⊗ 1) μ = c 1` on `D` gives the same on
`P`. -/
theorem descend_exposed (he : A.EvNorm) (c : ℂ) {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g)
    (h : d.adjoint X.DF.mul ≫ (g ▷ X.DF.obj) ≫ X.DF.mul = c • 𝟙 X.DF.obj) :
    d.adjoint X.mulP ≫ (X.descend g ▷ X.P) ≫ X.mulP = c • 𝟙 X.P := by
  have h' : d.adjoint X.DF.mul ≫ (g ⊗ₘ 𝟙 X.DF.obj) ≫ X.DF.mul = c • 𝟙 X.DF.obj := by
    rw [MonoidalCategory.tensorHom_id]
    exact h
  have e : X.descend g ▷ X.P = X.descend g ⊗ₘ X.descend (𝟙 X.DF.obj) := by
    rw [X.descend_id he, MonoidalCategory.tensorHom_id]
  rw [e, X.descend_mulRow he hg X.hostComm_id (X.hostComm_smul c X.hostComm_id) h',
    X.descend_smul he c X.hostComm_id, X.descend_id he]

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
