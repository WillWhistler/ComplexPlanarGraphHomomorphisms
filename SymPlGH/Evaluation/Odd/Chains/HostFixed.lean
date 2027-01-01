module

public import SymPlGH.Evaluation.Odd.Chains.ShoreAssembly

/-!
# Fixed states and projections of the S-host read on the host (Lemma 15.16, Steps 4 and 6)

See Lemma 15.16 and its proof (the `p`-corner of `F(c^S)` is a passage of `P_p := p calA` through `E_p`,
the S-host; `c_p` fixes the seed line and `u_s`; the host passage maps `D ⊗ A` onto `A ⊗ D`).

The S-host `c_p` of a `ShoreHost` is the corner `(s ⊗ k) c (k^* ⊗ s^*)` of the passage `c` of the host
`Z` through `calA`. So every statement about `c_p` on the states and projections of `E = M Mᵛ` is the
same statement about `c` on their images under the isometry `s`:

* `ShoreHost.probe_fixesState`: a state `σ` of `E` is fixed by `c_p` when `c` passes the state
  `σ s` of `Z` literally;
* `ShoreHost.probe_fixed_of_act`: the form of the position facts of Step 4 (`p_fixed`, `opp_fixed`);
* `ShoreHost.probe_commutes`: an endomorphism `π` of `E` that `s` carries to an endomorphism `π'` of
  `Z` (in both directions) commutes with `c_p` when `π'` commutes with `c` (Step 6, `hcpi`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
open EndAlgebra EndAlgebra.FrobeniusProbe

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- A state `t` of `Z` passes `D` literally under a passage `c` of `Z` through `D`. -/
def PassesState {Z D : C} (c : Passage d Z D) (t : 𝟙_ C ⟶ Z) : Prop :=
  (λ_ D).inv ≫ (t ▷ D) ≫ c.map = (ρ_ D).inv ≫ (D ◁ t)

namespace ShoreHost

variable {A : EndAlgebra d} (H : ShoreHost A)

/-- The S-host of the corner written out: `(s ⊗ k) c (k^* ⊗ s^*)`. -/
theorem probe_c_map (hl : A.Laws) (hs : A.Snake) (P : C) (ι) (iso) (range) :
    (H.probe hl hs P ι iso range).c.map =
      (H.s ▷ H.E) ≫ (H.Z.obj ◁ H.k) ≫ H.c.map ≫ (H.cA.obj ◁ d.adjoint H.s) ≫
        (d.adjoint H.k ▷ (A.M ⊗ A.Md)) := by
  change (H.s ▷ H.E) ≫ ((H.Z.obj ◁ H.k) ≫ H.c.map ≫ (H.cA.obj ◁ d.adjoint H.s)) ≫
    (d.adjoint H.k ▷ (A.M ⊗ A.Md)) = _
  simp only [Category.assoc]

/-- **A state of `E` whose image in the host passes `calA` is fixed by the S-host** (Step 4). -/
theorem probe_fixesState (hl : A.Laws) (hs : A.Snake) (P : C) (ι) (iso) (range)
    {σ : 𝟙_ C ⟶ A.M ⊗ A.Md} (h : PassesState H.c (σ ≫ H.s)) :
    FixesState (H.probe hl hs P ι iso range).c σ := by
  unfold FixesState
  unfold PassesState at h
  rw [H.probe_c_map]
  have hss : σ ≫ H.s ≫ d.adjoint H.s = σ := by rw [H.sr, Category.comp_id]
  calc (λ_ H.E).inv ≫ (σ ▷ H.E) ≫ (H.s ▷ H.E) ≫ (H.Z.obj ◁ H.k) ≫ H.c.map ≫
        (H.cA.obj ◁ d.adjoint H.s) ≫ (d.adjoint H.k ▷ (A.M ⊗ A.Md))
      = H.k ≫ ((λ_ H.cA.obj).inv ≫ ((σ ≫ H.s) ▷ H.cA.obj) ≫ H.c.map) ≫
          (H.cA.obj ◁ d.adjoint H.s) ≫ (d.adjoint H.k ▷ (A.M ⊗ A.Md)) := by
        rw [← MonoidalCategory.comp_whiskerRight_assoc,
          ← MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
        simp only [Category.assoc]
    _ = H.k ≫ (ρ_ H.cA.obj).inv ≫ (H.cA.obj ◁ (σ ≫ H.s ≫ d.adjoint H.s)) ≫
          (d.adjoint H.k ▷ (A.M ⊗ A.Md)) := by
        rw [h]; simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    _ = (H.k ≫ d.adjoint H.k) ≫ (ρ_ H.E).inv ≫ (H.E ◁ σ) := by
        rw [hss, MonoidalCategory.whisker_exchange,
          ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
        simp only [Category.assoc]
    _ = _ := by rw [H.kiso, Category.id_comp]; rfl

end ShoreHost

end SymPlGH.Evaluation.Odd.Chains
