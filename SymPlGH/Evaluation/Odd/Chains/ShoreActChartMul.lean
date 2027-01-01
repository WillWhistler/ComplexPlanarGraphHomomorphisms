module

public import SymPlGH.Evaluation.Odd.Chains.ShoreRealize

@[expose] public section

attribute [local simp] Function.swap

/-!
# The left action of the corner probe in the S-host chart is multiplicative (Lemma 15.16 and Section 15)

Lemma 15.16 and Section 15 (the host `Z` with the product of the chart).

The left action `actChart` of the corner probe `D` on the cut wire `M` sends `d` to `s^*(ζ(k d ⊗ u_B))` in
`E = M Mᵛ`. The splitting `k` of `p calA` is multiplicative, the host map `s` is an isometric algebra map onto the
`p`-cut of `Z`, and every map commutes with the central cut `p`. So when `a ↦ ζ(a ⊗ u_B)` multiplies the products
of `calA` into the product of `Z` up to a scalar `τ`, the action carries the product of `D` to `τ` times the product
of `E` (`actChart_mul`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

namespace BimCat

open MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace ShorePackages

variable {z : K} {hz : ∀ a, z * a = a * z} {W : BimCat F} {hidem : z * z = z} {hstar : star z = z}
  {c : ℂ} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))} {ho hq : ℕ}
  {own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  (S : ShorePackages z hz W hidem hstar c seed dim own opp)
  {B : BimCat F} (ζ : S.H.cA.obj ⊗ B ⟶ S.H.Z.obj) (uB : 𝟙_ (BimCat F) ⟶ B)

/-- The map `a ↦ ζ(a ⊗ u_B)` of `calA` into the host. -/
def zetaUnit : S.H.cA.obj ⟶ S.H.Z.obj := (ρ_ S.H.cA.obj).inv ≫ (S.H.cA.obj ◁ uB) ≫ ζ

/-- **The product of `E = M Mᵛ` through the host map** (Section 15): `s` is an isometric algebra map. -/
theorem A_mul_eq_host : S.A.mul = (S.H.s ⊗ₘ S.H.s) ≫ S.H.Z.mul ≫ adj S.H.s := by
  have hsr : S.H.s ≫ adj S.H.s = 𝟙 _ := S.H.sr
  calc S.A.mul = (S.A.mul ≫ S.H.s) ≫ adj S.H.s := by rw [Category.assoc, hsr, Category.comp_id]
    _ = ((S.H.s ▷ _) ≫ (_ ◁ S.H.s) ≫ S.H.Z.mul) ≫ adj S.H.s := by rw [← S.H.smul]
    _ = (S.H.s ⊗ₘ S.H.s) ≫ S.H.Z.mul ≫ adj S.H.s := by
        rw [MonoidalCategory.tensorHom_def]
        simp only [Category.assoc]

/-- **The left action of the corner probe is multiplicative** (Lemma 15.16 and Section 15): when `a ↦ ζ(a ⊗ u_B)`
carries the product of `calA` to `τ` times the product of the host, the action carries the product of the corner
probe to `τ` times the product of `E = M Mᵛ`. -/
theorem actChart_mul {τ : ℂ}
    (hζm : (S.zetaUnit ζ uB ⊗ₘ S.zetaUnit ζ uB) ≫ S.H.Z.mul = τ • (S.H.cA.mul ≫ S.zetaUnit ζ uB)) :
    (S.actChart ζ uB ⊗ₘ S.actChart ζ uB) ≫ S.A.mul = τ • (S.probe.DF.mul ≫ S.actChart ζ uB) := by
  have hk : S.kD ≫ unitLeft S.H.p S.H.cA.obj = S.kD := by
    rw [← S.kD_range, ← Category.assoc, S.kD_iso, Category.id_comp]
  have hsr : adj S.H.s ≫ S.H.s = unitLeft S.H.p S.H.Z.obj := S.H.srange
  have hcut : (S.kD ≫ S.zetaUnit ζ uB ≫ adj S.H.s) ≫ S.H.s = S.kD ≫ S.zetaUnit ζ uB := by
    rw [Category.assoc, Category.assoc, hsr, ← unitLeft_natural, ← Category.assoc, hk]
  have hkm : (S.kD ⊗ₘ S.kD) ≫ S.H.cA.mul = S.probe.DF.mul ≫ S.kD := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc]
    exact S.H.corner.kmul
  have hact : S.actChart ζ uB = S.kD ≫ S.zetaUnit ζ uB ≫ adj S.H.s := by
    unfold actChart zetaUnit
    simp only [Category.assoc]
  rw [S.A_mul_eq_host, hact]
  calc ((S.kD ≫ S.zetaUnit ζ uB ≫ adj S.H.s) ⊗ₘ (S.kD ≫ S.zetaUnit ζ uB ≫ adj S.H.s)) ≫
        (S.H.s ⊗ₘ S.H.s) ≫ S.H.Z.mul ≫ adj S.H.s
      = (((S.kD ≫ S.zetaUnit ζ uB ≫ adj S.H.s) ≫ S.H.s) ⊗ₘ ((S.kD ≫ S.zetaUnit ζ uB ≫ adj S.H.s) ≫ S.H.s)) ≫
          S.H.Z.mul ≫ adj S.H.s := by
        rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
    _ = (S.kD ⊗ₘ S.kD) ≫ ((S.zetaUnit ζ uB ⊗ₘ S.zetaUnit ζ uB) ≫ S.H.Z.mul) ≫ adj S.H.s := by
        rw [hcut, ← MonoidalCategory.tensorHom_comp_tensorHom]
        simp only [Category.assoc]
    _ = τ • (((S.kD ⊗ₘ S.kD) ≫ S.H.cA.mul) ≫ S.zetaUnit ζ uB ≫ adj S.H.s) := by
        rw [hζm, Linear.smul_comp, Linear.comp_smul]
        simp only [Category.assoc]
    _ = τ • (S.probe.DF.mul ≫ S.kD ≫ S.zetaUnit ζ uB ≫ adj S.H.s) := by
        rw [hkm, Category.assoc]

end ShorePackages

end BimCat

end SymPlGH.Evaluation.Odd.Chains
