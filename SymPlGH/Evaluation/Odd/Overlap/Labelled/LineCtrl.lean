module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.LineSwap

/-!
# The controlled conjugation of a line code

Lemma 15.21 (the conjugation of the code projection by a line unitary
acting on both legs of `End(X)`, an actual controlled map, from which one actual map gives the
multiplication table).

`ctrlG = (1 ⊗ lineMul)(Δ ⊗ 1)` on `[t,t] ++ [t,t]` is `∑_a |ŵ_a⟩⟨ŵ_a| ⊗ W_a / Tr(u_a^* u_a)`
(`ctrlG_eq`), with `W_a (X ⊗ Y) = u_a X^Γ ⊗ Y^Γ u_a^*` the conjugation by the line unitary on
the two legs, the grading `Γ` raised to the parity of `u_a`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace LabelledProd

open Matrix
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure

variable {S : SiteAlphabet} {t : Fin S.types}

/-- The grading raised to `e`, acting on the vectors of the site. -/
def Gm (e : ZMod 2) : SiteMatrix ℂ S [t] [t] :=
  Matrix.diagonal fun y => Algebra.Super.sgn (e * siteParity S y.1)

/-- The matrix `Gm e` acts on vectorised matrices as graded conjugation. -/
theorem Gm_mulVec (e : ZMod 2) (X : SiteMat S t) : Gm e *ᵥ vecOf X = vecOf (gconj e X) := by
  funext y; rw [Gm, mulVec_diagonal]; rfl

/-- Reassociation of a six-fold vector Kronecker product. -/
theorem reassoc6 (p q z : WordSiteIdx S [t, t] → ℂ) :
    vkron (X := [t, t] ++ [t, t]) (X' := [t, t]) (vkron (X := [t, t]) (X' := [t, t]) p q) z =
      vkron (X := [t, t]) (X' := [t, t] ++ [t, t]) p (vkron (X := [t, t]) (X' := [t, t]) q z) := by
  funext ⟨y₁, y₂, y₃, y₄, y₅, y₆, ⟨⟩⟩
  change p (y₁, y₂, ()) * q (y₃, y₄, ()) * z (y₅, y₆, ()) =
    p (y₁, y₂, ()) * (q (y₃, y₄, ()) * z (y₅, y₆, ()))
  ring

variable {d : ℕ} (u : Fin d → SiteMat S t) (pd : Fin d → ZMod 2)

/-- The conjugation by a line unitary on the two legs of the code word. -/
def Wop (a : Fin d) : SiteMatrix ℂ S [t, t] [t, t] :=
  siteKron (Lmat (u a) * Gm (pd a)) (Rmat (u a)ᴴ * Gm (pd a))

/-- The controlled line operator at `a` sends the tensor of vectorised `X` and `Y` to the tensor of
    vectorised `u a * gconj (pd a) X` and `gconj (pd a) Y * (u a)ᴴ`. -/
theorem Wop_apply (a : Fin d) (X Y : SiteMat S t) :
    Wop u pd a *ᵥ vkron (X := [t]) (X' := [t]) (vecOf X) (vecOf Y) =
      vkron (X := [t]) (X' := [t]) (vecOf (u a * gconj (pd a) X))
        (vecOf (gconj (pd a) Y * (u a)ᴴ)) := by
  rw [Wop, siteKron_mulVec_vkron, ← mulVec_mulVec, ← mulVec_mulVec, Gm_mulVec, Gm_mulVec,
    Lmat_mulVec, Rmat_mulVec, matOfVec_vecOf, matOfVec_vecOf]

/-- The controlled conjugation. -/
def ctrlG : SiteMatrix ℂ S [t, t, t, t] [t, t, t, t] :=
  mulW (B := WordSiteIdx S [t, t, t, t, t, t])
    (siteKron (1 : SiteMatrix ℂ S [t, t] [t, t]) (lineMul t))
    (siteKron (copyM u) (1 : SiteMatrix ℂ S [t, t] [t, t]))

variable (hne : ∀ a, u a ≠ 0) (horth : ∀ a b, a ≠ b → trace ((u a)ᴴ * u b) = 0)
  (hhom : ∀ a, Algebra.Super.IsHom (sitePar S t) (pd a) (u a))
include hne horth hhom

/-- The controlled conjugation of a line code as a sum over the lines. -/
theorem ctrlG_eq : ctrlG u = ∑ a, siteKron (vecMulVec (wv u a) (star (wv u a)))
    ((sq u a)⁻¹ • Wop u pd a) := by
  refine ext_vkron_nested (X := [t, t]) (X₁ := [t]) (X₂ := [t]) fun v x y => ?_
  rw [ctrlG, mulW, ← mulVec_mulVec, siteKron_mulVec_vkron, one_mulVec, copy_mulVec u hne horth,
    vkron_sum_left, mulVec_sum, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [vkron_smul_left, mulVec_smul, reassoc6, siteKron_mulVec_vkron, one_mulVec,
    siteKron_mulVec_vkron, vecMulVec_mulVec, op_smul_eq_smul, vkron_smul_left, smul_mulVec]
  congr 2
  rw [wv, lineVec_eq, vkron_smul_left, mulVec_smul, ← vecOf_matOfVec x, ← vecOf_matOfVec y,
    lineMul_apply _ _ _ _ (hhom a).conjTranspose, Wop_apply]

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
