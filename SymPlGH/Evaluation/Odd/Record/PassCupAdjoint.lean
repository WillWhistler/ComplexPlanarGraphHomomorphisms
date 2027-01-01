module

public import SymPlGH.Evaluation.Odd.Codes.FrobMergeLaws
public import SymPlGH.Core.SuccessivePassageUnitarity

/-!
# The adjoint blocks of a passage of a code through the cup (Lemmas 13.19 and 13.28)

Lemma 13.28 (naturality for the products, units and their adjoints), Lemma 13.19 (a carrier passed by the
codes).

A passage `T` of a code through a carrier is unitary and natural for the product and the unit. So it is natural for
the adjoint of the product, hence for the cup `m^* η`: the cup passes the carrier,
`Σ_(w, w') cup(w, w') B(v, w) B(v', w') = cup(v, v') 1` (`FrobPassLaws.cup_blocks`), `B(o, i)` the blocks of `T`. With
the unitarity of the blocks, `Σ_o B(o, i)† B(o, i') = [i = i']` (`FrobPassLaws.sum_block_adj_mul`), the adjoint blocks
are the blocks bent by the cup: `Σ_(z') cup(z', k) B(z', z)† = Σ_c cup(z, c) B(k, c)`
(`FrobPassLaws.cup_adj_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

namespace FrobPassLaws

variable {K : FrobCode} {Y : Type} [Fintype Y] [DecidableEq Y] {T : Matrix (Y × K.H) (K.H × Y) ℂ}

/-- **The blocks of a passage are unitary in the passing coordinate**: `Σ_o B(o, i)† B(o, i') = [i = i']`. -/
theorem sum_block_adj_mul (L : FrobPassLaws K T) (i i' : K.H) :
    ∑ o, (passageBlock T o i)ᴴ * passageBlock T o i' = if i = i' then 1 else 0 := by
  ext y₁ y₂
  have e := congrFun (congrFun L.iso (i, y₁)) (i', y₂)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply] at e
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]
  rw [Finset.sum_comm, e]
  by_cases h : i = i'
  · subst h
    simp [Matrix.one_apply]
  · simp [h]

/-- **The cup passes the carrier** (Lemma 13.28: naturality for the adjoints): `Σ_(w, w') cup(w, w') B(v, w) B(v', w') =
cup(v, v') 1`. -/
theorem cup_blocks (L : FrobPassLaws K T) (v v' : K.H) :
    ∑ w : K.H × K.H, K.cup w.1 w.2 • (passageBlock T v w.1 * passageBlock T v' w.2) = K.cup v v' • 1 := by
  have hS := successiveCablePassage_unitary T T L.iso L.coiso L.iso L.coiso
  have hadj := MatrixPassNatural.adjoint L.mul hS.2 L.iso
  have hc := MatrixPassNatural.mul hadj L.unit
  have hb := (matrixPassNatural_iff_block _ _ _).1 hc (v, v') ()
  have hu : passageBlock (unitCarrierPassage (H := Y)) () () = 1 := by
    ext y z
    rfl
  simp only [Fintype.sum_unique, hu] at hb
  exact hb

/-- **The adjoint blocks of a passage are its blocks bent by the cup** (Lemmas 13.19 and 13.28):
`Σ_(z') cup(z', k) B(z', z)† = Σ_c cup(z, c) B(k, c)`. -/
theorem cup_adj_blocks (L : FrobPassLaws K T) (z k : K.H) :
    ∑ z', K.cup z' k • (passageBlock T z' z)ᴴ = ∑ c, K.cup z c • passageBlock T k c := by
  calc ∑ z', K.cup z' k • (passageBlock T z' z)ᴴ
      = ∑ z', (passageBlock T z' z)ᴴ * (K.cup z' k • (1 : Matrix Y Y ℂ)) := by
        simp only [Matrix.mul_smul, Matrix.mul_one]
    _ = ∑ z', (passageBlock T z' z)ᴴ *
          ∑ w : K.H × K.H, K.cup w.1 w.2 • (passageBlock T z' w.1 * passageBlock T k w.2) := by
        simp only [cup_blocks L]
    _ = ∑ w : K.H × K.H, K.cup w.1 w.2 •
          ((∑ z', (passageBlock T z' z)ᴴ * passageBlock T z' w.1) * passageBlock T k w.2) := by
        simp only [Matrix.mul_sum, Matrix.mul_smul, Finset.sum_mul, Finset.smul_sum, Matrix.mul_assoc]
        exact Finset.sum_comm
    _ = ∑ w : K.H × K.H, K.cup w.1 w.2 • ((if z = w.1 then 1 else 0) * passageBlock T k w.2) := by
        simp only [sum_block_adj_mul L]
    _ = ∑ c, K.cup z c • passageBlock T k c := by
        rw [Fintype.sum_prod_type]
        simp only [ite_mul, Matrix.one_mul, Matrix.zero_mul, smul_ite, smul_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_ite_eq]
        simp

end FrobPassLaws

end SymPlGH.Evaluation.Odd.Codes
