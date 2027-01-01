module

public import SymPlGH.Evaluation.Odd.Structure.OuterPositionUnitTrace
public import SymPlGH.Evaluation.Odd.Structure.OuterCarrierMates
public import SymPlGH.Evaluation.Odd.Chains.BimTraceRange
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostOpen

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner of the host carrier lies in the range of the host chart (Lemma 15.16, `hZ`)

Lemma 15.16 (`F(Z_R)` is the sum over the right positions `j` of the `E_(z^R_j)`).

The dimension count: on `E = F(L1 ⊗ Lv)` every block of the passage of `O_R` has trace `|S| q`
(`trace_tensorMate_block`: the blocks of `L1` have trace `|S|`, those of `Lv` are their transposes),
so `Tr_E(l(z) r(z)) = |S| q τ(z)`; on `F(D_L ⊗ A_R)` the copied point passes by unit blocks, so
`Tr(l(z) r(z)) = |S| q τ(z)` as well. Hence the chart `F(G_L)` restricted to `p F(Z_R) p` is onto
`p E p` (`OuterOpening.hostChart_cornerRange`, the hypothesis `hZ` of `hostMap_iso`), by
`BimCat.cornerUnit_comp_adj_comp_of_trace`. The argument holds at any copied point whose blocks have these traces
(`OuterOpening.hostChart_cornerRange_of`); the mirror shore uses it at the point of `O_L`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  {C : MaskedHadamardClassNumbering H S}

/-- **The blocks of `O_R` through `L1 ⊗ Lv` have trace `|S| |I|`.** -/
theorem trace_tensorMate_block (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) {N : ℕ}
    (hN : 1 ≤ N) (laws : ChargedDualLaws (transportCodePassage (normalizedSource H) C.chargedPassage) N)
    (b x : Fin (Fintype.card I / S.card)) :
    (passageBlock (successiveCarrierPassage
        (carrierPowerPassage (transportCodePassage (normalizedSource H) C.chargedPassage) 1)
        (carrierPowerPassage (transportCodePassage (normalizedSource H) C.chargedPassage) (N - 1))) b x).trace =
      (S.card : ℂ) * Fintype.card I := by
  rw [passageBlock_successiveCarrierPassage, Matrix.trace_sum]
  have hterm : ∀ h : Fin (Fintype.card I / S.card),
      (passageBlock (carrierPowerPassage (transportCodePassage (normalizedSource H) C.chargedPassage) 1) h x ⊗ₖ
        passageBlock (carrierPowerPassage (transportCodePassage (normalizedSource H) C.chargedPassage) (N - 1))
          b h).trace = (S.card : ℂ) * S.card := by
    intro h
    rw [Matrix.trace_kronecker, SymPlGH.Evaluation.Odd.passageBlock_mate hN laws, Matrix.trace_transpose,
      F.trace_transportedBlock hadamard, F.trace_transportedBlock hadamard]
  rw [Finset.sum_congr rfl (fun h _ => hterm h), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h' : (S.card : ℂ) * ((Fintype.card I / S.card : ℕ) : ℂ) = Fintype.card I := by
    rw [← Nat.cast_mul, card_mul_classCount C]
  rw [← h']
  ring

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.TwoSorted
open scoped Kronecker

namespace Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The two-sided action of a self-adjoint central element is self-adjoint. -/
theorem cornerUnit_adj (z : K) (hz : ∀ a, z * a = a * z) (hstar : star z = z) (X : BimCat F) :
    adj (unitLeft (centralUnit z hz) X ≫ unitRight (centralUnit z hz) X) =
      unitLeft (centralUnit z hz) X ≫ unitRight (centralUnit z hz) X := by
  apply mat_injective
  simp only [mat_adj, mat_comp, mat_unitLeft, mat_unitRight]
  rw [conjTranspose_mul, ← X.bim.left_star, ← X.bim.right_star, hstar, X.bim.commute]

/-- The two-sided action of a central idempotent is idempotent. -/
theorem cornerUnit_idem (z : K) (hz : ∀ a, z * a = a * z) (hidem : z * z = z) (X : BimCat F) :
    (unitLeft (centralUnit z hz) X ≫ unitRight (centralUnit z hz) X) ≫
        (unitLeft (centralUnit z hz) X ≫ unitRight (centralUnit z hz) X) =
      unitLeft (centralUnit z hz) X ≫ unitRight (centralUnit z hz) X := by
  apply mat_injective
  simp only [mat_comp, mat_unitLeft, mat_unitRight]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (X.bim.left z), X.bim.commute, Matrix.mul_assoc,
    ← map_mul, hidem, ← Matrix.mul_assoc, ← map_mul, ← op_mul, hidem]

end Chains.BimCat


namespace OuterOpening

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F)

/-- **`hZ` at a copied point** (Lemma 15.16): for an isometric natural chart `g : H → P ⊗ Q` from a carrier passed
literally at the point `x` of the code `s`, whose passage through `P ⊗ Q` has blocks of trace `|Z|` at `x`, the corner
`p E p` of `E = F(P ⊗ Q)` at the position `p` of `x` lies in the range of the opened chart. -/
theorem hostChart_cornerRange_of {Y Y' Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    [Fintype Z] [DecidableEq Z] {H : F.Carrier Z} {P : F.Carrier Y} {Q : F.Carrier Y'}
    {s : σ} {x : F.X s} (flips : F.PointFlips s x)
    (hHB : ∀ x', passageBlock (H.pass s) x' x = if x' = x then 1 else 0)
    (hB : ∀ b, (passageBlock ((P.tensor Q).pass s) b x).trace = (Fintype.card Z : ℂ))
    {g : Matrix (Y × Y') Z ℂ} (hG : CodeFamily.Carrier.Hom H (P.tensor Q) g) (hgi : gᴴ * g = 1)
    {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
    (pH : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass H O.sort O.res.ι) (V * Vᴴ))
    (pE : PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
      (F.compPass (P.tensor Q) O.sort O.res.ι) (V * Vᴴ))
    (i : Fin (O.n + 2)) (hi : O.sort i = s)
    (hz : ∀ b, (⟨cornerHom hV (O.position x i), _, rfl⟩ : cornerAlg hV) * b =
      b * ⟨cornerHom hV (O.position x i), _, rfl⟩)
    (hidem : (⟨cornerHom hV (O.position x i), _, rfl⟩ : cornerAlg hV) * ⟨cornerHom hV (O.position x i), _, rfl⟩ =
      ⟨cornerHom hV (O.position x i), _, rfl⟩)
    (hstar : star (⟨cornerHom hV (O.position x i), _, rfl⟩ : cornerAlg hV) =
      ⟨cornerHom hV (O.position x i), _, rfl⟩) :
    unitLeft (centralUnit _ hz) (carrierData O.res (P.tensor Q) hV hp pE).letter ≫
        unitRight (centralUnit _ hz) (carrierData O.res (P.tensor Q) hV hp pE).letter ≫
        adj (carrierHom O.res hV hp hG pH pE) ≫ carrierHom O.res hV hp hG pH pE =
      unitLeft (centralUnit _ hz) (carrierData O.res (P.tensor Q) hV hp pE).letter ≫
        unitRight (centralUnit _ hz) (carrierData O.res (P.tensor Q) hV hp pE).letter := by
  refine cornerUnit_comp_adj_comp_of_trace _ (carrierHom_iso_of O.res hV hp P Q pE H hG pH hgi)
    _ (Chains.BimCat.cornerUnit_adj _ hz hstar _) (Chains.BimCat.cornerUnit_idem _ hz hidem _) ?_
  simp only [mat_comp, mat_unitLeft, mat_unitRight]
  rw [Matrix.trace_mul_comm, Matrix.trace_mul_comm ((carrierData O.res (P.tensor Q) hV hp pE).letter.bim.right _)]
  rw [O.trace_position_unitBlock H hV hp pH flips i (fun b => (hHB b).trans (by split_ifs <;> rfl)) hidem,
    O.trace_position (P.tensor Q) hV hp pE x i hi hB]

end Generic

section SupportPair

open scoped Classical

variable {q : ℕ} {Pr : Presentation q q} {S T : Finset (Fin q)} (charts : DoubleHadamardCharts Pr S T)

end SupportPair

end OuterOpening

end SymPlGH.Evaluation.Odd
