module

public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuum
public import SymPlGH.Evaluation.Odd.Chains.ProbeDescentTrace
public import SymPlGH.Core.Native.NativeSameClassProduct

/-!
# The rank of the vacuum of the descended probe of a shore (Section 15)

Lemma 15.16 (the vacuum of the probe; `P_0` is the average on classes of size `s`), Lemma 15.17 (the squared
norm of a unit is its dimension; the descended probe), Lemma 15.16 (the realized unit of the probe, of Gram `q
|S|` up to its scale).

* `trace_carrierHom_left`: an opened map `F(f) = 1 ⊗ f` against the left action `l(x) = x ⊗ 1` of the corner has the
  trace `τ(x) Tr f`;
* `ShoreSide.Vacuum.trace_P₀`: the vacuum `P₀` of the fine carrier has the diagonal `1/s` (its exposed row), so
  `s Tr P₀ = |S|`;
* `ShoreSide.side_unit_scale_normSq`: the scale `κ = q^(-1/2) c̄⁻¹ c` of the realized unit of the side
  (`ShoreSide.side_unit`) and the Gram `q |S|` of the nested cup (`ShoreSide.side_gram'`) give the Gram `|S|`;
* `ShoreSide.vacCut_trace`: **the cut vacuum `k F(P₀) k^*` has `s Tr = |S| τ(p)`**, `p` the position of the shore;
* `ShoreSide.probeVac_trace`: **the vacuum of the descended probe has `s Tr = |S| τ(1)`**: the descent multiplies the
  trace by `q / |S|` (`BimCat.shoreProbe_trace_descend`) and `|S| τ(1) = q τ(p)` (`BimCat.cut_a_tau_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

namespace Fine

section Resolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y : Type} [Fintype Y] [DecidableEq Y] {P : F.Carrier Y}
  {r' : ℕ} {V' : Matrix (Fin k) (Fin r') ℂ} (hV' : CornerData R.refAlg V') (hp' : V' * V'ᴴ ∈ R.refAlg)

/-- **The trace of an opened map against the left action of the corner**: `Tr (F(f) l(x)) = τ(x) Tr f`, the opened map
being `1 ⊗ f` and the left action `x ⊗ 1` on the opened carrier. -/
theorem trace_carrierHom_left {f : Matrix Y Y ℂ} (hf : CodeFamily.Carrier.Hom P P f) (pP) (x : cornerAlg hV') :
    (BimCat.mat (carrierHom R hV' hp' hf pP pP) * (carrierData R P hV' hp' pP).letter.bim.left x).trace =
      (cornerRefFrobenius hV').τ x * f.trace := by
  rw [mat_carrierHom, OpenedCarrierData.letter_left_val]
  change ((1 : Matrix (Fin r') (Fin r') ℂ) ⊗ₖ f * ((x : Matrix (Fin r') (Fin r') ℂ) ⊗ₖ (1 : Matrix Y Y ℂ))).trace = _
  rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, trace_kronecker,
    cornerTau_eq_trace (laws := R.specialDaggerFrobenius) (hp := hp')]

end Resolution

end Fine

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ}

/-- **The trace of the vacuum of the fine carrier** (Lemma 15.16: `P₀` averages on classes of size `s`): its exposed row
puts `1/s` on its diagonal, so `s Tr P₀ = |S|`. -/
theorem ShoreSide.Vacuum.trace_P₀ {σ : ShoreSide F e pt q} (ν : σ.Vacuum) : (ν.s : ℂ) * ν.P₀.trace = σ.S.card := by
  have hd : ∀ j, ν.P₀ j j = ((ν.s : ℂ))⁻¹ := fun j => by
    have h := congrFun (congrFun ν.exposed j) j
    simpa only [mul_coordinateCopy_apply, coordinateCopy_adjoint_mul_apply, Matrix.kronecker_apply,
      Matrix.one_apply_eq, mul_one, Matrix.smul_apply, smul_eq_mul] using h
  have hs : (ν.s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ν.s_pos.ne'
  have ht : ν.P₀.trace = (σ.S.card : ℂ) * ((ν.s : ℂ))⁻¹ := by
    simp only [Matrix.trace, Matrix.diag_apply, hd, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul]
  rw [ht, mul_left_comm, mul_inv_cancel₀ hs, mul_one]

namespace ShoreSide

variable (σ : ShoreSide F e pt q)

/-- **The Gram of the realized unit of a side** (Section 15): the scale `κ = q^(-1/2) c̄⁻¹ c` of the realized unit
(`side_unit`) and the Gram `q |S|` of the nested cup (`side_gram'`) give `|κ|² q |S| = |S|`. -/
theorem side_unit_scale_normSq :
    hadamardClassScale (Fin q) * ((star (chartUnitScale (Fin q) σ.S))⁻¹ * chartUnitScale (Fin q) σ.S) *
        (starRingEnd ℂ) (hadamardClassScale (Fin q) * ((star (chartUnitScale (Fin q) σ.S))⁻¹ *
          chartUnitScale (Fin q) σ.S)) * ((q : ℂ) * (σ.S.card : ℂ)) = σ.S.card := by
  have hq : (q : ℂ) ≠ 0 := by
    obtain ⟨⟨x, _⟩⟩ := σ.nonemptyS
    exact Nat.cast_ne_zero.2 (Fin.pos x).ne'
  have key : ∀ h c : ℂ, star h = h → h * h = (q : ℂ)⁻¹ → c ≠ 0 →
      h * ((star c)⁻¹ * c) * (starRingEnd ℂ) (h * ((star c)⁻¹ * c)) * ((q : ℂ) * (σ.S.card : ℂ)) =
        σ.S.card := by
    intro h c hs hh hc
    have hc' : star c ≠ 0 := star_ne_zero.2 hc
    rw [starRingEnd_apply, star_mul', star_mul', star_inv₀, star_star, hs]
    calc h * ((star c)⁻¹ * c) * (h * (c⁻¹ * star c)) * ((q : ℂ) * (σ.S.card : ℂ))
        = (h * h) * ((star c)⁻¹ * star c) * (c * c⁻¹) * (q : ℂ) * (σ.S.card : ℂ) := by ring
      _ = σ.S.card := by
          rw [hh, inv_mul_cancel₀ hc', mul_inv_cancel₀ hc, mul_one, mul_one, inv_mul_cancel₀ hq, one_mul]
  exact key _ _ hadamardClassScale_adjoint (by rw [hadamardClassScale_mul_self, Fintype.card_fin]) σ.scale_ne

variable (ν : σ.Vacuum) (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2)) (pD : CPass O.res V σ.D)
  (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv) (hi : O.sort i = e σ.s)

/-- **The trace of the cut vacuum** (Lemma 15.16): `s Tr (k F(P₀) k^*) = |S| τ(p)`, the cut being the
compression to the corner `p calA` of the position `p`. -/
theorem vacCut_trace :
    (ν.s : ℂ) * (BimCat.mat (σ.vacCut ν O hV hp i pD pA pW pWv hi)).trace =
      σ.S.card * (cornerRefFrobenius hV).τ (σ.pos O hV i) := by
  have h1 : (BimCat.mat (σ.vacCut ν O hV hp i pD pA pW pWv hi)).trace =
      (BimCat.mat (carrierHom O.res hV hp ν.hom pD pD) *
        (carrierData O.res σ.D hV hp pD).letter.bim.left (σ.pos O hV i)).trace :=
    BimCat.trace_cut_of_range (σ.shoreHost O hV hp i pD pA pW pWv hi).k (σ.pos_central O hV i)
      (σ.shoreHost O hV hp i pD pA pW pWv hi).krange (σ.vacOpen ν O hV hp pD)
  rw [h1, trace_carrierHom_left, mul_left_comm, ν.trace_P₀, mul_comm]

/-- **The trace of the vacuum of the descended probe** (Lemmas 15.16 and 15.17): `s Tr Π₀ = |S| τ(1)`. The descent
multiplies traces by `q / |S|` (`BimCat.shoreProbe_trace_descend`), the cut vacuum has `s Tr = |S| τ(p)`
(`vacCut_trace`), and `|S| τ(1) = q τ(p)` (`BimCat.cut_a_tau_one`). -/
theorem probeVac_trace :
    (ν.s : ℂ) * (BimCat.mat (σ.probeVac ν O hV hp i pD pA pW pWv hi)).trace =
      σ.S.card * (cornerRefFrobenius hV).τ 1 := by
  have hW : ∀ x, ((carrierData O.res σ.W hV hp pW).letter.bim.left x).trace =
      (q : ℂ) * (cornerRefFrobenius hV).τ x := fun x =>
    ((carrierData O.res σ.W hV hp pW).trace_letter_left x).trans
      (congrArg (· * _) (congrArg Nat.cast (Fintype.card_fin q)))
  have hd : (σ.S.card : ℂ) * (BimCat.mat (σ.probeVac ν O hV hp i pD pA pW pWv hi)).trace =
      (q : ℂ) * (BimCat.mat (σ.vacCut ν O hV hp i pD pA pW pWv hi)).trace :=
    BimCat.shoreProbe_trace_descend (σ.shoreHost O hV hp i pD pA pW pWv hi)
      (σ.shoreHost_p O hV hp i pD pA pW pWv hi) (σ.shore_trace O hV hp i pW hi) σ.scale_normSq σ.scale_ne hW
      (σ.vacCut_hostComm ν O hV hp i pD pA pW pWv hi)
  have hone : (σ.S.card : ℂ) * (cornerRefFrobenius hV).τ 1 = (q : ℂ) * (cornerRefFrobenius hV).τ (σ.pos O hV i) :=
    BimCat.cut_a_tau_one (σ.shore_trace O hV hp i pW hi) hW
  have hcut := σ.vacCut_trace ν O hV hp i pD pA pW pWv hi
  have hS : (σ.S.card : ℂ) ≠ 0 := by
    obtain ⟨⟨x, hx⟩⟩ := σ.nonemptyS
    exact Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨x, hx⟩).ne'
  apply mul_left_cancel₀ hS
  calc (σ.S.card : ℂ) * ((ν.s : ℂ) * (BimCat.mat (σ.probeVac ν O hV hp i pD pA pW pWv hi)).trace)
      = (ν.s : ℂ) * ((σ.S.card : ℂ) * (BimCat.mat (σ.probeVac ν O hV hp i pD pA pW pWv hi)).trace) := by ring
    _ = (q : ℂ) * ((ν.s : ℂ) * (BimCat.mat (σ.vacCut ν O hV hp i pD pA pW pWv hi)).trace) := by rw [hd]; ring
    _ = (σ.S.card : ℂ) * ((σ.S.card : ℂ) * (cornerRefFrobenius hV).τ 1) := by rw [hcut, hone]; ring

end ShoreSide

end SymPlGH.Evaluation.Odd
