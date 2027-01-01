module

public import SymPlGH.Evaluation.Odd.Chains.BalancedTrace
public import SymPlGH.Evaluation.Odd.Chains.ProbeDescent
public import SymPlGH.Evaluation.Odd.Chains.DescendedAlgebra
public import SymPlGH.Evaluation.Odd.Chains.CutGram

/-!
# The trace of a descended endomorphism (Section 15)

See Lemma 15.16 (the unitary Morita factor `χ : D M → M P`), Lemma 15.16 (its constructions hold
over `K⁺`, so the right `K⁺`-multiplicities of `M` are
`a d_α`), Lemma 15.17.

At a descended probe `X` of `E = M Mᵛ` in the bimodules over the reference, the descent `descend g` of an endomorphism
`g` of the probe `D` commuting with the host satisfies `1_M ⊗ descend g = χ^* (g ⊗ 1_M) χ` with `χ` unitary, so the
traces of the two whiskerings agree. For `M` free of rank `a` on the right, of left trace `q τ(z ·)`, and `D` supported
on `z` on the right (`BalancedTrace`):

* `trace_descend`: **`a Tr (descend g) = q Tr g`**: the descent keeps the ratios of traces;
* `card_descended`: at `g = 1`, `a dim P = q dim D`.

At a shore, the cut wire `M = zW` of a wire `W` of left trace `q τ` on which the position `z` has the rank fraction
`a` (Section 15):

* `cutObj_trace_right`, `cutObj_trace_left`: `M` has the right trace `a τ` and the left trace `q τ(z ·)`;
* `cut_a_tau_one`: **`a τ(1) = q τ(z)`**, the trace of `z` on `W` read through the rank fraction and through the
  left trace;
* `shoreProbe_DF_right`: the corner `D` of the descended probe at an S-host with the position `z` is supported on `z`
  on the right;
* `shoreProbe_trace_descend`: so `a Tr (descend g) = q Tr g` at the descended probe of the S-host.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.EndAlgebra.FrobeniusProbe

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.Evaluation.Odd.Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {A : EndAlgebra (bimMonoidalDagger (F := F))} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- **The descent keeps the ratios of traces** (Lemmas 15.17 and 15.16): for `M` free of rank `a` on the right, of
left trace `q τ(z ·)`, and the probe `D` supported on `z` on the right, `a Tr (descend g) = q Tr g` for every
endomorphism `g` of `D` commuting with the host. -/
theorem trace_descend (he : A.EvNorm) {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) {a q : ℂ} {z : K}
    (ha : ∀ x, (A.M.bim.right (op x)).trace = a * F.τ x) (hq : ∀ x, (A.M.bim.left x).trace = q * F.τ (z * x))
    (hD : X.DF.obj.bim.right (op z) = 1) :
    a * (mat (X.descend g)).trace = q * (mat g).trace := by
  have e := congrArg (fun f => (mat f).trace) (X.whiskerLeft_descend he hg)
  have hχ : (mat X.chiL)ᴴ * mat X.chiL = 1 := congrArg mat X.chiL_unitary.1
  simp only [mat_comp] at e
  rw [trace_whiskerLeft _ _ ha] at e
  rw [e]
  change (mat X.chiL * mat (g ▷ A.M) * (mat X.chiL)ᴴ).trace = _
  rw [Matrix.trace_mul_cycle, hχ, Matrix.one_mul, trace_whiskerRight _ _ hq, hD, Matrix.mul_one]

end SymPlGH.Evaluation.Odd.Chains.EndAlgebra.FrobeniusProbe

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {z : K} {hz : ∀ a, z * a = a * z} {W : BimCat F} {hidem : z * z = z} {hstar : star z = z} {c : ℂ}

/-- **The cut wire is free of rank `a` on the right** (Lemma 15.16) when the position has the rank fraction `a` on the
wire. -/
theorem cutObj_trace_right {a : ℂ} (htr : ∀ k : K, (W.bim.left z * W.bim.right (op k)).trace = a * F.τ k) (k : K) :
    ((cutObj z hz W hidem hstar).bim.right (op k)).trace = a * F.τ k :=
  (trace_cutObj_right z hz W hidem hstar k).trans (htr k)

/-- **The left trace of the cut wire** is `q τ(z ·)` for a wire of left trace `q τ`. -/
theorem cutObj_trace_left {q : ℂ} (hW : ∀ x, (W.bim.left x).trace = q * F.τ x) (x : K) :
    ((cutObj z hz W hidem hstar).bim.left x).trace = q * F.τ (z * x) := by
  rw [trace_cutObj_left, ← map_mul, hW]

/-- **The rank of the position on the wire** (Lemma 15.16): `a τ(1) = q τ(z)`, the trace of `z` on the wire
read through the rank fraction and through the left trace. -/
theorem cut_a_tau_one {a q : ℂ} (htr : ∀ k : K, (W.bim.left z * W.bim.right (op k)).trace = a * F.τ k)
    (hW : ∀ x, (W.bim.left x).trace = q * F.τ x) : a * F.τ 1 = q * F.τ z := by
  have h1 := htr 1
  rw [op_one, map_one, Matrix.mul_one] at h1
  rw [← h1, hW]

/-- **The corner of the descended probe at an S-host is supported on the position on the right** (Lemma 15.16). -/
theorem shoreProbe_DF_right (H : ShoreHost (cutEnd z hz W hidem hstar c)) (hpH : H.p = centralUnit z hz)
    (hl : (cutEnd z hz W hidem hstar c).Laws) (hs : (cutEnd z hz W hidem hstar c).Snake) (P : BimCat F) (ι) (iso)
    (range) : (H.probe hl hs P ι iso range).DF.obj.bim.right (op z) = 1 := by
  have h := H.probe_DF_supp hl hs P ι iso range
  rw [hpH] at h
  have e := congrArg mat h
  rwa [mat_unitRight, mat_id] at e

/-- **The descent at the S-host of a shore keeps the ratios of traces** (Lemmas 15.17 and 15.16): for a wire of left
trace `q τ` on which the position has the rank fraction `a`, `a Tr (descend g) = q Tr g`. -/
theorem shoreProbe_trace_descend (H : ShoreHost (cutEnd z hz W hidem hstar c)) (hpH : H.p = centralUnit z hz)
    {hl : (cutEnd z hz W hidem hstar c).Laws} {hs : (cutEnd z hz W hidem hstar c).Snake} {P : BimCat F} {ι} {iso}
    {range} {a q : ℂ} (htr : ∀ k : K, (W.bim.left z * W.bim.right (op k)).trace = a * F.τ k)
    (hca : star c * c = a) (hc : c ≠ 0) (hW : ∀ x, (W.bim.left x).trace = q * F.τ x)
    {g : (H.probe hl hs P ι iso range).DF.obj ⟶ (H.probe hl hs P ι iso range).DF.obj}
    (hg : (H.probe hl hs P ι iso range).HostComm g) :
    a * (mat ((H.probe hl hs P ι iso range).descend g)).trace = q * (mat g).trace :=
  (H.probe hl hs P ι iso range).trace_descend (cutEnd_evNorm htr hca hc) hg
    (cutObj_trace_right (hz := hz) (hidem := hidem) (hstar := hstar) htr)
    (cutObj_trace_left (hz := hz) (hidem := hidem) (hstar := hstar) hW) (shoreProbe_DF_right H hpH hl hs P ι iso range)

end SymPlGH.Evaluation.Odd.Chains.BimCat
