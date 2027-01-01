module

public import SymPlGH.Evaluation.Odd.Chains.ShorePackages

/-!
# The full support of the wire of the support pair from the two rank statements (Section 15)

See Theorem 44.3 and its proof, with Lemma 15.16: for a nonzero central projection `a` of `K`,
`a Y z_(i,j) ≠ 0`, its dual `z_(i,j) Yᵛ a` being nonzero by the rank statement at the charge of `Yᵛ`.

In the bimodules over a reference that is a star algebra of matrices:

* `BimCat.support_dual_of_trace`: if a central `x` has `Tr_W(l(k) r(x)) = a τ(k)` for every `k`, `a ≠ 0` (the left
  support of `W` at `x`), then `x Wᵛ e ≠ 0` on the genuine dual `Wᵛ` (the conjugate bimodule, whose left action is the
  transposed right action of `W` and whose right action is the transposed left action) for every nonzero
  self-adjoint idempotent `e` of the unit;
* `BimCat.wireSupport_of_traces`: any inputs of Lemma 15.16 in the bimodules whose dual letter is the genuine dual
  have full support (`SupportPairPreCore.WireSupport`) when every product of positions `z_c = z^L_l z^R_r` is a central
  element of the reference with the two rank statements `Tr_W(l(z_c) r(k)) = a_c τ(k)` and
  `Tr_W(l(k) r(z_c)) = a_c τ(k)`, `a_c ≠ 0`;
* `BimCat.pairPre_wireSupport`, `BimCat.pairPreCore_wireSupport`: its instances at the inputs of Lemma 15.16 built
  from the packages of the two shores.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Decision.Spaces.Pair

variable {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)} {F : RefFrobenius A}

/-- **Full support of the genuine dual from the left support** (Theorem 44.3): if `Tr_W(l(k) r(x)) = a τ(k)` for
every `k`, `a ≠ 0`, then `x Wᵛ e ≠ 0` for every nonzero self-adjoint idempotent `e` of the unit. -/
theorem support_dual_of_trace (W : BimCat F) (x : A) (hx : ∀ b, x * b = b * x) (a : ℂ) (ha : a ≠ 0)
    (htr : ∀ k : A, (W.bim.left k * W.bim.right (op x)).trace = a * F.τ k)
    (e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) (he : e ≫ e = e) (hs : adj e = e) (hne : e ≠ 0) :
    lact (centralUnit x hx) (dualObj W) ≫ ract e (dualObj W) ≠ 0 := by
  obtain ⟨k, hk, -, -, hkc⟩ := exists_central_projection F e he hs
  have he' : e = centralUnit k hkc := mat_injective (by rw [hk]; rfl)
  have hτ : F.τ k ≠ 0 := by
    rw [← trace_leftMat, ← hk]
    exact trace_ne_zero_of_projection e he hs hne
  intro h0
  have h1 := congrArg (fun f => (mat f).trace) h0
  change (mat (unitLeft (centralUnit x hx) (dualObj W) ≫ unitRight e (dualObj W))).trace =
    (mat (0 : dualObj W ⟶ dualObj W)).trace at h1
  rw [mat_comp, he', mat_unitRight, mat_unitLeft] at h1
  change ((W.bim.left k)ᵀ * (W.bim.right (op x))ᵀ).trace =
    (0 : Matrix (dualObj W).bim.ι (dualObj W).bim.ι ℂ).trace at h1
  rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm, htr, Matrix.trace_zero] at h1
  exact mul_ne_zero ha hτ h1

/-- **The full support of the wire of any inputs of Lemma 15.16 in the bimodules** (Lemma 15.16 and Theorem 44.3):
for a wire whose dual letter is the genuine dual, from the two rank statements at every product of positions
`z_c = z^L_l z^R_r`, a central element `x_c` of the reference: `Tr_W(l(x_c) r(k)) = a_c τ(k)` (the right support of
`W`) and `Tr_W(l(k) r(x_c)) = a_c τ(k)` (the left support of `W`, the right support of `Wᵛ`), `a_c ≠ 0`. -/
theorem wireSupport_of_traces {act' : ActualClass (bimMonoidalDagger (F := F))}
    (I : ReadWords.SupportPairPreCore (bimMonoidalDagger (F := F)) act') (hWd : I.Wi.Wd = dualObj I.Wi.W)
    (x : Fin I.hL × Fin I.hR → A) (hx : ∀ c b, x c * b = b * x c)
    (hz : ∀ c, I.zL c.1 ≫ I.zR c.2 = centralUnit (x c) (hx c)) (a : Fin I.hL × Fin I.hR → ℂ)
    (ha : ∀ c, a c ≠ 0)
    (hl : ∀ c (k : A), (I.Wi.W.bim.left (x c) * I.Wi.W.bim.right (op k)).trace = a c * F.τ k)
    (hr : ∀ c (k : A), (I.Wi.W.bim.left k * I.Wi.W.bim.right (op (x c))).trace = a c * F.τ k) :
    I.WireSupport where
  W c e he hs hne := by
    rw [hz c]
    exact support_of_trace I.Wi.W _ (a c) (ha c) (fun k => by rw [mat_unitLeft]; exact hl c k) e he hs hne
  Wd c e he hs hne := by
    rw [hz c, hWd]
    exact support_dual_of_trace I.Wi.W (x c) (hx c) (a c) (ha c) (hr c) e he hs hne

section Pair

variable {W : BimCat F} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))}
  {hL hR : ℕ} {zL : Fin hL → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {zR : Fin hR → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  {xR : A} {hxR : ∀ a, xR * a = a * xR} {iR : xR * xR = xR} {sR : star xR = xR} {cL : ℂ}
  {xL : A} {hxL : ∀ a, xL * a = a * xL} {iL : xL * xL = xL} {sL : star xL = xL} {cR : ℂ}

/-- **The full support of the wire of the inputs of Lemma 15.16, positions without the resolution of the identity**
(Lemma 15.16 and Theorem 44.3), from the two rank statements at every product of
positions `z_c = z^L_l z^R_r`, a central element `x_c` of the reference: `Tr_W(l(x_c) r(k)) = a_c τ(k)` (the right
support of `W`) and `Tr_W(l(k) r(x_c)) = a_c τ(k)` (the left support of `W`, the right support of `Wᵛ`),
`a_c ≠ 0`. -/
theorem pairPreCore_wireSupport (SL : ShorePackages xR hxR W iR sR cL seed dim zL zR) (QL : ShoreSquares SL)
    (SR : ShorePackages xL hxL W iL sL cR seed dim zR zL) (QR : ShoreSquares SR)
    (zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0)
    (zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0)
    (x : Fin hL × Fin hR → A) (hx : ∀ c b, x c * b = b * x c)
    (hz : ∀ c, zL c.1 ≫ zR c.2 = centralUnit (x c) (hx c)) (a : Fin hL × Fin hR → ℂ) (ha : ∀ c, a c ≠ 0)
    (hl : ∀ c (k : A), (W.bim.left (x c) * W.bim.right (op k)).trace = a c * F.τ k)
    (hr : ∀ c (k : A), (W.bim.left k * W.bim.right (op (x c))).trace = a c * F.τ k) :
    (pairPreCore SL QL SR QR zL_idem zR_idem).WireSupport :=
  wireSupport_of_traces (pairPreCore SL QL SR QR zL_idem zR_idem) rfl x hx hz a ha hl hr

/-- **The full support of the wire of the inputs of Lemma 15.16** (Lemma 15.16 and Theorem 44.3), from the two rank
statements at every product of positions `z_c = z^L_l z^R_r`, a central element `x_c` of the reference:
`Tr_W(l(x_c) r(k)) = a_c τ(k)` (the right support of `W`) and `Tr_W(l(k) r(x_c)) = a_c τ(k)` (the left support of `W`,
the right support of `Wᵛ`), `a_c ≠ 0`. -/
theorem pairPre_wireSupport (SL : ShorePackages xR hxR W iR sR cL seed dim zL zR) (QL : ShoreSquares SL)
    (SR : ShorePackages xL hxL W iL sL cR seed dim zR zL) (QR : ShoreSquares SR)
    (zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0)
    (zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0)
    (zL_sum : ∑ i, zL i = 𝟙 (𝟙_ (BimCat F))) (zR_sum : ∑ j, zR j = 𝟙 (𝟙_ (BimCat F)))
    (x : Fin hL × Fin hR → A) (hx : ∀ c b, x c * b = b * x c)
    (hz : ∀ c, zL c.1 ≫ zR c.2 = centralUnit (x c) (hx c)) (a : Fin hL × Fin hR → ℂ) (ha : ∀ c, a c ≠ 0)
    (hl : ∀ c (k : A), (W.bim.left (x c) * W.bim.right (op k)).trace = a c * F.τ k)
    (hr : ∀ c (k : A), (W.bim.left k * W.bim.right (op (x c))).trace = a c * F.τ k) :
    (pairPre SL QL SR QR zL_idem zR_idem zL_sum zR_sum).WireSupport :=
  pairPreCore_wireSupport SL QL SR QR zL_idem zR_idem x hx hz a ha hl hr

end Pair

end SymPlGH.Evaluation.Odd.Chains.BimCat
