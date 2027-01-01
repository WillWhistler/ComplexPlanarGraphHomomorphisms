module

public import SymPlGH.Paper.Section15PiecesPartialTrace
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlacesRight
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSuppCentral
public import SymPlGH.Evaluation.Odd.Record.CodeVectorImages
public import SymPlGH.Evaluation.Odd.Record.LegLineProduct

/-!
# Lemma 15.17(b): the other partial trace of a piece, with `𝒩` on the other side

For a natural action `ρ` of a code on the strand `Y` of a carrier, the projection `Θ_x` of the label `x` on `𝒩 ⊗ Y`
is carried by the passage `c` of the frame through the carrier to the operator `c Θ_x c^*` on `Y ⊗ 𝒩`
(`carriedProj`), the decomposition at the wire of `x` for `υ c^*`. It is
`Σ_h E_h ⊗ L(γ_x(e_h))`, with `E_h` the fibres of the adjoint slices carried through the passage of the code and `L`
the left multiplications of `𝒩` (`carriedProj_eq`). So the partial trace over the strand is the left multiplication
by `γ_x(h')`, with `h'_h = tr E_h` the trace form of the carried fibres (`openedProj_ptrL`), and the partial traces
of `Θ_x^* Θ_y` are the closures of the Gram of the carried fibres by the left multiplications
(`ptrL_openedProj_adj_mul`).

With `E'_x = d⁻¹ L(γ_x(h'))` (`ptrLProj`): `E'_x` is self-adjoint (`ptrLProj_herm`), being `d⁻¹` times the partial
trace of a self-adjoint operator; it is idempotent when `m(h' ⊗ h') = d h'` (`ptrLProj_idem`), since `γ_x` and `L`
are multiplicative; and it is central (`ptrLProj_central`): it commutes with the right multiplications, being a left
multiplication, and with the left multiplications, since `Θ_x` does and the passage carries them across.

Paper: Lemma 15.17(b); Section 15.12, Step 6 (the partial traces, the other partial trace); Lemma 13.19.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker

section Generic

variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- The partial trace over the first factor of a Kronecker product. -/
theorem ptrL_kronecker (A : Matrix Y Y ℂ) (B : Matrix G G ℂ) : ptrL (A ⊗ₖ B) = A.trace • B := by
  ext a b
  simp only [ptrL, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag, Finset.sum_mul]

/-- The partial trace over the first factor commutes with finite sums. -/
theorem ptrL_fsum {ι : Type} [Fintype ι] (f : ι → Matrix (Y × G) (Y × G) ℂ) :
    ptrL (∑ i, f i) = ∑ i, ptrL (f i) := by
  ext a b
  simp only [ptrL, Matrix.of_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- The partial trace over the first factor of an adjoint is the adjoint of the partial trace. -/
theorem ptrL_conjTranspose (M : Matrix (Y × G) (Y × G) ℂ) : ptrL Mᴴ = (ptrL M)ᴴ := by
  ext a b
  simp only [ptrL, Matrix.of_apply, Matrix.conjTranspose_apply, star_sum]

/-- **The partial trace of `M^* M'` for sums of Kronecker products** `M = Σ_h E_h ⊗ L_h`, `M' = Σ_h E'_h ⊗ L'_h`:
`Σ_(h, h') tr(E_h^* E'_h') L_h^* L'_h'`. -/
theorem ptrL_sum_kronecker_adj_mul {H : Type} [Fintype H] (E E' : H → Matrix Y Y ℂ) (L L' : H → Matrix G G ℂ) :
    ptrL ((∑ h, E h ⊗ₖ L h)ᴴ * ∑ h, E' h ⊗ₖ L' h) =
      ∑ h, ∑ h', ((E h)ᴴ * E' h').trace • ((L h)ᴴ * L' h') := by
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, ptrL_fsum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum, ptrL_fsum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ptrL_kronecker]

/-- Left multiplication is linear in the multiplier. -/
theorem leftMulM_fsum_smul (m : Matrix G (G × G) ℂ) {ι : Type} [Fintype ι] (c : ι → ℂ) (w : ι → G → ℂ) :
    ∑ i, c i • leftMulM m (w i) = leftMulM m (∑ i, c i • w i) := by
  ext a b
  simp only [leftMulM, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_apply,
    Pi.smul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Left multiplications compose to the left multiplication by the product, for an associative product. -/
theorem leftMulM_mul_vecProd {k : ℕ} (m : Matrix (Fin k) (Fin k × Fin k) ℂ)
    (hm : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c)) (x y : Fin k → ℂ) :
    leftMulM m x * leftMulM m y = leftMulM m (SymPlGH.Evaluation.Odd.Record.vecProd m x y) := by
  exact (SymPlGH.Evaluation.Odd.Record.leftMulM_mulB hm x y).symm

end Generic

namespace FrobCodeFamily.Coords.FrameResolution

open SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
open ComplexRecordData (carriedFibre)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The projection of a label carried to the other side**: `c Θ_x c^*` on `Y ⊗ 𝒩`, for the passage `c` of the
frame through the carrier. -/
def carriedProj (V : F.Carrier Y) (s : σ) (ρ : Matrix Y ((F.code s).H × Y) ℂ) (x : C.X s) :
    Matrix (Y × Fin k) (Y × Fin k) ℂ :=
  R.carrierPass V * R.openedProj s ρ x * (R.carrierPass V)ᴴ

/-- **The trace form of the carried fibres**: `h'_h = tr E_h`, with `E_h` the fibres of the adjoint slices carried
through the passage of the code through the carrier. -/
def carriedTrace (V : F.Carrier Y) {s : σ} (ρ : Matrix Y ((F.code s).H × Y) ℂ) : (F.code s).H → ℂ :=
  fun h => (carriedFibre (V.pass s) (fun h => (placeSlice ρ h)ᴴ) h).trace

/-- **The projection of the other partial trace** of a label: `E'_x = d⁻¹ L(γ_x(h'))`. -/
def ptrLProj (V : F.Carrier Y) (s : σ) (ρ : Matrix Y ((F.code s).H × Y) ℂ) (d : ℂ) (x : C.X s) :
    Matrix (Fin k) (Fin k) ℂ :=
  leftMulM R.toSlotFrame.mul (codeImage R s (Fintype.equivFin (C.X s) x) (d⁻¹ • carriedTrace V ρ))

variable {s : σ} {ρ : Matrix Y ((F.code s).H × Y) ℂ} (V : F.Carrier Y)

/-- The carried projection of a label is self-adjoint. -/
theorem carriedProj_conjTranspose (hρ : (F.code s).PlaceAction ρ) (x : C.X s) :
    (R.carriedProj V s ρ x)ᴴ = R.carriedProj V s ρ x := by
  unfold carriedProj
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    R.openedProj_conjTranspose hρ, Matrix.mul_assoc]

/-- The carried projections of two labels are orthogonal idempotents. -/
theorem carriedProj_mul (hρ : (F.code s).PlaceAction ρ) (x y : C.X s) :
    R.carriedProj V s ρ x * R.carriedProj V s ρ y = if x = y then R.carriedProj V s ρ x else 0 := by
  have hu := (R.carrierPass_unitary V).1
  have e : R.carriedProj V s ρ x * R.carriedProj V s ρ y =
      R.carrierPass V * (R.openedProj s ρ x * R.openedProj s ρ y) * (R.carrierPass V)ᴴ := by
    unfold carriedProj
    calc R.carrierPass V * R.openedProj s ρ x * (R.carrierPass V)ᴴ *
          (R.carrierPass V * R.openedProj s ρ y * (R.carrierPass V)ᴴ)
        = R.carrierPass V * R.openedProj s ρ x * ((R.carrierPass V)ᴴ * R.carrierPass V) *
            R.openedProj s ρ y * (R.carrierPass V)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e, R.openedProj_mul hρ]
  split_ifs
  · rfl
  · rw [Matrix.mul_zero, Matrix.zero_mul]

/-- **The carried projection of a label in the left reading** (Lemmas 13.19 and 13.23): for a natural action,
`c Θ_x c^* = Σ_h E_h ⊗ L(γ_x(e_h))`. -/
theorem carriedProj_eq (hρ : (F.code s).PlaceAction ρ)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) (placeSlice ρ)) (x : C.X s) :
    R.carriedProj V s ρ x =
      ∑ h, carriedFibre (V.pass s) (fun h => (placeSlice ρ h)ᴴ) h ⊗ₖ
        leftMulM R.toSlotFrame.mul (R.placeImage s x h) := by
  unfold carriedProj
  rw [R.openedProj_eq_placeReader hρ x]
  exact R.actionReader_copyImage_carried hρ V nat (Fintype.equivFin (C.X s) x)

/-- **The other partial trace of `Θ_x^* Θ_y`** is the closure of the Gram of the carried fibres by the left
multiplications: `Σ_(h, h') Gr'(h, h') L(γ_x(e_h))^* L(γ_y(e_h'))`. -/
theorem ptrL_openedProj_adj_mul (hρ : (F.code s).PlaceAction ρ)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) (placeSlice ρ)) (x y : C.X s) :
    ptrL ((R.carriedProj V s ρ x)ᴴ * R.carriedProj V s ρ y) =
      ∑ h, ∑ h', famGram (carriedFibre (V.pass s) (fun h => (placeSlice ρ h)ᴴ)) h h' •
        ((leftMulM R.toSlotFrame.mul (R.placeImage s x h))ᴴ * leftMulM R.toSlotFrame.mul (R.placeImage s y h')) := by
  rw [R.carriedProj_eq V hρ nat x, R.carriedProj_eq V hρ nat y, ptrL_sum_kronecker_adj_mul]
  rfl

/-- **The other partial trace of `Θ_x^* Θ_y`** for a Gram `d Π` of the carried fibres. -/
theorem ptrL_openedProj_adj_mul_of_gram (hρ : (F.code s).PlaceAction ρ)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) (placeSlice ρ)) {d : ℂ}
    {Pj : Matrix (F.code s).H (F.code s).H ℂ}
    (hg : famGram (carriedFibre (V.pass s) (fun h => (placeSlice ρ h)ᴴ)) = d • Pj) (x y : C.X s) :
    ptrL ((R.carriedProj V s ρ x)ᴴ * R.carriedProj V s ρ y) =
      d • ∑ h, ∑ h', Pj h h' •
        ((leftMulM R.toSlotFrame.mul (R.placeImage s x h))ᴴ * leftMulM R.toSlotFrame.mul (R.placeImage s y h')) := by
  rw [R.ptrL_openedProj_adj_mul V hρ nat, hg, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, smul_smul]

/-- **The other partial trace of a label is a left multiplication**: `tr_Y(c Θ_x c^*) = L(γ_x(h'))`. -/
theorem ptrL_carriedProj (hρ : (F.code s).PlaceAction ρ)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) (placeSlice ρ)) (x : C.X s) :
    ptrL (R.carriedProj V s ρ x) =
      leftMulM R.toSlotFrame.mul (codeImage R s (Fintype.equivFin (C.X s) x) (carriedTrace V ρ)) := by
  rw [R.carriedProj_eq V hρ nat x, ptrL_fsum]
  simp only [ptrL_kronecker]
  unfold codeImage
  rw [← leftMulM_fsum_smul]
  rfl

/-- **The projection of the other partial trace** is `d⁻¹` times the partial trace: `E'_x = d⁻¹ tr_Y(c Θ_x c^*)`. -/
theorem ptrLProj_eq (hρ : (F.code s).PlaceAction ρ)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) (placeSlice ρ)) (d : ℂ) (x : C.X s) :
    R.ptrLProj V s ρ d x = d⁻¹ • ptrL (R.carriedProj V s ρ x) := by
  rw [R.ptrL_carriedProj V hρ nat x, ptrLProj]
  unfold codeImage
  rw [← leftMulM_fsum_smul, ← leftMulM_fsum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- **The other partial trace of a label** is `d E'_x`, for `d ≠ 0`. -/
theorem openedProj_ptrL (hρ : (F.code s).PlaceAction ρ)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) (placeSlice ρ)) {d : ℂ} (hd : d ≠ 0) (x : C.X s) :
    ptrL (R.carriedProj V s ρ x) = d • R.ptrLProj V s ρ d x := by
  rw [R.ptrLProj_eq V hρ nat d x, smul_smul, mul_inv_cancel₀ hd, one_smul]

/-- **The projection of the other partial trace is idempotent** when the trace form of the carried fibres satisfies
`m(h' ⊗ h') = d h'`: the images `γ_x` and the left multiplications are multiplicative. -/
theorem ptrLProj_idem {d : ℂ} (hd : d ≠ 0)
    (hmt : ∀ a, ∑ h, ∑ h', (F.code s).m a (h, h') * carriedTrace V ρ h * carriedTrace V ρ h' =
      d * carriedTrace V ρ a) (x : C.X s) :
    R.ptrLProj V s ρ d x * R.ptrLProj V s ρ d x = R.ptrLProj V s ρ d x := by
  unfold ptrLProj
  rw [leftMulM_mul_vecProd _ R.toSlotFrame.mul_assoc, vecProd_codeImage]
  congr 2
  funext a
  simp only [Pi.smul_apply, smul_eq_mul]
  calc ∑ h, ∑ h', (F.code s).m a (h, h') * (d⁻¹ * carriedTrace V ρ h) * (d⁻¹ * carriedTrace V ρ h')
      = d⁻¹ * d⁻¹ * ∑ h, ∑ h', (F.code s).m a (h, h') * carriedTrace V ρ h * carriedTrace V ρ h' := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = d⁻¹ * carriedTrace V ρ a := by
        rw [hmt a, ← mul_assoc, mul_assoc d⁻¹ d⁻¹ d, inv_mul_cancel₀ hd, mul_one]

/-- **The projection of the other partial trace is self-adjoint**, for a real `d`. -/
theorem ptrLProj_herm (hρ : (F.code s).PlaceAction ρ)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) (placeSlice ρ)) {d : ℂ} (hdr : star d = d) (x : C.X s) :
    (R.ptrLProj V s ρ d x)ᴴ = R.ptrLProj V s ρ d x := by
  rw [R.ptrLProj_eq V hρ nat d x, Matrix.conjTranspose_smul, ← ptrL_conjTranspose,
    R.carriedProj_conjTranspose V hρ x, star_inv₀, hdr]

/-- **The projection of the other partial trace is central** (Lemma 15.17(b), the other partial trace): for a natural
action on a carrier that is its own mate, `E'_x` commutes with the left multiplications, as `Θ_x` does and the passage
carries them across, and with the right multiplications, being a left multiplication. -/
theorem ptrLProj_central (hρ : (F.code s).PlaceAction ρ) (e : Y ≃ Y) (hm : V.MateOf V e)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) (placeSlice ρ)) (d : ℂ) (x : C.X s) :
    ∀ w : Fin k → ℂ,
      R.ptrLProj V s ρ d x * leftMulM R.toSlotFrame.mul w = leftMulM R.toSlotFrame.mul w * R.ptrLProj V s ρ d x ∧
      R.ptrLProj V s ρ d x * rightMulM R.toSlotFrame.mul w = rightMulM R.toSlotFrame.mul w * R.ptrLProj V s ρ d x := by
  intro w
  refine ⟨?_, (commute_leftMulM_rightMulM _ R.toSlotFrame.mul_assoc _ w)⟩
  have hP : ∀ a, (leftMulM R.toSlotFrame.mul (Pi.single a 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * R.openedProj s ρ x =
      R.openedProj s ρ x * (leftMulM R.toSlotFrame.mul (Pi.single a 1) ⊗ₖ (1 : Matrix Y Y ℂ)) := fun a => by
    rw [R.openedProj_eq_placeReader hρ x]
    exact actionReader_comm_leftMulM _ R.toSlotFrame.mul_assoc _ _ _
  have h := ptrCarried_conj_comm_leftMulM R.toSlotFrame.mul (R.carrierPass V) (R.carrierPass_unitary V).1
    (R.carrierPass_unitary V).2 (frameSwap_carrierPass_unitary R V e hm) (R.carrierPass_natural_mul V)
    (R.openedProj s ρ x) hP w
  have h' : ptrL (R.carriedProj V s ρ x) * leftMulM R.toSlotFrame.mul w =
      leftMulM R.toSlotFrame.mul w * ptrL (R.carriedProj V s ρ x) := h
  rw [R.ptrLProj_eq V hρ nat d x, Matrix.smul_mul, Matrix.mul_smul, h']

end FrobCodeFamily.Coords.FrameResolution

end SymPlGH.Evaluation.Odd.Codes
