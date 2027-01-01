module

public import SymPlGH.Paper.Section15StepsBundlesCoarseCarrier

/-!
# Section 15.11, group D10: the coarse label wires pass the bundle (Lemma 15.57)

The space of the lift of an object `X` of grade zero at a place is the range of `Π` in `X ⊗ H ⊗ M`; the coarse codes pass
`H = 𝒩 ⊗ Vᵛ`, the letters of `X` and `M = 𝒩 ⊗ V` (`coarseAmb`, a carrier). Compressed to the lift by
`J = (ι ⊗ 1) i` (`coarseEmbed`), whose range every block keeps, it is a carrier of the lift (`bundleCarrier`): the coarse
label wires pass the bundle by unitary magic passages with the braid relations (proof of Lemma 15.57; Lemma 15.56, (v):
the passage of the further lists through the lift is the restriction of their passage through `H`, the letters of `X`
and `M`).

* `coarseAmb`, `coarseEmbed`, `coarseEmbed_iso`;
* `coarseAmb_pass_eq`: in the coordinates `X ⊗ (H ⊗ M)` the passage of a code is `beside3`;
* `coarse_keepsRange`: the range of `J` is kept, when `ι ι^*` commutes with the passages through the string of `X` and
  `Π` with the passages through `X ⊗ H ⊗ M`;
* `bundleCarrier`: the carrier of the bundle.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.StepsClassChannelAt
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (d : FineCodeData M.X S.charts.right S.charts.left) {N : ℕ} (s : Fin N → Bool)
  (L : List FineLetter) {Xo : Type} [Fintype Xo] [DecidableEq Xo]

/-- **The coarse codes pass `H`, the letters of the object, and `M`.** -/
abbrev coarseAmb : (shoreFamily M).Carrier
    (((shoreFamily M).Tup s × strType q [false]) × (stringWire d L × ((shoreFamily M).Tup s × strType q [true]))) :=
  (legHCarrier M s).tensor ((wordCarrier M d L).tensor (legMCarrier M s))

/-- **The embedding `J = (ι ⊗ 1) i` of the lift into `H ⊗ (X ⊗ M)`.** -/
def coarseEmbed {Lb : Type} [Fintype Lb] [DecidableEq Lb] (incl : Matrix (stringWire d L) Xo ℂ)
    (i : Matrix (Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) Lb ℂ) :
    Matrix (((shoreFamily M).Tup s × strType q [false]) × (stringWire d L × ((shoreFamily M).Tup s × strType q [true])))
      Lb ℂ :=
  besideSwap * ((incl ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
    (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) * i)

variable {M d s L}

theorem coarseEmbed_iso {Lb : Type} [Fintype Lb] [DecidableEq Lb] {incl : Matrix (stringWire d L) Xo ℂ}
    {i : Matrix (Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) Lb ℂ}
    (hincl : inclᴴ * incl = 1) (hi : iᴴ * i = 1) : (coarseEmbed M d s L incl i)ᴴ * coarseEmbed M d s L incl i = 1 := by
  unfold coarseEmbed
  rw [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc besideSwapᴴ,
    besideSwap_unitary.1, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (incl ⊗ₖ _),
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hincl, Matrix.one_mul, one_kronecker_one,
    Matrix.one_mul, hi]

/-- **In the coordinates `X ⊗ (H ⊗ M)` the passage of a code is `beside3`.** -/
theorem coarseAmb_pass_eq (c : Bool) :
    (coarseAmb M d s L).pass c =
      (besideSwap ⊗ₖ (1 : Matrix ((shoreFamily M).X c) ((shoreFamily M).X c) ℂ)) *
        beside3 ((legHCarrier M s).pass c) (successiveCarrierPassage ((wordCarrier M d L).pass c) ((legMCarrier M s).pass c)) *
        ((1 : Matrix ((shoreFamily M).X c) ((shoreFamily M).X c) ℂ) ⊗ₖ besideSwapᴴ) := by
  rw [← dispCompress_besideSwap, dispCompress]
  simp only [CodeFamily.Carrier.tensor_pass]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← kron1_mul, besideSwap_unitary.2, one_kronecker_one, Matrix.one_mul,
    Matrix.mul_assoc, ← one_kron_mul, besideSwap_unitary.2, one_kronecker_one, Matrix.mul_one]

/-- **The range of the lift in `H ⊗ (X ⊗ M)` is kept by the passages of the coarse codes**, when `ι ι^*` commutes with
the passages through the string of `X` and `Π = i i^*` with the passages through `X ⊗ H ⊗ M`. -/
theorem coarse_keepsRange {Lb : Type} [Fintype Lb] [DecidableEq Lb] {incl : Matrix (stringWire d L) Xo ℂ}
    {i : Matrix (Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) Lb ℂ}
    (hincl : inclᴴ * incl = 1) (hi : iᴴ * i = 1)
    (hX : ∀ c, ((incl * inclᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).X c) _ ℂ)) * (wordCarrier M d L).pass c =
      (wordCarrier M d L).pass c * ((1 : Matrix ((shoreFamily M).X c) _ ℂ) ⊗ₖ (incl * inclᴴ)))
    (hPi : ∀ c, ((i * iᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).X c) _ ℂ)) *
        beside3 ((legHCarrier M s).pass c)
          (successiveCarrierPassage (dispCompress ((wordCarrier M d L).pass c) incl) ((legMCarrier M s).pass c)) =
      beside3 ((legHCarrier M s).pass c)
          (successiveCarrierPassage (dispCompress ((wordCarrier M d L).pass c) incl) ((legMCarrier M s).pass c)) *
        ((1 : Matrix ((shoreFamily M).X c) _ ℂ) ⊗ₖ (i * iᴴ))) :
    KeepsRange (coarseAmb M d s L) (coarseEmbed M d s L incl i) := by
  refine keepsRange_of_comm _ _ (coarseEmbed_iso hincl hi) fun c => ?_
  have hKi : (incl ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
      (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ))ᴴ * (incl ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
        (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hincl, Matrix.one_mul, one_kronecker_one]
  have hKK : (incl ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
      (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) * (incl ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
        (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ))ᴴ =
      (incl * inclᴴ) ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
      (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  have hcomm := comm_compress_proj (beside3 ((legHCarrier M s).pass c)
      (successiveCarrierPassage ((wordCarrier M d L).pass c) ((legMCarrier M s).pass c)))
    (incl ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
      (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) (i * iᴴ) hKi
    (by rw [hKK]; exact beside3_comm_X _ _ _ _ (hX c))
    (by
      have e := dispCompress_beside3_incl ((legHCarrier M s).pass c) ((wordCarrier M d L).pass c)
        ((legMCarrier M s).pass c) incl
      unfold dispCompress at e
      rw [e]
      exact hPi c)
  have hJ : coarseEmbed M d s L incl i * (coarseEmbed M d s L incl i)ᴴ =
      besideSwap * ((incl ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
        (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) * (i * iᴴ) *
        (incl ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
        (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ))ᴴ) * besideSwapᴴ := by
    unfold coarseEmbed
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [hJ, coarseAmb_pass_eq, kron1_mul, kron1_mul, one_kron_mul, one_kron_mul]
  generalize (incl ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
        (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) * (i * iᴴ) *
      (incl ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
        (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ))ᴴ = Pm at hcomm ⊢
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (besideSwapᴴ ⊗ₖ (1 : Matrix ((shoreFamily M).X c) _ ℂ)), ← kron1_mul,
    besideSwap_unitary.1, one_kronecker_one, Matrix.one_mul, ← Matrix.mul_assoc (Pm ⊗ₖ _), hcomm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix ((shoreFamily M).X c) _ ℂ) ⊗ₖ besideSwapᴴ)
    ((1 : Matrix ((shoreFamily M).X c) _ ℂ) ⊗ₖ besideSwap), ← one_kron_mul besideSwapᴴ besideSwap,
    besideSwap_unitary.1, one_kronecker_one, Matrix.one_mul]

/-- **The carrier of the bundle**: the coarse codes pass the lift by their passages through `H`, the letters of `X`
and `M`, compressed to the lift (Lemma 15.57; Lemma 15.56, (v)). -/
def bundleCarrier {Lb : Type} [Fintype Lb] [DecidableEq Lb] {incl : Matrix (stringWire d L) Xo ℂ}
    {i : Matrix (Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) Lb ℂ}
    (hincl : inclᴴ * incl = 1) (hi : iᴴ * i = 1)
    (hX : ∀ c, ((incl * inclᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).X c) _ ℂ)) * (wordCarrier M d L).pass c =
      (wordCarrier M d L).pass c * ((1 : Matrix ((shoreFamily M).X c) _ ℂ) ⊗ₖ (incl * inclᴴ)))
    (hPi : ∀ c, ((i * iᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).X c) _ ℂ)) *
        beside3 ((legHCarrier M s).pass c)
          (successiveCarrierPassage (dispCompress ((wordCarrier M d L).pass c) incl) ((legMCarrier M s).pass c)) =
      beside3 ((legHCarrier M s).pass c)
          (successiveCarrierPassage (dispCompress ((wordCarrier M d L).pass c) incl) ((legMCarrier M s).pass c)) *
        ((1 : Matrix ((shoreFamily M).X c) _ ℂ) ⊗ₖ (i * iᴴ))) :
    (shoreFamily M).Carrier Lb :=
  carrierCompress (coarseAmb M d s L) (coarseEmbed M d s L incl i) (coarseEmbed_iso hincl hi)
    (coarse_keepsRange hincl hi hX hPi)

end SymPlGH.Paper.Section15Steps
