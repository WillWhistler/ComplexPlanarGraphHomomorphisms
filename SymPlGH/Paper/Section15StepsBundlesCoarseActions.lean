module

public import SymPlGH.Paper.Section15StepsBundlesCoarseWire
public import SymPlGH.Paper.Section15StepsBundlesTheta
public import SymPlGH.Paper.Section15HostCarrierProduct
public import SymPlGH.Paper.Section15StepsListFullPlaces
public import SymPlGH.Paper.Section15StepsLiftsMoritaLift

/-!
# Section 15.11, group D10: the coarse label wires act naturally on the bundle (Lemmas 15.57, 15.59)

The left action of a point `γ_k(e_a)` of the list algebra on the lift is its left multiplication on the leg
`H = 𝒩 ⊗ Vᵛ`, compressed to the lift. The points at one number are the image of the label wire of that number by a map
natural for the codes (`slotCols_hom`), and the product of the list algebra is natural (`frameMul_hom`); so the left
multiplications by the points act naturally on `H`, on `X ⊗ H ⊗ M`, and, compressed, on the bundle. These are the
hypotheses `hNL`, `hNR` of `bundleTheta_adjRight` (Lemma 15.59).

* `labelAct_hom_tensor`, `labelAct_hom_compress`: a natural action of a label wire beside a further carrier, and
  compressed to a kept range;
* `slotCols`, `slotCols_hom`: the points at the number `k`, as a map from the label wire, natural for the codes;
* `slotLeft_hom`: the left multiplications by the points at `k` act naturally on the slot tuples;
* `coarseAmb_slotLeft_hom`: the same on `H ⊗ (X ⊗ M)`;
* `bundle_slotLeft_hom`: the left action of the points at `k` on the bundle is natural for the coarse codes;
* `bundle_coarseActL_hom`, `bundle_coarseActR_hom`: the hypotheses `hNL`, `hNR` of `bundleTheta_adjRight` at the
  bundle.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.StepsClassChannelAt SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {Y Z W L : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype W] [DecidableEq W] [Fintype L] [DecidableEq L]

/-- **A natural action of a label wire, beside a further carrier.** -/
theorem labelAct_hom_tensor {s : Bool} (P : F.Carrier Y) (Q : F.Carrier Z) (A : F.X s → Matrix Y Y ℂ)
    (hN : Carrier.Hom ((F.lineCarrier s).tensor P) P (labelAct A)) :
    Carrier.Hom ((F.lineCarrier s).tensor (P.tensor Q)) (P.tensor Q)
      (labelAct fun a => A a ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  have e : (labelAct fun a => A a ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (labelAct A ⊗ₖ (1 : Matrix Z Z ℂ)) * Carrier.assocMat (F.X s) Y Z := by
    ext ⟨y, z⟩ ⟨a, ⟨y', z'⟩⟩
    rw [Carrier.mul_assocMat_apply]
    simp [labelAct, kroneckerMap_apply]
  rw [e]
  exact (Carrier.Hom.assoc (F.lineCarrier s) P Q).comp (Carrier.Hom.kron hN (Carrier.Hom.id Q))

/-- **A natural action of a label wire, compressed to a kept range** with which it commutes. -/
theorem labelAct_hom_compress {s : Bool} (Cw : F.Carrier W) (B : Matrix W L ℂ) (iso : Bᴴ * B = 1)
    (keep : KeepsRange Cw B) (A : F.X s → Matrix W W ℂ) (hA : ∀ a, B * Bᴴ * A a = A a * (B * Bᴴ))
    (hN : Carrier.Hom ((F.lineCarrier s).tensor Cw) Cw (labelAct A)) :
    Carrier.Hom ((F.lineCarrier s).tensor (carrierCompress Cw B iso keep)) (carrierCompress Cw B iso keep)
      (labelAct fun a => Bᴴ * A a * B) := by
  intro u x c
  have eL : (labelAct fun a => Bᴴ * A a * B) =
      Bᴴ * labelAct A * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ B) := by
    ext l ⟨a, l'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_eq_single a (fun b hb => Finset.sum_eq_zero fun y _ => by simp [kroneckerMap_apply, Matrix.one_apply, hb])]
    simp [labelAct, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply]
  have hcomm : B * Bᴴ * labelAct A = labelAct A * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (B * Bᴴ)) := by
    ext w ⟨a, w'⟩
    have := congrFun (congrFun (hA a) w) w'
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_eq_single a (fun b hb => Finset.sum_eq_zero fun y _ => by simp [kroneckerMap_apply, Matrix.one_apply, hb])]
    simpa [labelAct, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply] using this
  have hS : passageBlock (((F.lineCarrier s).tensor (carrierCompress Cw B iso keep)).pass u) x c =
      ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ Bᴴ) * passageBlock (((F.lineCarrier s).tensor Cw).pass u) x c *
        ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ B) := by
    simp only [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, carrierCompress_block, Matrix.sum_mul,
      Matrix.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hK : ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (B * Bᴴ)) * passageBlock (((F.lineCarrier s).tensor Cw).pass u) x c *
      ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ B) =
      passageBlock (((F.lineCarrier s).tensor Cw).pass u) x c * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ B) := by
    simp only [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [keep u x h]
  rw [carrierCompress_block, eL, hS]
  calc Bᴴ * passageBlock (Cw.pass u) x c * B * (Bᴴ * labelAct A * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ B))
      = Bᴴ * passageBlock (Cw.pass u) x c * (B * Bᴴ * labelAct A) * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ B) := by
        simp only [Matrix.mul_assoc]
    _ = Bᴴ * (passageBlock (Cw.pass u) x c * labelAct A) *
          (((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (B * Bᴴ)) * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ B)) := by
        rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = Bᴴ * (labelAct A * passageBlock (((F.lineCarrier s).tensor Cw).pass u) x c) *
          ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ B) := by
        rw [hN u x c, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc B, iso, Matrix.mul_one]
    _ = Bᴴ * labelAct A * (((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (B * Bᴴ)) *
          passageBlock (((F.lineCarrier s).tensor Cw).pass u) x c * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ B)) := by
        rw [hK]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [show ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (B * Bᴴ)) =
            ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ B) * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ Bᴴ) by
          rw [← mul_kronecker_mul, Matrix.one_mul]]
        simp only [Matrix.mul_assoc]

end Generic

section Slots

variable (F : CodeFamily Bool) {N : ℕ} (s : Fin N → Bool)

/-- **The points at the number `k`**, as a map from the label wire of that number to the slot tuples. -/
def slotCols (k : Fin N) : Matrix (F.Tup s) (F.X (s k)) ℂ := Matrix.of fun z a => slotPoint F s k a z

/-- **The points at one number are natural for the codes**: a code passes `γ_k(e_a)` as it passes the label wire. -/
theorem slotCols_hom (k : Fin N) :
    Carrier.Hom (F.lineCarrier (s k)) (SymPlGH.Paper.Section15.tupCarrier F s) (slotCols F s k) := by
  have h : Carrier.Hom (SymPlGH.Paper.Section15.tupCarrier F s) (F.lineCarrier (s k)) (slotCols F s k)ᴴ := by
    intro u x c
    ext a z'
    have e := congrFun (FrameChain.framePassage_elem_slotPoint F (F.lineCarrier u) s c x k a) z'
    simp only [Matrix.mulVec, dotProduct, strandBlock, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
    simp only [Matrix.mul_apply, passageBlock, Matrix.of_apply, CodeFamily.lineCarrier_pass, conjTranspose_apply,
      slotCols, SymPlGH.Paper.Section15.tupCarrier_pass]
    have e2 : ∑ z, star (slotPoint F s k a z) * star (F.framePassage (F.lineCarrier u) s (c, z') (z, x)) =
        star (∑ z, F.framePassage (F.lineCarrier u) s (c, z') (z, x) * slotPoint F s k a z) := by
      rw [star_sum]; exact Finset.sum_congr rfl fun z _ => by rw [star_mul', mul_comm]
    rw [e2, e, star_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [star_mul', CodeFamily.lineCarrier_pass, F.opposite u (s k)]
    simp [passageBlock, conjTranspose_apply]
  have h2 := Carrier.Hom.adjoint h
  rwa [conjTranspose_conjTranspose] at h2

/-- **The left multiplications by the points at `k` act naturally on the slot tuples.** -/
theorem slotLeft_hom (k : Fin N) :
    Carrier.Hom ((F.lineCarrier (s k)).tensor (SymPlGH.Paper.Section15.tupCarrier F s))
      (SymPlGH.Paper.Section15.tupCarrier F s) (labelAct fun a => listLeft F s (slotPoint F s k a)) := by
  have e : (labelAct fun a => listLeft F s (slotPoint F s k a)) =
      F.frameMul s * (slotCols F s k ⊗ₖ (1 : Matrix (F.Tup s) (F.Tup s) ℂ)) := by
    ext y ⟨a, y'⟩
    simp only [labelAct, Matrix.of_apply, listLeft, leftMulM, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, slotCols, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [e]
  exact (Carrier.Hom.kron (slotCols_hom F s k) (Carrier.Hom.id _)).comp (SymPlGH.Paper.Section15.frameMul_hom F s)

end Slots

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (d : FineCodeData M.X S.charts.right S.charts.left) {n : ℕ} (s : Fin (n + 2) → Bool) (L : List FineLetter)

/-- **The left multiplications by the points at `k` on the leg `H` act naturally on `H ⊗ (X ⊗ M)`.** -/
theorem coarseAmb_slotLeft_hom (k : Fin (n + 2)) :
    Carrier.Hom (((shoreFamily M).lineCarrier (s k)).tensor (coarseAmb M d s L)) (coarseAmb M d s L)
      (labelAct fun a => adjLeft (Y := strType q [false]) (shoreFamily M) s (slotPoint (shoreFamily M) s k a) ⊗ₖ
        (1 : Matrix (stringWire d L × ((shoreFamily M).Tup s × strType q [true]))
          (stringWire d L × ((shoreFamily M).Tup s × strType q [true])) ℂ)) :=
  labelAct_hom_tensor _ _ _ (labelAct_hom_tensor _ _ _ (slotLeft_hom (shoreFamily M) s k))

variable {M d s L}

theorem besideSwap_lact {Xo Gh Gm : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Gh] [DecidableEq Gh] [Fintype Gm]
    [DecidableEq Gm] (A : Matrix Gh Gh ℂ) :
    (A ⊗ₖ (1 : Matrix (Xo × Gm) (Xo × Gm) ℂ)) * besideSwap (Hh := Gh) (Sw := Xo) (Mm := Gm) =
      besideSwap * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (A ⊗ₖ (1 : Matrix Gm Gm ℂ))) := by
  ext ⟨h, ⟨x, m⟩⟩ ⟨x', ⟨h', m'⟩⟩
  simp [besideSwap, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_and]

theorem besideSwap_adj_lact {Xo Gh Gm : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Gh] [DecidableEq Gh] [Fintype Gm]
    [DecidableEq Gm] (A : Matrix Gh Gh ℂ) :
    ((1 : Matrix Xo Xo ℂ) ⊗ₖ (A ⊗ₖ (1 : Matrix Gm Gm ℂ))) * (besideSwap (Hh := Gh) (Sw := Xo) (Mm := Gm))ᴴ =
      (besideSwap (Hh := Gh) (Sw := Xo) (Mm := Gm))ᴴ * (A ⊗ₖ (1 : Matrix (Xo × Gm) (Xo × Gm) ℂ)) := by
  calc ((1 : Matrix Xo Xo ℂ) ⊗ₖ (A ⊗ₖ (1 : Matrix Gm Gm ℂ))) * (besideSwap (Hh := Gh) (Sw := Xo) (Mm := Gm))ᴴ
      = (besideSwap (Hh := Gh) (Sw := Xo) (Mm := Gm))ᴴ * besideSwap (Hh := Gh) (Sw := Xo) (Mm := Gm) *
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ (A ⊗ₖ (1 : Matrix Gm Gm ℂ))) * (besideSwap (Hh := Gh) (Sw := Xo) (Mm := Gm))ᴴ := by
        rw [besideSwap_unitary.1, Matrix.one_mul]
    _ = (besideSwap (Hh := Gh) (Sw := Xo) (Mm := Gm))ᴴ * ((A ⊗ₖ (1 : Matrix (Xo × Gm) (Xo × Gm) ℂ)) *
          besideSwap (Hh := Gh) (Sw := Xo) (Mm := Gm)) * (besideSwap (Hh := Gh) (Sw := Xo) (Mm := Gm))ᴴ := by
        rw [besideSwap_lact]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, besideSwap_unitary.2, Matrix.mul_one]

/-- **The left action of the points at `k` on the bundle is natural for the coarse codes**: the bundle carrier, with
the left action of the lift compressed from the leg `H`. -/
theorem bundle_slotLeft_hom {pc : (shoreFamily M).Tup s → ℂ} {cc : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {sX : Matrix (((shoreFamily M).Tup s × strType q (padded [])) × Xo) (Xo × ((shoreFamily M).Tup s × strType q (padded []))) ℂ}
    {Lb : Type} [Fintype Lb] [DecidableEq Lb] {incl : Matrix (stringWire d L) Xo ℂ}
    {i : Matrix (Xo × (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))) Lb ℂ}
    (hincl : inclᴴ * incl = 1) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc cc sX)
    (hX : ∀ c, ((incl * inclᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).X c) _ ℂ)) * (wordCarrier M d L).pass c =
      (wordCarrier M d L).pass c * ((1 : Matrix ((shoreFamily M).X c) _ ℂ) ⊗ₖ (incl * inclᴴ)))
    (hPi : ∀ c, ((i * iᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).X c) _ ℂ)) *
        beside3 ((legHCarrier M s).pass c)
          (successiveCarrierPassage (dispCompress ((wordCarrier M d L).pass c) incl) ((legMCarrier M s).pass c)) =
      beside3 ((legHCarrier M s).pass c)
          (successiveCarrierPassage (dispCompress ((wordCarrier M d L).pass c) incl) ((legMCarrier M s).pass c)) *
        ((1 : Matrix ((shoreFamily M).X c) _ ℂ) ⊗ₖ (i * iᴴ)))
    (k : Fin (n + 2)) :
    Carrier.Hom (((shoreFamily M).lineCarrier (s k)).tensor (bundleCarrier hincl hi hX hPi)) (bundleCarrier hincl hi hX hPi)
      (labelAct fun a => iᴴ * lactY (M := M) (sort := s) (Xo := Xo) (slotPoint (shoreFamily M) s k a) * i) := by
  set A : (shoreFamily M).X (s k) → Matrix _ _ ℂ := fun a =>
    adjLeft (Y := strType q [false]) (shoreFamily M) s (slotPoint (shoreFamily M) s k a) ⊗ₖ
      (1 : Matrix (stringWire d L × ((shoreFamily M).Tup s × strType q [true]))
        (stringWire d L × ((shoreFamily M).Tup s × strType q [true])) ℂ) with hAdef
  set Jm := coarseEmbed M d s L incl i with hJm
  have hP : ∀ a, i * iᴴ * lactY (M := M) (sort := s) (Xo := Xo) (slotPoint (shoreFamily M) s k a) =
      lactY (M := M) (sort := s) (Xo := Xo) (slotPoint (shoreFamily M) s k a) * (i * iᴴ) := by
    intro a; rw [hii]; exact hostPiFull_lact _
  have hAJ : ∀ a, A a * Jm = Jm * (iᴴ * lactY (M := M) (sort := s) (Xo := Xo) (slotPoint (shoreFamily M) s k a) * i) := by
    intro a
    have k1 := besideSwap_lact (Xo := stringWire d L) (Gm := (shoreFamily M).Tup s × strType q [true])
      (adjLeft (Y := strType q [false]) (shoreFamily M) s (slotPoint (shoreFamily M) s k a))
    have k2 : ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
        (adjLeft (Y := strType q [false]) (shoreFamily M) s (slotPoint (shoreFamily M) s k a) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup s × strType q [true]) ((shoreFamily M).Tup s × strType q [true]) ℂ))) *
        (incl ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
          (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) =
        (incl ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
          (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) *
          lactY (M := M) (sort := s) (Xo := Xo) (slotPoint (shoreFamily M) s k a) := by
      simp only [lactY, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have k3 : lactY (M := M) (sort := s) (Xo := Xo) (slotPoint (shoreFamily M) s k a) * i =
        i * (iᴴ * lactY (M := M) (sort := s) (Xo := Xo) (slotPoint (shoreFamily M) s k a) * i) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP a, Matrix.mul_assoc, Matrix.mul_assoc i, hi, Matrix.mul_one]
    rw [hJm, hAdef]
    unfold coarseEmbed
    rw [← Matrix.mul_assoc, k1, Matrix.mul_assoc, ← Matrix.mul_assoc _ (incl ⊗ₖ _), k2, Matrix.mul_assoc, k3]
    simp only [Matrix.mul_assoc]
  have hJA : ∀ a, Jmᴴ * A a = (iᴴ * lactY (M := M) (sort := s) (Xo := Xo) (slotPoint (shoreFamily M) s k a) * i) * Jmᴴ := by
    intro a
    have k1 := besideSwap_adj_lact (Xo := stringWire d L) (Gm := (shoreFamily M).Tup s × strType q [true])
      (adjLeft (Y := strType q [false]) (shoreFamily M) s (slotPoint (shoreFamily M) s k a))
    have k2 : (inclᴴ ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
          (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
        (adjLeft (Y := strType q [false]) (shoreFamily M) s (slotPoint (shoreFamily M) s k a) ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup s × strType q [true]) ((shoreFamily M).Tup s × strType q [true]) ℂ))) =
        lactY (M := M) (sort := s) (Xo := Xo) (slotPoint (shoreFamily M) s k a) *
        (inclᴴ ⊗ₖ (1 : Matrix (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true]))
          (((shoreFamily M).Tup s × strType q [false]) × ((shoreFamily M).Tup s × strType q [true])) ℂ)) := by
      simp only [lactY, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have k3 : iᴴ * lactY (M := M) (sort := s) (Xo := Xo) (slotPoint (shoreFamily M) s k a) =
        (iᴴ * lactY (M := M) (sort := s) (Xo := Xo) (slotPoint (shoreFamily M) s k a) * i) * iᴴ := by
      rw [Matrix.mul_assoc _ i, Matrix.mul_assoc, ← hP a, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, Matrix.one_mul]
    rw [hJm, hAdef]
    unfold coarseEmbed
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]
    rw [← k1, ← Matrix.mul_assoc _ ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ _), k2]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc iᴴ, k3]
    simp only [Matrix.mul_assoc]
  have hA : ∀ a, Jm * Jmᴴ * A a = A a * (Jm * Jmᴴ) := by
    intro a
    rw [Matrix.mul_assoc, hJA, ← Matrix.mul_assoc, ← hAJ, Matrix.mul_assoc]
  have h := labelAct_hom_compress (coarseAmb M d s L) Jm (coarseEmbed_iso hincl hi) (coarse_keepsRange hincl hi hX hPi)
    A hA (coarseAmb_slotLeft_hom M d s L k)
  have e : (fun a => Jmᴴ * A a * Jm) =
      fun a => iᴴ * lactY (M := M) (sort := s) (Xo := Xo) (slotPoint (shoreFamily M) s k a) * i := by
    funext a
    rw [hJA, Matrix.mul_assoc, coarseEmbed_iso hincl hi, Matrix.mul_one]
  rw [e] at h
  exact h

/-- **Lemma 15.59, `hNL` at the bundle**: the coarse classes of rows act naturally on the bundle. -/
theorem bundle_coarseActL_hom {pc : (shoreFamily M).Tup bundleSort → ℂ} {cc : ℝ} {Xo : Type} [Fintype Xo]
    [DecidableEq Xo]
    {sX : Matrix (((shoreFamily M).Tup bundleSort × strType q (padded [])) × Xo)
      (Xo × ((shoreFamily M).Tup bundleSort × strType q (padded []))) ℂ}
    {Lb : Type} [Fintype Lb] [DecidableEq Lb] {incl : Matrix (stringWire d L) Xo ℂ}
    {i : Matrix (Xo × (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true]))) Lb ℂ}
    (hincl : inclᴴ * incl = 1) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc cc sX)
    (hX : ∀ c, ((incl * inclᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).X c) _ ℂ)) * (wordCarrier M d L).pass c =
      (wordCarrier M d L).pass c * ((1 : Matrix ((shoreFamily M).X c) _ ℂ) ⊗ₖ (incl * inclᴴ)))
    (hPi : ∀ c, ((i * iᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).X c) _ ℂ)) *
        beside3 ((legHCarrier M bundleSort).pass c)
          (successiveCarrierPassage (dispCompress ((wordCarrier M d L).pass c) incl) ((legMCarrier M bundleSort).pass c)) =
      beside3 ((legHCarrier M bundleSort).pass c)
          (successiveCarrierPassage (dispCompress ((wordCarrier M d L).pass c) incl) ((legMCarrier M bundleSort).pass c)) *
        ((1 : Matrix ((shoreFamily M).X c) _ ℂ) ⊗ₖ (i * iᴴ))) :
    Carrier.Hom (((shoreFamily M).lineCarrier false).tensor (bundleCarrier hincl hi hX hPi))
      (bundleCarrier hincl hi hX hPi) (labelAct (coarseActL (liftBimod pc cc sX i hi hii))) :=
  bundle_slotLeft_hom (n := 0) (s := bundleSort) hincl hi hii hX hPi 0

/-- **Lemma 15.59, `hNR` at the bundle**: the coarse classes of columns act naturally on the bundle. -/
theorem bundle_coarseActR_hom {pc : (shoreFamily M).Tup bundleSort → ℂ} {cc : ℝ} {Xo : Type} [Fintype Xo]
    [DecidableEq Xo]
    {sX : Matrix (((shoreFamily M).Tup bundleSort × strType q (padded [])) × Xo)
      (Xo × ((shoreFamily M).Tup bundleSort × strType q (padded []))) ℂ}
    {Lb : Type} [Fintype Lb] [DecidableEq Lb] {incl : Matrix (stringWire d L) Xo ℂ}
    {i : Matrix (Xo × (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true]))) Lb ℂ}
    (hincl : inclᴴ * incl = 1) (hi : iᴴ * i = 1) (hii : i * iᴴ = hostPiFull pc cc sX)
    (hX : ∀ c, ((incl * inclᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).X c) _ ℂ)) * (wordCarrier M d L).pass c =
      (wordCarrier M d L).pass c * ((1 : Matrix ((shoreFamily M).X c) _ ℂ) ⊗ₖ (incl * inclᴴ)))
    (hPi : ∀ c, ((i * iᴴ) ⊗ₖ (1 : Matrix ((shoreFamily M).X c) _ ℂ)) *
        beside3 ((legHCarrier M bundleSort).pass c)
          (successiveCarrierPassage (dispCompress ((wordCarrier M d L).pass c) incl) ((legMCarrier M bundleSort).pass c)) =
      beside3 ((legHCarrier M bundleSort).pass c)
          (successiveCarrierPassage (dispCompress ((wordCarrier M d L).pass c) incl) ((legMCarrier M bundleSort).pass c)) *
        ((1 : Matrix ((shoreFamily M).X c) _ ℂ) ⊗ₖ (i * iᴴ))) :
    Carrier.Hom (((shoreFamily M).lineCarrier true).tensor (bundleCarrier hincl hi hX hPi))
      (bundleCarrier hincl hi hX hPi) (labelAct (coarseActR (liftBimod pc cc sX i hi hii))) :=
  bundle_slotLeft_hom (n := 0) (s := bundleSort) hincl hi hii hX hPi 1

end SymPlGH.Paper.Section15Steps
