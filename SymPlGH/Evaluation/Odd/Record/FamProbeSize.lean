module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamUnits
public import SymPlGH.Evaluation.Odd.Record.FamSizes
public import SymPlGH.Decision.Compile.Bal.OddBranchB
public import SymPlGH.Decision.Compile.Bal.CornerShape

/-!
# The dimension of the probes of all the shores of a support pair (Section 44)

Section 44 (each full chain has dimension at most `p` by its presentation in `Mᵛ D_b M`, since each of these
factors embeds into a free image of dimension at most `kq`) and Section 15 (the descended probe `P = Mᵛ ⊗_(E_p) (D M)`,
the range of the balancing projection).

* `BimCat.card_le_of_iso`, `BimCat.card_cutObj_le`: an isometry of bimodules does not lower the dimension, and a cut
  at a central projection has at most the dimension of the bimodule;
* `OpenedCarrierData.card_letter_eq`: an opened carrier on `Y` at a corner of rank `r` has dimension `r |Y|`;
  `CornerData.le_card`: the rank of a corner is at most the size of the matrices;
* `ShoreSide.card_shoreProbeObj_le`: the descended probe of a shore has dimension at most `(rq)^3`: it embeds into
  `Mᵛ ⊗ (D ⊗ M)` with the cut wire `M` in the opened wire `F(W)` of dimension `rq` and the corner `D` in the opened
  fine carrier `F(D)` of dimension `r |S| ≤ rq`;
* `Detectors.card_famExtSides_probe`: the probe of a shore of a family, read on the words with the projection letters,
  is the descended probe of the shore;
* `card_famProbe_le`: **the probes of all the shores have dimension at most `oddDimP Q`** when `q ≤ Q`, as
  `(rq)^3 ≤ (kQ)^3 = oddTableP Q` with `r ≤ dim K^+ ≤ k = Q^{2Q}` (the bound `hp` of `oddSupplyAt_of_lift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **An isometry of bimodules does not lower the dimension.** -/
theorem card_le_of_iso {X Y : BimCat F} (f : X ⟶ Y) (h : f ≫ adj f = 𝟙 X) :
    Fintype.card X.bim.ι ≤ Fintype.card Y.bim.ι :=
  Decision.Compile.Bal.card_le_of_mul_eq_one (mat (adj f)) (mat f) (by rw [← mat_comp, h, mat_id])

/-- **A cut at a central projection has at most the dimension of the bimodule.** -/
theorem card_cutObj_le (z : K) (hz : ∀ a, z * a = a * z) (W : BimCat F) (hidem : z * z = z)
    (hstar : star z = z) : Fintype.card (cutObj z hz W hidem hstar).bim.ι ≤ Fintype.card W.bim.ι :=
  card_le_of_iso _ (cutι_iso z hz W hidem hstar)

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

/-- **The rank of a corner is at most the size of the matrices.** -/
theorem CornerData.le_card {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)} {r : ℕ}
    {V : Matrix X (Fin r) ℂ} (hV : CornerData A V) : r ≤ Fintype.card X := by
  have h := Matrix.rank_mul_le_left Vᴴ V
  rw [hV.iso, Matrix.rank_one, Fintype.card_fin] at h
  exact h.trans (Matrix.rank_le_card_width Vᴴ)

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

/-- **An opened carrier on `Y` at a corner of rank `r` has dimension `r |Y|`.** -/
theorem OpenedCarrierData.card_letter_eq (D : OpenedCarrierData laws std hV hp) :
    Fintype.card D.letter.bim.ι = r * Fintype.card D.Y := by
  have h : Fintype.card D.letter.bim.ι = Fintype.card (Fin r × D.Y) := rfl
  rw [h, Fintype.card_prod, Fintype.card_fin]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.ShoreSide

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (σ : ShoreSide F e pt q) (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)

/-- **The descended probe of a shore has dimension at most `(rq)^3`** (Sections 15 and 44): it embeds into
`Mᵛ ⊗ (D ⊗ M)`, the cut wire `M` into the opened wire `F(W)` of dimension `rq` and the corner `D` of the S-host into
the opened fine carrier `F(D)` of dimension `r |S| ≤ rq`. -/
theorem card_shoreProbeObj_le (hi : O.sort i = e σ.s) :
    Fintype.card (σ.shoreProbeObj O hV hp i pD pA pW pWv hi).bim.ι ≤ r * q * (r * q * (r * q)) := by
  have hW : Fintype.card (carrierData O.res σ.W hV hp pW).letter.bim.ι = r * q :=
    (OpenedCarrierData.card_letter_eq _).trans (congrArg (r * ·) (Fintype.card_fin q))
  have hD : Fintype.card (carrierData O.res σ.D hV hp pD).letter.bim.ι ≤ r * q := by
    rw [OpenedCarrierData.card_letter_eq]
    exact Nat.mul_le_mul_left r
      (((Fintype.card_coe σ.S).trans_le (Finset.card_le_univ σ.S)).trans_eq (Fintype.card_fin q))
  have hM := BimCat.card_cutObj_le (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
    (σ.pos_idem O hV i) (σ.pos_star O hV i)
  have hE := BimCat.card_cutObj_le (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
    (σ.pos_idem O hV i) (σ.pos_star O hV i)
  rw [hW] at hM
  exact (BimCat.card_le_of_iso (σ.shoreProbeι O hV hp i pD pA pW pWv hi) (BimCat.rangeι_iso _ _ _)).trans
    ((Decision.Compile.Bal.card_tensor_le _ _).trans (Nat.mul_le_mul hM
      ((Decision.Compile.Bal.card_tensor_le _ _).trans (Nat.mul_le_mul (hE.trans hD) hM))))

end SymPlGH.Evaluation.Odd.ShoreSide

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.ReadWords SymPlGH.Evaluation.Odd.Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {Fr : RefFrobenius K}
  (F : SupportPairFamPre (bimMonoidalDagger (F := Fr)) allMaps)
  {L₀ : Type} {read₀ : L₀ → BimCat Fr} (act₀ : ActualClass (dagger read₀ (bimMonoidalDagger (F := Fr))))
  (rl : ∀ a, RangeLetterData act₀ (F.toShores.read a))
  (cup_actual : F.toShores.liftWire.cup ∈ (F.toShores.rangeAct act₀ rl).actual)
  (cap_actual : F.toShores.liftWire.cap ∈ (F.toShores.rangeAct act₀ rl).actual)
  (seed_actual : F.toShores.liftWire.seed ∈ (F.toShores.rangeAct act₀ rl).actual)
  (zL_actual : ∀ i, F.toShores.hmU (F.zL i) ∈ (F.toShores.rangeAct act₀ rl).actual)
  (zR_actual : ∀ j, F.toShores.hmU (F.zR j) ∈ (F.toShores.rangeAct act₀ rl).actual)
  (ha : ∀ k, F.toShores.ShoreActual k (F.toShores.rangeAct act₀ rl)) (h₀ : ActualFiniteRays act₀)
  (c₀ : Fin F.hL × Fin F.hR)

/-- **The probe of a shore of the family, read on the words with the projection letters, is the descended probe of
the shore.** -/
theorem card_famExtSides_probe (k : Fin F.hR ⊕ Fin F.hL) :
    Fintype.card ((ReadWords.functor (extRead act₀ F.toShores.read)).obj
      ((famExtSides F act₀ rl cup_actual cap_actual seed_actual zL_actual zR_actual ha h₀ c₀) k).probe.obj).bim.ι =
      Fintype.card (F.toShores.sh k).S.X.P.bim.ι := by
  cases k <;> rfl

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

/-- **The probes of all the shores have dimension at most `oddDimP Q`** (Section 44, the bound `hp` of
`oddSupplyAt_of_lift`) when `q ≤ Q`: at most `(rq)^3 ≤ (kQ)^3 = oddTableP Q`, the rank `r` of the corner being at
most the dimension of the reference of the joint old opening, at most `k = Q^{2Q}`. -/
theorem card_famProbe_le {Q : ℕ} (hq : q ≤ Q) (c₀ : Fin (Fm).hL × Fin (Fm).hR) (k : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    Fintype.card ((ReadWords.functor _).obj
      ((famSides M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) k).probe.obj).bim.ι ≤
      Decision.Compile.Bal.oddDimP Q := by
  have hX : ∀ b, Fintype.card (M.outerFamily.X b) ≤ Q := fun b => (M.card_outerFamily_X_le b).trans hq
  have hr : r ≤ Decision.Compile.Bal.oddTableK Q :=
    (hV.le_card.trans_eq (Fintype.card_fin O.k)).trans (O.k_le_oddTableK hX)
  have hc : Fintype.card ((ReadWords.functor _).obj
      ((famSides M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀) k).probe.obj).bim.ι ≤
      r * q * (r * q * (r * q)) := by
    refine (Detectors.card_famExtSides_probe _ _ _ _ _ _ _ _ _ _ _ k).trans_le ?_
    rcases k with j | l
    · exact M.leftSide.card_shoreProbeObj_le O hV hp (M.outerFamily.slotAt O.sort true j) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt true j)
    · exact M.rightSide.card_shoreProbeObj_le O hV hp (M.outerFamily.slotAt O.sort false l) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt false l)
  have h1 : r * q ≤ Decision.Compile.Bal.oddTableK Q * Q := Nat.mul_le_mul hr hq
  calc _ ≤ r * q * (r * q * (r * q)) := hc
    _ ≤ Decision.Compile.Bal.oddTableK Q * Q *
          (Decision.Compile.Bal.oddTableK Q * Q * (Decision.Compile.Bal.oddTableK Q * Q)) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h1)
    _ = Decision.Compile.Bal.oddTableP Q := by unfold Decision.Compile.Bal.oddTableP; ring
    _ ≤ Decision.Compile.Bal.oddDimP Q := le_max_right _ _

end SymPlGH.Evaluation.Odd.Record
