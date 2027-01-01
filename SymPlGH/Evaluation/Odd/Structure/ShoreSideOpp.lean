module

public import SymPlGH.Evaluation.Odd.Structure.ShoreOppReaders
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostRightCurry

@[expose] public section

attribute [local simp] Function.swap

/-!
# The S-host fixes the curries of the positions of the own code, over a side (Lemma 15.16)

Lemma 15.16 (for a right position `k`, with `s := z^R_k` and `u_s` in `E_p` the curry of the right multiplication
by `s` on `M`, `c_p` fixes `u_s`; the right multiplication by a position on `M = zW` is read by merging that slot, and
in
the first chart the multiplier is fixed by the host, using the unit on the fine factor).

The readers of the right multiplication by a position of the own code are the blocks `B_J` of the own code through
the wire at its point. `ShoreSide.Opp σ` records, for every letter `J`, a column `k_J` of the host factor
passed by the S-host passage `sm`, and the reading of the curry of `B_J^*` at the cup through the chart:
`(B_J^* ⊗ 1) η = G (c (1 ⊗ k_J))`. Over a side `σ` with these data (namespace `ShoreSide`):

* `oppCable`, `oppCable_hom`, `oppCable_keep`, `oppCable_passes`: the S-host read on `End W` through the chart is a
  natural passage of `D` through `W ⊗ Wᵛ` that keeps the chart and passes the curry of every reader;
* `oppState`, `shostPassage_oppState`, `oppCurry_host`: the opened S-host passes the state of a position literally, and
  the host map sends the curry of the right multiplication by a position to `c` times that state;
* `posUnit_eq_zero`, `oppFixed_slot`, `shore_oppFixed`: **the field `opp_fixed` of the shore packages**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

/-- **The blocks of a successive passage after a literal exchange**: if every block of `A` is
`A_(e i) = [e = i] 1`, then `(A ; B)_(e i) = 1 ⊗ B_(e i)`. -/
theorem passageBlock_successive_literal {Dc X Y : Type} [Fintype Dc] [DecidableEq Dc] [Fintype X]
    [DecidableEq X] [Fintype Y] (A : Matrix (X × Dc) (Dc × X) ℂ) (B : Matrix (Y × Dc) (Dc × Y) ℂ)
    (hA : ∀ e i, passageBlock A e i = if e = i then 1 else 0) (out input : Dc) :
    passageBlock (successiveCarrierPassage A B) out input =
      (1 : Matrix X X ℂ) ⊗ₖ passageBlock B out input := by
  rw [passageBlock_successiveCarrierPassage]
  simp only [hA]
  rw [Finset.sum_eq_single input (fun h _ hh => by simp [hh]) (by simp)]
  simp

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ}

/-- **The readers of the positions of the own code** (Lemma 15.16): for every letter `J`, a column `k_J` of the host
factor passed by the S-host passage, and the curry of `B_J^*` at the cup read through the chart. -/
structure ShoreSide.Opp (σ : ShoreSide F e pt q) where
  k : F.X (e σ.s) → Matrix (Fin q) Unit ℂ
  c : ℂ
  reader_cup : ∀ J, ((passageBlock (σ.W.pass (e σ.s)) (pt σ.s) J)ᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
      (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ) =
    σ.g * (c • Matrix.of fun (ly : σ.S × Fin q) (_ : Unit) => onesCol σ.S ly.1 () * k J ly.2 ())
  sm_passes : ∀ J, σ.sm * (((1 : Matrix σ.S σ.S ℂ) ⊗ₖ k J) * (Carrier.rightUnitorMat σ.S)ᴴ) =
    (k J ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) * (Carrier.leftUnitorMat σ.S)ᴴ

/-- The column `η ⊗ k_J` of the reader of `J` on `S × A`. -/
abbrev ShoreSide.Opp.col {σ : ShoreSide F e pt q} (op : σ.Opp) (J : F.X (e σ.s)) :
    Matrix (σ.S × Fin q) Unit ℂ :=
  Matrix.of fun (ly : σ.S × Fin q) (_ : Unit) => onesCol σ.S ly.1 () * op.k J ly.2 ()

namespace ShoreSide

variable (σ : ShoreSide F e pt q)

/-- **The opposite cable**: the S-host read on `End(W) = W ⊗ Wᵛ` through the chart,
`(G ⊗ 1) (I ⊗ S)(R ⊗ I) (1 ⊗ G^*)`, a natural passage of `D` through `W ⊗ Wᵛ`. -/
abbrev oppCable : Matrix ((Fin q × Fin q) × σ.S) (σ.S × (Fin q × Fin q)) ℂ :=
  (σ.g ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) * (sHostMatrix σ.r σ.sm * ((1 : Matrix σ.S σ.S ℂ) ⊗ₖ σ.gᴴ))

/-- The opposite cable is a carrier map. -/
theorem oppCable_hom :
    Carrier.Hom (σ.D.tensor (σ.W.tensor σ.Wv)) ((σ.W.tensor σ.Wv).tensor σ.D) σ.oppCable :=
  (((Carrier.Hom.id σ.D).kron σ.chart_hom.adjoint).comp (sHostMatrix_hom σ.r_hom σ.s_hom)).comp
    (σ.chart_hom.kron (Carrier.Hom.id σ.D))

/-- **The S-host keeps the chart**: the matrix identity of `shostPassage_keep` for `t = G^*` and the opposite cable
(`G^* G = 1`). -/
theorem oppCable_keep :
    Carrier.assocMat σ.S (Fin q) σ.S * ((1 : Matrix σ.S σ.S ℂ) ⊗ₖ σ.sm) * (Carrier.assocMat σ.S σ.S (Fin q))ᴴ *
        (σ.r ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * Carrier.assocMat σ.S σ.S (Fin q) *
        ((1 : Matrix σ.S σ.S ℂ) ⊗ₖ σ.gᴴ) =
      (σ.gᴴ ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) * σ.oppCable := by
  rw [← sHostMatrix_eq_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, σ.chart_iso, Matrix.one_mul,
    one_kronecker_one, Matrix.one_mul]

/-- **The opposite cable passes the curry of every reader at the cup** (Lemma 15.16). -/
theorem oppCable_passes (op : σ.Opp) (J : F.X (e σ.s)) :
    σ.oppCable * (((1 : Matrix σ.S σ.S ℂ) ⊗ₖ
        (((passageBlock (σ.W.pass (e σ.s)) (pt σ.s) J)ᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
          (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ))) *
        (Carrier.rightUnitorMat σ.S)ᴴ) =
      ((((passageBlock (σ.W.pass (e σ.s)) (pt σ.s) J)ᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
          (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ)) ⊗ₖ
          (1 : Matrix σ.S σ.S ℂ)) * (Carrier.leftUnitorMat σ.S)ᴴ := by
  rw [op.reader_cup J]
  change σ.oppCable * (((1 : Matrix σ.S σ.S ℂ) ⊗ₖ (σ.g * (op.c • op.col J))) * (Carrier.rightUnitorMat σ.S)ᴴ) =
    ((σ.g * (op.c • op.col J)) ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) * (Carrier.leftUnitorMat σ.S)ᴴ
  have hpass : sHostMatrix σ.r σ.sm * (((1 : Matrix σ.S σ.S ℂ) ⊗ₖ op.col J) * (Carrier.rightUnitorMat σ.S)ᴴ) =
      (op.col J ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) * (Carrier.leftUnitorMat σ.S)ᴴ :=
    sHostMatrix_passes σ.r σ.sm (onesCol σ.S) (op.k J) σ.laws.r_unitThrough (op.sm_passes J)
  have hv : ((1 : Matrix σ.S σ.S ℂ) ⊗ₖ σ.gᴴ) * ((1 : Matrix σ.S σ.S ℂ) ⊗ₖ (σ.g * (op.c • op.col J))) =
      (1 : Matrix σ.S σ.S ℂ) ⊗ₖ (op.c • op.col J) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, σ.chart_iso, Matrix.one_mul]
  calc σ.oppCable * (((1 : Matrix σ.S σ.S ℂ) ⊗ₖ (σ.g * (op.c • op.col J))) * (Carrier.rightUnitorMat σ.S)ᴴ)
      = (σ.g ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) * (sHostMatrix σ.r σ.sm *
            ((((1 : Matrix σ.S σ.S ℂ) ⊗ₖ σ.gᴴ) * ((1 : Matrix σ.S σ.S ℂ) ⊗ₖ (σ.g * (op.c • op.col J)))) *
              (Carrier.rightUnitorMat σ.S)ᴴ)) := by
        simp only [oppCable, Matrix.mul_assoc]
    _ = (σ.g ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) *
          (op.c • ((op.col J ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) * (Carrier.leftUnitorMat σ.S)ᴴ)) := by
        rw [hv, kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, hpass]
    _ = ((σ.g * (op.c • op.col J)) ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) * (Carrier.leftUnitorMat σ.S)ᴴ := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_kronecker]
        congr 1
        rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]

/-- **The reader of `D ⊗ W` at the point** (the own code passes `D` by the literal exchange): `1 ⊗ B_J`. -/
theorem DW_refBlock (J : F.X (e σ.s)) :
    passageBlock ((σ.D.tensor σ.W).pass (e σ.s)) (pt σ.s) J =
      (1 : Matrix σ.S σ.S ℂ) ⊗ₖ passageBlock (σ.W.pass (e σ.s)) (pt σ.s) J :=
  passageBlock_successive_literal (σ.D.pass (e σ.s)) (σ.W.pass (e σ.s)) σ.D_lit _ J

variable (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W)
  (pWv : CPass O.res V σ.Wv)

/-- **The opposite state of `w`**: the middle action of `w` on `F(V) ⊗ F(Vᵛ) ≅ F(V ⊗ Vᵛ)` at the opened
cup, read through the chart into `F(D ⊗ A)`. -/
abbrev oppState (w : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))) :
    𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶
      (carrierData O.res (σ.D.tensor σ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD pA)).letter :=
  (((unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
      carrierHom O.res hV hp σ.cup_hom (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pW pWv)) ≫
    ((carrierTensorIso O.res σ.W σ.Wv hV hp pW pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv)).inv ≫
      (unitRight w (carrierData O.res σ.W hV hp pW).letter ▷ (carrierData O.res σ.Wv hV hp pWv).letter) ≫
      (carrierTensorIso O.res σ.W σ.Wv hV hp pW pWv (passesCarrier_tensor O.res hV hp _ _ pW pWv)).hom)) ≫
    carrierHom O.res hV hp σ.chart_hom.adjoint (passesCarrier_tensor O.res hV hp _ _ pW pWv)
      (passesCarrier_tensor O.res hV hp _ _ pD pA)

set_option maxHeartbeats 1000000 in
/-- **The opened S-host passes the opposite state of a position of the own code literally** (Lemma 15.16), from the
other side: the chart carries the S-host to the opposite cable, which passes
the curry at the cup of every reader of the position. -/
theorem shostPassage_oppState (op : σ.Opp) (j : Fin (F.slotCount O.sort (e σ.s))) :
    (ρ_ (carrierData O.res σ.D hV hp pD).letter).inv ≫
      ((carrierData O.res σ.D hV hp pD).letter ◁
        σ.oppState O hV hp pD pA pW pWv
          (σ.posUnit O hV (F.slotAt O.sort (e σ.s) j))) ≫
      (shostPassage σ.r_hom σ.s_hom σ.laws (σ.hostPasses O hV hp pD pA)).map =
    (λ_ (carrierData O.res σ.D hV hp pD).letter).inv ≫
      (σ.oppState O hV hp pD pA pW pWv
          (σ.posUnit O hV (F.slotAt O.sort (e σ.s) j)) ▷
        (carrierData O.res σ.D hV hp pD).letter) := by
  have pU := passesCarrier_unitC O.res hV hp
  have pE := passesCarrier_tensor O.res hV hp _ _ pW pWv
  have pDP := passesCarrier_tensor O.res hV hp _ _ pD pW
  have pQD := passesCarrier_tensor O.res hV hp _ _ pWv pD
  have pD_PQ := passesCarrier_tensor O.res hV hp _ _ pD pE
  have pPQ_D := passesCarrier_tensor O.res hV hp _ _ pE pD
  have pDP_Q := passesCarrier_tensor O.res hV hp _ _ pDP pWv
  have pP_QD := passesCarrier_tensor O.res hV hp _ _ pW pQD
  have pDU := passesCarrier_tensor O.res hV hp _ _ pD pU
  have pUD := passesCarrier_tensor O.res hV hp _ _ pU pD
  have hP : (carrierData O.res σ.W hV hp pW).rightW
      ((O.position (s := e σ.s) (pt σ.s)
        (F.slotAt O.sort (e σ.s) j) : O.res.refAlg) :
          Matrix (Fin O.k) (Fin O.k) ℂ) =
      ∑ x, (Vᴴ * rightMulM O.mul (fun t => F.compSlotImage O.sort O.res
          ⟨e σ.s, x⟩ (F.slotAt O.sort (e σ.s) j) t ()) * V) ⊗ₖ
        (passageBlock (σ.W.pass (e σ.s)) (pt σ.s) x)ᴴ :=
    O.rightW_position_at σ.W hV hp pW (pt σ.s) j
  have hDP0 : (carrierData O.res (σ.D.tensor σ.W) hV hp pDP).rightW
      ((O.position (s := e σ.s) (pt σ.s)
        (F.slotAt O.sort (e σ.s) j) : O.res.refAlg) :
          Matrix (Fin O.k) (Fin O.k) ℂ) =
      ∑ x, (Vᴴ * rightMulM O.mul (fun t => F.compSlotImage O.sort O.res
          ⟨e σ.s, x⟩ (F.slotAt O.sort (e σ.s) j) t ()) * V) ⊗ₖ
        (passageBlock ((σ.D.tensor σ.W).pass (e σ.s)) (pt σ.s) x)ᴴ :=
    O.rightW_position_at (σ.D.tensor σ.W) hV hp pDP (pt σ.s) j
  have hDP := hDP0
  simp only [σ.DW_refBlock, conjTranspose_kronecker, conjTranspose_one] at hDP
  have hkeep := shostPassage_keep (hV := hV) (hp := hp) (hr := σ.r_hom) (hs := σ.s_hom)
    (L := σ.laws) (π := σ.hostPasses O hV hp pD pA) (σ.W.tensor σ.Wv) pE pD_PQ pPQ_D
    σ.chart_hom.adjoint σ.oppCable_hom σ.oppCable_keep
  have hmid := tensorOpened_passes_middle O.res hV hp σ.D σ.W σ.Wv σ.cup_hom σ.oppCable_hom pD pW pWv
    pU pE pDP pQD pD_PQ pPQ_D pDP_Q pP_QD pDU pUD
    (O.position (s := e σ.s) (pt σ.s) (F.slotAt O.sort (e σ.s) j))
    (O.position_central (σ.flips σ.s) _) (σ.pos_central O hV _)
    (fun x => Vᴴ * rightMulM O.mul (fun t => F.compSlotImage O.sort O.res
      ⟨e σ.s, x⟩ (F.slotAt O.sort (e σ.s) j) t ()) * V)
    (fun x => (passageBlock (σ.W.pass (e σ.s)) (pt σ.s) x)ᴴ) hP hDP
    (fun x => σ.oppCable_passes op x)
  have e := congrArg (· ≫ (carrierHom O.res hV hp σ.chart_hom.adjoint pE
    (passesCarrier_tensor O.res hV hp _ _ pD pA) ▷ (carrierData O.res σ.D hV hp pD).letter)) hmid
  simp only [Category.assoc] at e
  rw [← hkeep] at e
  unfold oppState
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  exact e

set_option maxHeartbeats 1000000 in
/-- **The host image of the curry of a right multiplication** (Lemma 15.16): the host map sends the
curry of `r_M(w)` on the cut wire to `c` times the opposite state of `w`, cut by `p` on the left. -/
theorem oppCurry_host (hi : O.sort i = e σ.s)
    (w : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))) :
    EndAlgebra.FrobeniusProbe.curryOf (A := σ.shoreEnd O hV hp i pW)
        ((λ_ (σ.shoreEnd O hV hp i pW).M).hom ≫ unitRight w (σ.shoreEnd O hV hp i pW).M) ≫
      (σ.shoreHost O hV hp i pD pA pW pWv hi).s =
    chartUnitScale (Fin q) σ.S • (σ.oppState O hV hp pD pA pW pWv w ≫
      unitLeft (σ.posUnit O hV i)
        (carrierData O.res (σ.D.tensor σ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD pA)).letter) := by
  have pU := passesCarrier_unitC O.res hV hp
  have pE := passesCarrier_tensor O.res hV hp _ _ pW pWv
  have pH := passesCarrier_tensor O.res hV hp _ _ pD pA
  have h := hostMap_unitRightCurry (R := O.res) (hV := hV) (hp := hp) (P := σ.W) (Q := σ.Wv)
    (hcap := σ.cap_hom) (hcup := σ.cup_hom) (pP := pW) (pQ := pWv) (pU := pU) (pPQ := pE)
    (pQP := passesCarrier_tensor O.res hV hp _ _ pWv pW)
    (pUP := passesCarrier_tensor O.res hV hp _ _ pU pW) (pPU := passesCarrier_tensor O.res hV hp _ _ pW pU)
    (pUQ := passesCarrier_tensor O.res hV hp _ _ pU pWv) (pQU := passesCarrier_tensor O.res hV hp _ _ pWv pU)
    (pPQ_P := passesCarrier_tensor O.res hV hp _ _ pE pW)
    (pP_QP := passesCarrier_tensor O.res hV hp _ _ pW (passesCarrier_tensor O.res hV hp _ _ pWv pW))
    (pQP_Q := passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pWv pW) pWv)
    (pQ_PQ := passesCarrier_tensor O.res hV hp _ _ pWv pE)
    (snakeL := copy_snake_left) (snakeR := copy_snake_right) (hcapG := onesRow_copyAdj_gram)
    (hcupG := copy_onesRowAdj_gram) (H := σ.D.tensor σ.A) (hG := σ.chart_hom) (pH := pH)
    (z := σ.pos O hV i) (hz := σ.pos_central O hV i) (hidem := σ.pos_idem O hV i)
    (hstar := σ.pos_star O hV i) (chartUnitScale (Fin q) σ.S) w
  have hadj : BimCat.adj (carrierHom O.res hV hp σ.chart_hom pH pE) =
      carrierHom O.res hV hp σ.chart_hom.adjoint pE pH :=
    adj_carrierHom O.res hV hp σ.chart_hom pH pE
  refine h.trans ?_
  congr 1
  rw [unitLeft_natural, hadj]
  simp only [Category.assoc]

/-- **The position vanishes at a slot of the other sort**: the image of a point of the own code at a
slot of the other sort is `0` Lemma 13.19. -/
theorem posUnit_eq_zero (k : Fin (O.n + 2)) (hk : O.sort k ≠ e σ.s) : σ.posUnit O hV k = 0 := by
  have h0 : O.position (s := e σ.s) (pt σ.s) k = 0 := by
    apply Subtype.ext
    change frobeniusLeftAction O.mul (F.compSlotImage O.sort O.res
      ⟨e σ.s, pt σ.s⟩ k) = 0
    rw [O.res.compSlotImage_eq_zero (Ne.symm hk)]
    ext a b
    simp [frobeniusLeftAction, insertLeftUnit]
  have hpos : σ.pos O hV k = 0 := by
    apply Subtype.ext
    change cornerHom hV (O.position (s := e σ.s) (pt σ.s) k) = 0
    rw [h0, map_zero]
  apply BimCat.mat_injective
  simp only [BimCat.mat_centralUnit, hpos, map_zero, BimCat.mat_zero]

/-- **The S-host fixes the curry of a position of the own code** (Lemma 15.16: `c_p` fixes `u_s`): at a
slot `k` of the own sort, the curry of `r_M(z_k)` acts as `r_M(z_k)` on the cut wire and is fixed by the S-host. -/
theorem oppFixed_slot (op : σ.Opp) (hi : O.sort i = e σ.s)
    (j : Fin (F.slotCount O.sort (e σ.s))) :
    ∃ t, EndAlgebra.FixesState (σ.shoreProbe O hV hp i pD pA pW pWv hi).c t ∧
      (σ.shoreEnd O hV hp i pW).stateAct t =
        unitRight (σ.posUnit O hV (F.slotAt O.sort (e σ.s) j))
          (σ.shoreEnd O hV hp i pW).M := by
  refine ⟨EndAlgebra.FrobeniusProbe.curryOf (A := σ.shoreEnd O hV hp i pW)
    ((λ_ (σ.shoreEnd O hV hp i pW).M).hom ≫
      unitRight (σ.posUnit O hV (F.slotAt O.sort (e σ.s) j))
        (σ.shoreEnd O hV hp i pW).M), ?_, ?_⟩
  · apply ShoreHost.probe_fixesState
    rw [σ.oppCurry_host O hV hp i pD pA pW pWv hi]
    exact ((Passage.passesState_reverse _ (σ.shostPassage_oppState O hV hp pD pA pW pWv op j)).unitLeft _
      (σ.pos_calA O hV hp i pD)).smul _
  · unfold EndAlgebra.stateAct
    change (λ_ _).inv ≫ EndAlgebra.FrobeniusProbe.lamOf _ = _
    rw [EndAlgebra.FrobeniusProbe.lamOf_curryOf (hs := σ.shoreEnd_snake O hV hp i pW),
      Iso.inv_hom_id_assoc]

/-- **The S-host fixes the curries of the positions of the own code** (Lemma 15.16): the field
`opp_fixed` of the shore packages. At a slot of the other sort the position vanishes and the zero state serves. -/
theorem shore_oppFixed (op : σ.Opp) (hi : O.sort i = e σ.s) : σ.OppFixed O hV hp i pD pA pW pWv hi := by
  intro k
  by_cases hk : O.sort k = e σ.s
  · have h := σ.oppFixed_slot O hV hp i pD pA pW pWv op hi
      (Fin.cast (congrArg (F.slotCount O.sort) hk) (slotSigma O.sort k).2)
    rwa [slotAt_slotSigma _ O.sort k hk] at h
  · refine ⟨0, ?_, ?_⟩
    · unfold EndAlgebra.FixesState
      simp only [MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero,
        Limits.zero_comp, Limits.comp_zero]
    · rw [σ.posUnit_eq_zero O hV k hk]
      unfold EndAlgebra.stateAct unitRight
      simp only [MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero,
        Limits.zero_comp, Limits.comp_zero]

end ShoreSide

end SymPlGH.Evaluation.Odd
