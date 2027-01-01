module

public import SymPlGH.Evaluation.Odd.Record.JointSelectorPass
public import SymPlGH.Evaluation.Odd.Record.LegLineProduct

/-!
# The joint selector of the ordered word `J ⊗ (O ⊗ L)` is central

See Lemmas 15.17 and 13.19.

For codes on their whole spaces and a map `M : J ⊗ (O ⊗ L) → Z` intertwining the cabled crossings of the word with
every code with the crossings of `Z`, the joint selector `g` (`JointSelector.jointSelector`) is central:
`L(g) = R(g)` (`JointSelector.jointSelector_central`). The proof is a line argument: the nested copairing mapped by
`M` passes every line carrier as a unit, hence it is a map of carriers from the unit carrier to the tensor of the
lines of `L, O, J, Z` (`carrierHom_unitC_of_natural`), so the successive adjoint passages of the regular frame through
the lines carry it (`carrierLines_of_hom`); the images of the outer legs pass the reference through the product line
(`wordImage_imagesPass`), and `positionMapSum_comm_of_lines` moves every vector through `g`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open SymPlGH.Even.Record (ImagesPass)
open scoped Kronecker

namespace JointSelector

section Blocks

variable {G : Type} [Fintype G] [DecidableEq G] (m : Matrix G (G × G) ℂ)

/-- **Images passing by blocks, reindexed along an equivalence.** -/
theorem ImagesPassBlocks.reindex {X X' : Type} [Fintype X] [Fintype X'] (e : X' ≃ X) {h : X → G → ℂ}
    {C : X → X → Matrix G G ℂ} (hp : ImagesPassBlocks m h C) :
    ImagesPassBlocks m (fun x => h (e x)) (fun x' x => C (e x') (e x)) := by
  intro x
  rw [hp (e x), ← Equiv.sum_comp e]

end Blocks

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- **A vector natural as a unit for the adjoint passages of the codes through a carrier is a map of carriers from
the unit carrier.** -/
theorem carrierHom_unitC_of_natural {X : Type} [Fintype X] [DecidableEq X] (V : F.Carrier X) (w : Matrix X Unit ℂ)
    (h : ∀ t, MatrixPassNatural (unitCarrierPassage (H := (F.code t).H)) (V.pass t)ᴴ w) :
    FrobCodeFamily.Carrier.Hom (FrobCodeFamily.Carrier.unitC F) V w := by
  intro t a b
  set S := (V.pass t)ᴴ with hS
  have hN : S * (w ⊗ₖ (1 : Matrix (F.code t).H (F.code t).H ℂ)) =
      ((1 : Matrix (F.code t).H (F.code t).H ℂ) ⊗ₖ w) * unitCarrierPassage (H := (F.code t).H) := h t
  have hSu : Sᴴ * S = 1 := by
    rw [hS, Matrix.conjTranspose_conjTranspose]
    exact (V.laws t).coiso
  have hU := (unitCarrierPassage_unitary (X := (F.code t).H)).2
  have key : Sᴴ * ((1 : Matrix (F.code t).H (F.code t).H ℂ) ⊗ₖ w) =
      (w ⊗ₖ (1 : Matrix (F.code t).H (F.code t).H ℂ)) * (unitCarrierPassage (H := (F.code t).H))ᴴ := by
    calc Sᴴ * ((1 : Matrix (F.code t).H (F.code t).H ℂ) ⊗ₖ w)
        = Sᴴ * ((1 : Matrix (F.code t).H (F.code t).H ℂ) ⊗ₖ w) * (unitCarrierPassage (H := (F.code t).H) *
            (unitCarrierPassage (H := (F.code t).H))ᴴ) := by rw [hU, Matrix.mul_one]
      _ = Sᴴ * (S * (w ⊗ₖ (1 : Matrix (F.code t).H (F.code t).H ℂ))) *
            (unitCarrierPassage (H := (F.code t).H))ᴴ := by
          rw [hN]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc, hSu, Matrix.one_mul]
  have hpass : V.pass t = Sᴴ := by rw [hS, Matrix.conjTranspose_conjTranspose]
  rw [hpass]
  ext u ⟨⟩
  have hl : (passageBlock Sᴴ a b * w) u () =
      (Sᴴ * ((1 : Matrix (F.code t).H (F.code t).H ℂ) ⊗ₖ w)) (u, a) (b, ()) := by
    rw [Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single b (fun x _ hx => Finset.sum_eq_zero fun j _ => by
        simp [Matrix.kroneckerMap_apply, hx]) (by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [passageBlock, Matrix.kroneckerMap_apply]
  have hr : ((w ⊗ₖ (1 : Matrix (F.code t).H (F.code t).H ℂ)) * (unitCarrierPassage (H := (F.code t).H))ᴴ)
      (u, a) (b, ()) = w u () * if a = b then 1 else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, unitCarrierPassage, Matrix.conjTranspose_apply]
  have hb : (w * passageBlock ((FrobCodeFamily.Carrier.unitC F).pass t) a b) u () =
      w u () * if a = b then 1 else 0 := by
    simp [Matrix.mul_apply, passageBlock, FrobCodeFamily.Carrier.unitC_pass, coordinateCodeExchange,
      Matrix.one_apply]
  rw [hl, key, hr, hb]

/-- **The successive adjoint passages of the regular frame through two carriers carry a map of carriers from the unit
carrier to their tensor**: `∑_(x, z) w(x, z) ∑_v c_Xᴴ(u, x'; x, v) c_Zᴴ(v, z'; z, w') = [u = w'] w(x', z')`. -/
theorem carrierLines_of_hom {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (VX : F.Carrier X) (VZ : F.Carrier Z) (w : Matrix (X × Z) Unit ℂ)
    (hw : FrobCodeFamily.Carrier.Hom (FrobCodeFamily.Carrier.unitC F) (VX.tensor VZ) w)
    (u : Fin k) (x' : X) (z' : Z) (w' : Fin k) :
    ∑ x, ∑ z, w (x, z) () * ∑ v, (R.carrierPass VX)ᴴ (u, x') (x, v) * (R.carrierPass VZ)ᴴ (v, z') (z, w') =
      if u = w' then w (x', z') () else 0 := by
  set c := R.carrierPass (VX.tensor VZ) with hc
  set D := (unitCarrierPassage (H := Fin k))ᴴ with hD
  have hd : c * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ w) = (w ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * D := by
    ext ⟨y', r⟩ ⟨r', ⟨⟩⟩
    have e := R.carrierPass_sum_of_hom hw y' r r' ()
    rw [R.carrierPass_unitC] at e
    rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single r' (fun r'' _ hr => Finset.sum_eq_zero fun w _ => by
        simp [Matrix.kroneckerMap_apply, hr]) (by simp)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    rw [← hc] at e
    rw [e, Matrix.mul_apply, Fintype.sum_prod_type]
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hD, unitCarrierPassage, eq_comm]
  have hcu := R.carrierPass_unitary (VX.tensor VZ)
  have hDu : D * Dᴴ = 1 := by
    rw [hD, Matrix.conjTranspose_conjTranspose]
    exact (unitCarrierPassage_unitary (X := Fin k)).1
  have hadj : cᴴ * (w ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) = ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ w) * Dᴴ := by
    calc cᴴ * (w ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
        = cᴴ * (w ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * (D * Dᴴ) := by rw [hDu, Matrix.mul_one]
      _ = cᴴ * (c * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ w)) * Dᴴ := by
          rw [hd]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc, hcu.1, Matrix.one_mul]
  have hcs : cᴴ = successiveCablePassage (R.carrierPass VX)ᴴ (R.carrierPass VZ)ᴴ := by
    rw [hc, FrobCodeFamily.Coords.FrameResolution.carrierPass_tensor, successiveCarrierPassage_adjoint]
  have eL : (cᴴ * (w ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))) (u, (x', z')) ((), w') =
      ∑ y : X × Z, cᴴ (u, (x', z')) (y, w') * w y () := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single w' (fun r _ hr => by simp [Matrix.kroneckerMap_apply, hr]) (by simp)]
    simp [Matrix.kroneckerMap_apply]
  have eR : (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ w) * Dᴴ) (u, (x', z')) ((), w') =
      w (x', z') () * if u = w' then 1 else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u (fun r _ hr => by simp [Matrix.kroneckerMap_apply, Ne.symm hr]) (by simp)]
    simp [Matrix.kroneckerMap_apply, hD, unitCarrierPassage, Matrix.one_apply, eq_comm]
  have lhs : ∑ x, ∑ z, w (x, z) () *
      ∑ v, (R.carrierPass VX)ᴴ (u, x') (x, v) * (R.carrierPass VZ)ᴴ (v, z') (z, w') =
      ∑ y : X × Z, successiveCablePassage (R.carrierPass VX)ᴴ (R.carrierPass VZ)ᴴ
        (u, (x', z')) (y, w') * w y () := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
    rw [mul_comm]
    rfl
  rw [lhs, ← hcs, ← eL, hadj, eR]
  by_cases h : u = w' <;> simp [h]

end Frame

section Central

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- The columns of the image of the outer legs are the products of the images of the legs. -/
theorem wordImage_col (sL sO sJ : σ) (iL : Fin (Fintype.card (C.X sL))) (iO : Fin (Fintype.card (C.X sO)))
    (iJ : Fin (Fintype.card (C.X sJ))) (x : ((F.code sL).H × (F.code sO).H) × (F.code sJ).H) :
    (fun t => wordImage R sL sO sJ iL iO iJ t x) =
      mulB (C.compMul R.ι) (mulB (C.compMul R.ι) (R.copyImage sL iL x.1.1) (R.copyImage sO iO x.1.2))
        (R.copyImage sJ iJ x.2) := by
  funext t
  unfold wordImage mulB
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, img, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The joint selector is the sum over the outer legs of the products of their image with the image of the mapped
copairing. -/
theorem jointSelector_eq_sum (sL sO sJ sZ : σ)
    (M : Matrix (F.code sZ).H ((F.code sJ).H × ((F.code sO).H × (F.code sL).H)) ℂ)
    (iL : Fin (Fintype.card (C.X sL))) (iO : Fin (Fintype.card (C.X sO))) (iJ : Fin (Fintype.card (C.X sJ)))
    (iZ : Fin (Fintype.card (C.X sZ))) :
    jointSelector R sL sO sJ sZ M iL iO iJ iZ =
      ∑ x, vecProd (C.compMul R.ι) (fun t => wordImage R sL sO sJ iL iO iJ t x)
        (fun t => ∑ z, wordCup sL sO sJ sZ M (x, z) () * R.copyImage sZ iZ z t) := by
  funext t
  have lhs : jointSelector R sL sO sJ sZ M iL iO iJ iZ t = ∑ p, ∑ q, ∑ x, ∑ z, C.compMul R.ι t (p, q) *
      (wordImage R sL sO sJ iL iO iJ p x * R.copyImage sZ iZ z q * wordCup sL sO sJ sZ M (x, z) ()) := by
    simp only [jointSelector, jointSelectorCol, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, img, Matrix.of_apply, Finset.mul_sum]
  have rhs : (∑ x, vecProd (C.compMul R.ι) (fun t => wordImage R sL sO sJ iL iO iJ t x)
      (fun t => ∑ z, wordCup sL sO sJ sZ M (x, z) () * R.copyImage sZ iZ z t)) t =
      ∑ x, ∑ p, ∑ q, ∑ z, C.compMul R.ι t (p, q) *
        (wordImage R sL sO sJ iL iO iJ p x * R.copyImage sZ iZ z q * wordCup sL sO sJ sZ M (x, z) ()) := by
    simp only [Finset.sum_apply, vecProd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [lhs, rhs]
  calc _ = ∑ p, ∑ x, ∑ q, ∑ z, C.compMul R.ι t (p, q) *
        (wordImage R sL sO sJ iL iO iJ p x * R.copyImage sZ iZ z q * wordCup sL sO sJ sZ M (x, z) ()) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

variable (hP : ∀ s, (F.code s).P = 1)

include hP in
/-- The line blocks of the tensor of the lines of `L`, `O`, `J` are the products of the line blocks. -/
theorem lineBlocks_wordLine (sL sO sJ : σ) :
    lineBlocks (R.carrierPass (((F.lineCarrier sL).tensor (F.lineCarrier sO)).tensor (F.lineCarrier sJ))) =
      fun x' x => (lineBlocks (R.lineCompress sL) x'.1.1 x.1.1 * lineBlocks (R.lineCompress sO) x'.1.2 x.1.2) *
        lineBlocks (R.lineCompress sJ) x'.2 x.2 := by
  rw [FrobCodeFamily.Coords.FrameResolution.carrierPass_tensor,
    FrobCodeFamily.Coords.FrameResolution.carrierPass_tensor, ← lineCompress_eq_carrierPass_of_full R hP sL,
    ← lineCompress_eq_carrierPass_of_full R hP sO, ← lineCompress_eq_carrierPass_of_full R hP sJ]
  funext x' x
  ext u w
  simp only [lineBlocks, Matrix.of_apply, successiveCarrierPassage_adjoint]
  rfl

include hP in
/-- **The images of the outer legs pass the reference through the tensor of their lines** (Lemma 13.19). -/
theorem wordImage_imagesPass (sL sO sJ : σ) (iL : Fin (Fintype.card (C.X sL)))
    (iO : Fin (Fintype.card (C.X sO))) (iJ : Fin (Fintype.card (C.X sJ))) :
    ImagesPass R.toSlotFrame.mul (fun x t => wordImage R sL sO sJ iL iO iJ t x)
      (R.carrierPass (((F.lineCarrier sL).tensor (F.lineCarrier sO)).tensor (F.lineCarrier sJ))) := by
  have hm := R.toSlotFrame.mul_assoc
  have bL := (imagesPass_iff_blocks _ _ _).1 (copyImage_imagesPass R sL iL)
  have bO := (imagesPass_iff_blocks _ _ _).1 (copyImage_imagesPass R sO iO)
  have bJ := (imagesPass_iff_blocks _ _ _).1 (copyImage_imagesPass R sJ iJ)
  have bLO := ImagesPassBlocks.reindex R.toSlotFrame.mul (Equiv.prodComm _ _) (ImagesPassBlocks.mul hm bO bL)
  have bT := ImagesPassBlocks.reindex R.toSlotFrame.mul (Equiv.prodComm _ _) (ImagesPassBlocks.mul hm bJ bLO)
  rw [imagesPass_iff_blocks, lineBlocks_wordLine R hP sL sO sJ]
  have e : (fun x t => wordImage R sL sO sJ iL iO iJ t x) = fun x => mulB R.toSlotFrame.mul
      (mulB R.toSlotFrame.mul (R.copyImage sL iL x.1.1) (R.copyImage sO iO x.1.2)) (R.copyImage sJ iJ x.2) := by
    funext x
    exact wordImage_col R sL sO sJ iL iO iJ x
  rw [e]
  exact bT

include hP in
/-- **The joint selector is central**: for codes on their whole spaces and `M` intertwining the
cabled crossings of `J ⊗ (O ⊗ L)` with every code with the crossings of `Z`, `L(g) = R(g)`. -/
theorem jointSelector_central (sL sO sJ sZ : σ)
    (M : Matrix (F.code sZ).H ((F.code sJ).H × ((F.code sO).H × (F.code sL).H)) ℂ)
    (hM : ∀ t, MatrixPassNatural (successiveCablePassage (F.T sJ t) (successiveCablePassage (F.T sO t) (F.T sL t)))
      (F.T sZ t) M)
    (iL : Fin (Fintype.card (C.X sL))) (iO : Fin (Fintype.card (C.X sO))) (iJ : Fin (Fintype.card (C.X sJ)))
    (iZ : Fin (Fintype.card (C.X sZ))) :
    leftMulM R.toSlotFrame.mul (jointSelector R sL sO sJ sZ M iL iO iJ iZ) =
      rightMulM R.toSlotFrame.mul (jointSelector R sL sO sJ sZ M iL iO iJ iZ) := by
  set VX := ((F.lineCarrier sL).tensor (F.lineCarrier sO)).tensor (F.lineCarrier sJ) with hVX
  have hpass : ∀ t, ((VX.tensor (F.lineCarrier sZ)).pass t)ᴴ = successiveCablePassage
      (successiveCablePassage (successiveCablePassage ((F.lineCarrier t).pass sL) ((F.lineCarrier t).pass sO))
        ((F.lineCarrier t).pass sJ)) ((F.lineCarrier t).pass sZ) := by
    intro t
    simp only [hVX, FrobCodeFamily.Carrier.tensor_pass, successiveCarrierPassage_adjoint,
      FrobCodeFamily.lineCarrier_pass]
    rw [T_eq_conjTranspose_of_full hP sL t, T_eq_conjTranspose_of_full hP sO t, T_eq_conjTranspose_of_full hP sJ t,
      T_eq_conjTranspose_of_full hP sZ t]
    simp only [Matrix.conjTranspose_conjTranspose]
  have hw : ∀ t, MatrixPassNatural (unitCarrierPassage (H := (F.code t).H)) ((VX.tensor (F.lineCarrier sZ)).pass t)ᴴ
      (wordCup sL sO sJ sZ M) := by
    intro t
    rw [hpass t]
    exact mapCup_natural (nestCup_natural (nestCup_natural (cup_natural (F.lineCarrier t) sL)
      (cup_natural (F.lineCarrier t) sO)) (cup_natural (F.lineCarrier t) sJ)) (hM t)
  have hhom := carrierHom_unitC_of_natural (VX.tensor (F.lineCarrier sZ)) (wordCup sL sO sJ sZ M) hw
  have hF : ∀ (u : Fin k) (x' : ((F.code sL).H × (F.code sO).H) × (F.code sJ).H) (z' : (F.code sZ).H) (w' : Fin k),
      ∑ x, ∑ z, (Matrix.of fun z x => wordCup sL sO sJ sZ M (x, z) ()) z x *
        ∑ w, (R.carrierPass VX)ᴴ (u, x') (x, w) * (R.lineCompress sZ)ᴴ (w, z') (z, w') =
      if u = w' then (Matrix.of fun z x => wordCup sL sO sJ sZ M (x, z) ()) z' x' else 0 := by
    intro u x' z' w'
    rw [lineCompress_eq_carrierPass_of_full R hP sZ]
    exact carrierLines_of_hom R VX (F.lineCarrier sZ) (wordCup sL sO sJ sZ M) hhom u x' z' w'
  have hT := wordImage_imagesPass R hP sL sO sJ iL iO iJ
  have hZ := copyImage_imagesPass R sZ iZ
  refine leftMulM_eq_rightMulM_of_comm _ fun W => ?_
  have h := positionMapSum_comm_of_lines R.toSlotFrame.mul R.toSlotFrame.mul_assoc
    (Matrix.of fun z x => wordCup sL sO sJ sZ M (x, z) ()) hT hZ hF W
  rw [jointSelector_eq_sum]
  exact h

end Central


end JointSelector

end SymPlGH.Evaluation.Odd.Record
