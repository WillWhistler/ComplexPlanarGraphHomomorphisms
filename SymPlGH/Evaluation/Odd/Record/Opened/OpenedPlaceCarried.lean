module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderCarried
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaceReaderRight

/-!
# The readers of natural actions at the pair words: right linear and carried (Lemmas 13.23 and 15.17)

Lemma 13.23, Lemma 13.19 (opened points), Lemma 15.17
(the action of `J` on the pair is natural for the code passages).

For a natural dagger action `ρ` of any code `s` on the strand of a carrier, natural slice by slice for the passage of
every code through the carrier and through the line of `s`, the reader `Θ_i = ∑_h R(h_(i,h)) ⊗ ρ_hᴴ` at a slot:

* satisfies the star form `Θ_i c^* = ∑_h (L(h_(i,h)) ⊗ 1) c^* (ρ_hᴴ ⊗ 1)` for the passage `c` of the regular
  frame through the carrier (`FrameResolution.actionReader_copyImage_star`), from the coaction form of the
  naturality of the adjoint slices (`actionReader_star_of_coaction`; no self-adjointness of the slices);
* is carried by the passage: `c Θ_i c^* = ∑_h E_h ⊗ L(h_(i,h))`, `E_h` the fibres of the adjoint slices carried through
  the passage of the code through the carrier (`FrameResolution.actionReader_copyImage_carried`).

At charged data on the passages of the frame through the charged carriers, the passage of the pair word of a fused
letter is the passage through the pair carrier (`ResolvedChargedData.pairPass_carrier`), so the readers of natural
actions on the pair carriers are right linear at the pair words (`ResolvedChargedData.placeReaders_right`) and carried
by their passages (`ResolvedChargedData.placeReaders_carried`), for every such datum: the place forms of
`pairPass_reader_carried`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open ComplexRecordData (carriedFibre)
open scoped Kronecker

section Generic

variable {G X Y : Type} [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **An action reader against the inverse passage, from the coaction form of naturality** (Lemma 13.23): when the
images pass the reference through the line and the family satisfies the coaction identity through the inverse
passages, `(∑_x R(h_x) ⊗ ρ_x) c^* = ∑_x (L(h_x) ⊗ 1) c^* (ρ_x ⊗ 1)`; no self-adjointness of `ρ` is used. -/
theorem actionReader_star_of_coaction (m : Matrix G (G × G) ℂ) (h : X → G → ℂ) (line : Matrix (X × G) (G × X) ℂ)
    (hp : ImagesPass m h line) (ρ : X → Matrix Y Y ℂ) (pass : Matrix (Y × G) (G × Y) ℂ)
    (hco : ∀ u x y y' w, ∑ y₁, ρ x y y₁ * passᴴ (u, y₁) (y', w) =
      ∑ w₂, ∑ x₁, ∑ y₂, lineᴴ (u, x) (x₁, w₂) * passᴴ (w₂, y) (y₂, w) * ρ x₁ y₂ y') :
    actionReader m h ρ * passᴴ =
      ∑ x, (leftMulM m (h x) ⊗ₖ (1 : Matrix Y Y ℂ)) * passᴴ * (ρ x ⊗ₖ (1 : Matrix G G ℂ)) := by
  have star : ∀ t y y' w, ∑ x, ∑ s, ∑ y₁, rightMulM m (h x) t s * ρ x y y₁ * passᴴ (s, y₁) (y', w) =
      ∑ x, ∑ s, ∑ y₂, leftMulM m (h x) t s * passᴴ (s, y) (y₂, w) * ρ x y₂ y' := by
    intro t y y' w
    calc ∑ x, ∑ u, ∑ y₁, rightMulM m (h x) t u * ρ x y y₁ * passᴴ (u, y₁) (y', w)
        = ∑ x, ∑ u, rightMulM m (h x) t u *
            ∑ w₂, ∑ x₁, ∑ y₂, lineᴴ (u, x) (x₁, w₂) * passᴴ (w₂, y) (y₂, w) * ρ x₁ y₂ y' := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
          rw [← hco u x y y' w, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ w₂, ∑ x₁, ∑ y₂, (∑ u, ∑ x, rightMulM m (h x) t u * lineᴴ (u, x) (x₁, w₂)) *
            (passᴴ (w₂, y) (y₂, w) * ρ x₁ y₂ y') := by
          simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
          exact Fintype.sum_equiv ⟨fun p => (p.2.2.1, p.2.2.2.1, p.2.2.2.2, p.2.1, p.1),
            fun q => (q.2.2.2.2, q.2.2.2.1, q.1, q.2.1, q.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
            (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
          rw [← hp.leftMul_apply]
          exact Finset.sum_congr rfl fun _ _ => by ring
  ext ⟨t, y⟩ ⟨y', w⟩
  have e := star t y y' w
  simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, actionReader, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at e ⊢
  rw [Finset.sum_comm] at e
  simp only [Finset.sum_mul] at e ⊢
  convert e using 2 with x _
  · rw [Finset.sum_comm]
  · exact Finset.sum_comm

end Generic

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The star form of the reader of a natural action at a slot** (Lemmas 13.23 and 13.19):
`Θ_i c^* = ∑_h (L(h_(i,h)) ⊗ 1) c^* (ρ_hᴴ ⊗ 1)` for the passage `c` of the regular frame through the carrier. -/
theorem _root_.SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution.actionReader_copyImage_star
    {s : σ} {ρ : Matrix Y ((F.code s).H × Y) ℂ} (hρ : (F.code s).PlaceAction ρ) (V : F.Carrier Y)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) (placeSlice ρ)) (i : Fin (Fintype.card (C.X s))) :
    actionReader R.toSlotFrame.mul (R.copyImage s i) (fun h => (placeSlice ρ h)ᴴ) * (R.carrierPass V)ᴴ =
      ∑ h, (leftMulM R.toSlotFrame.mul (R.copyImage s i h) ⊗ₖ (1 : Matrix Y Y ℂ)) * (R.carrierPass V)ᴴ *
        ((placeSlice ρ h)ᴴ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
  have natF := R.carrierPass_sliceNatural V (placeSlice ρ) hρ.sum_P_smul nat
  have hp : ImagesPass R.toSlotFrame.mul (R.copyImage s i) (R.lineCompress s) := by
    have h := R.placeImages_pass s ((Fintype.equivFin (C.X s)).symm i)
    unfold FrobCodeFamily.Coords.FrameResolution.placeImage at h
    rwa [Equiv.apply_symm_apply] at h
  exact actionReader_star_of_coaction _ _ _ hp _ _ fun u x y y' w =>
    SymPlGH.Evaluation.Odd.Codes.PassReaderNatural.coaction_conjTranspose_apply natF u x y y' w

/-- **The reader of a natural action at a slot, carried by the passage of the carrier** (Lemmas 13.23 and 13.19):
`c Θ_i c^* = ∑_h E_h ⊗ L(h_(i,h))` for `Θ_i = ∑_h R(h_(i,h)) ⊗ ρ_hᴴ`, `c` the passage of the regular frame through the
carrier and `E_h` the fibres of the adjoint slices carried through the passage of the code through the carrier. -/
theorem _root_.SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution.actionReader_copyImage_carried
    {s : σ} {ρ : Matrix Y ((F.code s).H × Y) ℂ} (hρ : (F.code s).PlaceAction ρ) (V : F.Carrier Y)
    (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) (placeSlice ρ)) (i : Fin (Fintype.card (C.X s))) :
    R.carrierPass V * actionReader R.toSlotFrame.mul (R.copyImage s i) (fun h => (placeSlice ρ h)ᴴ) *
        (R.carrierPass V)ᴴ =
      ∑ h, carriedFibre (V.pass s) (fun h => (placeSlice ρ h)ᴴ) h ⊗ₖ
        leftMulM R.toSlotFrame.mul (R.copyImage s i h) :=
  carried_of_star' R.toSlotFrame.mul _ (R.carrierPass_mul V) (R.carrierPass_unitary V).2 _ _
    (R.carrierPass_copyImage V s i) _ _ (R.actionReader_copyImage_star hρ V nat i)

end Frame

section Charged

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  {R : Cd.FrameResolution k} {V W : ℕ → F.Carrier (Fin q)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort lrd)
  {srt : Fin 2 → σ}
  {ρ : ∀ j, Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))
    ((F.code (srt j)).H × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ℂ}
  (hρ : ∀ j, (F.code (srt j)).PlaceAction (ρ j))
  (nat : ∀ j t, PassReaderNatural ((frobPairCarrier period V W j).pass t) (F.T t (srt j)) (placeSlice (ρ j)))

end Charged

end SymPlGH.Evaluation.Odd.Record
