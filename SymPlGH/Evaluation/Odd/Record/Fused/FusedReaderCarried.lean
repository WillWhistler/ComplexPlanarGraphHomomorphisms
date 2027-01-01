module

public import SymPlGH.Evaluation.Odd.Record.FrobPairReaders
public import SymPlGH.Evaluation.Odd.Record.ReaderCarried
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpened

/-!
# The readers of the fused letters in the coordinates free of the right action (Lemmas 15.17 and 13.23)

Lemmas 13.19 and 13.23 (in the coordinates `F(Y) = Y ⊗ K` free of the right action, given by the passage of `K`,
`Θ_i(y ⊗ k)` is the sum over `γ` of `E'_γ y ⊗ h_(i,γ) k`; the slot embedding `γ_i` passes every letter by the code
passage), Lemma 15.17.

For a reference `m`, a passage `c` of the reference through a letter with the product law and `c c^* = 1`, the images
`h_x` of the points of a code at a slot and a reader `ρ`:

* `actionReader_star_of_line`: when the images pass the reference through the line of the code and `ρ` is natural for
  the passages through the letter and the line, `Θ c^* = ∑_x (L(h_x) ⊗ 1) c^* (ρ_x ⊗ 1)` for `Θ = ∑_x R(h_x) ⊗ ρ_x`;
* `passage_leftMulM`: when the images pass the letter by a code passage `c_D` (`c (Γ ⊗ 1) = (1 ⊗ Γ) c_D`),
  `c (L(h_x) ⊗ 1) = (∑_x' B_(x'x) ⊗ L(h_x')) c`;
* `carried_of_star'`: then `c Θ c^* = ∑_x' E'_x' ⊗ L(h_x')`, `E'_x' = ∑_x B_(x'x) ρ_x` (`carriedFibre`).

At a resolution of the regular frame the images of the coordinates of a code at a slot pass every carrier by the
passage of the code (`FrameResolution.carrierPass_copyImage`, from `framePass_gmat`). At the pair words of the fused
letters the carried form of the readers of the action `J` of the comparison codes (`OpenedCompReaders.PairCarried`)
follows from their form against the inverse passage (`OpenedCompReaders.pairCarried_of_star`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open ComplexRecordData (codeBlock carriedFibre)
open scoped Kronecker Matrix

section Generic

variable {G Y X : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]

omit [DecidableEq G] [DecidableEq X] in
/-- **Left multiplication by an image passes the letter by the code passage** (Lemma 13.19): with the product law of
`c` and `c (Γ ⊗ 1) = (1 ⊗ Γ) c_D`, `c (L(h_x) ⊗ 1) = (∑_x' B_(x'x) ⊗ L(h_x')) c`. -/
theorem passage_leftMulM (m : Matrix G (G × G) ℂ) (c : Matrix (Y × G) (G × Y) ℂ)
    (hmul : ∀ y' v x y y'', ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
    (Γ : Matrix G X ℂ) (cD : Matrix (Y × X) (X × Y) ℂ)
    (passes : c * (Γ ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ Γ) * cD) (x : X) :
    c * (leftMulM m (fun t => Γ t x) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (∑ x', codeBlock cD x' x ⊗ₖ leftMulM m (fun t => Γ t x')) * c := by
  have hp : ∀ y' t y₁, ∑ x₀, c (y', t) (x₀, y₁) * Γ x₀ x = ∑ x', Γ t x' * cD (y', x') (x, y₁) := by
    intro y' t y₁
    have e := congrFun (congrFun passes (y', t)) (x, y₁)
    simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
      mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    rw [e, Finset.sum_eq_single y' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  ext ⟨y', v⟩ ⟨y'', y⟩
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.sum_apply, codeBlock, of_apply, leftMulM]
  calc ∑ t, c (y', v) (t, y) * ∑ x₀, m t (x₀, y'') * Γ x₀ x
      = ∑ x₀, Γ x₀ x * ∑ t, c (y', v) (t, y) * m t (x₀, y'') := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ x₀, Γ x₀ x * ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x₀, y₁) * m v (t, s) := by
        simp only [hmul]
    _ = ∑ y₁, ∑ s, c (y₁, s) (y'', y) * ∑ t, (∑ x₀, c (y', t) (x₀, y₁) * Γ x₀ x) * m v (t, s) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun q => (q.2.1, q.2.2.1, q.2.2.2, q.1),
          fun q => (q.2.2.2, q.1, q.2.1, q.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ y₁, ∑ s, c (y₁, s) (y'', y) * ∑ t, (∑ x', Γ t x' * cD (y', x') (x, y₁)) * m v (t, s) := by
        simp only [hp]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq X] in
/-- **(Lemma 13.23), the right-free form, for a passage with the product law**: from
`Θ c^* = ∑_x (L(h_x) ⊗ 1) c^* (ρ_x ⊗ 1)`, `c Θ c^* = ∑_x' E'_x' ⊗ L(h_x')`. -/
theorem carried_of_star' (m : Matrix G (G × G) ℂ) (c : Matrix (Y × G) (G × Y) ℂ)
    (hmul : ∀ y' v x y y'', ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
    (hunit : c * cᴴ = 1) (Γ : Matrix G X ℂ) (cD : Matrix (Y × X) (X × Y) ℂ)
    (passes : c * (Γ ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ Γ) * cD) (ρ : X → Matrix Y Y ℂ)
    (Θ : Matrix (G × Y) (G × Y) ℂ)
    (star : Θ * cᴴ = ∑ x, (leftMulM m (fun t => Γ t x) ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ * (ρ x ⊗ₖ (1 : Matrix G G ℂ))) :
    c * Θ * cᴴ = ∑ x', carriedFibre cD ρ x' ⊗ₖ leftMulM m (fun t => Γ t x') := by
  have each : ∀ x, c * ((leftMulM m (fun t => Γ t x) ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ * (ρ x ⊗ₖ (1 : Matrix G G ℂ))) =
      ∑ x', (codeBlock cD x' x * ρ x) ⊗ₖ leftMulM m (fun t => Γ t x') := by
    intro x
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, passage_leftMulM m c hmul Γ cD passes x, Matrix.mul_assoc _ c,
      hunit, Matrix.mul_one, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← mul_kronecker_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc, star, Matrix.mul_sum, Finset.sum_congr rfl fun x _ => each x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  ext p q
  simp only [carriedFibre, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

end Generic

section FrameResolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The images of the points of a code at a slot pass every carrier by the passage of the code** (Lemma 13.19):
`c_V (Γ_i ⊗ 1) = (1 ⊗ Γ_i) V_s`, for the matrix `Γ_i` whose columns are the images. -/
theorem _root_.SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution.carrierPass_copyImage
    (V : F.Carrier Y) (s : σ) (i : Fin (Fintype.card (C.X s))) :
    R.carrierPass V * (Matrix.of (fun t (x : (F.code s).H) => R.copyImage s i x t) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ Matrix.of (fun t (x : (F.code s).H) => R.copyImage s i x t)) * V.pass s := by
  set G := C.gmat s ((Fintype.equivFin (C.X s)).symm i)
  have hPG : C.frameCode.P * G = G := C.P_mul_gmat s _
  have hG : C.framePass V * (G ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ G) * V.pass s :=
    C.framePass_gmat V s _
  rw [R.copyImage_matrix, FrobCodeFamily.Coords.FrameResolution.carrierPass, passCompress, Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc R.ι, R.range, hPG, Matrix.mul_one, Matrix.mul_assoc, hG,
    ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

end FrameResolution

section Placement

open SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- The passage of the frame through the pair word of a fused letter, on the coordinates of the reference of the
datum. -/
abbrev ResolvedChargedData.pairPassB {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
    {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => q)}
    {letterSort : Fin (2 * period) → σ}
    {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
    (X : ResolvedChargedData D period Fr Lt letterSort lrd) (a : Fin 2) :
    Matrix (WordIdx X.base.letterDim (X.pairOf a) × Fin X.base.rdim)
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf a)) ℂ :=
  X.pairPass a

namespace OpenedCompReaders

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R : Cd.FrameResolution k}

/-- **The readers of the action of `J` in the coordinates free of the right action** (Lemmas 13.23 and 15.17): at all
charged data on the charged letters of the resolved frame of the resolution, the opened reader of the action of the
comparison code at a slot, conjugated by the passage of its pair word, is `∑_h' E'_h' ⊗ L(h_(i,h'))`, with the
carried fibres `E'_h'` of the adjoint slices of the action through the passage of the code through the carrier of the
pair. -/
def PairCarried (J : OpenedCompReaders Dt L R) : Prop :=
  ∀ {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X ((openedNewCodes Dt L).letterSort a))) →
      Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
    (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort lrd)
    (a : Fin 2) (i : Fin (Fintype.card (Cd.X ((ResolvedChargedData.srtJ (L := L)) a)))),
    X.pairPassB a * X.openedReaderJ J a i * (X.pairPassB a)ᴴ =
      ∑ h', carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' a).pass
          ((ResolvedChargedData.srtJ (L := L)) a)) (X.actJ J a) h' ⊗ₖ
        leftMulM R.toSlotFrame.mul (R.copyImage ((ResolvedChargedData.srtJ (L := L)) a) i h')

end OpenedCompReaders

end Placement

end SymPlGH.Evaluation.Odd.Record
