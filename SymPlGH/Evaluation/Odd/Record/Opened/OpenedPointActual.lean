module

public import SymPlGH.Evaluation.Odd.Record.CompJMidReader
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersOfAction
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedLetterSplit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The adjoint slices of the action of a comparison code are actual (Lemma 15.17)

Lemma 15.17 (the reader and its adjoint are actual), Section 15 (`X` is brought from the exterior past `V^v` by
its half-passage and acts in the middle).

The action of a comparison code realized in an opened word on the pair word `Vᵛ V = l(s, e) l(s, −e)` of a fused letter
`j` is the passed partition of the actions `Act` of the coordinates of the word acting in the middle
(`openedPointAction`): the vector `h` of the code passes the first letter `l(s, e)` of the pair by the half-passage of
the opened word, and the coordinates act in the middle (`passedPartition_mid_apply`). When the matrix of the action in
the middle is a member between the word `l(s, e) · opened word · l(s, −e)` and the pair (`pairMidMatJ`), the coaction of
the adjoint slices `(h, y') y ↦ (ρ_h)ᴴ (y', y)` is a member from the pin chart of the pair to the range chart of the
code and the pin chart (`openedPointAction_actualAdj`): it is the adjoint of the member after the passage of the
opened word through the first letter beside the second, restricted to the range of the code and read on the
coordinates of the pair. No self-adjointness of the slices and no literal passage are used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Codes
  SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_adj)
open SymPlGH.Evaluation.Odd.Record.ExpansionTable (pairDeg pairDegV)
open scoped Kronecker

section PlaceGeneric

variable {U H Λ X Y : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H] [Fintype Λ] [DecidableEq Λ]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- A rotation of three sums. -/
theorem placeSum_rotate {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- A sum of an indicator of an equality of coordinates, summed over a second coordinate. -/
theorem placeSum_ite_eq {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] (a : α) (f : α → β → ℂ) :
    ∑ a', ∑ b, (if a = a' then f a' b else 0) = ∑ b, f a b := by
  simp [Finset.sum_ite_eq]

set_option linter.unusedSimpArgs false in
/-- **An entry of the passed partition of all the points** (Section 15): for a passage `S = (1 ⊗ emb)ᴴ A (emb ⊗ 1)`
with `A` keeping the range of the code, the point `x` passes the first letter by `A`, and the coordinates act in the
middle. -/
theorem passedPartition_mid_apply {S : Matrix (U × H) (H × U) ℂ} (emb : Matrix X H ℂ) (embIso : embᴴ * emb = 1)
    (A : Matrix (U × X) (X × U) ℂ)
    (hrng : A * ((emb * embᴴ) ⊗ₖ (1 : Matrix U U ℂ)) = ((1 : Matrix U U ℂ) ⊗ₖ (emb * embᴴ)) * A)
    (hSeq : S = ((1 : Matrix U U ℂ) ⊗ₖ emb)ᴴ * A * (emb ⊗ₖ (1 : Matrix U U ℂ)))
    (Act : X → Matrix (U × Y) (U × Y) ℂ) (x : H) (y : U × Y) (u₁ : U) (u₂ : Y) :
    refPassedPartition S id (middleAction emb Act) x y (u₁, u₂) =
      ∑ w₁, ∑ w, midActMatrix Act y ((w₁, w), u₂) * (A * (emb ⊗ₖ (1 : Matrix U U ℂ))) (w₁, w) (x, u₁) := by
  have h1 : ((1 : Matrix U U ℂ) ⊗ₖ emb) * S = A * (emb ⊗ₖ (1 : Matrix U U ℂ)) := by
    rw [hSeq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hrng, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.mul_assoc, embIso, Matrix.mul_one, Matrix.mul_one]
  rw [← h1]
  unfold refPassedPartition middleAction
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, passageBlock, Matrix.smul_apply, smul_eq_mul, midActMatrix, id, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul,
    Finset.mul_sum]
  simp only [placeSum_ite_eq]
  rw [placeSum_rotate, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A sum over a coordinate with a trivial second factor. -/
theorem placeSum_unit (f : Unit → ℂ) : ∑ u, f u = f () :=
  Fintype.sum_unique f

set_option linter.unusedSimpArgs false in
/-- **The middle member after the passage through a letter on its coordinates `Fin q × Unit`, restricted to the
code**, read on `Fin q`: the action in the middle after the compressed half-passage. -/
theorem placeMidPass_apply {n : ℕ} {A : Matrix (Fin n × X) (X × Fin n) ℂ}
    {Lc : Matrix ((Fin n × Unit) × X) (X × (Fin n × Unit)) ℂ}
    (hLc : ∀ y k k' y', Lc ((y, ()), k) (k', (y', ())) = A (y, k) (k', y')) {K : Type}
    (N : Matrix K ((Fin n × X) × Y) ℂ) (Nl : Matrix K (((Fin n × Unit) × X) × Y) ℂ)
    (hN : ∀ k y₁ x y, Nl k (((y₁, ()), x), y) = N k ((y₁, x), y)) (emb : Matrix X H ℂ) (k : K) (x : H) (u₁ : Fin n)
    (u₂ : Y) :
    (Nl * (Lc ⊗ₖ (1 : Matrix Y Y ℂ)) * ((emb ⊗ₖ (1 : Matrix (Fin n × Unit) (Fin n × Unit) ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ))) k ((x, (u₁, ())), u₂) =
      ∑ w₁, ∑ w, N k ((w₁, w), u₂) * (A * (emb ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) (w₁, w) (x, u₁) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, placeSum_unit, Matrix.kroneckerMap_apply, Matrix.one_apply,
    hLc, hN, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum, Prod.mk.injEq, and_true]
  rw [placeSum_rotate]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end PlaceGeneric

section ListCable

variable {q : ℕ} {period : ℕ} [NeZero period] {K : Type} [Fintype K] [DecidableEq K]

/-- **The passage through a word of one letter is the passage through the letter.** -/
theorem listCable_one_apply (f : Fin (Charged.dLetters period) → Matrix (Fin q × K) (K × Fin q) ℂ)
    (b : Fin (Charged.dLetters period)) (y y' : Fin q) (k k' : K) :
    listCable f [b] ((y, ()), k) (k', (y', ())) = f b (y, k) (k', y') := by
  change successiveCarrierPassage (f b) (coordinateCodeExchange (D := K) (X := Unit)) ((y, ()), k) (k', (y', ())) = _
  rw [successiveCarrierPassage_apply, Finset.sum_eq_single k]
  · simp [coordinateCodeExchange, Matrix.one_apply]
  · intro h _ hh
    have hh' : k ≠ h := fun e => hh e.symm
    simp [coordinateCodeExchange, hh']
  · intro hk
    exact absurd (Finset.mem_univ _) hk

end ListCable

section PairLetters

variable (period : ℕ) [NeZero period]

/-- The first letter `l(s, e)` of the pair of the fused letter `j`. -/
abbrev pairLetterE (j : Fin 2) : Fin (Charged.dLetters period) :=
  Charged.dletter period (decide (j = 1)) (pairDeg period (decide (j = 1)))

/-- The second letter `l(s, −e)` of the pair of the fused letter `j`. -/
abbrev pairLetterV (j : Fin 2) : Fin (Charged.dLetters period) :=
  Charged.dletter period (decide (j = 1)) (pairDegV period (decide (j = 1)))

end PairLetters

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)
  {Xf : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Xf.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Xf.palette.rightOrder}
  (xfer : FineToLocal D period Xf hl hr)
  (C : FramedCyclicPresentation D period) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

open scoped Notation.Lp RNatCell.Notation.WI

/-- **The matrix of an action in the middle of the pair of the fused letter `j`**, on the coordinates of the first
letter, of an opened word and of the second letter. -/
def pairMidMatJ (j : Fin 2) {w : List (Fin (Charged.dLetters period))}
    (Act : openedIdx S w → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) :
    Matrix (WI (chargedPair period j))
      ((WI [pairLetterE period j] × openedIdx S w) ×
        WI [pairLetterV period j]) ℂ :=
  fun y x => midActMatrix Act y ((x.1.1.1, x.1.2), x.2)

variable {S}

/-- The passage of a code realized in an opened word through the first letter of the pair of the fused letter `j`
is the half-passage of its opened word there, compressed to the code. -/
theorem pairFirst_pass_inr_kept {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt) (j : Fin 2) (t : RNatSort) :
    (pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inr t) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Dt t).emb)ᴴ *
        (Dt t).passA (pairLetterE period j) (Charged.isKeptD_pairDeg period _) *
          ((Dt t).emb ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
  have e : (pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inr t) =
      (Dt t).letterPass (pairLetterE period j) :=
    (((openedNewCodes Dt L).chargedSel_pass_inr (pairLetterE period j)
      (Charged.isKeptD_pairDeg period _) t).trans
        (openedNewCodes_passSel Dt L _ (Charged.isKeptD_pairDeg period _) t)).trans
      ((Dt t).letterPass_kept _ (Charged.isKeptD_pairDeg period _)).symm
  rw [e, (Dt t).letterPass_kept _ (Charged.isKeptD_pairDeg period _), (Dt t).passEq]

include xfer C positive conj keep in
/-- **The adjoint slices of the action of a comparison code are actual** (Lemma 15.17: the reader and its adjoint
are actual) when the matrix of the action of the coordinates in the middle is a member between
`l(s, e) · opened word · l(s, −e)` and the pair. -/
theorem openedPointAction_actualAdj {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt) (j : Fin 2)
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word →
      Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hM : pairMidMatJ S j (Act j) ∈ (Lp).currentCodeMapBank
      (Fin.append (Fin.append (shores (keptPalWord D period [pairLetterE period j]))
        (shores (openedKeptWord D period (Dt (RNatSort.comp j)).word)))
          (shores (keptPalWord D period [pairLetterV period j])))
      (shores (keptPalWord D period (chargedPair period j)))
      (Fin.append (Fin.append (currents (keptPalWord D period [pairLetterE period j]))
        (currents (openedKeptWord D period (Dt (RNatSort.comp j)).word)))
          (currents (keptPalWord D period [pairLetterV period j])))
      (currents (keptPalWord D period (chargedPair period j)))
      (orderedProductChart (orderedProductChart (chargedWordChart D period
        [pairLetterE period j]) (openedKeptChart S (Dt (RNatSort.comp j)).word))
          (chargedWordChart D period [pairLetterV period j]))
      (pairPinChart D period j)) :
    (fun (cy : (Dt (RNatSort.comp j)).code.H × WI (chargedPair period j)) y =>
      (placeSlice (openedPointAction Dt L Act j) cy.1)ᴴ cy.2 y) ∈ (Lp).currentCodeMapBank
      (shores (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period j)))
      (Fin.append (shores (openedKeptWord D period (Dt (RNatSort.comp j)).word)) (shores (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
      (currents (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period j)))
      (Fin.append (currents (openedKeptWord D period (Dt (RNatSort.comp j)).word)) (currents (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
      (pairPinChart D period j)
      (orderedProductChart (openedKeptChart S (Dt (RNatSort.comp j)).word * (Dt (RNatSort.comp j)).emb)
        (pairPinChart D period j)) := by
  have ha : Charged.IsKeptD period (pairLetterE period j) :=
    Charged.isKeptD_pairDeg period _
  have m1 := listCable_mem C positive (openedKeptChart_iso S (Dt (RNatSort.comp j)).word)
    (opened_wire (S := S) xfer (chargedWordChart_wire C positive (Dt (RNatSort.comp j)).word))
    (Dt (RNatSort.comp j)).ambPassA [pairLetterE period j] (fun a h => by
      rw [List.mem_singleton.mp h, (Dt (RNatSort.comp j)).ambPassA_kept _ ha]
      exact (Dt (RNatSort.comp j)).passMem _ ha)
  have m3 := (Lp).currentCodeMapBank_parallel m1
    (chargedWordChart_wire C positive [pairLetterV period j])
  have m4 := (Lp).currentCodeMapBank_series (chart_iso_classical (orderedProductChart_isometry _ _
    (orderedProductChart_isometry _ _ (chargedWordChart_iso _) (openedKeptChart_iso S _)) (chargedWordChart_iso _)))
    m3 hM
  have m5 := (Lp).currentCodeMapBank_rangeIn
    (orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ (openedKeptChart_iso S _)
      (chargedWordChart_iso _)) (chargedWordChart_iso _))
    ((Lp).currentCodeMapBank_rangeProj_oneRight ((Lp).currentCodeMapBank_rangeProj_oneRight
      (Dt (RNatSort.comp j)).full (chargedWordChart_wire C positive _)) (chargedWordChart_wire C positive _)) m4
  rw [orderedProductChart_mul_kronecker, orderedProductChart_mul_kronecker, Matrix.mul_one, Matrix.mul_one] at m5
  have m6 := (Lp).currentCodeMapBank_assocInputRight m5
  have hiso : (openedKeptChart S (Dt (RNatSort.comp j)).word * (Dt (RNatSort.comp j)).emb)ᴴ *
      (openedKeptChart S (Dt (RNatSort.comp j)).word * (Dt (RNatSort.comp j)).emb) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (openedKeptChart S _),
      openedKeptChart_iso, Matrix.one_mul, (Dt (RNatSort.comp j)).embIso]
  have m7 := (Lp).currentCodeMapBank_series (chart_iso_classical (orderedProductChart_isometry _ _ hiso
    (orderedProductChart_isometry _ _ (chargedWordChart_iso _) (chargedWordChart_iso _))))
    ((Lp).currentCodeMapBank_parallel ((Lp).currentCodeMapBank_rangeWire (Dt (RNatSort.comp j)).full)
      (local_adjoint C conj keep (wordSplit_mem C positive [pairLetterE period j]
        [pairLetterV period j]))) m6
  have m8 := local_adjoint C conj keep m7
  refine (congrArg (fun T => T ∈ (Lp).currentCodeMapBank _ _ _ _ _ _) ?_).mpr m8
  have hSeq := pairFirst_pass_inr_kept L j (RNatSort.comp j)
  ext ⟨x, u₁, u₂⟩ y
  rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
  congr 1
  unfold wordSplit
  rw [ofEquiv_adj, mul_one_kron_ofEquiv_apply, Equiv.symm_symm]
  have e : appendEquiv (fun _ : Fin (Charged.dLetters period) => q)
      [pairLetterE period j] [pairLetterV period j]
      (u₁, u₂) = ((u₁, ()), u₂) := rfl
  rw [e, Matrix.submatrix_apply]
  refine (passedPartition_mid_apply _ (Dt (RNatSort.comp j)).embIso _ ((Dt (RNatSort.comp j)).passRange _ ha) hSeq
    (Act j) x y u₁ u₂).trans ?_
  refine (placeMidPass_apply (fun y k k' y' => ?_) (midActMatrix (Act j)) (pairMidMatJ S j (Act j))
    (fun _ _ _ _ => rfl) _ y x u₁ u₂).symm
  rw [listCable_one_apply, (Dt (RNatSort.comp j)).ambPassA_kept _ ha]

end SymPlGH.Evaluation.Odd.Record
