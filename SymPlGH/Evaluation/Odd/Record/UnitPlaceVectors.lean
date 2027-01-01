module

public import SymPlGH.Evaluation.Odd.Record.PositionImageProducts
public import SymPlGH.Evaluation.Odd.Codes.FrobCupStar
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameExamples
public import SymPlGH.Evaluation.Odd.Codes.FrobCarrierTensor

/-!
# The unit of a code at the place of a slot piece (Lemma 15.17)

Lemma 15.17 (the positions of `Z` at the two ends of a letter; the opened
reader of a slot is the opened projection of the place of the slot; `κ(j_i ⊗ x) = x p_i`),
Theorem 13.16 and Lemma 13.19.

A slot piece sits at the place of its slot, so on the piece the reading `x ↦ x p_c` of the position of a point `c` is
the identity when `c` is the place of the piece and zero otherwise. The position vectors seen by a piece `a` are
therefore the place indicators of the unit, `[c = pos a] η` (`placeUnitVec`). For codes on their whole spaces they are
orthogonal idempotents summing to the unit, fixed by the star of the code, natural from the unit carrier to the line
of the code and passed as a unit by every carrier, and their images at any slot are the unit of the frame or zero
(`placeUnitVec_laws`). The unit of a code on its whole space is natural from the unit carrier to its line
(`CodeUnit.lineCarrier_unit_hom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

namespace CodeUnit

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily σ)

/-- The unit of a code read as a column of its values. -/
theorem of_η (K : FrobCode) : (Matrix.of fun h (_ : Unit) => K.η h ()) = K.η := by
  ext h u
  cases u
  rfl

/-- **The unit of a code is idempotent**: `m (η ⊗ η) = η`. -/
theorem η_idem (K : FrobCode) : K.m *ᵥ (fun p : K.H × K.H => K.η p.1 () * K.η p.2 ()) = fun h => K.η h () := by
  funext x
  have e := congrFun (congrFun (K.rmul_mul_η K.η) x) ()
  rw [K.supp.unitSupport] at e
  rw [← e]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, FrobCode.rmul_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun q _ => by ring

/-- **The unit of a code on its whole space is fixed by the star of the code**. -/
theorem η_cup_star (K : FrobCode) (hP : K.P = 1) (h : K.H) :
    ∑ h', K.cup h h' * star (K.η h' ()) = K.η h () := by
  refine K.cup_star_eq_of_rmul_adjoint hP (fun h => K.η h ()) ?_ h
  rw [of_η, K.rmul_unit, hP, Matrix.conjTranspose_one]

/-- **Every carrier passes the unit of a code as a unit.** -/
theorem η_passNatural {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) (s : σ) :
    MatrixPassNatural (unitCarrierPassage (H := Y)) (V.pass s)
      (Matrix.of fun h (_ : Unit) => (F.code s).η h ()) := by
  rw [of_η]
  exact (V.laws s).unit

/-- **The unit of a code on its whole space is natural from the unit carrier to the line of the code**: the crossing of
every code through the line passes the unit of the line, since it is the inverse of the crossing of the line through
the code, which passes its own unit. -/
theorem lineCarrier_unit_hom (hP : ∀ s, (F.code s).P = 1) (s : σ) :
    SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom
      (SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.unitC F) (F.lineCarrier s)
      (Matrix.of fun h (_ : Unit) => (F.code s).η h ()) := by
  rw [of_η]
  intro t a b
  have hT : F.T t s = (F.T s t)ᴴ := by
    have e := F.opposite s t
    rwa [hP, hP, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one] at e
  have hu := (F.laws s t).unit
  unfold MatrixPassNatural at hu
  have key : F.T t s * (((1 : Matrix (F.code t).H (F.code t).H ℂ) ⊗ₖ (F.code s).η) *
      unitCarrierPassage (H := (F.code t).H)) = (F.code s).η ⊗ₖ (1 : Matrix (F.code t).H (F.code t).H ℂ) := by
    rw [hT, ← hu, ← Matrix.mul_assoc, (F.laws s t).iso, Matrix.one_mul]
  have hE : ((1 : Matrix (F.code t).H (F.code t).H ℂ) ⊗ₖ (F.code s).η) * unitCarrierPassage (H := (F.code t).H) =
      Matrix.of fun (p : (F.code t).H × (F.code s).H) (q : Unit × (F.code t).H) =>
        if p.1 = q.2 then (F.code s).η p.2 () else 0 := by
    ext ⟨b', z⟩ ⟨u, c⟩
    simp only [Matrix.mul_apply, unitCarrierPassage, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Matrix.of_apply]
    by_cases h : b' = c
    · subst h
      simp
    · simp [h]
  rw [hE] at key
  have hblock : passageBlock (F.T t s) a b * (F.code s).η = if a = b then (F.code s).η else 0 := by
    ext y u
    cases u
    have e := congrFun (congrFun key (y, a)) ((), b)
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_zero] at e
    rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)] at e
    simp only [ite_true] at e
    rw [Matrix.mul_apply]
    simp only [passageBlock]
    rw [e]
    split_ifs <;> simp
  rw [SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.unitC_pass, coordinateCodeExchange_block,
    SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.lineCarrier_pass, hblock]
  split_ifs <;> simp

end CodeUnit

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily σ} {C : F.Coords}
  {k : ℕ} (R : C.FrameResolution k)

open Classical in
/-- **The position vectors seen by a slot piece**: at the piece `a` of sort `sJ a`, the unit of the code at the place
`pos a` of the piece and zero at every other point. -/
def placeUnitVec (F : SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily σ) {A κ : Type} (sJ : A → σ) (pos : A → κ) :
    ∀ a, κ → (F.code (sJ a)).H → ℂ :=
  fun a c h => if c = pos a then (F.code (sJ a)).η h () else 0

/-- The placed unit vector at its position is the unit of the code. -/
theorem placeUnitVec_pos {A κ : Type} (sJ : A → σ) (pos : A → κ) (a : A) :
    placeUnitVec F sJ pos a (pos a) = fun h => (F.code (sJ a)).η h () := by
  funext h
  simp [placeUnitVec]

/-- The placed unit vector away from its position is zero. -/
theorem placeUnitVec_ne {A κ : Type} (sJ : A → σ) (pos : A → κ) (a : A) {c : κ} (hc : c ≠ pos a) :
    placeUnitVec F sJ pos a c = 0 := by
  funext h
  simp [placeUnitVec, hc]

open Classical in
/-- **The image of a place indicator of the unit at a slot** is the unit of the frame at the place and zero
elsewhere. -/
theorem codeImage_placeUnitVec {A κ : Type} (sJ : A → σ) (pos : A → κ) (i : ∀ a, Fin (Fintype.card (C.X (sJ a))))
    (a : A) (c : κ) :
    codeImage R (sJ a) (i a) (placeUnitVec F sJ pos a c) = if c = pos a then R.toSlotFrame.unit else 0 := by
  unfold placeUnitVec
  split_ifs with h
  · exact codeImage_unit R (sJ a) (i a)
  · funext t
    simp [codeImage]

open Classical in
/-- **The laws of the place indicators of the unit** (Lemma 15.17): for codes on their whole spaces, at
every piece the place indicators of the unit are orthogonal idempotents summing to the unit, fixed by the star of the
code, with images at the slot `i a` in any subring containing the unit of the frame, natural from the unit carrier to
the line of the code and passed as a unit by the carrier `V`. -/
theorem placeUnitVec_laws (hP : ∀ s, (F.code s).P = 1) {A κ : Type} [Fintype κ] (sJ : A → σ) (pos : A → κ)
    (i : ∀ a, Fin (Fintype.card (C.X (sJ a)))) {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y)
    (S : Subring ℂ) (hS : ∀ t, R.toSlotFrame.unit t ∈ S) :
    (∀ a c c', (F.code (sJ a)).m *ᵥ (fun p => placeUnitVec F sJ pos a c p.1 * placeUnitVec F sJ pos a c' p.2) =
      if c = c' then placeUnitVec F sJ pos a c else 0) ∧
    (∀ a, ∑ c, placeUnitVec F sJ pos a c = fun h => (F.code (sJ a)).η h ()) ∧
    (∀ a c h, ∑ h', (F.code (sJ a)).cup h h' * star (placeUnitVec F sJ pos a c h') = placeUnitVec F sJ pos a c h) ∧
    (∀ a c t, codeImage R (sJ a) (i a) (placeUnitVec F sJ pos a c) t ∈ S) ∧
    (∀ a c, SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.Hom
      (SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Carrier.unitC F) (F.lineCarrier (sJ a))
      (Matrix.of fun h (_ : Unit) => placeUnitVec F sJ pos a c h)) ∧
    (∀ a c, MatrixPassNatural (unitCarrierPassage (H := Y)) (V.pass (sJ a))
      (Matrix.of fun h (_ : Unit) => placeUnitVec F sJ pos a c h)) := by
  refine ⟨fun a c c' => ?_, fun a => ?_, fun a c h => ?_, fun a c t => ?_, fun a c => ?_, fun a c => ?_⟩
  · by_cases hc : c = pos a
    · by_cases hc' : c' = pos a
      · subst hc hc'
        simp only [placeUnitVec_pos, ↓reduceIte]
        exact CodeUnit.η_idem (F.code (sJ a))
      · have hcc : c ≠ c' := fun h => hc' (h ▸ hc)
        rw [placeUnitVec_ne sJ pos a hc', ite_eq_right_iff.mpr (fun h => absurd h hcc)]
        funext x
        simp [Matrix.mulVec, dotProduct]
    · rw [placeUnitVec_ne sJ pos a hc]
      have e : (if c = c' then (0 : (F.code (sJ a)).H → ℂ) else 0) = 0 := by split_ifs <;> rfl
      rw [e]
      funext x
      simp [Matrix.mulVec, dotProduct]
  · funext h
    simp [placeUnitVec, Finset.sum_apply]
  · by_cases hc : c = pos a
    · subst hc
      rw [placeUnitVec_pos]
      exact CodeUnit.η_cup_star (F.code (sJ a)) (hP (sJ a)) h
    · simp [placeUnitVec, hc]
  · rw [codeImage_placeUnitVec]
    split_ifs
    · exact hS t
    · exact S.zero_mem
  · by_cases hc : c = pos a
    · subst hc
      rw [placeUnitVec_pos]
      exact CodeUnit.lineCarrier_unit_hom F hP (sJ a)
    · have e : (Matrix.of fun h (_ : Unit) => placeUnitVec F sJ pos a c h) = 0 := by
        ext h u
        simp [placeUnitVec, hc]
      rw [e]
      intro t x y
      rw [Matrix.mul_zero, Matrix.zero_mul]
  · by_cases hc : c = pos a
    · subst hc
      rw [placeUnitVec_pos]
      exact CodeUnit.η_passNatural F V (sJ a)
    · have e : (Matrix.of fun h (_ : Unit) => placeUnitVec F sJ pos a c h) = 0 := by
        ext h u
        simp [placeUnitVec, hc]
      rw [e]
      exact MatrixPassNatural.zero

end Frame

end SymPlGH.Evaluation.Odd.Record
