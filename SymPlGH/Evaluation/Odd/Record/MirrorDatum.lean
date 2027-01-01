module

public import SymPlGH.Evaluation.Odd.Record.TermAdjointValue
public import SymPlGH.Evaluation.Odd.Record.LegRoot
public import SymPlGH.Evaluation.Odd.Record.ExprSignatureMap
public import SymPlGH.Evaluation.Odd.Record.DatumMirrorExpr

@[expose] public section

attribute [local simp] Function.swap

/-!
# The datum with the mirrors of its coupon types

Lemma 17.24, Lemma 15.23 (the norms are
calculations with the mirror tree), Section 14 (the node gadget and its mirror).

`R.withMirrors` is the datum `R` whose coupons are those of `R` followed by the adjoints of all the coupon types
of `R.signature` (coupons, cups and caps), input and output exchanged; all other fields are those of `R`, so the
laws carry over (`withMirrors_laws`). Every coupon type of `R.withMirrors` has its mirror as a coupon type
(`mirrorIdx`, `signatureMat_mirrorIdx`), which gives the adjoint expressions of `TermAdjoints`
(`mirrorAdjoints`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- The matrices between two words of letters. -/
abbrev WordMat (u v : List (Fin R.letters)) : Type := Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K

/-- **The coupons with their mirrors**: the coupons of `R`, then the adjoints of the coupon types of
`R.signature`. -/
def mirrorCoupon : ∀ k : Fin (R.coupons + R.signature.coupons),
    R.WordMat (Fin.append R.couponIn R.signature.output k) (Fin.append R.couponOut R.signature.input k) :=
  Fin.addCases (motive := fun k => R.WordMat (Fin.append R.couponIn R.signature.output k)
      (Fin.append R.couponOut R.signature.input k))
    (fun i => cast (by rw [Fin.append_left, Fin.append_left]) (R.coupon i))
    (fun j => cast (by rw [Fin.append_right, Fin.append_right]) (R.adj (R.signatureMat j)))

/-- **The datum with the mirrors of its coupon types** (Lemma 17.24). -/
def withMirrors : RecordDatum L where
  sorts := R.sorts
  sortsFintype := R.sortsFintype
  sortsDecEq := R.sortsDecEq
  slots := R.slots
  rdim := R.rdim
  mul := R.mul
  unit := R.unit
  slotAction := R.slotAction
  letters := R.letters
  letterDim := R.letterDim
  dual := R.dual
  letterSort := R.letterSort
  readerSys := R.readerSys
  passage := R.passage
  reader := R.reader
  coupons := R.coupons + R.signature.coupons
  couponIn := Fin.append R.couponIn R.signature.output
  couponOut := Fin.append R.couponOut R.signature.input
  coupon := R.mirrorCoupon
  cup := R.cup
  cap := R.cap
  root := R.root
  reading := R.reading
  conj := R.conj

/-- **The laws carry over to the datum with mirrors**: no law concerns the coupons. -/
theorem withMirrors_laws (laws : R.Laws) : R.withMirrors.Laws := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
    h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩ := laws
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
    h23, h24, h25, h26, h27, h28, h29, h30, h31, h32⟩

/-! ## The coupon types of the datum with mirrors -/

/-- **A coupon type of `R` as a coupon type of the datum with mirrors**: a coupon is kept, a cup or a cap is
shifted past the mirrors. -/
def embedIdx (j : Fin R.signature.coupons) : Fin R.withMirrors.signature.coupons :=
  ⟨if j.val < R.coupons then j.val else j.val + (R.coupons + R.letters + R.letters), by
    have hj := j.2
    change j.val < R.coupons + R.letters + R.letters at hj
    change _ < (R.coupons + (R.coupons + R.letters + R.letters)) + R.letters + R.letters
    split_ifs <;> omega⟩

/-- **The mirror of a coupon type of `R`**, a coupon of the datum with mirrors. -/
def mirrorOf (j : Fin R.signature.coupons) : Fin R.withMirrors.signature.coupons :=
  ⟨R.coupons + j.val, by
    have hj := j.2
    change j.val < R.coupons + R.letters + R.letters at hj
    change _ < (R.coupons + (R.coupons + R.letters + R.letters)) + R.letters + R.letters
    omega⟩

/-- Every coupon type of the datum with mirrors is a kept coupon type or a mirror. -/
theorem embedIdx_or_mirrorOf (k : Fin R.withMirrors.signature.coupons) :
    (∃ j, k = R.embedIdx j) ∨ ∃ j, k = R.mirrorOf j := by
  have hk := k.2
  change k.val < (R.coupons + (R.coupons + R.letters + R.letters)) + R.letters + R.letters at hk
  by_cases h₁ : k.val < R.coupons
  · refine Or.inl ⟨⟨k.val, by change _ < R.coupons + R.letters + R.letters; omega⟩, Fin.ext ?_⟩
    simp [embedIdx, h₁]
  · by_cases h₂ : k.val < R.coupons + (R.coupons + R.letters + R.letters)
    · refine Or.inr ⟨⟨k.val - R.coupons, by change _ < R.coupons + R.letters + R.letters; omega⟩, Fin.ext ?_⟩
      simp only [mirrorOf]
      omega
    · refine Or.inl ⟨⟨k.val - (R.coupons + R.letters + R.letters), by
        change _ < R.coupons + R.letters + R.letters; omega⟩, Fin.ext ?_⟩
      simp only [embedIdx]
      split_ifs with h
      · change k.val - (R.coupons + R.letters + R.letters) < R.coupons at h
        omega
      · omega

/-- The index of the mirror of a signature coupon is a coupon of the datum with mirrors. -/
theorem mirrorOf_lt (j : Fin R.signature.coupons) : (R.mirrorOf j).val < R.withMirrors.coupons := by
  have hj := j.2
  change j.val < R.coupons + R.letters + R.letters at hj
  change R.coupons + j.val < R.coupons + (R.coupons + R.letters + R.letters)
  omega

/-- The mirror of a signature coupon `j` is the coupon at position `coupons + j`. -/
theorem mirrorOf_natAdd (j : Fin R.signature.coupons) :
    (⟨(R.mirrorOf j).val, R.mirrorOf_lt j⟩ : Fin R.withMirrors.coupons) = Fin.natAdd R.coupons j :=
  Fin.ext rfl

/-- The words of a mirror are those of the coupon type exchanged. -/
theorem input_mirrorOf (j : Fin R.signature.coupons) :
    R.withMirrors.signature.input (R.mirrorOf j) = R.signature.output j := by
  rw [signature_input_lt (R := R.withMirrors) _ (R.mirrorOf_lt j), R.mirrorOf_natAdd j]
  exact Fin.append_right _ _ j

/-- The output of the mirror of a signature coupon is the input of that coupon. -/
theorem output_mirrorOf (j : Fin R.signature.coupons) :
    R.withMirrors.signature.output (R.mirrorOf j) = R.signature.input j := by
  rw [signature_output_lt (R := R.withMirrors) _ (R.mirrorOf_lt j), R.mirrorOf_natAdd j]
  exact Fin.append_right _ _ j

/-- The coupon count of the datum with mirrors, with the signature count unfolded. -/
theorem withMirrors_coupons' : R.withMirrors.coupons = R.coupons + (R.coupons + R.letters + R.letters) := rfl

/-- The datum with mirrors has the same letters. -/
theorem withMirrors_letters : R.withMirrors.letters = R.letters := rfl

/-- A cup of the signature has empty input. -/
theorem signature_input_cup {k : Fin R.signature.coupons} (h : ¬ k.val < R.coupons)
    (h' : k.val < R.coupons + R.letters) : R.signature.input k = [] := by simp [signature, h, h']

/-- A cup of the signature for the letter `a` has output `[a, aᵛ]`. -/
theorem signature_output_cup {k : Fin R.signature.coupons} (h : ¬ k.val < R.coupons)
    (h' : k.val < R.coupons + R.letters) :
    R.signature.output k = [⟨k.val - R.coupons, by omega⟩, R.dual ⟨k.val - R.coupons, by omega⟩] := by
  simp [signature, h, h']

/-- A cap of the signature for the letter `a` has input `[aᵛ, a]`. -/
theorem signature_input_cap {k : Fin R.signature.coupons} (h : ¬ k.val < R.coupons)
    (h' : ¬ k.val < R.coupons + R.letters) :
    R.signature.input k = [R.dual ⟨k.val - R.coupons - R.letters, by
        have : k.val < R.coupons + R.letters + R.letters := k.2; omega⟩,
      ⟨k.val - R.coupons - R.letters, by have : k.val < R.coupons + R.letters + R.letters := k.2; omega⟩] := by
  simp [signature, h, h']

/-- A cap of the signature has empty output. -/
theorem signature_output_cap {k : Fin R.signature.coupons} (h : ¬ k.val < R.coupons)
    (h' : ¬ k.val < R.coupons + R.letters) : R.signature.output k = [] := by simp [signature, h, h']

/-- The embedding of a signature coupon below the coupon count keeps its index. -/
theorem embedIdx_val_lt {j : Fin R.signature.coupons} (h : j.val < R.coupons) : (R.embedIdx j).val = j.val := by
  simp [embedIdx, h]

/-- The embedding of a cup or cap shifts its index past the mirrors. -/
theorem embedIdx_val_ge {j : Fin R.signature.coupons} (h : ¬ j.val < R.coupons) :
    (R.embedIdx j).val = j.val + (R.coupons + R.letters + R.letters) := by
  simp [embedIdx, h]

/-- The embedding of a signature coupon below the coupon count is a coupon of the datum with
mirrors. -/
theorem embedIdx_lt {j : Fin R.signature.coupons} (h : j.val < R.coupons) :
    (R.embedIdx j).val < R.withMirrors.coupons := by
  rw [embedIdx_val_lt R h, withMirrors_coupons']
  omega

/-- The embedding of a cup or cap is not a coupon of the datum with mirrors. -/
theorem embedIdx_not_lt {j : Fin R.signature.coupons} (h : ¬ j.val < R.coupons) :
    ¬ (R.embedIdx j).val < R.withMirrors.coupons := by
  rw [embedIdx_val_ge R h, withMirrors_coupons']
  omega

/-- The embedding of a cup is a cup of the datum with mirrors. -/
theorem embedIdx_cup {j : Fin R.signature.coupons} (h : ¬ j.val < R.coupons) (h₂ : j.val < R.coupons + R.letters) :
    (R.embedIdx j).val < R.withMirrors.coupons + R.withMirrors.letters := by
  rw [embedIdx_val_ge R h, withMirrors_coupons', withMirrors_letters]
  omega

/-- The embedding of a cap is not a cup of the datum with mirrors. -/
theorem embedIdx_cap {j : Fin R.signature.coupons} (h : ¬ j.val < R.coupons)
    (h₂ : ¬ j.val < R.coupons + R.letters) :
    ¬ (R.embedIdx j).val < R.withMirrors.coupons + R.withMirrors.letters := by
  rw [embedIdx_val_ge R h, withMirrors_coupons', withMirrors_letters]
  omega

/-- The embedding of a signature coupon below the coupon count is its `castAdd` image. -/
theorem embedIdx_castAdd {j : Fin R.signature.coupons} (h : j.val < R.coupons) :
    (⟨(R.embedIdx j).val, R.embedIdx_lt h⟩ : Fin R.withMirrors.coupons) =
      Fin.castAdd R.signature.coupons ⟨j.val, h⟩ :=
  Fin.ext (embedIdx_val_lt R h)

/-- The words of a kept coupon type are its words. -/
theorem input_embedIdx (j : Fin R.signature.coupons) :
    R.withMirrors.signature.input (R.embedIdx j) = R.signature.input j := by
  have hj : j.val < R.coupons + R.letters + R.letters := j.2
  by_cases h : j.val < R.coupons
  · rw [signature_input_lt (R := R.withMirrors) _ (R.embedIdx_lt h), signature_input_lt (R := R) _ h,
      R.embedIdx_castAdd h]
    exact Fin.append_left _ _ _
  · by_cases h₂ : j.val < R.coupons + R.letters
    · rw [signature_input_cup R.withMirrors (R.embedIdx_not_lt h) (R.embedIdx_cup h h₂),
        signature_input_cup R h h₂]
      rfl
    · rw [signature_input_cap R.withMirrors (R.embedIdx_not_lt h) (R.embedIdx_cap h h₂),
        signature_input_cap R h h₂]
      have e : (⟨(R.embedIdx j).val - R.withMirrors.coupons - R.withMirrors.letters, by
          have : (R.embedIdx j).val < R.coupons + (R.coupons + R.letters + R.letters) + R.letters + R.letters :=
            (R.embedIdx j).2
          show (R.embedIdx j).val - (R.coupons + (R.coupons + R.letters + R.letters)) - R.letters < R.letters
          omega⟩ : Fin R.letters) =
          ⟨j.val - R.coupons - R.letters, by omega⟩ :=
        Fin.ext (by
          show (R.embedIdx j).val - (R.coupons + (R.coupons + R.letters + R.letters)) - R.letters =
            j.val - R.coupons - R.letters
          rw [embedIdx_val_ge R h]
          omega)
      exact congrArg (fun x : Fin R.letters => [R.dual x, x]) e

/-- The embedding preserves the outputs of the signature coupons. -/
theorem output_embedIdx (j : Fin R.signature.coupons) :
    R.withMirrors.signature.output (R.embedIdx j) = R.signature.output j := by
  have hj : j.val < R.coupons + R.letters + R.letters := j.2
  by_cases h : j.val < R.coupons
  · rw [signature_output_lt (R := R.withMirrors) _ (R.embedIdx_lt h), signature_output_lt (R := R) _ h,
      R.embedIdx_castAdd h]
    exact Fin.append_left _ _ _
  · by_cases h₂ : j.val < R.coupons + R.letters
    · rw [signature_output_cup R.withMirrors (R.embedIdx_not_lt h) (R.embedIdx_cup h h₂),
        signature_output_cup R h h₂]
      have e : (⟨(R.embedIdx j).val - R.withMirrors.coupons, by
          have : (R.embedIdx j).val < R.coupons + (R.coupons + R.letters + R.letters) + R.letters :=
            R.embedIdx_cup h h₂
          show (R.embedIdx j).val - (R.coupons + (R.coupons + R.letters + R.letters)) < R.letters
          omega⟩ : Fin R.letters) = ⟨j.val - R.coupons, by omega⟩ :=
        Fin.ext (by
          show (R.embedIdx j).val - (R.coupons + (R.coupons + R.letters + R.letters)) = j.val - R.coupons
          rw [embedIdx_val_ge R h]
          omega)
      exact congrArg (fun x : Fin R.letters => [x, R.dual x]) e
    · rw [signature_output_cap R.withMirrors (R.embedIdx_not_lt h) (R.embedIdx_cap h h₂),
        signature_output_cap R h h₂]
      rfl

/-- `h.mpr b` is heterogeneously equal to `b`. -/
alias mpr_heq := SymPlGH.Evaluation.Odd.Record.heq_mpr

/-- The signature matrix of a coupon is the coupon's matrix. -/
theorem signatureMat_lt {k : Fin R.signature.coupons} (h : k.val < R.coupons) :
    HEq (R.signatureMat k) (R.coupon ⟨k.val, h⟩) := by
  unfold signatureMat
  simp only [h, ↓reduceDIte]
  exact (mpr_heq _ _).trans (mpr_heq _ _)

/-- The signature matrix of a cup is the cup of its letter. -/
theorem signatureMat_cup {k : Fin R.signature.coupons} (h : ¬ k.val < R.coupons)
    (h' : k.val < R.coupons + R.letters) :
    HEq (R.signatureMat k) (R.cup ⟨k.val - R.coupons, by omega⟩) := by
  unfold signatureMat
  simp only [h, h', ↓reduceDIte]
  exact (mpr_heq _ _).trans (mpr_heq _ _)

/-- The signature matrix of a cap is the cap of its letter. -/
theorem signatureMat_cap {k : Fin R.signature.coupons} (h : ¬ k.val < R.coupons)
    (h' : ¬ k.val < R.coupons + R.letters) :
    HEq (R.signatureMat k) (R.cap ⟨k.val - R.coupons - R.letters, by
      have : k.val < R.coupons + R.letters + R.letters := k.2; omega⟩) := by
  unfold signatureMat
  simp only [h, h', ↓reduceDIte]
  exact (mpr_heq _ _).trans (mpr_heq _ _)

/-- The mirror coupon at `coupons + j` is the adjoint of the signature matrix of `j`. -/
theorem mirrorCoupon_natAdd (j : Fin R.signature.coupons) :
    HEq (R.mirrorCoupon (Fin.natAdd R.coupons j)) (R.adj (R.signatureMat j)) := by
  unfold mirrorCoupon
  rw [Fin.addCases_right]
  exact cast_heq _ _

/-- The mirror coupon at an original coupon is that coupon. -/
theorem mirrorCoupon_castAdd (i : Fin R.coupons) :
    HEq (R.mirrorCoupon (Fin.castAdd R.signature.coupons i)) (R.coupon i) := by
  unfold mirrorCoupon
  rw [Fin.addCases_left]
  exact cast_heq _ _

/-- **The matrix of a mirror** is the adjoint of the matrix of the coupon type. -/
theorem signatureMat_mirrorOf (j : Fin R.signature.coupons) :
    HEq (R.withMirrors.signatureMat (R.mirrorOf j)) (R.adj (R.signatureMat j)) :=
  (signatureMat_lt R.withMirrors (R.mirrorOf_lt j)).trans
    ((congr_arg_heq R.mirrorCoupon (R.mirrorOf_natAdd j)).trans (R.mirrorCoupon_natAdd j))

/-- **The matrix of a kept coupon type** is its matrix. -/
theorem signatureMat_embedIdx (j : Fin R.signature.coupons) :
    HEq (R.withMirrors.signatureMat (R.embedIdx j)) (R.signatureMat j) := by
  have hj : j.val < R.coupons + R.letters + R.letters := j.2
  by_cases h : j.val < R.coupons
  · exact (signatureMat_lt R.withMirrors (R.embedIdx_lt h)).trans
      (((congr_arg_heq R.mirrorCoupon (R.embedIdx_castAdd h)).trans (R.mirrorCoupon_castAdd _)).trans
        (signatureMat_lt R h).symm)
  · by_cases h₂ : j.val < R.coupons + R.letters
    · refine (signatureMat_cup R.withMirrors (R.embedIdx_not_lt h) (R.embedIdx_cup h h₂)).trans
        (HEq.trans ?_ (signatureMat_cup R h h₂).symm)
      have e : (⟨(R.embedIdx j).val - R.withMirrors.coupons, by
          have : (R.embedIdx j).val < R.coupons + (R.coupons + R.letters + R.letters) + R.letters :=
            R.embedIdx_cup h h₂
          show (R.embedIdx j).val - (R.coupons + (R.coupons + R.letters + R.letters)) < R.letters
          omega⟩ : Fin R.letters) = ⟨j.val - R.coupons, by omega⟩ :=
        Fin.ext (by
          show (R.embedIdx j).val - (R.coupons + (R.coupons + R.letters + R.letters)) = j.val - R.coupons
          rw [embedIdx_val_ge R h]
          omega)
      exact congr_arg_heq R.cup e
    · refine (signatureMat_cap R.withMirrors (R.embedIdx_not_lt h) (R.embedIdx_cap h h₂)).trans
        (HEq.trans ?_ (signatureMat_cap R h h₂).symm)
      have e : (⟨(R.embedIdx j).val - R.withMirrors.coupons - R.withMirrors.letters, by
          have : (R.embedIdx j).val < R.coupons + (R.coupons + R.letters + R.letters) + R.letters + R.letters :=
            (R.embedIdx j).2
          show (R.embedIdx j).val - (R.coupons + (R.coupons + R.letters + R.letters)) - R.letters < R.letters
          omega⟩ : Fin R.letters) =
          ⟨j.val - R.coupons - R.letters, by omega⟩ :=
        Fin.ext (by
          show (R.embedIdx j).val - (R.coupons + (R.coupons + R.letters + R.letters)) - R.letters =
            j.val - R.coupons - R.letters
          rw [embedIdx_val_ge R h]
          omega)
      exact congr_arg_heq R.cap e

/-! ## The mirrors of the coupon types of the datum with mirrors -/

/-- **The mirror of a coupon type of the datum with mirrors**: a kept coupon type goes to its mirror, a mirror
back to the kept coupon type. -/
def mirrorIdx (k : Fin R.withMirrors.signature.coupons) : Fin R.withMirrors.signature.coupons :=
  if h : k.val < R.coupons then R.mirrorOf ⟨k.val, by show _ < R.coupons + R.letters + R.letters; omega⟩
  else if h' : k.val < R.coupons + (R.coupons + R.letters + R.letters) then
    R.embedIdx ⟨k.val - R.coupons, by show _ < R.coupons + R.letters + R.letters; omega⟩
  else R.mirrorOf ⟨k.val - (R.coupons + R.letters + R.letters), by
    have hk : k.val < R.coupons + (R.coupons + R.letters + R.letters) + R.letters + R.letters := k.2
    show _ < R.coupons + R.letters + R.letters
    omega⟩

/-- The mirror index of an embedded coupon is its mirror. -/
theorem mirrorIdx_embedIdx (j : Fin R.signature.coupons) : R.mirrorIdx (R.embedIdx j) = R.mirrorOf j := by
  have hj : j.val < R.coupons + R.letters + R.letters := j.2
  unfold mirrorIdx
  by_cases h : j.val < R.coupons
  · have e := R.embedIdx_val_lt h
    have c₁ : (R.embedIdx j).val < R.coupons := by rw [e]; exact h
    simp only [c₁, ↓reduceDIte]
    exact congrArg R.mirrorOf (Fin.ext e)
  · have e := R.embedIdx_val_ge h
    have c₁ : ¬ (R.embedIdx j).val < R.coupons := by rw [e]; omega
    have c₂ : ¬ (R.embedIdx j).val < R.coupons + (R.coupons + R.letters + R.letters) := by rw [e]; omega
    simp only [c₁, c₂, ↓reduceDIte]
    exact congrArg R.mirrorOf (Fin.ext (by simp only [e]; omega))

/-- The mirror index of a mirror is the embedded coupon. -/
theorem mirrorIdx_mirrorOf (j : Fin R.signature.coupons) : R.mirrorIdx (R.mirrorOf j) = R.embedIdx j := by
  have hj : j.val < R.coupons + R.letters + R.letters := j.2
  unfold mirrorIdx
  have e : (R.mirrorOf j).val = R.coupons + j.val := rfl
  have c₁ : ¬ (R.mirrorOf j).val < R.coupons := by rw [e]; omega
  have c₂ : (R.mirrorOf j).val < R.coupons + (R.coupons + R.letters + R.letters) := by rw [e]; omega
  simp only [c₁, c₂, ↓reduceDIte]
  exact congrArg R.embedIdx (Fin.ext (by simp only [e]; omega))

/-- The input of the mirror index is the output of the coupon. -/
theorem input_mirrorIdx (k : Fin R.withMirrors.signature.coupons) :
    R.withMirrors.signature.input (R.mirrorIdx k) = R.withMirrors.signature.output k := by
  rcases R.embedIdx_or_mirrorOf k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [mirrorIdx_embedIdx, input_mirrorOf, output_embedIdx]
  · rw [mirrorIdx_mirrorOf, input_embedIdx, output_mirrorOf]

/-- The output of the mirror index is the input of the coupon. -/
theorem output_mirrorIdx (k : Fin R.withMirrors.signature.coupons) :
    R.withMirrors.signature.output (R.mirrorIdx k) = R.withMirrors.signature.input k := by
  rcases R.embedIdx_or_mirrorOf k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [mirrorIdx_embedIdx, output_mirrorOf, input_embedIdx]
  · rw [mirrorIdx_mirrorOf, output_embedIdx, input_mirrorOf]

/-- The record adjoint respects heterogeneous equality of matrices along equalities of their words.
-/
theorem adj_heq {a b a' b' : List (Fin R.letters)} (ha : a = a') (hb : b = b') {M : R.WordMat a b}
    {M' : R.WordMat a' b'} (h : HEq M M') : HEq (R.adj M) (R.adj M') := by
  subst ha hb
  cases h
  rfl

/-- The signature matrix of the mirror index is the record adjoint of the signature matrix. -/
theorem signatureMat_mirrorIdx (laws : R.Laws) (k : Fin R.withMirrors.signature.coupons) :
    HEq (R.withMirrors.signatureMat (R.mirrorIdx k)) (R.adj (R.withMirrors.signatureMat k)) := by
  rcases R.embedIdx_or_mirrorOf k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [mirrorIdx_embedIdx]
    exact (R.signatureMat_mirrorOf j).trans
      (R.adj_heq (R.input_embedIdx j).symm (R.output_embedIdx j).symm (R.signatureMat_embedIdx j).symm)
  · rw [mirrorIdx_mirrorOf]
    refine (R.signatureMat_embedIdx j).trans ?_
    rw [← R.adj_adj laws (R.signatureMat j)]
    exact R.adj_heq (R.input_mirrorOf j).symm (R.output_mirrorOf j).symm (R.signatureMat_mirrorOf j).symm

/-- The expression of one coupon retyped along equalities of its words. -/
def couponOn {S : CouponSignature R.letters} (k : Fin S.coupons) {u v : List (Fin R.letters)}
    (hu : S.input k = u) (hv : S.output k = v) : Expr S u v :=
  hv ▸ hu ▸ Expr.coupon k

/-- The value of a coupon expression is its matrix, transported along the equalities of its input
and output. -/
theorem value_couponOn {S : CouponSignature R.letters}
    (mat : ∀ k, Matrix (WordIdx R.letterDim (S.output k)) (WordIdx R.letterDim (S.input k)) L.K)
    (k : Fin S.coupons) {u v : List (Fin R.letters)} (hu : S.input k = u) (hv : S.output k = v) :
    HEq (Expr.value R.letterDim mat (R.couponOn k hu hv)) (mat k) := by
  subst hu hv
  rfl

/-- **The adjoint expressions of the datum with mirrors**: the mirror of every coupon type. -/
def mirrorAdjoints (laws : R.Laws) : R.withMirrors.TermAdjoints (R.withMirrors_laws laws) :=
  TermAdjoints.ofValue (fun _ => True)
    (fun k _ => R.couponOn (S := R.withMirrors.signature) (R.mirrorIdx k) (R.input_mirrorIdx k) (R.output_mirrorIdx k))
    (fun k _ => eq_of_heq ((R.value_couponOn R.withMirrors.signatureMat _ _ _).trans (R.signatureMat_mirrorIdx laws k)))

/-- Every expression in the datum with mirrors is good for the mirror adjoints. -/
theorem mirrorAdjoints_good (laws : R.Laws) {u v : List (Fin R.withMirrors.letters)}
    (e : Expr R.withMirrors.signature u v) : (R.mirrorAdjoints laws).Good e := by
  induction e with
  | coupon _ => trivial
  | id _ => trivial
  | read _ => trivial
  | comp _ _ ih ih' => exact ⟨ih, ih'⟩
  | tensor _ _ ih ih' => exact ⟨ih, ih'⟩

/-! ## The expressions of `R` in the datum with mirrors -/

/-- **An expression of `R` as an expression of the datum with mirrors.** -/
def toMirrors {u v : List (Fin R.letters)} (e : Expr R.signature u v) : Expr R.withMirrors.signature u v :=
  Expr.mapSig R.embedIdx R.input_embedIdx R.output_embedIdx e

/-- The labels of an expression of `R` in the datum with mirrors. -/
def labelsToMirrors {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    Expr.Labels R.withMirrors.Perms R.withMirrors.readerCount (R.toMirrors e) :=
  Expr.labelsMap R.Perms R.readerCount R.embedIdx R.input_embedIdx R.output_embedIdx e ℓ

end RecordDatum


/-! ## The planar maps of the datum with mirrors -/

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ}

/-- **The code legs of `R` on the datum with mirrors**: the same legs. -/
def RecordCodeLegs.toMirrors (CL : RecordCodeLegs R laws q) :
    RecordCodeLegs R.withMirrors (R.withMirrors_laws laws) q where
  CodeSort := CL.CodeSort
  codeSortFintype := CL.codeSortFintype
  codeSortDecEq := CL.codeSortDecEq
  codeSize := CL.codeSize
  codeSize_le := CL.codeSize_le
  ptsOf := CL.ptsOf
  ptsOf_le := CL.ptsOf_le
  resWord := CL.resWord
  resBlock := CL.resBlock
  resBlock_injective := CL.resBlock_injective
  resBlock_lt := CL.resBlock_lt
  res := CL.res
  res_block := CL.res_block
  res_off := CL.res_off
  rdWord := CL.rdWord
  rdBlock := CL.rdBlock
  rdBlock_injective := CL.rdBlock_injective
  rdBlock_lt := CL.rdBlock_lt
  rd := CL.rd
  rd_block := CL.rd_block
  rd_off := CL.rd_off

/-- Membership in the record base is preserved along equalities of the words and heterogeneous
equality of the matrices. -/
theorem recordBase_cast {a b a' b' : List (Fin R.letters)} (ha : a = a') (hb : b = b')
    {M : R.WordMat a b} {M' : R.WordMat a' b'} (h : HEq M M')
    (hM : RecordBase R laws (s := .word a) (t := .word b) M) :
    RecordBase R laws (s := .word a') (t := .word b') M' := by
  subst ha hb
  cases h
  exact hM

/-- **The generators of the datum with mirrors are generators of `R`**: a kept coupon type is a coupon type of
`R`, a mirror is the adjoint of one Lemma 17.24. -/
theorem RecordBase.ofMirrors {s t : Shape R.withMirrors.letters}
    {M : Matrix (Shape.Idx R.withMirrors.Reg R.withMirrors.letterDim t)
      (Shape.Idx R.withMirrors.Reg R.withMirrors.letterDim s) L.K}
    (h : RecordBase R.withMirrors (R.withMirrors_laws laws) M) : RecordBase R laws (s := s) (t := t) M := by
  cases h with
  | unit => exact RecordBase.unit (R := R) (laws := laws)
  | mul => exact RecordBase.mul (R := R) (laws := laws)
  | passage w => exact RecordBase.passage (R := R) (laws := laws) w
  | passageInv w => exact RecordBase.passageInv (R := R) (laws := laws) w
  | coupon k =>
    rcases R.embedIdx_or_mirrorOf k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact recordBase_cast (R.input_embedIdx j).symm (R.output_embedIdx j).symm
        (R.signatureMat_embedIdx j).symm (RecordBase.coupon (R := R) (laws := laws) j)
    · exact recordBase_cast (R.input_mirrorOf j).symm (R.output_mirrorOf j).symm
        (R.signatureMat_mirrorOf j).symm (RecordBase.couponAdj (R := R) (laws := laws) j)
  | appendRows v v' => exact RecordBase.appendRows (R := R) (laws := laws) v v'
  | appendCols u u' => exact RecordBase.appendCols (R := R) (laws := laws) u u'
  | unitVec => exact RecordBase.unitVec (R := R) (laws := laws)
  | split => exact RecordBase.split (R := R) (laws := laws)
  | rootVec => exact RecordBase.rootVec (R := R) (laws := laws)
  | drop => exact RecordBase.drop (R := R) (laws := laws)
  | mulAdj => exact RecordBase.mulAdj (R := R) (laws := laws)
  | couponAdj k =>
    rcases R.embedIdx_or_mirrorOf k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact recordBase_cast (R.output_embedIdx j).symm (R.input_embedIdx j).symm
        (R.adj_heq (R.input_embedIdx j) (R.output_embedIdx j) (R.signatureMat_embedIdx j)).symm
        (RecordBase.couponAdj (R := R) (laws := laws) j)
    · refine recordBase_cast (R.output_mirrorOf j).symm (R.input_mirrorOf j).symm ?_
        (RecordBase.coupon (R := R) (laws := laws) j)
      rw [← R.adj_adj laws (R.signatureMat j)]
      exact R.adj_heq (R.input_mirrorOf j).symm (R.output_mirrorOf j).symm (R.signatureMat_mirrorOf j).symm
  | appendRowsAdj v v' => exact RecordBase.appendRowsAdj (R := R) (laws := laws) v v'
  | appendColsAdj u u' => exact RecordBase.appendColsAdj (R := R) (laws := laws) u u'
  | splitAdj => exact RecordBase.splitAdj (R := R) (laws := laws)
  | dropAdj => exact RecordBase.dropAdj (R := R) (laws := laws)

/-- **The planar maps of the datum with mirrors are planar maps of `R`**, with given generators that are given
generators of `R`. -/
theorem PlanarHolds.ofMirrors (CL : RecordCodeLegs R laws q) {X' : LegGens R.withMirrors q} {X : LegGens R q}
    (hX : ∀ {m : ℕ} {s t : Shape R.withMirrors.letters}
      (T : (Fin m → Fin q) → Matrix (Shape.Idx R.withMirrors.Reg R.withMirrors.letterDim t)
        (Shape.Idx R.withMirrors.Reg R.withMirrors.letterDim s) L.K), X' T → X T)
    {m : ℕ} {s t : Shape R.withMirrors.letters}
    {T : (Fin m → Fin q) → Matrix (Shape.Idx R.withMirrors.Reg R.withMirrors.letterDim t)
      (Shape.Idx R.withMirrors.Reg R.withMirrors.letterDim s) L.K}
    (h : PlanarHolds R.withMirrors (R.withMirrors_laws laws) CL.toMirrors X' T) :
    PlanarHolds R laws CL X (s := s) (t := t) T := by
  induction h with
  | base M hM => exact PlanarHolds.base (CL := CL) M (RecordBase.ofMirrors hM)
  | res => exact PlanarHolds.res (R := R) (laws := laws) (CL := CL)
  | resRev => exact PlanarHolds.resRev (R := R) (laws := laws) (CL := CL)
  | rd a => exact PlanarHolds.rd (R := R) (laws := laws) (CL := CL) a
  | one => exact PlanarHolds.one (R := R) (laws := laws) (CL := CL)
  | mul M N _ _ ihM ihN => exact PlanarHolds.mul (R := R) (laws := laws) (CL := CL) M N ihM ihN
  | kron_one M _ ih => exact PlanarHolds.kron_one (R := R) (laws := laws) (CL := CL) M ih
  | const_kron M N _ _ ihM ihN => exact PlanarHolds.const_kron (R := R) (laws := laws) (CL := CL) M N ihM ihN
  | assoc => exact PlanarHolds.assoc (R := R) (laws := laws) (CL := CL)
  | assoc_symm => exact PlanarHolds.assoc_symm (R := R) (laws := laws) (CL := CL)
  | reindex T σ _ ih => exact PlanarHolds.reindex (R := R) (laws := laws) (CL := CL) T σ ih
  | sumLast T _ ih => exact PlanarHolds.sumLast (R := R) (laws := laws) (CL := CL) T ih
  | extra T hT => exact PlanarHolds.extra (R := R) (laws := laws) (CL := CL) T (hX T hT)

end SymPlGH.Evaluation.Odd.Record
