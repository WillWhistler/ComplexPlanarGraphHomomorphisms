module

public import SymPlGH.Evaluation.Odd.Record.Bending
public import SymPlGH.Evaluation.Odd.Record.Snake

/-!
# The record datum with the rotations of its coupons

Lemma 15.23 (a coupon of the tree has one reference port and its arms;
rotations of completed leaves), Section 15 (the cups and caps of the letters).

`RecordDatum.bendDatum R hdual` (the dual of letters an involution) has the coupons of `R`
followed by their rotations: a coupon `k : [a] → V` gives the state `[] → [a^v] ++ V`, the cup
`[] → [a^v, a]` followed by `k` (`bentMatrix`); a coupon with another input word gives the zero
state on `u^v ++ V`, never used. Its laws are those
of `R` (`bendDatum_laws`): the laws do not involve the coupons. `bendSignature R` embeds the
signature of `R` (coupons, cups, caps) into that of `bendDatum R`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- The rotation of a coupon matrix with one input `a`: `(d, v) ↦ ∑_x cup_{a^v}(d, x) M(v, x)`,
the second letter `a^{vv}` of the cup read as `a` by `hdual`. -/
def bentMatrixAux (hdual : ∀ a, R.dual (R.dual a) = a) {V : List (Fin R.letters)} :
    ∀ u : List (Fin R.letters),
    Matrix (WordIdx R.letterDim V) (WordIdx R.letterDim u) L.K →
      Matrix (WordIdx R.letterDim (u.map R.dual ++ V)) (WordIdx R.letterDim []) L.K
  | [a], M => Matrix.of fun dv _ =>
      ∑ x : Fin (R.letterDim a),
        R.cup (R.dual a) ((appendEquiv R.letterDim [R.dual a] V dv).1.1,
            (Fin.cast (congrArg R.letterDim (hdual a)).symm x, ())) () *
          M (appendEquiv R.letterDim [R.dual a] V dv).2 (x, ())
  | _, _ => 0

/-- **The rotation of a coupon** (Section 15): the cup of the dual of its input letter followed
by it. -/
def bentMatrix (hdual : ∀ a, R.dual (R.dual a) = a) (k : Fin R.coupons) :
    Matrix (WordIdx R.letterDim ((R.couponIn k).map R.dual ++ R.couponOut k))
      (WordIdx R.letterDim []) L.K :=
  R.bentMatrixAux hdual (R.couponIn k) (R.coupon k)

/-- **The datum with the rotations of its coupons**, the dual of letters being an involution. -/
def bendDatum (hdual : ∀ a, R.dual (R.dual a) = a) : RecordDatum L :=
  { R with
    coupons := R.coupons + R.coupons
    couponIn := fun j => if h : j.val < R.coupons then R.couponIn ⟨j.val, h⟩ else []
    couponOut := fun j => if h : j.val < R.coupons then R.couponOut ⟨j.val, h⟩ else
      (R.couponIn ⟨j.val - R.coupons, by omega⟩).map R.dual ++
        R.couponOut ⟨j.val - R.coupons, by omega⟩
    coupon := fun j =>
      if h : j.val < R.coupons then by
        simp only [h, dite_true]
        exact R.coupon ⟨j.val, h⟩
      else by
        simp only [h, dite_false]
        exact R.bentMatrix hdual ⟨j.val - R.coupons, by omega⟩ }

variable (hdual : ∀ a, R.dual (R.dual a) = a)

/-- The laws of the datum with the rotations are those of the datum. -/
theorem bendDatum_laws (laws : R.Laws) : (R.bendDatum hdual).Laws := by
  cases laws; constructor <;> assumption

/-- The snake identities of the datum with the rotations are those of the datum. -/
theorem bendDatum_snake (h : R.Snake) : (R.bendDatum hdual).Snake := by
  obtain ⟨h1, h2⟩ := h; exact ⟨h1, h2⟩

/-- The index of a coupon of the signature of `R` in the signature of `bendDatum R`: the coupons
stay, the cups and caps move past the rotations. -/
def bendEmb (k : Fin R.signature.coupons) : Fin (R.bendDatum hdual).signature.coupons :=
  if h : k.val < R.coupons then
    ⟨k.val, by show k.val < R.coupons + R.coupons + R.letters + R.letters; omega⟩
  else ⟨k.val + R.coupons, by
    have := k.2
    change k.val < R.coupons + R.letters + R.letters at this
    show k.val + R.coupons < R.coupons + R.coupons + R.letters + R.letters; omega⟩

/-- A coupon of the original signature embeds at the same number in the bent datum. -/
theorem bendEmb_coupon {k : Fin R.signature.coupons} (h : k.val < R.coupons) :
    R.bendEmb hdual k = ⟨k.val, by show k.val < R.coupons + R.coupons + R.letters + R.letters; omega⟩ := by
  simp [bendEmb, h]

/-- A cup or cap of the signature embeds shifted by the number of coupons in the bent datum. -/
theorem bendEmb_cupCap {k : Fin R.signature.coupons} (h : ¬ k.val < R.coupons) :
    R.bendEmb hdual k = ⟨k.val + R.coupons, by
      have := k.2
      change k.val < R.coupons + R.letters + R.letters at this
      show k.val + R.coupons < R.coupons + R.coupons + R.letters + R.letters; omega⟩ := by
  simp [bendEmb, h]

/-- The embedding into the bent datum keeps the input word of a coupon. -/
theorem bendEmb_input (k : Fin R.signature.coupons) :
    (R.bendDatum hdual).signature.input (R.bendEmb hdual k) = R.signature.input k := by
  obtain ⟨kv, hk⟩ := k
  have hk' : kv < R.coupons + R.letters + R.letters := hk
  by_cases h0 : kv < R.coupons
  · rw [bendEmb_coupon R hdual h0]
    have h1 : kv < R.coupons + R.coupons := by omega
    simp [signature, bendDatum, h0, h1]
  · rw [bendEmb_cupCap R hdual h0]
    have h1 : ¬ (kv + R.coupons < R.coupons + R.coupons) := by omega
    by_cases h3 : kv < R.coupons + R.letters
    · have h4 : kv + R.coupons < R.coupons + R.coupons + R.letters := by omega
      simp [signature, bendDatum, h0, h1, h3, h4]
    · have h4 : ¬ (kv + R.coupons < R.coupons + R.coupons + R.letters) := by omega
      have e : ∀ p q, (⟨kv + R.coupons - (R.coupons + R.coupons) - R.letters, p⟩ : Fin R.letters) =
          ⟨kv - R.coupons - R.letters, q⟩ := fun _ _ => Fin.ext (by simp only; omega)
      simp [signature, bendDatum, h0, h1, h3, h4]
      constructor <;> first | omega | rw [e]

/-- The embedding into the bent datum keeps the output word of a coupon. -/
theorem bendEmb_output (k : Fin R.signature.coupons) :
    (R.bendDatum hdual).signature.output (R.bendEmb hdual k) = R.signature.output k := by
  obtain ⟨kv, hk⟩ := k
  have hk' : kv < R.coupons + R.letters + R.letters := hk
  by_cases h0 : kv < R.coupons
  · rw [bendEmb_coupon R hdual h0]
    have h1 : kv < R.coupons + R.coupons := by omega
    simp [signature, bendDatum, h0, h1]
  · rw [bendEmb_cupCap R hdual h0]
    have h1 : ¬ (kv + R.coupons < R.coupons + R.coupons) := by omega
    by_cases h3 : kv < R.coupons + R.letters
    · have h4 : kv + R.coupons < R.coupons + R.coupons + R.letters := by omega
      have e : ∀ p q, (⟨kv + R.coupons - (R.coupons + R.coupons), p⟩ : Fin R.letters) =
          ⟨kv - R.coupons, q⟩ := fun _ _ => Fin.ext (by simp only; omega)
      simp [signature, bendDatum, h0, h1, h3, h4]
      constructor <;> first | omega | rw [e]
    · have h4 : ¬ (kv + R.coupons < R.coupons + R.coupons + R.letters) := by omega
      simp [signature, bendDatum, h0, h1, h3, h4]

/-- A coupon with a one-letter input is an original coupon. -/
theorem bendRot_lt {k : Fin R.signature.coupons} {a : Fin R.letters}
    (h : R.signature.input k = [a]) : k.val < R.coupons := by
  by_contra hc
  simp only [signature, hc, dite_false] at h
  split_ifs at h
  simp at h

/-- The index of the rotation of a coupon with one input. -/
def bendRot (k : Fin R.signature.coupons) (a : Fin R.letters) (h : R.signature.input k = [a]) :
    Fin (R.bendDatum hdual).signature.coupons :=
  ⟨k.val + R.coupons, by
    have hk := R.bendRot_lt h
    show k.val + R.coupons < R.coupons + R.coupons + R.letters + R.letters; omega⟩

/-- The rotation of a coupon with one-letter input has empty input. -/
theorem bendRot_input (k : Fin R.signature.coupons) (a : Fin R.letters)
    (h : R.signature.input k = [a]) : (R.bendDatum hdual).signature.input (R.bendRot hdual k a h) = [] := by
  have hk := R.bendRot_lt h
  have h1 : k.val + R.coupons < R.coupons + R.coupons := by omega
  have h2 : ¬ (k.val + R.coupons < R.coupons) := by omega
  simp [bendRot, signature, bendDatum, h1, h2]

/-- The rotation of a coupon with input `[a]` has output the dual of `a` followed by the original output. -/
theorem bendRot_output (k : Fin R.signature.coupons) (a : Fin R.letters)
    (h : R.signature.input k = [a]) :
    (R.bendDatum hdual).signature.output (R.bendRot hdual k a h) =
      [R.dual a] ++ R.signature.output k := by
  have hk := R.bendRot_lt h
  have h1 : k.val + R.coupons < R.coupons + R.coupons := by omega
  have h2 : ¬ (k.val + R.coupons < R.coupons) := by omega
  have hin : R.couponIn ⟨k.val, hk⟩ = [a] := by simpa [signature, hk] using h
  simp [bendRot, signature, bendDatum, hk, h1, h2, hin]

/-- The cup of a letter in the signature of `bendDatum R`. -/
def bendCup (a : Fin R.letters) : Fin (R.bendDatum hdual).signature.coupons :=
  ⟨R.coupons + R.coupons + a.val, by
    show R.coupons + R.coupons + a.val < R.coupons + R.coupons + R.letters + R.letters; omega⟩

/-- The cap of a letter in the signature of `bendDatum R`. -/
def bendCap (a : Fin R.letters) : Fin (R.bendDatum hdual).signature.coupons :=
  ⟨R.coupons + R.coupons + R.letters + a.val, by
    show R.coupons + R.coupons + R.letters + a.val < R.coupons + R.coupons + R.letters + R.letters
    omega⟩

/-- The cup of the bent datum has empty input. -/
theorem bendCup_input (a : Fin R.letters) : (R.bendDatum hdual).signature.input (R.bendCup hdual a) = [] := by
  have h1 : ¬ (R.coupons + R.coupons + a.val < R.coupons + R.coupons) := by omega
  have h3 : R.coupons + R.coupons + a.val < R.coupons + R.coupons + R.letters := by omega
  simp [bendCup, signature, bendDatum, h1, h3]

/-- The cup of `a` in the bent datum has output `[a, a*]`. -/
theorem bendCup_output (a : Fin R.letters) :
    (R.bendDatum hdual).signature.output (R.bendCup hdual a) = [a, R.dual a] := by
  have h1 : ¬ (R.coupons + R.coupons + a.val < R.coupons + R.coupons) := by omega
  have h3 : R.coupons + R.coupons + a.val < R.coupons + R.coupons + R.letters := by omega
  simp [bendCup, signature, bendDatum, h1, h3]

/-- The cap of `a` in the bent datum has input `[a*, a]`. -/
theorem bendCap_input (a : Fin R.letters) :
    (R.bendDatum hdual).signature.input (R.bendCap hdual a) = [R.dual a, a] := by
  have h1 : ¬ (R.coupons + R.coupons + R.letters + a.val < R.coupons + R.coupons) := by omega
  have h3 : ¬ (R.coupons + R.coupons + R.letters + a.val < R.coupons + R.coupons + R.letters) := by
    omega
  have e : ∀ h, (⟨R.coupons + R.coupons + R.letters + a.val - (R.coupons + R.coupons) - R.letters, h⟩ :
      Fin R.letters) = a := fun _ => Fin.ext (by simp only; omega)
  simp [bendCap, signature, bendDatum, h1, h3, e]

/-- The cap of the bent datum has empty output. -/
theorem bendCap_output (a : Fin R.letters) : (R.bendDatum hdual).signature.output (R.bendCap hdual a) = [] := by
  have h1 : ¬ (R.coupons + R.coupons + R.letters + a.val < R.coupons + R.coupons) := by omega
  have h3 : ¬ (R.coupons + R.coupons + R.letters + a.val < R.coupons + R.coupons + R.letters) := by
    omega
  simp [bendCap, signature, bendDatum, h1, h3]

/-- **The signature of `R` in that of the datum with the rotations.** -/
def bendSignature : BendSignature R.signature (R.bendDatum hdual).signature R.dual where
  emb := R.bendEmb hdual
  emb_input := R.bendEmb_input hdual
  emb_output := R.bendEmb_output hdual
  bent := R.bendRot hdual
  bent_input := R.bendRot_input hdual
  bent_output := R.bendRot_output hdual
  cupOf a := R.bendCup hdual (R.dual a)
  cupOf_input a := R.bendCup_input hdual (R.dual a)
  cupOf_output a := by rw [R.bendCup_output hdual, hdual]
  capOf a := R.bendCap hdual (R.dual a)
  capOf_input a := by rw [R.bendCap_input hdual, hdual]
  capOf_output a := R.bendCap_output hdual (R.dual a)

/-- **The matrices of the bending** (Lemma 15.23 with the snake identity of Section 15): the
statement that `bendDatum R` carries the coupons of `R`, their rotations, and its cups and caps
satisfying the snake identity. -/
def BendMatricesStatement : Prop :=
  R.Snake → BendMatrices (R.bendSignature hdual) R.letterDim R.signatureMat
    (R.bendDatum hdual).signatureMat

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
