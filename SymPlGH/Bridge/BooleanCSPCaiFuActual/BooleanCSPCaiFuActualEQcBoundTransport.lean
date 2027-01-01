module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedEQcResources
public import SymPlGH.Bridge.Palette.PaletteFormalBoundaryLabelTransport

/-!
# Widening an actual bounded EQᶜ boundary

The finite left parity palette depends on a degree bound. A fixed
physical boundary certified at one bound can be read at a larger bound
without changing its labels, ordered ports, or source table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F]

/-- A label valid for the bounded equality palette stays valid after raising the bound. -/
theorem caiFuBoundedEQc_valid_widen
    (right : List (Statement.Signature F 2))
    {small large arity : ℕ} (hle : small ≤ large)
    (label : Bool × ℕ)
    (hvalid : PaletteLabelValid
      (caiFuBoundedEQcPalette right small) arity label) :
    PaletteLabelValid
      (caiFuBoundedEQcPalette right large) arity label := by
  rcases label with ⟨side, index⟩
  cases side with
  | true =>
      simpa [PaletteLabelValid, paletteSide,
        caiFuBoundedEQcPalette] using hvalid
  | false =>
      obtain ⟨i, hi, hari⟩ := hvalid
      have hsmall : index < small + 2 := by
        simpa [paletteSide, caiFuBoundedEQcPalette, hi] using i.isLt
      have hlarge : index < large + 2 := by omega
      have harity : index = arity := by
        have hsig :
            ((paletteSide
              (caiFuBoundedEQcPalette right small) false).get i).arity =
                i.val := by
          rcases i with ⟨value, hvalue⟩
          simp [paletteSide, caiFuBoundedEQcPalette,
            List.get_eq_getElem, List.getElem_map,
            List.getElem_range, caiFuEvenParitySignature]
        change ((paletteSide
          (caiFuBoundedEQcPalette right small) false).get i).arity =
            arity at hari
        calc
          index = i.val := hi.symm
          _ = ((paletteSide
            (caiFuBoundedEQcPalette right small) false).get i).arity :=
              hsig.symm
          _ = arity := hari
      refine ⟨⟨index, by
        simpa [paletteSide, caiFuBoundedEQcPalette] using hlarge⟩,
        rfl, ?_⟩
      simpa [paletteSide, caiFuBoundedEQcPalette,
        List.get_eq_getElem, List.getElem_map,
        List.getElem_range, caiFuEvenParitySignature] using harity

/-- Raising the bound of the bounded equality palette does not change the signature of a valid
    label. -/
theorem caiFuBoundedEQc_closedSignature_widen
    (right : List (Statement.Signature F 2))
    {small large arity : ℕ} (hle : small ≤ large)
    (label : Bool × ℕ)
    (hvalid : PaletteLabelValid
      (caiFuBoundedEQcPalette right small) arity label) :
    closedPaletteSignature
        (caiFuBoundedEQcPalette right large) arity label =
      closedPaletteSignature
        (caiFuBoundedEQcPalette right small) arity label := by
  rcases label with ⟨side, index⟩
  cases side with
  | true =>
      rfl
  | false =>
      obtain ⟨i, hi, hari⟩ := hvalid
      have hsmall : index < small + 2 := by
        simpa [paletteSide, caiFuBoundedEQcPalette, hi] using i.isLt
      have hlarge : index < large + 2 := by omega
      have harity : arity = index := by
        have hsig :
            ((paletteSide
              (caiFuBoundedEQcPalette right small) false).get i).arity =
                i.val := by
          rcases i with ⟨value, hvalue⟩
          simp [paletteSide, caiFuBoundedEQcPalette,
            List.get_eq_getElem, List.getElem_map,
            List.getElem_range, caiFuEvenParitySignature]
        change ((paletteSide
          (caiFuBoundedEQcPalette right small) false).get i).arity =
            arity at hari
        calc
          arity = ((paletteSide
            (caiFuBoundedEQcPalette right small) false).get i).arity :=
              hari.symm
          _ = i.val := hsig
          _ = index := hi
      cases harity
      funext bits
      unfold closedPaletteSignature
      dsimp only []
      let eval : List (Statement.Signature F 2) → F := fun side =>
        if hlabel : arity < side.length then
          let sig := side.get ⟨arity, hlabel⟩
          if harity : arity = sig.arity then
            sig.table (fun port => bits (Fin.rev (Fin.cast harity.symm port)))
          else 0
        else 0
      change eval (caiFuBoundedEQcPalette right large).left =
        eval (caiFuBoundedEQcPalette right small).left
      let evalSig (sig : Statement.Signature F 2) : F :=
        if harity : arity = sig.arity then
          sig.table (fun port => bits (Fin.rev (Fin.cast harity.symm port)))
        else 0
      have hbigBound : arity <
          (caiFuBoundedEQcPalette right large).left.length := by
        simpa [caiFuBoundedEQcPalette] using hlarge
      have hsmallBound : arity <
          (caiFuBoundedEQcPalette right small).left.length := by
        simpa [caiFuBoundedEQcPalette] using hsmall
      have hbigEval :
          eval (caiFuBoundedEQcPalette right large).left =
            evalSig ((caiFuBoundedEQcPalette right large).left.get
              ⟨arity, hbigBound⟩) := by
        simp [eval, evalSig, hbigBound]
      have hsmallEval :
          eval (caiFuBoundedEQcPalette right small).left =
            evalSig ((caiFuBoundedEQcPalette right small).left.get
              ⟨arity, hsmallBound⟩) := by
        simp [eval, evalSig, hsmallBound]
      have hbigSig :
          (caiFuBoundedEQcPalette right large).left.get
              ⟨arity, hbigBound⟩ =
            caiFuEvenParitySignature arity := by
        exact caiFuBoundedEQc_get right large arity hlarge
      have hsmallSig :
          (caiFuBoundedEQcPalette right small).left.get
              ⟨arity, hsmallBound⟩ =
            caiFuEvenParitySignature arity := by
        exact caiFuBoundedEQc_get right small arity hsmall
      calc
        _ = evalSig ((caiFuBoundedEQcPalette right large).left.get
              ⟨arity, hbigBound⟩) := hbigEval
        _ = evalSig (caiFuEvenParitySignature arity) :=
          congrArg evalSig hbigSig
        _ = evalSig ((caiFuBoundedEQcPalette right small).left.get
              ⟨arity, hsmallBound⟩) :=
          (congrArg evalSig hsmallSig).symm
        _ = _ := hsmallEval.symm

/-- Widen the finite literal parity palette while retaining the
physical boundary and every vertex label. -/
def PaletteFormalBoundary.widenCaiFuEQcBound
    {right : List (Statement.Signature F 2)}
    {n : ℕ} {colour : Fin n → Bool}
    {small large : ℕ}
    (diagram : PaletteFormalBoundary
      (caiFuBoundedEQcPalette right small) colour)
    (hle : small ≤ large) :
    PaletteFormalBoundary
      (caiFuBoundedEQcPalette right large) colour :=
  diagram.relabelPalette diagram.cert.labels
    (fun vertex => caiFuBoundedEQc_valid_widen right hle
      _ (diagram.cert.supported vertex))
    (fun _ => rfl)
    (fun vertex => caiFuBoundedEQc_closedSignature_widen right hle
      _ (diagram.cert.supported vertex))

/-- Widening changes neither the diagram nor its exact boundary
table, including nullary rows and free circles. -/
@[simp] theorem PaletteFormalBoundary.widenCaiFuEQcBound_sourceValue
    {right : List (Statement.Signature F 2)}
    {n : ℕ} {colour : Fin n → Bool}
    {small large : ℕ}
    (diagram : PaletteFormalBoundary
      (caiFuBoundedEQcPalette right small) colour)
    (hle : small ≤ large) :
    (diagram.widenCaiFuEQcBound hle).sourceValue =
      diagram.sourceValue := rfl

/-- The complete ordered labelled code is invariant under widening. -/
@[simp] theorem PaletteFormalBoundary.widenCaiFuEQcBound_labelledCode
    {right : List (Statement.Signature F 2)}
    {n : ℕ} {colour : Fin n → Bool}
    {small large : ℕ}
    (diagram : PaletteFormalBoundary
      (caiFuBoundedEQcPalette right small) colour)
    (hle : small ≤ large) :
    (diagram.widenCaiFuEQcBound hle).cert.labelledCode =
      diagram.cert.labelledCode := rfl

end SymPlGH.Bridge
