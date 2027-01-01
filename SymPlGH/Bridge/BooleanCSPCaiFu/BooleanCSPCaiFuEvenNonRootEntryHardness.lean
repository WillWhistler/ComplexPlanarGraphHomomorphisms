module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenCopyReadout
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenDiagonalActualCopyHardness
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenSourceZeroFace
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualMinimalSupportPin

/-!
# The normalized non-root entry case of Cai–Fu Theorem 4.9

Pin the zero positions of one even supported word, then contract
the remaining ports with an even copy. The resulting right diagonal
retains the original two entries and therefore their ratio.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

/-- Read the vacuum and any positive even supported coefficient as
an actual diagonal over the same palette. The construction also
applies when the ratio is a fourth root. -/
theorem exists_caiFuActualEvenSource_endpointDiagonal (P : Presentation 2)
    (arity : ℕ)
    (right : PaletteFormalBoundary P.palette (fun _ : Fin arity => false))
    (point : Fin arity → Fin 2) (even : booleanHammingWeight point % 2 = 0)
    (positive : 0 < booleanHammingWeight point)
    (eqFour : PaletteFormalBoundary P.palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (pin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false))
    (eqValue : eqFour.sourceValue = (caiFuCopySignature (F := P.K) 4).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (pinValue : ∀ u : Fin 2, pin.sourceValue ![u] = if u = 0 then 1 else 0) :
    ∃ diagonal : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false),
      ∀ u v : Fin 2, diagonal.sourceValue ![u,v] =
        if u = v then (if u = 0 then right.sourceValue (fun _ => 0) else right.sourceValue point) else 0 := by
  let leftPin := caiFuEvenSourceLeftZeroPin eqFour wire pin
  obtain ⟨face, atZero, atOne⟩ := caiFuActual_zeroPinFace leftPin
    (caiFuEvenSourceLeftZeroPin_value eqFour wire pin eqValue wireValue pinValue) arity right point positive
  let width := booleanHammingWeight point
  have atLeast : 4 ≤ width + 2 := by dsimp [width]; omega
  have copyEven : (width + 2) % 2 = 0 := by dsimp [width]; omega
  obtain ⟨copy, copyValue⟩ := exists_caiFuEvenCopy_value eqFour wire eqValue wireValue (width+2) atLeast copyEven
  let diagonal := caiFuActualEvenCopyDiagonal width face copy wire
  refine ⟨diagonal, fun u v => ?_⟩
  have entries := caiFuActualEvenCopyDiagonal_value width face copy wire copyValue wireValue u v
  rw [entries]
  by_cases equal : u = v
  · subst v
    rw [ite_eq_left rfl, ite_eq_left rfl]
    fin_cases u
    · simpa using atZero
    · simpa using atOne
  · simp [equal]

/-- An even right boundary with a nonzero non-root entry at an even word gives structured planar
    hardness, as in the non-root case of Cai–Fu Theorem 4.9. -/
theorem caiFuEvenSource_nonRootEntry_structuredHard (P : Presentation 2)
    (arity : ℕ)
    (right : PaletteFormalBoundary P.palette (fun _ : Fin arity => false))
    (point : Fin arity → Fin 2) (even : booleanHammingWeight point % 2 = 0)
    (eqFour : PaletteFormalBoundary P.palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (pin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false))
    (parity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => false))
    (eqValue : eqFour.sourceValue = (caiFuCopySignature (F := P.K) 4).table)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := P.K) 3).table)
    (wireValue : ∀ u v : Fin 2, wire.sourceValue ![u,v] = if u = v then 1 else 0)
    (pinValue : ∀ u : Fin 2, pin.sourceValue ![u] = if u = 0 then 1 else 0)
    (vacuum : right.sourceValue (fun _ => 0) ≠ 0)
    (nonzero : right.sourceValue point ≠ 0)
    (outside : (right.sourceValue point / right.sourceValue (fun _ => 0)) ^ 4 ≠ 1) : CaiFuStructuredPlanarHard P := by
  have positive : 0 < booleanHammingWeight point := by
    by_contra nonpositive
    have zeroWeight : booleanHammingWeight point = 0 := by omega
    have zeroCount : SymPlGH.GHStatement.binaryOneCount point = 0 := by
      rw [← caiFuHammingWeight_eq_binaryOneCount]
      exact zeroWeight
    have zeroPoint : point = fun _ => 0 :=
      funext ((SymPlGH.GHStatement.binaryOneCount_eq_zero_iff_allZero point).mp zeroCount)
    apply outside
    rw [zeroPoint, div_self vacuum, one_pow]
  obtain ⟨diagonal, entries⟩ := exists_caiFuActualEvenSource_endpointDiagonal P arity right point even positive
    eqFour wire pin eqValue wireValue pinValue
  let scale := right.sourceValue (fun _ => 0)
  let ratio := right.sourceValue point / scale
  have scaled : scale * ratio = right.sourceValue point := by dsimp [ratio, scale]; field_simp
  have first : diagonal.sourceValue ![0,0] = scale := by simpa [scale] using entries 0 0
  have last : diagonal.sourceValue ![1,1] = scale * ratio := by
    rw [scaled]
    simpa using entries 1 1
  exact caiFuEvenDiagonal_of_actualCopyFour_structuredHard P eqFour diagonal wire parity
    eqValue parityValue wireValue scale ratio vacuum first last (div_ne_zero nonzero vacuum) outside

end SymPlGH.Bridge
