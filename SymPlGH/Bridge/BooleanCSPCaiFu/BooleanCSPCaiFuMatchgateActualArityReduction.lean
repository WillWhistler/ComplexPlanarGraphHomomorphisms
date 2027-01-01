module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateActualPin
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateActualTrace
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateArityReduction
public import SymPlGH.Problem.Binary.BinaryAffineSupportOrbit

/-!
# Actual four-port matchgate obstruction from ordered derivatives

The algebraic arity descent accepts the physical zero pin and two
opposite-shore diagonal caps. The output is an actual ordered right
boundary with nonzero vacuum, even parity and a violated identity.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.GHStatement

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Use the occupied port set as the input word of an actual boundary. -/
def caiFuActualMatchgateCoefficients {n : ℕ}
    (actual : PaletteFormalBoundary palette (fun _ : Fin n => false)) :
    Finset (Fin n) → K :=
  fun s => actual.sourceValue (binaryWordOfSupport s)

private theorem wordOfSupport_zeroPin {n : ℕ} (s : Finset (Fin n)) (p : Fin (n + 1)) :
    Fin.insertNth p 0 (binaryWordOfSupport s) =
      binaryWordOfSupport (s.map p.succAboveOrderEmb.toEmbedding) := by
  funext i
  by_cases selected : i = p
  · subst i
    have absent : p ∉ s.map p.succAboveOrderEmb.toEmbedding := by
      intro member
      obtain ⟨j, _, equal⟩ := Finset.mem_map.mp member
      exact Fin.succAbove_ne p j equal
    rw [Fin.insertNth_apply_same]
    simp only [binaryWordOfSupport, absent, ite_false]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq selected
    have member : p.succAbove j ∈ s.map p.succAboveOrderEmb.toEmbedding ↔ j ∈ s :=
      Finset.mem_map' p.succAboveOrderEmb.toEmbedding
    simp only [Fin.insertNth_apply_succAbove, binaryWordOfSupport, member]

/-- The actual zero pin implements the algebraic zero pin as an
identity of complete ordered tables. -/
theorem caiFuActualOrderedZeroPin_coefficients (k : ℕ)
    (source : PaletteFormalBoundary palette (fun _ : Fin (k + 2) => false))
    (pin : CaiFuZeroPinResource palette) (p : Fin (k + 2)) :
    caiFuActualMatchgateCoefficients (caiFuActualOrderedZeroPin k source pin p) =
      caiFuMatchgateZeroPin (caiFuActualMatchgateCoefficients source) p := by
  funext support
  unfold caiFuActualMatchgateCoefficients caiFuMatchgateZeroPin
  rw [caiFuActualOrderedZeroPin_value, wordOfSupport_zeroPin]

/-- An actual left cap proportional to `[1,0,t]` with nonzero scalar. -/
structure CaiFuActualDiagonalCap (palette : Palette K 2) (t : K) where
  boundary : PaletteFormalBoundary palette (fun _ : Fin 2 => true)
  scalar : K
  nonzero : scalar ≠ 0
  value : ∀ i j : Fin 2, boundary.sourceValue ![i,j] =
    scalar * (if i = j then if i = 0 then 1 else t else 0)

private theorem wordOfSupport_head {n : ℕ} (s : Finset (Fin n)) (occupied : Bool) :
    binaryWordOfSupport (s.map (caiFuHeadTracePorts n).toEmbedding ∪
      (if occupied then {0, 1} else ∅)) =
      Fin.cons (if occupied then 1 else 0)
        (Fin.cons (if occupied then 1 else 0) (binaryWordOfSupport s)) := by
  let lifted := s.map (caiFuHeadTracePorts n).toEmbedding
  have noHead (i : Fin (n + 2)) (small : i.val < 2) : i ∉ lifted := by
    intro member
    obtain ⟨j, _, equal⟩ := Finset.mem_map.mp member
    have hvalue : j.val + 2 = i.val := (caiFuHeadTracePorts_val n j).symm.trans (congrArg Fin.val equal)
    omega
  funext i
  refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun j => ?_) rest) i
  · have absent : (0 : Fin (n + 2)) ∉ lifted := noHead 0 (by simp)
    cases occupied <;> simp [binaryWordOfSupport, ← show lifted = s.map (caiFuHeadTracePorts n).toEmbedding from rfl,
      absent]
  · have absent : (1 : Fin (n + 2)) ∉ lifted := noHead 1 (by simp)
    cases occupied
    · simp [binaryWordOfSupport, ← show lifted = s.map (caiFuHeadTracePorts n).toEmbedding from rfl, absent]
    · simp [binaryWordOfSupport]
  · have portEq : j.succ.succ = caiFuHeadTracePorts n j := Fin.ext (by simp)
    have member : j.succ.succ ∈ lifted ↔ j ∈ s := by
      rw [portEq]
      exact Finset.mem_map' (caiFuHeadTracePorts n).toEmbedding
    have notZero : j.succ.succ ≠ (0 : Fin (n + 2)) := by
      intro equal
      have hv := congrArg Fin.val equal
      simp at hv
    have notOne : j.succ.succ ≠ (1 : Fin (n + 2)) := by
      intro equal
      have hv := congrArg Fin.val equal
      simp at hv
    cases occupied <;> simp [binaryWordOfSupport, ← show lifted = s.map (caiFuHeadTracePorts n).toEmbedding from rfl,
      member, notZero, notOne]

/-- The matchgate coefficients of the head trace of a boundary are the cap scalar times the
    diagonal trace of the source coefficients at `t`. -/
theorem caiFuActualHeadTrace_coefficients (n : ℕ)
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 2) => false))
    {t : K} (cap : CaiFuActualDiagonalCap palette t) (s : Finset (Fin n)) :
    caiFuActualMatchgateCoefficients (caiFuActualHeadTrace n source cap.boundary) s =
      cap.scalar * caiFuMatchgateDiagonalTrace (caiFuActualMatchgateCoefficients source) t s := by
  unfold caiFuActualMatchgateCoefficients caiFuMatchgateDiagonalTrace
  rw [caiFuActualHeadTrace_value n source cap.boundary cap.scalar t cap.value]
  have unoccupied := wordOfSupport_head s false
  have occupied := wordOfSupport_head s true
  simp only [Bool.false_eq_true, ite_false, Finset.union_empty] at unoccupied
  simp only [ite_true] at occupied
  simp only [unoccupied, occupied]

variable [CharZero K]

end SymPlGH.Bridge
