module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualMinimalSupportPin
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateActualTriggeredSignCap

/-!
# Tracing the minimum-support pure tensor

The physical minimum-support zero-pin schedule leaves only the
all-ones word. A named left `EQᶜ₂` cap on two adjacent ports removes
two occupied ports without changing that nonzero coefficient. Repeating
this operation reaches one or two ordered right ports.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {K : Type} [Field K] [CharZero K] {palette : Palette K 2}

/-- A two-port positive diagonal trace of an actual all-ones pure
tensor is again an actual all-ones pure tensor, with the same scalar.
The first two source ports are the traced ports; the surviving order
is unchanged. -/
theorem caiFuActualPureTensor_traceFirstPair
    (n : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (gate : CaiFuEvenParityGateResource palette 1)
    (scalar : K)
    (hvalue : source.sourceValue (fun _ => 1) = scalar)
    (honly : ∀ bits, source.sourceValue bits ≠ 0 →
      bits = fun _ => 1) :
    let reduced := caiFuActualHeadTrace n source gate.boundary
    reduced.sourceValue (fun _ => 1) = scalar ∧
      ∀ bits, reduced.sourceValue bits ≠ 0 →
        bits = fun _ => 1 := by
  let reduced := caiFuActualHeadTrace n source gate.boundary
  have hcap : ∀ x y : Fin 2,
      gate.boundary.sourceValue ![x, y] =
        (1 : K) * (if x = y then if x = 0 then 1 else 1 else 0) :=
    (gate.actualPositiveDiagonalCap).value
  have hzero (bits : Fin n → Fin 2) :
      source.sourceValue (Fin.cons 0 (Fin.cons 0 bits)) = 0 := by
    by_contra hnonzero
    have hall := honly _ hnonzero
    have hfirst := congrFun hall (0 : Fin (n + 2))
    simp at hfirst
  have hread (bits : Fin n → Fin 2) :
      reduced.sourceValue bits =
        source.sourceValue (Fin.cons 1 (Fin.cons 1 bits)) := by
    change (caiFuActualHeadTrace n source gate.boundary).sourceValue bits = _
    rw [caiFuActualHeadTrace_value n source gate.boundary 1 1 hcap]
    rw [hzero]
    ring
  have hword (bits : Fin n → Fin 2) :
      Fin.cons (1 : Fin 2) (Fin.cons (1 : Fin 2) bits) =
        (fun _ : Fin (n + 2) => (1 : Fin 2)) ↔
        bits = fun _ => (1 : Fin 2) := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i.succ.succ
      simpa using hi
    · intro h
      rw [h]
      funext i
      refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun _ => ?_) rest) i <;>
        rfl
  constructor
  · rw [hread]
    have hall := (hword (fun _ : Fin n => (1 : Fin 2))).mpr rfl
    rw [hall, hvalue]
  · intro bits hnonzero
    rw [hread] at hnonzero
    exact (hword bits).mp (honly _ hnonzero)

end SymPlGH.Bridge
