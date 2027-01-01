module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricSeedOpenWitness
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFirstContractionActual

/-!
# Physical first-port symmetric seed contraction

The finite open witness has a literal outer-planar realization when
the required unary power is an actual positive boundary. The exact
projective scale and original ordered binary ports are retained.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

/-- The normalized first-port contraction agrees with the raw
ordered contraction at unary table `[1, weight]`. -/
theorem caiFuFirstUnaryContraction_eq_raw
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) :
    caiFuFirstUnaryContraction table weight =
      caiFuTernaryFirstRawContraction table ![1, weight] := by
  funext bits
  have hcons (state : Fin 2) :
      Fin.cons state bits = ![state, bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  simp [caiFuFirstUnaryContraction,
    caiFuTernaryFirstRawContraction, hcons]

/-- A physical positive unary power closes the first ternary port
and realizes exactly a scaled binary table on the two surviving
negative ports. -/
theorem caiFuSymmetricFirstPower_scaledActual
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight scalar : P.K)
    (copies : ℕ)
    (hsource : table ∈ actualBoundaryValues P.palette 3
      (fun _ => false))
    (hprobe : unaryBoundaryValue
        (fun state : Fin 2 => scalar *
          (if state = 0 then 1 else weight ^ copies)) ∈
      actualBoundaryValues P.palette 1 ![true]) :
    (fun bits : Fin 2 → Fin 2 => scalar *
      caiFuTernaryFirstRawContraction table
        ![1, weight ^ copies] bits) ∈
      actualBoundaryValues P.palette 2
        (fun _ => false) := by
  have h := caiFuFirstContraction_scaledActual
    P table (weight ^ copies) scalar
    (fun state : Fin 2 => scalar *
      (if state = 0 then 1 else weight ^ copies))
    hsource hprobe (by intro state; rfl)
  simpa only [caiFuFirstUnaryContraction_eq_raw] using h

end SymPlGH.Bridge
