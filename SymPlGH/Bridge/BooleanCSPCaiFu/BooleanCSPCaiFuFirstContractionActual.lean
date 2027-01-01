module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDependentUnarySections
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedFourWeightMenu
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOneTableScaleProductType
public import SymPlGH.Bridge.Palette.PaletteUnaryHeadTwo

/-!
# The first-contraction induction branch as a physical planar collar

If a first-port unary contraction of an actual right boundary is
already outside product type, a genuine planar head collar realizes
that lower-arity table. The normalized unary's projective scalar is
retained in the exact table and in the nonproduct conclusion.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

/-- A physically realized projective unary at the first port gives
the normalized Cai–Fu contraction on the surviving ports in their
original order, multiplied by the unary's exact scale. -/
theorem caiFuFirstContraction_scaledActual
    (P : Presentation 2)
    {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → P.K)
    (weight scalar : P.K)
    (probe : Fin 2 → P.K)
    (hsource : table ∈
      actualBoundaryValues P.palette (n + 1)
        (fun _ => false))
    (hprobe : unaryBoundaryValue probe ∈
      actualBoundaryValues P.palette 1 ![true])
    (htable : ∀ state : Fin 2,
      probe state = scalar *
        (if state = 0 then 1 else weight)) :
    (fun suffix : Fin n → Fin 2 =>
      scalar * caiFuFirstUnaryContraction
        table weight suffix) ∈
      actualBoundaryValues P.palette n
        (fun _ => false) := by
  have hphysical := actualBoundaryValues_unaryCollarFirst
    P.palette n (fun _ => false) table probe
    hsource (by simpa using hprobe)
  have hvalue :
      (fun suffix : Fin n → Fin 2 =>
        ∑ state : Fin 2,
          table (Fin.cons state suffix) * probe state) =
      (fun suffix : Fin n → Fin 2 =>
        scalar * caiFuFirstUnaryContraction
          table weight suffix) := by
    funext suffix
    rw [Fin.sum_univ_two, htable 0, htable 1]
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp only [ite_eq_right h01, ite_true,
      caiFuFirstUnaryContraction]
    ring
  simpa only [hvalue] using hphysical

end SymPlGH.Bridge
