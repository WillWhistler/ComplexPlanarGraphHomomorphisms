module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCommonSupportRegrouping
/-!
# Unary primitive factors of an inactive parity component

An inactive parity component has singleton support, hence its local
factor is a scalar times one pin for each port. To make these actual
primitive factors, assign the scalar to one selected port and leave
the other pins unscaled. This module proves that product identity and
specializes it to the components extracted from product type.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open scoped Classical BigOperators

/-- An inactive component factor is exactly a product of unary
primitive factors on its own port fiber. The scalar is placed at
`pivot`, so the equation holds even when zero values are present. -/
theorem CaiFuLocalParityFrame.inactiveFactor_unaryProduct
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (component : frame.Component)
    (hinactive : ¬ frame.PrimitiveActive unary component)
    (pivot : frame.Ports component) :
    ∃ pinned : frame.Ports component → Fin 2,
      ∀ bits : frame.Ports component → Fin 2,
        frame.factor unary component bits =
          ∏ port : frame.Ports component,
            (if port = pivot then
              frame.factor unary component pinned
             else (1 : K)) *
            (if bits port = pinned port then (1 : K) else 0) := by
  rcases frame.factor_singletonOrTwoPoint unary component with
    ⟨pinned, hfactor⟩ | hactive
  · refine ⟨pinned, ?_⟩
    intro bits
    have hscalar :
        (∏ port : frame.Ports component,
          if port = pivot then
            frame.factor unary component pinned
          else (1 : K)) =
            frame.factor unary component pinned := by
      rw [Finset.prod_eq_single pivot]
      · simp
      · intro port _ hne
        simp [hne]
      · simp
    calc
      frame.factor unary component bits =
          frame.factor unary component pinned *
            ∏ port : frame.Ports component,
              if bits port = pinned port then (1 : K) else 0 :=
        hfactor bits
      _ = (∏ port : frame.Ports component,
            if port = pivot then
              frame.factor unary component pinned
            else (1 : K)) *
          (∏ port : frame.Ports component,
            if bits port = pinned port then (1 : K) else 0) := by
              rw [hscalar]
      _ = _ := by rw [Finset.prod_mul_distrib]
  · exact False.elim (hinactive hactive)

/-- A component frame whose component map is surjective supplies
the pivot needed to split every inactive factor. -/
theorem CaiFuLocalParityFrame.inactiveFactor_existsUnaryProduct
    {K : Type} [Field K] {n : ℕ}
    {relations : List (BooleanPortParity n)}
    (frame : CaiFuLocalParityFrame n relations)
    (unary : Fin n → Fin 2 → K)
    (hsurjective : Function.Surjective frame.componentOf)
    (component : frame.Component)
    (hinactive : ¬ frame.PrimitiveActive unary component) :
    ∃ (pivot : frame.Ports component)
      (pinned : frame.Ports component → Fin 2),
      ∀ bits : frame.Ports component → Fin 2,
        frame.factor unary component bits =
          ∏ port : frame.Ports component,
            (if port = pivot then
              frame.factor unary component pinned
             else (1 : K)) *
            (if bits port = pinned port then (1 : K) else 0) := by
  obtain ⟨port, hport⟩ := hsurjective component
  let pivot : frame.Ports component := ⟨port, hport⟩
  obtain ⟨pinned, hfactor⟩ :=
    frame.inactiveFactor_unaryProduct unary component
      hinactive pivot
  exact ⟨pivot, pinned, hfactor⟩

end SymPlGH.Bridge
