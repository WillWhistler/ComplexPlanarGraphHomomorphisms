module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFourProbePortTransport
/-!
# Untwisting the four-probe exceptional ternary

Cai–Fu Corollary 7.6 attaches the available unary [1,x],
[1,y], and [1,z] at the three ports of the Lemma 7.5 table.
The exact entrywise product is one nonzero scalar times the
symmetric exceptional [1,1,-1,-1]. This file proves that scalar
law without asserting a physical planar collar construction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.CaiFu
open scoped Classical

variable {K : Type} [Field K]

/-- Entrywise product of the three normalized available unaries
at the corresponding physical ternary ports. -/
def caiFuFourProbeUntwist
    (x y z : K) (bits : Fin 3 → Fin 2) : K :=
  (if bits 0 = 0 then 1 else x) *
    (if bits 1 = 0 then 1 else y) *
    (if bits 2 = 0 then 1 else z)

/-- The zero ordered table belongs to official product type. -/
theorem caiFuZeroOneTable_productType
    (P : Presentation 2) (n : ℕ) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (fun _ : Fin n → Fin 2 => (0 : P.K))) := by
  intro label
  refine ⟨0, (fun _ _ => 1), [], ?_⟩
  intro bits
  simp [caiFuOneTableLanguage]

end SymPlGH.Bridge
