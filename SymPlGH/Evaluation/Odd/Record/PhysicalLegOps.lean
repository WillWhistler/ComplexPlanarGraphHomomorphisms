module

public import SymPlGH.Evaluation.Odd.Record.PhysicalModelFrame
/-!
# The code-line operations on a top block

Section 13 (a code D has an orthonormal basis with product μ(e_i⊗e_j)=[i=j]e_i and unit
η=Σe_i, and all four structure maps are actual; the crossing of two codes is part of the data; on the free
legs code COPY, symmetric exchanges and counit are used).

`TopLegOps PF`: four operations on the legs of a reference with its block, each a palette diagram whose opening
factors through the opening of its source by a literal map of the leg values (`legKernel`):

* `rebracket`: any block to the top block of its sorts, the legs unchanged;
* `swap`: the exchange of two legs of a top block (the crossings of the code lines);
* `merge`: the last two legs of a top block, of one sort, merged into one (the COPY product of the code);
* `counit`: the last leg of a top block summed (the counit of the code).

They hold when every matrix is a diagram (`topLegOps_of_full`), in particular for the physical frame of the code
datum (`codeFrame_topLegOps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} (PF : PhysicalFrame R q)

/-- **A literal map of the leg values**, the identity on the regular summand. -/
def PhysicalFrame.legKernel {p p' : ℕ} (σ' : Fin p' → PF.LegSort) (σ : Fin p → PF.LegSort)
    (f : (Fin p' → Fin q) → (Fin p → Fin q) → ℂ) : Matrix (R.Reg × PF.Typed σ') (R.Reg × PF.Typed σ) ℂ :=
  Matrix.of fun r r' => if r.1 = r'.1 then f r.2.1 r'.2.1 else 0

/-- **The code-line operations on a top block** (Section 13). -/
structure TopLegOps : Prop where
  /-- Any block to the top block of its sorts, the legs unchanged. -/
  rebracket : ∀ {p : ℕ} (β : PF.Block p), ∃ F : Diagram PF.B.Gen (PF.blockWord β) (PF.blockWord (PF.top (PF.blockSort β))),
    PF.blockOpen (PF.top (PF.blockSort β)) * PF.B.read' F =
      PF.legKernel (PF.blockSort (PF.top (PF.blockSort β))) (PF.blockSort β)
        (fun y x => if y = x then 1 else 0) * PF.blockOpen β
  /-- The exchange of two legs of a top block: the crossings of the code lines. -/
  swap : ∀ {p : ℕ} (τ : Fin p → PF.LegSort) (i j : Fin p),
    ∃ F : Diagram PF.B.Gen (PF.blockWord (PF.top τ)) (PF.blockWord (PF.top (τ ∘ Equiv.swap i j))),
      PF.blockOpen (PF.top (τ ∘ Equiv.swap i j)) * PF.B.read' F =
        PF.legKernel (PF.blockSort (PF.top (τ ∘ Equiv.swap i j))) (PF.blockSort (PF.top τ))
          (fun y x => if y = x ∘ Equiv.swap i j then 1 else 0) * PF.blockOpen (PF.top τ)
  /-- The last two legs of a top block, of one sort, merged: the COPY product of the code. -/
  merge : ∀ {p : ℕ} (τ : Fin (p + 1) → PF.LegSort),
    ∃ F : Diagram PF.B.Gen (PF.blockWord (PF.top (Fin.snoc τ (τ (Fin.last p)))))
        (PF.blockWord (PF.top τ)),
      PF.blockOpen (PF.top τ) * PF.B.read' F =
        PF.legKernel (PF.blockSort (PF.top τ)) (PF.blockSort (PF.top (Fin.snoc τ (τ (Fin.last p)))))
          (fun y x => if x = Fin.snoc y (y (Fin.last p)) then 1 else 0) *
          PF.blockOpen (PF.top (Fin.snoc τ (τ (Fin.last p))))
  /-- The last leg of a top block summed: the counit of the code. -/
  counit : ∀ {p : ℕ} (τ : Fin (p + 1) → PF.LegSort),
    ∃ F : Diagram PF.B.Gen (PF.blockWord (PF.top τ)) (PF.blockWord (PF.top (Fin.init τ))),
      PF.blockOpen (PF.top (Fin.init τ)) * PF.B.read' F =
        PF.legKernel (PF.blockSort (PF.top (Fin.init τ))) (PF.blockSort (PF.top τ))
          (fun y x => if y = Fin.init x then 1 else 0) * PF.blockOpen (PF.top τ)

variable (S : Type) [Fintype S] [DecidableEq S] (n : S → ℕ) (a₀ : S)

end SymPlGH.Evaluation.Odd.Record
