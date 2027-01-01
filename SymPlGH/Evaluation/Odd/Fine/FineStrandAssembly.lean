module

public import SymPlGH.Evaluation.Odd.Fine.FineVacuum

/-!
# The opened fine strand at a component under the vacuum point image (Section 15)

See Section 15. On a component under the point image `z_vac` of the
vacuum atom (`Vᴴ R(z_vac) = Vᴴ`), the unit of the opened strand lies in the vacuum reader
(`FineCodeData.fineUnit_vac`) and the vacuum row holds (`FineCodeData.fineVacuum`). The closure read
of a reader is the exposed row closed by the unit, since the closure of `ρ` on its free side equals `r` (`Tr P_a = r`)
times the counit of `K` before opening; thus `F(Ω)^* (Π_a ⊗ I) F(Ω) = r`:
`s⁻¹ read(η^* η)`, a positive real since the opened strand is a nonzero object
(`FineCodeData.fineClosureRead`, `FineCodeData.fineClosureValue_pos`). So the opened fine strand is a
strand component given the finite rays of the cup table, of the Gram table and of the count of
commuting positions (`FineCodeData.strandComponentAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Even.Record SymPlGH.Decision.Spaces.Pair.BalObj
open scoped ComplexOrder
open SymPlGH.TwoSorted

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))
  (hk : 0 < (cornerRefFrobenius hV).k) (p : Bool)

/-- The read of the norm of the opened unit. -/
def unitRead : ℂ :=
  rdUnitRead R d.strandCarrier hV hp d.strandCarrier_magic d.strandCarrier_rowUnit pass p hk

/-- **The opened fine strand at a component under the vacuum point image is a strand component**
(Lemma 15.16), given the finite rays of the cup table, of the Gram table and of the count of
commuting positions. -/
def strandComponentAt
    (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))
    (vac : Fin (d.codeFamily.slotCount sort p))
    (hz : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R p vac (d.root p)) = Vᴴ)
    (powersU : (projectiveRay ℂ '' Set.range (fun n : ℕ =>
      (fun c : Fin (d.codeFamily.slotCount sort p) × Fin (d.codeFamily.slotCount sort p) =>
        (letI := frobeniusPairing (d.fineAlgebra R hV hp pass p);
          cupRead (d.fineRead R hV hp pass hk) (d.fineProj R hV hp pass p) c.1 c.2)) ^ (n + 1))).Finite)
    (powersG : (projectiveRay ℂ '' Set.range (fun n : ℕ =>
      (fun c : Fin (d.codeFamily.slotCount sort p) × Fin (d.codeFamily.slotCount sort p) ×
          Fin (d.codeFamily.slotCount sort p) =>
        (letI := frobeniusPairing (d.fineAlgebra R hV hp pass p);
          gramRead (d.fineRead R hV hp pass hk) (d.fineProj R hV hp pass p)
            ((d.fineDagger R hV hp pass).adjoint (d.fineAlgebra R hV hp pass p).mul) c)) ^
          (n + 1))).Finite)
    (powersZ : (projectiveRay ℂ '' Set.range (fun n : ℕ =>
      (fun a : Fin (d.codeFamily.slotCount sort p) => ∑ b, ∑ c,
        (letI := frobeniusPairing (d.fineAlgebra R hV hp pass p);
          gramRead (d.fineRead R hV hp pass hk) (d.fineProj R hV hp pass p)
            ((d.fineDagger R hV hp pass).adjoint (d.fineAlgebra R hV hp pass p).mul) (c, a, b)) *
        (letI := frobeniusPairing (d.fineAlgebra R hV hp pass p);
          gramRead (d.fineRead R hV hp pass hk) (d.fineProj R hV hp pass p)
            ((d.fineDagger R hV hp pass).adjoint (d.fineAlgebra R hV hp pass p).mul) (c, b, a))) ^
          (n + 1))).Finite) :
    StrandComponent (d.fineRead R hV hp pass hk) :=
  haveI := d.nonempty p
  readerStrandComponentAt R d.strandCarrier hV hp d.strandCarrier_magic d.strandCarrier_rowUnit pass p (d.strandReader p) d.root (d.root_line p) (fun x => (d.physicalFusionInputs p).vacuumR x) hk (fun x => (d.physicalFusionInputs p).exposedL x)
    (d.atoms_pos p) full vac hz powersU powersG powersZ

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
