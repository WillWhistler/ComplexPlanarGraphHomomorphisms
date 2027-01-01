module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueIdentity
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerCollect

/-!
# The record identity with the prefix-product collector

See Section 17. With the collected
blocks of the prefix-product collector (`collectBlocks`, blocks `LineBlock charge` read by their
words), the collection hypothesis of the record identity holds, and the zero case is the statement
that an input of nontrivial total charge has value zero (`compiledValueIdentity_collectBlocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement

variable {N : ℕ} {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (charge : LineLetter N → G)
  {q : ℕ} (P : Presentation q) {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N (LineBlock charge)) {𝕜 : Type} [CommRing 𝕜]
  (ι' : P.field.K →+* 𝕜) (κ' : L.K →+* 𝕜)

/-- The zero case for the collector: an input whose lines have nontrivial total charge has value
zero. -/
theorem zeroOnFailedTransport_collectBlocks (hN : 0 < N)
    (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
    (hzero : ∀ G', chargeOf charge (consumedLines hN (code G').2.1) ≠ 1 → value P G'.val.val = 0) :
    ZeroOnFailedTransport P hN (collectBlocks charge) code :=
  fun G' h => hzero G' ((collectBlocks_eq_none_iff charge _).mp h)

/-- **The record identity of the compiled expression with the collected blocks.** -/
theorem compiledValueIdentity_collectBlocks (hN : 0 < N)
    (hwords : ∀ b, ρ.words b = b.val)
    (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
    (hcode : ∀ G' : NonemptyConnectedPublicGraphInput,
      PlaneTreeCorrectOn (farOne G'.val.val.val.edges)
        ((List.range G'.val.val.val.vertices).map fun i => (false, i))
        G'.val.val.val.edges.length (legsOne G'.val.val.val.edges) (code G'))
    (s single : L.K) (κ : LineLetter N → L.K) (dim : Fin T.letters → ℕ)
    (mat : ∀ k, Matrix (WordIdx dim (T.signature.output k)) (WordIdx dim (T.signature.input k)) 𝕜)
    {n : ℕ} (hn : 0 < n) (cc : ClassCoords ρ (𝕜 := 𝕜) dim n) {U : Fin n → Fin n → 𝕜}
    {wt : LineLetter N → Fin n → 𝕜} (hlaws : RoleLaws cc mat U wt) {cls : Fin q → Fin n}
    {β : Fin q → 𝕜} {Sc : Fin n → Fin n → 𝕜}
    (hphys : PhysicalLink P ι' κ' U wt s single κ cls β Sc)
    (hzero : ∀ G', chargeOf charge (consumedLines hN (code G').2.1) ≠ 1 → value P G'.val.val = 0) :
    CompiledValueIdentity P (fun G' => compiledExprOf ρ hN (collectBlocks charge) (code G'))
      (fun G' => compiledScalar hN (collectBlocks charge) s single κ (code G')) ι' κ' dim mat :=
  compiledValueIdentity P ρ ι' κ' hN (collectBlocks charge)
    (fun occ bs h => by
      have := collectBlocks_perm charge occ bs h
      rwa [show (bs.flatMap ρ.words) = bs.flatMap Subtype.val from by
        congr 1; funext b; exact hwords b])
    code hcode s single κ dim mat hn cc hlaws hphys
    (zeroOnFailedTransport_collectBlocks charge P hN code hzero)

end SymPlGH.Evaluation.Ordinary.TypedRecord
