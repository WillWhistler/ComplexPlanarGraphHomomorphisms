module

public import SymPlGH.Problem.Paid.PaidPositiveGridClosure
public import SymPlGH.Problem.SymmetricUnaryPayment

/-!
# Positive rational points of the symmetric binary graph closure

The cofacial binary table is indexed by physical colours, each
of which has one label. A positive point of the closure can be
adjoined in one exact field together with the original edge table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.TwoSorted
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Classical

variable {q : ℕ} (P : Presentation q)

/-- Complex affine closure of the conically scaled actual cofacial
binary gadgets of the full symmetric edge language. -/
def Presentation.binaryGraphClosure : Set (Fin q × Fin q → ℂ) :=
  polynomialClosure ((fun x : Fin q × Fin q → P.field.K =>
    fun i => P.field.complexEmbedding (x i)) ''
      gridActualBinaryCoordinates (fun _ : Fin 1 => P.interaction.table))

/-- Pay a positive rational table with a supplied closure witness.
The resulting roster retains the original placement and all
edge and vertex multiplicities of the public problem. -/
theorem exists_paidPositiveRationalBinary
    (table : Fin q → Fin q → ℚ) (positive : ∀ i j, 0 < table i j)
    (member : (fun i : Fin q × Fin q => (table i.1 i.2 : ℂ)) ∈ P.binaryGraphClosure) :
    ∃ (G : ExactFieldPresentation) (φ : P.field.K →ₐ[ℚ] G.K)
      (b : ℕ) (M : Fin b → Matrix (Fin q) (Fin q) G.K)
      (B : Fin b → Fin 1 → Fin 1 → Prop) (original probe : Fin b),
      (∀ x, G.intoQbar (φ x) = P.field.intoQbar x) ∧
      M original = (Matrix.of P.interaction.table).map φ ∧ B original 0 0 ∧ B probe 0 0 ∧
      (∀ i j, M probe i j = (table i j : G.K)) ∧
      Nonempty (DomainProductQuery G.planarHomBasis M (Fin.elim0 : Fin 0 → Fin q → G.K)
        (fun _ => 1) (symmetricFullDomain q) B NoUnaryPlacement publicInputBits.toFinEncoding
        (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P)) := by
  let D := symmetricFullDomain q
  let R (_ : Fin 1) := P.interaction.table
  let A := (Fin.elim0 : Fin 0 → Fin q → P.field.K)
  let Y := R
  let T (i : Fin q × Fin q) : Qbarˣ :=
    Units.mk0 (table i.1 i.2 : Qbar) (Rat.cast_ne_zero.mpr (positive _ _).ne')
  have fibres (i : Fin q) : Nat.card {x : D 0 // x.val = i} = 1 := by
    let : Nonempty {x : D 0 // x.val = i} := ⟨⟨⟨i, Set.mem_univ _⟩, rfl⟩⟩
    let : Subsingleton {x : D 0 // x.val = i} :=
      ⟨fun x y => Subtype.ext (Subtype.ext (x.property.trans y.property.symm))⟩
    exact Nat.card_unique
  have embed (i : Fin q × Fin q) :
      qbarComplexEmbedding (T i : Qbar) = (table i.1 i.2 : ℂ) := by
    change qbarComplexEmbedding (table i.1 i.2 : Qbar) = _
    exact map_ratCast qbarComplexEmbedding _
  have pos (i : Fin q × Fin q) : 0 < (qbarComplexEmbedding (T i : Qbar)).re := by
    rw [embed, Complex.ratCast_re]
    exact_mod_cast positive i.1 i.2
  have real (i : Fin q × Fin q) :
      ((qbarComplexEmbedding (T i : Qbar)).re : ℂ) = qbarComplexEmbedding (T i : Qbar) := by
    rw [embed, Complex.ratCast_re, Complex.ofReal_ratCast]
  have closure : (fun i => qbarComplexEmbedding (T i : Qbar)) ∈ P.binaryGraphClosure := by
    rwa [funext embed]
  obtain ⟨G, φ, b, M, B, keep, probe, compat, old, placed, read, ⟨paid⟩⟩ :=
    exists_paidPositiveGridClosureLift P.field R A D SymmetricPlacement NoUnaryPlacement
      id 0 (fun _ => trivial) Subtype.val 1 zero_lt_one fibres Y (fun _ _ _ => rfl)
      (symmetricDomainProductQuery P) T pos real closure
  let U : Fin 0 → Fin q → G.K := Fin.elim0
  have unaries : (fun l x => φ (A l x)) = U := funext fun l => l.elim0
  rw [unaries] at paid
  refine ⟨G, φ, b, M, B, keep 0, probe, compat, (old 0).1, ?_, placed, ?_, ⟨paid⟩⟩
  · rw [(old 0).2]
    trivial
  · intro i j
    apply G.intoQbar.injective
    rw [map_ratCast]
    exact read (⟨i, Set.mem_univ _⟩ : D 0) (⟨j, Set.mem_univ _⟩ : D 0)

end SymPlGH.GHStatement
