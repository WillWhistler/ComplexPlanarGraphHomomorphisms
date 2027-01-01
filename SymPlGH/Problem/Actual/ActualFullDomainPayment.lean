module

public import SymPlGH.Problem.Paid.PaidActualGridGadget

/-!
# Paying actual two-terminal graphs on one full domain

The identity projection has singleton fibres. The same template
substitution and exact scalar normalization therefore work with
the original physical colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases

variable {Q W : Type} {q b u d n : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

/-- If the tag domain is full, every label allows the pair `(tag, tag)`, and `A` is a planar binary
    graph value of the labelled tables, then the matrix family can be extended by two new matrices,
    the last equal to `A`, with both new rules allowing only `(tag, tag)`, so that a domain product
    query still exists. -/
theorem exists_paidActualFullDomainBinaryGadget
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (dom : Fin d → Set (Fin q)) (B : Fin b → Fin d → Fin d → Prop) (T : Fin u → Fin d → Prop)
    (labels : Fin n → Fin b) (tag : Fin d) (full : dom tag = Set.univ)
    (placed : ∀ l, B (labels l) tag tag) (A : Matrix (Fin q) (Fin q) F.K)
    (actual : PlanarBinaryGraphValue (Set.range (M ∘ labels)) A)
    (access : DomainProductQuery F.planarHomBasis M U (fun _ => 1) dom B T qbits wbits oracle) :
    ∃ N : Fin (b + 1 + 1) → Matrix (Fin q) (Fin q) F.K,
      let policy (x y : Fin d) := x = tag ∧ y = tag
      let rules := appendOne (appendOne B policy) policy
      (∀ i, N ((i.castAdd 1).castAdd 1) = M i) ∧
      N (Fin.last (b+1)) = A ∧
      Nonempty (DomainProductQuery F.planarHomBasis N U (fun _ => 1) dom rules T qbits wbits oracle) := by
  have fibres (i : Fin q) : Nat.card {x : dom tag // x.val = i} = 1 := by
    let : Nonempty {x : dom tag // x.val = i} := ⟨⟨⟨i, full.symm ▸ Set.mem_univ _⟩, rfl⟩⟩
    let : Subsingleton {x : dom tag // x.val = i} :=
      ⟨fun x y => Subtype.ext (Subtype.ext (x.property.trans y.property.symm))⟩
    exact Nat.card_unique
  obtain ⟨N, retained, read, paid⟩ := TwoSorted.exists_paidActualGridGadget
    F M U dom B T labels tag placed Subtype.val 1 zero_lt_one fibres (M ∘ labels)
    (fun _ _ _ => rfl) access A actual
  refine ⟨N, retained, ?_, paid⟩
  ext i j
  exact read ⟨i, full.symm ▸ Set.mem_univ _⟩ ⟨j, full.symm ▸ Set.mem_univ _⟩

end SymPlGH
