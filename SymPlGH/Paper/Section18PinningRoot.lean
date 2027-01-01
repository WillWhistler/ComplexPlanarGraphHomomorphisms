module

public import SymPlGH.Paper.FormHardnessRestrict
public import SymPlGH.Paper.FormHardnessPinning
public import SymPlGH.Problem.SymmetricUnaryPayment

/-!
# Lemma 18.6 for the matrix itself

The list consisting of `M` alone, on one domain of all colours, is insertable for `PlGH(M)`
(`ownLabels`): a typed plane graph over it is a plane graph, read after erasing its full-colour
tags. With it, the forms of Lemma 18.6 over a list give the first two assertions of the lemma for
`M` itself.

* `ownLabels`: the insertable list of `M`.
* `pinning_at_one_root`: **Lemma 18.6**, first and second assertions: for a partition of the
  colours between whose parts `M` vanishes, the value of a connected plane graph with all colours
  in one part, and for any fixed set of colours the sum of the rooted value of a plane graph over
  the colours of the set, each computed by a costed finite query of `PlGH(M)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.PinningRoot

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Rectangular
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open SymPlGH.Reduction.Exact SymPlGH.Paper.FormHardness SymPlGH.Paper.FormHardness.Pinning

variable {q : ℕ} (P : Presentation q)

/-- **The insertable list of `M`**: the single binary `M` on the domain of all colours, paid by
one query of `PlGH(M)` per graph. -/
def ownLabels : PaidLabels P P.field (symmetricFullDomain q) :=
  ⟨1, fun _ => P.interaction.table, SymmetricPlacement, 0, Fin.elim0, NoUnaryPlacement,
    symmetricDomainProductQuery P⟩

/-- **Lemma 18.6, the first two assertions.** Let `M` (presented by `P`) vanish between different
parts of a partition `block` of the colours. For every part `β`, the value of a connected plane
graph with the colours of all its vertices in `β` (the value for the restriction of `M` to `β`) is
computed in polynomial time with an oracle for `PlGH(M)`. More generally, for every fixed set `C`
of colours, the sum over the colours of `C` of the value of a plane graph with its vertex `0`
rooted at that colour is. -/
theorem pinning_at_one_root {ι : Type} (block : Fin q → ι)
    (vanish : ∀ x y, block x ≠ block y → P.interaction.table x y = 0) :
    (∀ β : ι, Nonempty (StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding
        (ConnectedInput SymmetricPlacement NoUnaryPlacement))
      publicInputBits.toFinEncoding (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g // ConnectedInput SymmetricPlacement NoUnaryPlacement g} =>
        totalEvaluation (fun _ : Fin 1 => P.interaction.table)
          (extendedUnaries (Fin.elim0 : Fin 0 → Fin q → P.field.K)
            (fun s => symmetricFullDomain q s ∩ {x | block x = β})) (fun _ => 1) g.val)
      (value P))) ∧
    (∀ C : Set (Fin q), Nonempty (StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding
        (PinInput SymmetricPlacement NoUnaryPlacement))
      publicInputBits.toFinEncoding (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g // PinInput SymmetricPlacement NoUnaryPlacement g} =>
        rootedSum (fun _ : Fin 1 => P.interaction.table) (Fin.elim0 : Fin 0 → Fin q → P.field.K)
          (symmetricFullDomain q) C g.val)
      (value P))) := by
  refine ⟨fun β => ⟨(ownLabels P).restrictConnected {x | block x = β} ?_⟩,
    fun C => ⟨(ownLabels P).pin C⟩⟩
  intro i s t _ x _ y _ nonzero
  have same : block x = block y := by
    by_contra different
    exact nonzero (vanish x y different)
  show block x = β ↔ block y = β
  rw [same]

end SymPlGH.Paper.PinningRoot
