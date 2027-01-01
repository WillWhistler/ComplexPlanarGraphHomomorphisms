module

public import SymPlGH.Paper.PartsPrinted
public import SymPlGH.Paper.GadgetsBipartiteClosing

/-!
# Lemma 7.9 in full

`lemma_7_9_printed_full` states Lemma 7.9 for a twinned Hadamard matrix of either kind: (i) and
(ii) for every disk, and (iii) in the nonbipartite kind and in the bipartite kind (plane gadgets with
sides, their legs on the left, values on twin classes with sides).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PartsPrinted

section ClosingFull

open PlanarCounting.Statement SymPlGH.FiniteType SymPlGH.Paper SymPlGH.Paper.TwinnedHadamard
open scoped BigOperators ComplexConjugate Matrix ComplexOrder

open scoped Classical in
/-- **Lemma 7.9 (the two matrices of a closing)**, in full, in either kind. For a tensor
`h(a, b, c)` (a disk whose last slots are the pair to be closed): (i) the entries of the norm
matrix `N(h)` are nonnegative and their sum is `‖h‖²`; (ii) the Gram matrix `G(h)` of the closing
is positive semidefinite, has the diagonal of `N(h)`, has the entry sum `‖cl h‖²`, and is zero if
its diagonal is zero; (iii) if `h = f_j` for the values `f`, `g` on twin classes of two plane
gadgets with `w = m + 1 + j` legs, then `t ^ (2 (w - 1)) N(h)` and `t ^ (2 (w - 1)) G(h)` are the
values on twin classes of plane gadgets with two terminals, of degrees `ℓ` and `ℓ (ℓ - 1)`,
neutral for the period `ℓ`; in the bipartite kind the gadgets have sides, all legs and both
terminals on the left, and `t` is the number of colours of a left twin class. -/
theorem lemma_7_9_printed_full :
    -- (i) and (ii)
    (∀ {C : Type} [Fintype C] {m : ℕ} (X : Disk C (m + 1)),
      ((∀ x y, ∃ r : ℝ, 0 ≤ r ∧ readB X x y = r) ∧ ∑ x, ∑ y, readB X x y = (diskNorm X : ℂ)) ∧
      ((readD X).PosSemidef ∧ (∀ x, readD X x x = readB X x x) ∧
        ∑ x, ∑ x', readD X x x' = (diskNorm (capLast X) : ℂ) ∧
        ((∀ x, readD X x x = 0) → readD X = 0))) ∧
    -- (iii), nonbipartite
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M} {m j : ℕ} {V₁ V₂ E₁ E₂ : Type}
      [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂]
      (G₁ : MultiGraph (Fin (m + 1 + j) ⊕ V₁) E₁) (G₂ : MultiGraph (Fin (m + 1 + j) ⊕ V₂) E₂)
      {ℓ : ℕ} (_hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ)
      (_hG₁ : Nonempty (TerminalDrawing G₁)) (_hG₂ : Nonempty (TerminalDrawing G₂))
      (_legs₁ : ∀ i, vertexDegree G₁ (.inl i) = 1) (_legs₂ : ∀ i, vertexDegree G₂ (.inl i) = 1),
      (∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E),
        Nonempty (TerminalDrawing G) ∧ vertexDegree G (.inl 0) = ℓ ∧
        vertexDegree G (.inl 1) = ℓ * (ℓ - 1) ∧
        ∀ x y : Fin T.order, ι (T.classValue G ![x, y]) = (T.twinSize : ℂ) ^ (2 * (m + j)) *
          readB (seamDisk (fun α => ι (T.classValue G₁ α)) (fun α => ι (T.classValue G₂ α))
            (m + 1) j rfl) x y) ∧
      (∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E),
        Nonempty (TerminalDrawing G) ∧ vertexDegree G (.inl 0) = ℓ ∧
        vertexDegree G (.inl 1) = ℓ * (ℓ - 1) ∧
        ∀ x x' : Fin T.order, ι (T.classValue G ![x, x']) = (T.twinSize : ℂ) ^ (2 * (m + j)) *
          readD (seamDisk (fun α => ι (T.classValue G₁ α)) (fun α => ι (T.classValue G₂ α))
            (m + 1) j rfl) x x')) ∧
    -- (iii), bipartite
    (∀ {l r : ℕ} {B : Fin l → Fin r → Qbar} {T : TwinnedHadamardBlock B} {m j : ℕ}
      {V₁ V₂ E₁ E₂ : Type} [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂]
      (G₁ : MultiGraph (Fin (m + 1 + j) ⊕ V₁) E₁) (G₂ : MultiGraph (Fin (m + 1 + j) ⊕ V₂) E₂)
      (s₁ : V₁ → Fin 2) (s₂ : V₂ → Fin 2)
      {ℓ : ℕ} (_hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ)
      (_hG₁ : Nonempty (TerminalDrawing G₁)) (_hG₂ : Nonempty (TerminalDrawing G₂))
      (_legs₁ : ∀ i, vertexDegree G₁ (.inl i) = 1) (_legs₂ : ∀ i, vertexDegree G₂ (.inl i) = 1),
      (∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E)
        (sort : V → Fin 2),
        Nonempty (TerminalDrawing G) ∧ vertexDegree G (.inl 0) = ℓ ∧
        vertexDegree G (.inl 1) = ℓ * (ℓ - 1) ∧
        ∀ x y : Fin T.order, ι (T.sidedClassValue G (Sum.elim (leftWord 2) sort) ![x, y]) =
          (T.rowSize : ℂ) ^ (2 * (m + j)) *
            readB (seamDisk
              (fun α => ι (T.sidedClassValue G₁ (Sum.elim (leftWord (m + 1 + j)) s₁) α))
              (fun α => ι (T.sidedClassValue G₂ (Sum.elim (leftWord (m + 1 + j)) s₂) α))
              (m + 1) j rfl) x y) ∧
      (∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E)
        (sort : V → Fin 2),
        Nonempty (TerminalDrawing G) ∧ vertexDegree G (.inl 0) = ℓ ∧
        vertexDegree G (.inl 1) = ℓ * (ℓ - 1) ∧
        ∀ x x' : Fin T.order, ι (T.sidedClassValue G (Sum.elim (leftWord 2) sort) ![x, x']) =
          (T.rowSize : ℂ) ^ (2 * (m + j)) *
            readD (seamDisk
              (fun α => ι (T.sidedClassValue G₁ (Sum.elim (leftWord (m + 1 + j)) s₁) α))
              (fun α => ι (T.sidedClassValue G₂ (Sum.elim (leftWord (m + 1 + j)) s₂) α))
              (m + 1) j rfl) x x')) :=
  ⟨lemma_7_9_printed_core.1, lemma_7_9_printed_core.2,
    fun G₁ G₂ s₁ s₂ _ hℓ ι hG₁ hG₂ legs₁ legs₂ =>
      ⟨TwinnedHadamardBlock.IsPeriod.sidedNormMatrix_realised G₁ G₂ s₁ s₂ hℓ ι hG₁ hG₂ legs₁ legs₂,
        TwinnedHadamardBlock.IsPeriod.sidedGramMatrix_realised G₁ G₂ s₁ s₂ hℓ ι hG₁ hG₂ legs₁
          legs₂⟩⟩

/-- **Lemma 7.9 (the two matrices of a closing).** The printed statement: `lemma_7_9_printed_full`. -/
alias lemma_7_9_printed := lemma_7_9_printed_full

end ClosingFull

end SymPlGH.Paper.PartsPrinted
