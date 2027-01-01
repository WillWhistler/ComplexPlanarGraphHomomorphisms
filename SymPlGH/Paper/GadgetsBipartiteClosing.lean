module

public import SymPlGH.Paper.GadgetsBipartiteGluing

/-!
# The two matrices of a closing are realised: the bipartite kind

For a twinned Hadamard block and two plane gadgets with sides and `w = m + 1 + j`
legs (left terminals of degree one), let `h` be the tensor after `j` closings of
their values on twin classes with sides. Then `t ^ (2 (w - 1)) N(h)` and
`t ^ (2 (w - 1)) G(h)`, the norm matrix and the Gram matrix of the closing, are,
under any complex embedding, the values on twin classes of plane gadgets with two
left terminals of degrees `ℓ` and `ℓ (ℓ - 1)` (`IsPeriod.sidedNormMatrix_realised`,
`IsPeriod.sidedGramMatrix_realised`); `t` is the number of colours of a left twin
class. The gadgets are those of `GadgetsClosingMatrices` (`rotatedGlued`,
`fourGadget`, `normGadget`, `gramGadget`), with their drawings and degrees; only
the evaluation differs. The linear algebra of the two matrices (Lemma 7.9 (i), (ii)) does
not depend on the kind (`normMatrix_entries`, `gramMatrix_closing`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.FiniteType
open scoped BigOperators ComplexConjugate

namespace TwinnedHadamardBlock

variable {l r : ℕ} {B : Fin l → Fin r → Qbar} {T : TwinnedHadamardBlock B}

variable (T) in
open scoped Classical in
/-- Merging terminals restricts the value on twin classes to equal indices at
the merged terminals. -/
theorem sidedClassValue_mergeGadget {a b : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin (a + (b + 1)) ⊕ V) E) (s : V → Fin 2) (α : Fin (a + 1) → Fin T.order) :
    T.sidedClassValue (mergeGadget G) (Sum.elim (leftWord (a + 1)) s) α =
      T.sidedClassValue G (Sum.elim (leftWord (a + (b + 1))) s) (copyGatherPins α) := by
  unfold sidedClassValue
  refine Finset.sum_congr rfl fun β _ => ?_
  have h (u : Fin (a + (b + 1)) ⊕ V) :
      Sum.elim α β (copyGatherVertex u) = Sum.elim (copyGatherPins α) β u := by
    rcases u with i | v
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp [copyGatherPins]
      · simp [copyGatherPins]
    · rfl
  have hs (u : Fin (a + (b + 1)) ⊕ V) :
      Sum.elim (leftWord (a + 1)) s (copyGatherVertex u) = Sum.elim (leftWord (a + (b + 1))) s u := by
    rcases u with i | v <;> rfl
  simp only [vertexDegree_mergeGadget_inner, mergeGadget_src, mergeGadget_dst, h, hs, Sum.elim_inr]

section Values

variable {m j : ℕ} {V₁ V₂ E₁ E₂ : Type} [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂]
  (G₁ : MultiGraph (Fin (m + 1 + j) ⊕ V₁) E₁) (G₂ : MultiGraph (Fin (m + 1 + j) ⊕ V₂) E₂)
  (s₁ : V₁ → Fin 2) (s₂ : V₂ → Fin 2)

/-- The sides of the inner vertices of the glued gadget: the closed vertices on
the left. -/
abbrev gluedSides : Fin j ⊕ (V₁ ⊕ V₂) → Fin 2 := Sum.elim (leftWord j) (Sum.elim s₁ s₂)

/-- The sides of the inner vertices of the four-terminal gadget. -/
abbrev fourSides : Fin (m + m) ⊕ ((Fin j ⊕ (V₁ ⊕ V₂)) ⊕ (Fin j ⊕ (V₁ ⊕ V₂))) → Fin 2 :=
  Sum.elim (leftWord (m + m)) (Sum.elim (gluedSides (j := j) s₁ s₂) (gluedSides s₁ s₂))

open scoped Classical in
theorem IsPeriod.sidedClassValue_rotatedGlued {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ)
    (legs₁ : ∀ i, vertexDegree G₁ (.inl i) = 1) (legs₂ : ∀ i, vertexDegree G₂ (.inl i) = 1)
    (a b : Fin m → Fin T.order) (x y : Fin T.order) :
    ι (T.sidedClassValue (TwinnedHadamard.rotatedGlued G₁ G₂ ℓ)
        (Sum.elim (leftWord (2 + (m + m))) (gluedSides s₁ s₂))
        (Fin.append ![x, y] (Fin.append (b ∘ Fin.rev) a))) =
      (T.rowSize : ℂ) ^ j *
        seamDisk (fun α => ι (T.sidedClassValue G₁ (Sum.elim (leftWord (m + 1 + j)) s₁) α))
          (fun α => ι (T.sidedClassValue G₂ (Sum.elim (leftWord (m + 1 + j)) s₂) α))
          (m + 1) j rfl (Fin.snoc a x) (Fin.snoc b y) := by
  rw [TwinnedHadamard.rotatedGlued, sidedClassValue_reindexTerminals,
    sidedClassValue_reindexTerminals, sidedClassValue_reindexTerminals,
    ← hℓ.sidedClassValue_glued ι G₁ G₂ s₁ s₂ (fun i => by
      rw [legs₁, legs₂, mul_one, Nat.add_sub_cancel' hℓ.pos]) (Fin.snoc a x) (Fin.snoc b y)]
  refine congrArg (fun p => ι (T.sidedClassValue _ _ p)) ?_
  exact diskWord_rotate a x y b

open scoped Classical in
/-- The value on twin classes of the four-terminal gadget at the indices
`x, y, y', x'` of `u, u', ū', ū`. -/
theorem IsPeriod.sidedClassValue_fourGadget {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ)
    (legs₁ : ∀ i, vertexDegree G₁ (.inl i) = 1) (legs₂ : ∀ i, vertexDegree G₂ (.inl i) = 1)
    (x y y' x' : Fin T.order) :
    ι (T.sidedClassValue (TwinnedHadamard.fourGadget G₁ G₂ ℓ)
        (Sum.elim (leftWord (2 + 2)) (fourSides s₁ s₂)) ![x, y, y', x']) =
      (T.rowSize : ℂ) ^ (2 * (m + j)) * ∑ a : Fin m → Fin T.order, ∑ b : Fin m → Fin T.order,
        seamDisk (fun α => ι (T.sidedClassValue G₁ (Sum.elim (leftWord (m + 1 + j)) s₁) α))
            (fun α => ι (T.sidedClassValue G₂ (Sum.elim (leftWord (m + 1 + j)) s₂) α))
            (m + 1) j rfl (Fin.snoc a x) (Fin.snoc b y) *
          conj (seamDisk (fun α => ι (T.sidedClassValue G₁ (Sum.elim (leftWord (m + 1 + j)) s₁) α))
            (fun α => ι (T.sidedClassValue G₂ (Sum.elim (leftWord (m + 1 + j)) s₂) α))
            (m + 1) j rfl (Fin.snoc a x') (Fin.snoc b y')) := by
  have neutral : ∀ i : Fin (m + m),
      ℓ ∣ vertexDegree (TwinnedHadamard.rotatedGlued G₁ G₂ ℓ) (.inl (Fin.natAdd 2 i)) +
        vertexDegree (conjEdges (TwinnedHadamard.rotatedGlued G₁ G₂ ℓ) ℓ)
          (.inl (Fin.natAdd 2 i)) := fun i => by
    rw [vertexDegree_conjEdges]
    obtain ⟨k, hk⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by have := hℓ.pos; omega⟩
    exact ⟨vertexDegree (TwinnedHadamard.rotatedGlued G₁ G₂ ℓ) (.inl (Fin.natAdd 2 i)),
      by subst hk; simp; ring⟩
  have e1 : (fun i => (![x, y, y', x'] : Fin (2 + 2) → Fin T.order) (Fin.castAdd 2 i)) =
      ![x, y] := by
    funext i; fin_cases i <;> rfl
  have e2 : (fun i => (![x, y, y', x'] : Fin (2 + 2) → Fin T.order) (Fin.natAdd 2 i.rev)) =
      ![x', y'] := by
    funext i; fin_cases i <;> rfl
  rw [TwinnedHadamard.fourGadget, hℓ.sidedClassValue_seamGadget _ _ _ _ neutral, e1, e2, map_mul,
    map_pow, map_natCast, map_sum, ← (revAppendEquiv (C := Fin T.order) m).sum_comp (M := ℂ),
    Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [revAppendEquiv_apply, map_mul, hℓ.sidedClassValue_conjEdges ι,
    hℓ.sidedClassValue_rotatedGlued G₁ G₂ s₁ s₂ ι legs₁ legs₂,
    hℓ.sidedClassValue_rotatedGlued G₁ G₂ s₁ s₂ ι legs₁ legs₂]
  simp only [map_mul, map_pow, map_natCast]
  ring

open scoped Classical in
theorem sidedClassValue_normGadget {ℓ : ℕ} (α : Fin 2 → Fin T.order) :
    T.sidedClassValue (TwinnedHadamard.normGadget G₁ G₂ ℓ)
        (Sum.elim (leftWord (1 + 1)) (fourSides s₁ s₂)) α =
      T.sidedClassValue (TwinnedHadamard.fourGadget G₁ G₂ ℓ)
        (Sum.elim (leftWord (2 + 2)) (fourSides s₁ s₂)) ![α 0, α 1, α 1, α 0] := by
  rw [TwinnedHadamard.normGadget, sidedClassValue_reindexTerminals, sidedClassValue_mergeGadget,
    sidedClassValue_reindexTerminals, sidedClassValue_mergeGadget,
    sidedClassValue_reindexTerminals]
  refine congrArg (T.sidedClassValue _ _) ?_
  funext i
  fin_cases i <;> rfl

open scoped Classical in
theorem sidedClassValue_gramGadget {ℓ : ℕ} (α : Fin 2 → Fin T.order) :
    T.sidedClassValue (TwinnedHadamard.gramGadget G₁ G₂ ℓ)
        (Sum.elim (leftWord (1 + 1)) (fourSides s₁ s₂)) α =
      T.sidedClassValue (TwinnedHadamard.fourGadget G₁ G₂ ℓ)
        (Sum.elim (leftWord (2 + 2)) (fourSides s₁ s₂)) ![α 0, α 0, α 1, α 1] := by
  rw [TwinnedHadamard.gramGadget, sidedClassValue_reindexTerminals, sidedClassValue_mergeGadget,
    sidedClassValue_reindexTerminals, sidedClassValue_mergeGadget]
  refine congrArg (T.sidedClassValue _ _) ?_
  funext i
  fin_cases i <;> rfl

open scoped Classical in
/-- **The norm matrix of a closing is realised, bipartite kind** (Lemma 7.9 (iii), first
matrix). Let `Ψ₁`, `Ψ₂` be plane gadgets of a twinned Hadamard block with sides
`s₁`, `s₂` at their inner vertices and `w = m + 1 + j` legs on the left, `f`, `g`
their values on twin classes, `ℓ` a period, and `h = f_j` the tensor after `j`
closings (`seamDisk`, under a complex embedding `ι`). Then `t ^ (2 (w - 1)) N(h)`
is the value on twin classes of a plane gadget with sides and two left terminals,
of degrees `ℓ` and `ℓ (ℓ - 1)`, so both neutral. -/
theorem IsPeriod.sidedNormMatrix_realised {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ)
    (hG₁ : Nonempty (TerminalDrawing G₁)) (hG₂ : Nonempty (TerminalDrawing G₂))
    (legs₁ : ∀ i, vertexDegree G₁ (.inl i) = 1) (legs₂ : ∀ i, vertexDegree G₂ (.inl i) = 1) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E)
      (sort : V → Fin 2),
      Nonempty (TerminalDrawing G) ∧ vertexDegree G (.inl 0) = ℓ ∧
      vertexDegree G (.inl 1) = ℓ * (ℓ - 1) ∧
      ∀ x y : Fin T.order, ι (T.sidedClassValue G (Sum.elim (leftWord 2) sort) ![x, y]) =
        (T.rowSize : ℂ) ^ (2 * (m + j)) *
          readB (seamDisk (fun α => ι (T.sidedClassValue G₁ (Sum.elim (leftWord (m + 1 + j)) s₁) α))
            (fun α => ι (T.sidedClassValue G₂ (Sum.elim (leftWord (m + 1 + j)) s₂) α))
            (m + 1) j rfl) x y := by
  obtain ⟨k, hk⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by have := hℓ.pos; omega⟩
  obtain ⟨d0, d1, d2, d3⟩ := TwinnedHadamard.vertexDegree_fourGadget G₁ G₂ ℓ legs₁ legs₂
  obtain ⟨n0, n1⟩ := TwinnedHadamard.vertexDegree_normGadget G₁ G₂ ℓ
  refine ⟨_, _, inferInstance, inferInstance, TwinnedHadamard.normGadget G₁ G₂ ℓ,
    fourSides s₁ s₂, TwinnedHadamard.normGadget_drawing G₁ G₂ ℓ hG₁ hG₂, ?_, ?_,
    fun x y => ?_⟩
  · rw [n0, d3, d0, hk]; simp
  · rw [n1, d1, d2, hk]; simp; ring
  · have h := sidedClassValue_normGadget G₁ G₂ s₁ s₂ (ℓ := ℓ) (T := T) ![x, y]
    refine (congrArg ι h).trans ?_
    exact hℓ.sidedClassValue_fourGadget G₁ G₂ s₁ s₂ ι legs₁ legs₂ x y y x

open scoped Classical in
/-- **The Gram matrix of a closing is realised, bipartite kind** (Lemma 7.9 (iii),
second matrix): in the setting of `IsPeriod.sidedNormMatrix_realised`,
`t ^ (2 (w - 1)) G(h)` is the value on twin classes of a plane gadget with sides
and two left terminals, of degrees `ℓ` and `ℓ (ℓ - 1)`. -/
theorem IsPeriod.sidedGramMatrix_realised {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ)
    (hG₁ : Nonempty (TerminalDrawing G₁)) (hG₂ : Nonempty (TerminalDrawing G₂))
    (legs₁ : ∀ i, vertexDegree G₁ (.inl i) = 1) (legs₂ : ∀ i, vertexDegree G₂ (.inl i) = 1) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E)
      (sort : V → Fin 2),
      Nonempty (TerminalDrawing G) ∧ vertexDegree G (.inl 0) = ℓ ∧
      vertexDegree G (.inl 1) = ℓ * (ℓ - 1) ∧
      ∀ x x' : Fin T.order, ι (T.sidedClassValue G (Sum.elim (leftWord 2) sort) ![x, x']) =
        (T.rowSize : ℂ) ^ (2 * (m + j)) *
          readD (seamDisk (fun α => ι (T.sidedClassValue G₁ (Sum.elim (leftWord (m + 1 + j)) s₁) α))
            (fun α => ι (T.sidedClassValue G₂ (Sum.elim (leftWord (m + 1 + j)) s₂) α))
            (m + 1) j rfl) x x' := by
  obtain ⟨k, hk⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by have := hℓ.pos; omega⟩
  obtain ⟨d0, d1, d2, d3⟩ := TwinnedHadamard.vertexDegree_fourGadget G₁ G₂ ℓ legs₁ legs₂
  obtain ⟨n0, n1⟩ := TwinnedHadamard.vertexDegree_gramGadget G₁ G₂ ℓ
  refine ⟨_, _, inferInstance, inferInstance, TwinnedHadamard.gramGadget G₁ G₂ ℓ,
    fourSides s₁ s₂, TwinnedHadamard.gramGadget_drawing G₁ G₂ ℓ hG₁ hG₂, ?_, ?_,
    fun x x' => ?_⟩
  · rw [n0, d0, d1, hk]; simp; ring
  · rw [n1, d2, d3, hk]; simp; ring
  · have h := sidedClassValue_gramGadget G₁ G₂ s₁ s₂ (ℓ := ℓ) (T := T) ![x, x']
    refine (congrArg ι h).trans ?_
    exact hℓ.sidedClassValue_fourGadget G₁ G₂ s₁ s₂ ι legs₁ legs₂ x x x' x'

end Values

end TwinnedHadamardBlock

end SymPlGH.Paper
