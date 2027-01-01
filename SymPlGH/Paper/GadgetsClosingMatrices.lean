module

public import SymPlGH.Paper.GadgetsGluing
public import SymPlGH.FiniteType.Pump

/-!
# The two matrices of a closing

For a tensor `h(a, b, c)` whose first two indices are the pair to be closed, the
*norm matrix* is `N(h)(a, b) = ∑_c |h(a, b, c)|²` and the *Gram matrix of the
closing* is `G(h)(a, a') = ∑_c h(a, a, c) conj (h(a', a', c))`. On the disks of
the library, where the pair to be closed is the last slot of each of the two
words, these are `readB` and `readD`.

* The norm matrix has nonnegative entries with the sum `‖h‖²`; the Gram matrix of
  the closing is positive semidefinite, has the diagonal of the norm matrix, has
  the entry sum `‖cl h‖²`, and is zero if its diagonal is zero
  (`normMatrix_entries`, `gramMatrix_closing`).
* If `h` is the tensor after `j` closings of the values `f`, `g` on twin classes
  of two plane gadgets with `w = m + 1 + j` legs, then `t ^ (2 (w - 1)) N(h)` and
  `t ^ (2 (w - 1)) G(h)` are, under any complex embedding, the values on twin
  classes of plane gadgets with two terminals of degrees `ℓ` and `ℓ (ℓ - 1)`,
  neutral for the period `ℓ` (`IsPeriod.normMatrix_realised`,
  `IsPeriod.gramMatrix_realised`).

The gadgets are built from the glued gadget `Θ` of `GadgetsGluing`: its terminals
are rotated so that the pair to be closed comes first, it is glued to its own
conjugate along all other terminals (four terminals remain), and two pairs of
adjacent terminals are merged, by the copy gathering of the library
(`copyGatherGraph`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.FiniteType
open scoped BigOperators ComplexConjugate Matrix ComplexOrder

/-! ### The two matrices, as linear algebra -/

section Matrices

variable {C : Type} [Fintype C] {m : ℕ}

/-- **A Gram matrix is positive semidefinite.** -/
theorem gram_posSemidef {ι : Type} [Fintype ι] (v : C → ι → ℂ) : (gram v).PosSemidef := by
  have h : gram v = Matrix.of v * (Matrix.of v)ᴴ := by
    ext x y
    simp only [gram, cdot, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rfl
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- **The norm matrix of a closing** (Lemma 7.9 (i)): its entries are nonnegative real
numbers, and their sum is the squared norm of the tensor. -/
theorem normMatrix_entries (X : Disk C (m + 1)) :
    (∀ x y, ∃ r : ℝ, 0 ≤ r ∧ readB X x y = r) ∧ ∑ x, ∑ y, readB X x y = (diskNorm X : ℂ) :=
  ⟨fun x y => ⟨_, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Complex.normSq_nonneg _, readB_apply_real X x y⟩, sum_readB X⟩

/-- **The Gram matrix of a closing** (Lemma 7.9 (ii)): it is positive semidefinite, it
has the diagonal of the norm matrix, the sum of its entries is the squared norm of
the closed tensor, and it is zero if its diagonal is zero. -/
theorem gramMatrix_closing (X : Disk C (m + 1)) :
    (readD X).PosSemidef ∧ (∀ x, readD X x x = readB X x x) ∧
      ∑ x, ∑ x', readD X x x' = (diskNorm (capLast X) : ℂ) ∧
      ((∀ x, readD X x x = 0) → readD X = 0) := by
  refine ⟨?_, fun x => (readB_diag_eq_readD X x).symm, sum_readD X, fun h =>
    readD_eq_zero_of_diag X fun x => (readB_diag_eq_readD X x).trans (h x)⟩
  rw [readD_eq_gram]
  exact gram_posSemidef _

end Matrices

/-! ### Rotations and reflection of the terminals -/

section Rotations

variable {V E : Type}

/-- Moving the last terminal to the front keeps a terminal drawing. -/
theorem rotate_drawing {n : ℕ} (G : MultiGraph (Fin (n + 2) ⊕ V) E)
    (hG : Nonempty (TerminalDrawing G)) :
    Nonempty (TerminalDrawing (reindexTerminals (finRotate (n + 2)) G)) :=
  let ⟨d⟩ := hG
  ⟨TerminalDrawing.ofOrdered d.toOrdered.rotateCut⟩

/-- Moving the final block of terminals to the front keeps a terminal drawing. -/
theorem rotateBlocks_drawing {a b : ℕ} (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (hG : Nonempty (TerminalDrawing G)) :
    Nonempty (TerminalDrawing (reindexTerminals (finAddFlip : Fin (a + b) ≃ Fin (b + a)) G)) :=
  let ⟨d⟩ := hG
  ⟨TerminalDrawing.ofOrdered d.toOrdered.rotateBlocks⟩

/-- Reversing the order of the terminals (the mirror image) keeps a terminal
drawing. -/
theorem reflect_drawing {n : ℕ} (G : MultiGraph (Fin n ⊕ V) E)
    (hG : Nonempty (TerminalDrawing G)) :
    Nonempty (TerminalDrawing (reindexTerminals (Fin.revPerm : Equiv.Perm (Fin n)) G)) :=
  let ⟨d⟩ := hG
  ⟨TerminalDrawing.ofOrdered d.toOrdered.reflectBoundary⟩

/-- Renaming the terminals by an equality of their numbers keeps a terminal
drawing. -/
theorem cast_drawing {n n' : ℕ} (h : n = n') (G : MultiGraph (Fin n ⊕ V) E)
    (hG : Nonempty (TerminalDrawing G)) :
    Nonempty (TerminalDrawing (reindexTerminals (finCongr h) G)) :=
  reindexTerminals_drawing (finCongr h) (fun _ _ lt => lt) G hG

end Rotations

/-! ### Merging a final block of terminals -/

section Merge

variable {a b : ℕ} {V E : Type}

/-- The gadget in which the last `b + 1` terminals are merged into one terminal,
the last one. -/
def mergeGadget (G : MultiGraph (Fin (a + (b + 1)) ⊕ V) E) : MultiGraph (Fin (a + 1) ⊕ V) E :=
  ofLibGraph (copyGatherGraph (toLibGraph G))

theorem mergeGadget_src (G : MultiGraph (Fin (a + (b + 1)) ⊕ V) E) (e : E) :
    (mergeGadget G).src e = copyGatherVertex (G.src e) := rfl

theorem mergeGadget_dst (G : MultiGraph (Fin (a + (b + 1)) ⊕ V) E) (e : E) :
    (mergeGadget G).dst e = copyGatherVertex (G.dst e) := rfl

/-- Merging adjacent final terminals keeps a terminal drawing. -/
theorem mergeGadget_drawing (G : MultiGraph (Fin (a + (b + 1)) ⊕ V) E)
    (hG : Nonempty (TerminalDrawing G)) : Nonempty (TerminalDrawing (mergeGadget G)) :=
  let ⟨d⟩ := hG
  ⟨TerminalDrawing.ofOrdered d.toOrdered.gatherCopyTail⟩

variable [Fintype E]

theorem vertexDegree_mergeGadget_kept (G : MultiGraph (Fin (a + (b + 1)) ⊕ V) E) (i : Fin a) :
    vertexDegree (mergeGadget G) (.inl (Fin.castAdd 1 i)) =
      vertexDegree G (.inl (Fin.castAdd (b + 1) i)) :=
  copyGather_degree_kept (toLibGraph G) i

theorem vertexDegree_mergeGadget_last (G : MultiGraph (Fin (a + (b + 1)) ⊕ V) E) :
    vertexDegree (mergeGadget G) (.inl (Fin.last a)) =
      ∑ j : Fin (b + 1), vertexDegree G (.inl (Fin.natAdd a j)) :=
  copyGather_degree_root (toLibGraph G)

theorem vertexDegree_mergeGadget_inner (G : MultiGraph (Fin (a + (b + 1)) ⊕ V) E) (v : V) :
    vertexDegree (mergeGadget G) (.inr v) = vertexDegree G (.inr v) :=
  copyGather_degree_private (toLibGraph G) v

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M)

open scoped Classical in
/-- Merging terminals restricts the value on twin classes to equal indices at
the merged terminals. -/
theorem classValue_mergeGadget [Fintype V] (G : MultiGraph (Fin (a + (b + 1)) ⊕ V) E)
    (α : Fin (a + 1) → Fin T.order) :
    T.classValue (mergeGadget G) α = T.classValue G (copyGatherPins α) := by
  unfold classValue
  refine Finset.sum_congr rfl fun β _ => ?_
  have h (u : Fin (a + (b + 1)) ⊕ V) :
      Sum.elim α β (copyGatherVertex u) = Sum.elim (copyGatherPins α) β u := by
    rcases u with i | v
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp [copyGatherPins]
      · simp [copyGatherPins]
    · rfl
  simp only [vertexDegree_mergeGadget_inner, mergeGadget_src, mergeGadget_dst, h]

end TwinnedHadamard

end Merge

/-! ### The gadgets of the two matrices -/

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M}

section Construction

variable {m j : ℕ} {V₁ V₂ E₁ E₂ : Type}

/-- The glued gadget with its terminals rotated so that the pair to be closed
comes first: the terminals `1, …, m + 1, (m + 1)', …, 1'` become
`m + 1, (m + 1)', m', …, 1', 1, …, m`. -/
def rotatedGlued (G₁ : MultiGraph (Fin (m + 1 + j) ⊕ V₁) E₁)
    (G₂ : MultiGraph (Fin (m + 1 + j) ⊕ V₂) E₂) (ℓ : ℕ) :
    MultiGraph (Fin (2 + (m + m)) ⊕ (Fin j ⊕ (V₁ ⊕ V₂))) (E₁ ⊕ (Σ _ : E₂, Fin (ℓ - 1))) :=
  reindexTerminals (finCongr (by omega : m + 2 + m = 2 + (m + m)))
    (reindexTerminals (finAddFlip : Fin (m + (m + 2)) ≃ Fin (m + 2 + m))
      (reindexTerminals (finCongr (by omega : m + 1 + (m + 1) = m + (m + 2)))
        (glued G₁ G₂ ℓ)))

/-- The four-terminal gadget: the rotated glued gadget joined to its own
conjugate along all terminals but the first two. Its terminals are `u, u'` and
their partners `ū', ū` in the conjugate copy. -/
def fourGadget (G₁ : MultiGraph (Fin (m + 1 + j) ⊕ V₁) E₁)
    (G₂ : MultiGraph (Fin (m + 1 + j) ⊕ V₂) E₂) (ℓ : ℕ) :=
  seamGadget (rotatedGlued G₁ G₂ ℓ) (conjEdges (rotatedGlued G₁ G₂ ℓ) ℓ)

/-- The gadget of the norm matrix: in the four-terminal gadget `u'` is merged
with `ū'` and `ū` with `u`. -/
def normGadget (G₁ : MultiGraph (Fin (m + 1 + j) ⊕ V₁) E₁)
    (G₂ : MultiGraph (Fin (m + 1 + j) ⊕ V₂) E₂) (ℓ : ℕ) :=
  reindexTerminals (Fin.revPerm : Equiv.Perm (Fin (1 + 1)))
    (mergeGadget (a := 1) (b := 1)
      (reindexTerminals (finRotate (1 + 2))
        (mergeGadget (a := 2) (b := 1)
          (reindexTerminals (finRotate (2 + 2)) (fourGadget G₁ G₂ ℓ)))))

/-- The gadget of the Gram matrix of the closing: in the four-terminal gadget `u`
is merged with `u'` and `ū'` with `ū`. -/
def gramGadget (G₁ : MultiGraph (Fin (m + 1 + j) ⊕ V₁) E₁)
    (G₂ : MultiGraph (Fin (m + 1 + j) ⊕ V₂) E₂) (ℓ : ℕ) :=
  reindexTerminals (Fin.revPerm : Equiv.Perm (Fin (1 + 1)))
    (mergeGadget (a := 1) (b := 1)
      (reindexTerminals (finRotate (1 + 2))
        (mergeGadget (a := 2) (b := 1) (fourGadget G₁ G₂ ℓ))))

variable (G₁ : MultiGraph (Fin (m + 1 + j) ⊕ V₁) E₁) (G₂ : MultiGraph (Fin (m + 1 + j) ⊕ V₂) E₂)

theorem fourGadget_drawing [Finite V₁] [Finite V₂] [Finite E₁] [Finite E₂] (ℓ : ℕ)
    (hG₁ : Nonempty (TerminalDrawing G₁)) (hG₂ : Nonempty (TerminalDrawing G₂)) :
    Nonempty (TerminalDrawing (fourGadget G₁ G₂ ℓ)) := by
  have hΘ : Nonempty (TerminalDrawing (rotatedGlued G₁ G₂ ℓ)) :=
    cast_drawing _ _ (rotateBlocks_drawing _ (cast_drawing _ _
      (seamGadget_drawing _ _ hG₁ (conjEdges_drawing G₂ hG₂ ℓ))))
  exact seamGadget_drawing _ _ hΘ (conjEdges_drawing _ hΘ ℓ)

theorem normGadget_drawing [Finite V₁] [Finite V₂] [Finite E₁] [Finite E₂] (ℓ : ℕ)
    (hG₁ : Nonempty (TerminalDrawing G₁)) (hG₂ : Nonempty (TerminalDrawing G₂)) :
    Nonempty (TerminalDrawing (normGadget G₁ G₂ ℓ)) :=
  reflect_drawing _ (mergeGadget_drawing _ (rotate_drawing _ (mergeGadget_drawing _
    (rotate_drawing _ (fourGadget_drawing G₁ G₂ ℓ hG₁ hG₂)))))

theorem gramGadget_drawing [Finite V₁] [Finite V₂] [Finite E₁] [Finite E₂] (ℓ : ℕ)
    (hG₁ : Nonempty (TerminalDrawing G₁)) (hG₂ : Nonempty (TerminalDrawing G₂)) :
    Nonempty (TerminalDrawing (gramGadget G₁ G₂ ℓ)) :=
  reflect_drawing _ (mergeGadget_drawing _ (rotate_drawing _ (mergeGadget_drawing _
    (fourGadget_drawing G₁ G₂ ℓ hG₁ hG₂))))

/-! #### Degrees -/

theorem finAddFlip_symm_val {a b : ℕ} (x : Fin (b + a)) :
    ((finAddFlip : Fin (a + b) ≃ Fin (b + a)).symm x : ℕ) =
      if (x : ℕ) < b then x + a else x - b := by
  have h := finAddFlip_val ((finAddFlip : Fin (a + b) ≃ Fin (b + a)).symm x)
  rw [Equiv.apply_symm_apply] at h
  have h1 := ((finAddFlip : Fin (a + b) ≃ Fin (b + a)).symm x).isLt
  have h2 := x.isLt
  split_ifs at h ⊢ <;> omega

variable [Fintype E₁] [Fintype E₂]

theorem rotatedGlued_index_zero :
    (finCongr (by omega : m + 1 + (m + 1) = m + (m + 2))).symm
        ((finAddFlip : Fin (m + (m + 2)) ≃ Fin (m + 2 + m)).symm
          ((finCongr (by omega : m + 2 + m = 2 + (m + m))).symm (Fin.castAdd (m + m) (0 : Fin 2)))) =
      Fin.castAdd (m + 1) (Fin.last m) := by
  ext
  simp [finAddFlip_symm_val]

theorem rotatedGlued_index_one :
    (finCongr (by omega : m + 1 + (m + 1) = m + (m + 2))).symm
        ((finAddFlip : Fin (m + (m + 2)) ≃ Fin (m + 2 + m)).symm
          ((finCongr (by omega : m + 2 + m = 2 + (m + m))).symm (Fin.castAdd (m + m) (1 : Fin 2)))) =
      Fin.natAdd (m + 1) (0 : Fin (m + 1)) := by
  ext
  simp [finAddFlip_symm_val]
  omega

theorem vertexDegree_rotatedGlued_zero (ℓ : ℕ) (legs₁ : ∀ i, vertexDegree G₁ (.inl i) = 1) :
    vertexDegree (rotatedGlued G₁ G₂ ℓ) (.inl (Fin.castAdd (m + m) (0 : Fin 2))) = 1 := by
  rw [rotatedGlued, vertexDegree_reindexTerminals_inl, vertexDegree_reindexTerminals_inl,
    vertexDegree_reindexTerminals_inl, rotatedGlued_index_zero, glued,
    vertexDegree_seamGadget_left, legs₁]

theorem vertexDegree_rotatedGlued_one (ℓ : ℕ) (legs₂ : ∀ i, vertexDegree G₂ (.inl i) = 1) :
    vertexDegree (rotatedGlued G₁ G₂ ℓ) (.inl (Fin.castAdd (m + m) (1 : Fin 2))) = ℓ - 1 := by
  rw [rotatedGlued, vertexDegree_reindexTerminals_inl, vertexDegree_reindexTerminals_inl,
    vertexDegree_reindexTerminals_inl, rotatedGlued_index_one, glued,
    vertexDegree_seamGadget_right, vertexDegree_conjEdges, legs₂, mul_one]

/-- The degrees of the four terminals `u, u', ū', ū`: `1`, `ℓ - 1`, `(ℓ - 1) ^ 2`,
`ℓ - 1`. -/
theorem vertexDegree_fourGadget (ℓ : ℕ) (legs₁ : ∀ i, vertexDegree G₁ (.inl i) = 1)
    (legs₂ : ∀ i, vertexDegree G₂ (.inl i) = 1) :
    vertexDegree (fourGadget G₁ G₂ ℓ) (.inl 0) = 1 ∧
      vertexDegree (fourGadget G₁ G₂ ℓ) (.inl 1) = ℓ - 1 ∧
      vertexDegree (fourGadget G₁ G₂ ℓ) (.inl 2) = (ℓ - 1) * (ℓ - 1) ∧
      vertexDegree (fourGadget G₁ G₂ ℓ) (.inl 3) = (ℓ - 1) * 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change vertexDegree (fourGadget G₁ G₂ ℓ) (.inl (Fin.castAdd 2 (0 : Fin 2))) = 1
    rw [fourGadget, vertexDegree_seamGadget_left, vertexDegree_rotatedGlued_zero G₁ G₂ ℓ legs₁]
  · change vertexDegree (fourGadget G₁ G₂ ℓ) (.inl (Fin.castAdd 2 (1 : Fin 2))) = ℓ - 1
    rw [fourGadget, vertexDegree_seamGadget_left, vertexDegree_rotatedGlued_one G₁ G₂ ℓ legs₂]
  · change vertexDegree (fourGadget G₁ G₂ ℓ) (.inl (Fin.natAdd 2 (0 : Fin 2))) = _
    rw [fourGadget, vertexDegree_seamGadget_right, vertexDegree_conjEdges,
      show (0 : Fin 2).rev = 1 from rfl, vertexDegree_rotatedGlued_one G₁ G₂ ℓ legs₂]
  · change vertexDegree (fourGadget G₁ G₂ ℓ) (.inl (Fin.natAdd 2 (1 : Fin 2))) = _
    rw [fourGadget, vertexDegree_seamGadget_right, vertexDegree_conjEdges,
      show (1 : Fin 2).rev = 0 from rfl, vertexDegree_rotatedGlued_zero G₁ G₂ ℓ legs₁]

theorem vertexDegree_normGadget (ℓ : ℕ) :
    vertexDegree (normGadget G₁ G₂ ℓ) (.inl 0) =
        vertexDegree (fourGadget G₁ G₂ ℓ) (.inl 3) + vertexDegree (fourGadget G₁ G₂ ℓ) (.inl 0) ∧
      vertexDegree (normGadget G₁ G₂ ℓ) (.inl 1) =
        vertexDegree (fourGadget G₁ G₂ ℓ) (.inl 1) +
          vertexDegree (fourGadget G₁ G₂ ℓ) (.inl 2) := by
  constructor
  · rw [normGadget, vertexDegree_reindexTerminals_inl,
      show (Fin.revPerm : Equiv.Perm (Fin (1 + 1))).symm 0 = Fin.last 1 from rfl,
      vertexDegree_mergeGadget_last, Fin.sum_univ_two, vertexDegree_reindexTerminals_inl,
      vertexDegree_reindexTerminals_inl,
      show (finRotate (1 + 2)).symm (Fin.natAdd 1 0) = Fin.castAdd 1 (0 : Fin 2) from rfl,
      show (finRotate (1 + 2)).symm (Fin.natAdd 1 1) = Fin.castAdd 1 (1 : Fin 2) from rfl,
      vertexDegree_mergeGadget_kept, vertexDegree_mergeGadget_kept,
      vertexDegree_reindexTerminals_inl, vertexDegree_reindexTerminals_inl]
    rfl
  · rw [normGadget, vertexDegree_reindexTerminals_inl,
      show (Fin.revPerm : Equiv.Perm (Fin (1 + 1))).symm 1 = Fin.castAdd 1 (0 : Fin 1) from rfl,
      vertexDegree_mergeGadget_kept, vertexDegree_reindexTerminals_inl,
      show (finRotate (1 + 2)).symm (Fin.castAdd (1 + 1) (0 : Fin 1)) = Fin.last 2 from rfl,
      vertexDegree_mergeGadget_last, Fin.sum_univ_two, vertexDegree_reindexTerminals_inl,
      vertexDegree_reindexTerminals_inl]
    rfl

theorem vertexDegree_gramGadget (ℓ : ℕ) :
    vertexDegree (gramGadget G₁ G₂ ℓ) (.inl 0) =
        vertexDegree (fourGadget G₁ G₂ ℓ) (.inl 0) + vertexDegree (fourGadget G₁ G₂ ℓ) (.inl 1) ∧
      vertexDegree (gramGadget G₁ G₂ ℓ) (.inl 1) =
        vertexDegree (fourGadget G₁ G₂ ℓ) (.inl 2) +
          vertexDegree (fourGadget G₁ G₂ ℓ) (.inl 3) := by
  constructor
  · rw [gramGadget, vertexDegree_reindexTerminals_inl,
      show (Fin.revPerm : Equiv.Perm (Fin (1 + 1))).symm 0 = Fin.last 1 from rfl,
      vertexDegree_mergeGadget_last, Fin.sum_univ_two, vertexDegree_reindexTerminals_inl,
      vertexDegree_reindexTerminals_inl,
      show (finRotate (1 + 2)).symm (Fin.natAdd 1 0) = Fin.castAdd 1 (0 : Fin 2) from rfl,
      show (finRotate (1 + 2)).symm (Fin.natAdd 1 1) = Fin.castAdd 1 (1 : Fin 2) from rfl,
      vertexDegree_mergeGadget_kept, vertexDegree_mergeGadget_kept]
    rfl
  · rw [gramGadget, vertexDegree_reindexTerminals_inl,
      show (Fin.revPerm : Equiv.Perm (Fin (1 + 1))).symm 1 = Fin.castAdd 1 (0 : Fin 1) from rfl,
      vertexDegree_mergeGadget_kept, vertexDegree_reindexTerminals_inl,
      show (finRotate (1 + 2)).symm (Fin.castAdd (1 + 1) (0 : Fin 1)) = Fin.last 2 from rfl,
      vertexDegree_mergeGadget_last, Fin.sum_univ_two]
    rfl

end Construction

/-! #### Values on twin classes -/

section Values

variable {m j : ℕ} {V₁ V₂ E₁ E₂ : Type} [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂]
  (G₁ : MultiGraph (Fin (m + 1 + j) ⊕ V₁) E₁) (G₂ : MultiGraph (Fin (m + 1 + j) ⊕ V₂) E₂)

open scoped Classical in
theorem IsPeriod.classValue_rotatedGlued {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ)
    (legs₁ : ∀ i, vertexDegree G₁ (.inl i) = 1) (legs₂ : ∀ i, vertexDegree G₂ (.inl i) = 1)
    (a b : Fin m → Fin T.order) (x y : Fin T.order) :
    ι (T.classValue (rotatedGlued G₁ G₂ ℓ) (Fin.append ![x, y] (Fin.append (b ∘ Fin.rev) a))) =
      (T.twinSize : ℂ) ^ j * seamDisk (fun α => ι (T.classValue G₁ α))
        (fun α => ι (T.classValue G₂ α)) (m + 1) j rfl (Fin.snoc a x) (Fin.snoc b y) := by
  rw [rotatedGlued, classValue_reindexTerminals, classValue_reindexTerminals,
    classValue_reindexTerminals, ← hℓ.classValue_glued ι G₁ G₂ (fun i => by
      rw [legs₁, legs₂, mul_one, Nat.add_sub_cancel' hℓ.pos]) (Fin.snoc a x) (Fin.snoc b y)]
  congr 2
  exact diskWord_rotate a x y b

open scoped Classical in
/-- The value on twin classes of the four-terminal gadget at the indices
`x, y, y', x'` of `u, u', ū', ū`. -/
theorem IsPeriod.classValue_fourGadget {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ)
    (legs₁ : ∀ i, vertexDegree G₁ (.inl i) = 1) (legs₂ : ∀ i, vertexDegree G₂ (.inl i) = 1)
    (x y y' x' : Fin T.order) :
    ι (T.classValue (fourGadget G₁ G₂ ℓ) ![x, y, y', x']) =
      (T.twinSize : ℂ) ^ (2 * (m + j)) * ∑ a : Fin m → Fin T.order, ∑ b : Fin m → Fin T.order,
        seamDisk (fun α => ι (T.classValue G₁ α)) (fun α => ι (T.classValue G₂ α)) (m + 1) j rfl
            (Fin.snoc a x) (Fin.snoc b y) *
          conj (seamDisk (fun α => ι (T.classValue G₁ α)) (fun α => ι (T.classValue G₂ α))
            (m + 1) j rfl (Fin.snoc a x') (Fin.snoc b y')) := by
  have neutral : ∀ i : Fin (m + m), ℓ ∣ vertexDegree (rotatedGlued G₁ G₂ ℓ) (.inl (Fin.natAdd 2 i)) +
      vertexDegree (conjEdges (rotatedGlued G₁ G₂ ℓ) ℓ) (.inl (Fin.natAdd 2 i)) := fun i => by
    rw [vertexDegree_conjEdges]
    obtain ⟨k, hk⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by have := hℓ.pos; omega⟩
    exact ⟨vertexDegree (rotatedGlued G₁ G₂ ℓ) (.inl (Fin.natAdd 2 i)), by subst hk; simp; ring⟩
  have e1 : (fun i => (![x, y, y', x'] : Fin (2 + 2) → Fin T.order) (Fin.castAdd 2 i)) = ![x, y] := by
    funext i; fin_cases i <;> rfl
  have e2 : (fun i => (![x, y, y', x'] : Fin (2 + 2) → Fin T.order) (Fin.natAdd 2 i.rev)) =
      ![x', y'] := by
    funext i; fin_cases i <;> rfl
  rw [fourGadget, hℓ.classValue_seamGadget _ _ neutral, e1, e2, map_mul, map_pow, map_natCast,
    map_sum, ← (revAppendEquiv (C := Fin T.order) m).sum_comp (M := ℂ), Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [revAppendEquiv_apply, map_mul, hℓ.classValue_conjEdges ι,
    hℓ.classValue_rotatedGlued G₁ G₂ ι legs₁ legs₂, hℓ.classValue_rotatedGlued G₁ G₂ ι legs₁ legs₂]
  simp only [map_mul, map_pow, map_natCast]
  ring

open scoped Classical in
theorem classValue_normGadget {ℓ : ℕ} (α : Fin 2 → Fin T.order) :
    T.classValue (normGadget G₁ G₂ ℓ) α = T.classValue (fourGadget G₁ G₂ ℓ) ![α 0, α 1, α 1, α 0] := by
  rw [normGadget, classValue_reindexTerminals, classValue_mergeGadget, classValue_reindexTerminals,
    classValue_mergeGadget, classValue_reindexTerminals]
  congr 1
  funext i
  fin_cases i <;> rfl

open scoped Classical in
theorem classValue_gramGadget {ℓ : ℕ} (α : Fin 2 → Fin T.order) :
    T.classValue (gramGadget G₁ G₂ ℓ) α = T.classValue (fourGadget G₁ G₂ ℓ) ![α 0, α 0, α 1, α 1] := by
  rw [gramGadget, classValue_reindexTerminals, classValue_mergeGadget, classValue_reindexTerminals,
    classValue_mergeGadget]
  congr 1
  funext i
  fin_cases i <;> rfl

open scoped Classical in
/-- **The norm matrix of a closing is realised** (Lemma 7.9 (iii), first matrix). Let
`Ψ₁`, `Ψ₂` be plane gadgets with `w = m + 1 + j` legs, `f`, `g` their values on
twin classes, `ℓ` a period, and `h = f_j` the tensor after `j` closings (`seamDisk`,
under a complex embedding `ι`). Then `t ^ (2 (w - 1)) N(h)` is the value on twin
classes of a plane gadget with two terminals, of degrees `ℓ` and `ℓ (ℓ - 1)`, so
both neutral. -/
theorem IsPeriod.normMatrix_realised {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ)
    (hG₁ : Nonempty (TerminalDrawing G₁)) (hG₂ : Nonempty (TerminalDrawing G₂))
    (legs₁ : ∀ i, vertexDegree G₁ (.inl i) = 1) (legs₂ : ∀ i, vertexDegree G₂ (.inl i) = 1) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E),
      Nonempty (TerminalDrawing G) ∧ vertexDegree G (.inl 0) = ℓ ∧
      vertexDegree G (.inl 1) = ℓ * (ℓ - 1) ∧
      ∀ x y : Fin T.order, ι (T.classValue G ![x, y]) = (T.twinSize : ℂ) ^ (2 * (m + j)) *
        readB (seamDisk (fun α => ι (T.classValue G₁ α)) (fun α => ι (T.classValue G₂ α))
          (m + 1) j rfl) x y := by
  obtain ⟨k, hk⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by have := hℓ.pos; omega⟩
  obtain ⟨d0, d1, d2, d3⟩ := vertexDegree_fourGadget G₁ G₂ ℓ legs₁ legs₂
  obtain ⟨n0, n1⟩ := vertexDegree_normGadget G₁ G₂ ℓ
  refine ⟨_, _, inferInstance, inferInstance, normGadget G₁ G₂ ℓ,
    normGadget_drawing G₁ G₂ ℓ hG₁ hG₂, ?_, ?_, fun x y => ?_⟩
  · rw [n0, d3, d0, hk]; simp
  · rw [n1, d1, d2, hk]; simp; ring
  · rw [classValue_normGadget, hℓ.classValue_fourGadget G₁ G₂ ι legs₁ legs₂]
    rfl

open scoped Classical in
/-- **The Gram matrix of a closing is realised** (Lemma 7.9 (iii), second matrix): in the
setting of `IsPeriod.normMatrix_realised`, `t ^ (2 (w - 1)) G(h)` is the value on
twin classes of a plane gadget with two terminals, of degrees `ℓ` and
`ℓ (ℓ - 1)`. -/
theorem IsPeriod.gramMatrix_realised {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ)
    (hG₁ : Nonempty (TerminalDrawing G₁)) (hG₂ : Nonempty (TerminalDrawing G₂))
    (legs₁ : ∀ i, vertexDegree G₁ (.inl i) = 1) (legs₂ : ∀ i, vertexDegree G₂ (.inl i) = 1) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E),
      Nonempty (TerminalDrawing G) ∧ vertexDegree G (.inl 0) = ℓ ∧
      vertexDegree G (.inl 1) = ℓ * (ℓ - 1) ∧
      ∀ x x' : Fin T.order, ι (T.classValue G ![x, x']) = (T.twinSize : ℂ) ^ (2 * (m + j)) *
        readD (seamDisk (fun α => ι (T.classValue G₁ α)) (fun α => ι (T.classValue G₂ α))
          (m + 1) j rfl) x x' := by
  obtain ⟨k, hk⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by have := hℓ.pos; omega⟩
  obtain ⟨d0, d1, d2, d3⟩ := vertexDegree_fourGadget G₁ G₂ ℓ legs₁ legs₂
  obtain ⟨n0, n1⟩ := vertexDegree_gramGadget G₁ G₂ ℓ
  refine ⟨_, _, inferInstance, inferInstance, gramGadget G₁ G₂ ℓ,
    gramGadget_drawing G₁ G₂ ℓ hG₁ hG₂, ?_, ?_, fun x x' => ?_⟩
  · rw [n0, d0, d1, hk]; simp; ring
  · rw [n1, d2, d3, hk]; simp; ring
  · rw [classValue_gramGadget, hℓ.classValue_fourGadget G₁ G₂ ι legs₁ legs₂]
    rfl

end Values

end TwinnedHadamard

end SymPlGH.Paper
