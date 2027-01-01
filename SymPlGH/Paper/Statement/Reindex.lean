module

public import SymPlGH.Paper.Statement.Defs

/-!
# Finite type is unchanged by renumbering the colours

A bijection of the colours carries gadget values to gadget values by
renumbering the colourings of the terminals, and the identification of
repeated terminals commutes with it. So the lines spanned at a boundary
correspond one to one.
-/

@[expose] public section

namespace SymPlGH.Paper

section Renumber

variable {K D D' : Type} [Field K] (e : D' ≃ D)

/-- Renumbering the colourings of `n` slots along a bijection of the colours. -/
def renumber (n : ℕ) : (Fin n → D') ≃ (Fin n → D) := (Equiv.refl (Fin n)).arrowCongr e

theorem renumber_apply (n : ℕ) (x : Fin n → D') : renumber e n x = e ∘ x := rfl

/-- A function of the colourings, read through the renumbering, as a linear
bijection. -/
def renumberLin (n : ℕ) : ((Fin n → D) → K) ≃ₗ[K] ((Fin n → D') → K) :=
  LinearEquiv.funCongrLeft K K (renumber e n)

theorem renumberLin_apply (n : ℕ) (T : (Fin n → D) → K) :
    renumberLin (K := K) e n T = fun x => T (e ∘ x) := rfl

open scoped Classical in
/-- The identification of repeated terminals commutes with renumbering the
colours. -/
theorem identifyTerminals_renumber [Fintype D] [Fintype D'] {n m : ℕ} (occ : Fin n → Fin m)
    (T : (Fin m → D) → K) :
    identifyTerminals occ (renumberLin e m T) = renumberLin e n (identifyTerminals occ T) := by
  funext x
  simp only [identifyTerminals, renumberLin_apply]
  refine Fintype.sum_equiv (renumber e m) _ _ fun y => ?_
  simp only [renumber_apply, Function.comp_apply]
  congr 1
  exact Finset.prod_congr rfl fun i _ => if_congr e.apply_eq_iff_eq.symm rfl rfl

/-- Renumbering the colours carries the lines spanned by a set of functions
one to one onto the lines spanned by its renumbered image. -/
theorem lines_finite_renumber [Fintype D] [Fintype D'] {n m : ℕ} (occ : Fin n → Fin m)
    (S : Set ((Fin m → D) → K)) :
    ((fun T => Submodule.span K {T}) ''
        (identifyTerminals occ '' (renumberLin e m '' S))).Finite ↔
      ((fun T => Submodule.span K {T}) '' (identifyTerminals occ '' S)).Finite := by
  have himg : (fun T => Submodule.span K {T}) ''
        (identifyTerminals occ '' (renumberLin e m '' S)) =
      Submodule.map (renumberLin (K := K) e n).toLinearMap ''
        ((fun T => Submodule.span K {T}) '' (identifyTerminals occ '' S)) := by
    simp only [Set.image_image, identifyTerminals_renumber, Submodule.map_span, Set.image_singleton]
    rfl
  rw [himg, Set.finite_image_iff]
  exact (Submodule.map_injective_of_injective (renumberLin e n).injective).injOn

end Renumber

open scoped Classical in
open PlanarCounting.Statement in
/-- A gadget's value for the renumbered matrix is its value for the matrix at
the renumbered colouring. -/
theorem gadgetValue_submatrix {K C C' : Type} [Field K] [Fintype C] [Fintype C']
    (M : Matrix C C K) (e : C' ≃ C) {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) :
    gadgetValue (M.submatrix e e) G = renumberLin e n (gadgetValue M G) := by
  funext x
  simp only [gadgetValue, renumberLin_apply]
  refine Fintype.sum_equiv ((Equiv.refl V).arrowCongr e) _ _ fun σ => ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : ∀ v, e (Sum.elim x σ v) = Sum.elim (e ∘ x) ((Equiv.refl V).arrowCongr e σ) v := by
    rintro (v | v) <;> rfl
  simp only [Matrix.submatrix_apply, h]

/-- Finite type is unchanged by renumbering the colours. -/
theorem finiteType_submatrix {K C C' : Type} [Field K] [Fintype C] [Fintype C']
    (M : Matrix C C K) (e : C' ≃ C) : FiniteType (M.submatrix e e) ↔ FiniteType M := by
  have hS : ∀ m, gadgetValues (M.submatrix e e) m = renumberLin e m '' gadgetValues M m := by
    intro m
    ext f
    simp only [gadgetValues, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨V, E, _, _, G, hG, rfl⟩
      exact ⟨_, ⟨V, E, _, _, G, hG, rfl⟩, (gadgetValue_submatrix M e G).symm⟩
    · rintro ⟨_, ⟨V, E, _, _, G, hG, rfl⟩, rfl⟩
      exact ⟨V, E, _, _, G, hG, (gadgetValue_submatrix M e G).symm⟩
  simp only [FiniteType, hS, lines_finite_renumber]

/-- The shore of a colour is unchanged by renumbering the colours of each
shore. -/
theorem shore_sumCongr {L R L' R' : Type} (eL : L' ≃ L) (eR : R' ≃ R) (c : L' ⊕ R') :
    shore (Equiv.sumCongr eL eR c) = shore c := by
  rcases c with c | c <;> rfl

/-- The table of a renumbered block is the table of the block at the
renumbered colours. -/
theorem blockTable_submatrix {K L R L' R' : Type} [Zero K] (B : Matrix L R K) (eL : L' ≃ L)
    (eR : R' ≃ R) (a b : L' ⊕ R') :
    blockTable (B.submatrix eL eR) a b =
      blockTable B (Equiv.sumCongr eL eR a) (Equiv.sumCongr eL eR b) := by
  rcases a with a | a <;> rcases b with b | b <;> rfl

open scoped Classical in
open PlanarCounting.Statement in
/-- A gadget's value for the renumbered block is its value for the block at the
renumbered colouring. -/
theorem blockGadgetValue_submatrix {K L R L' R' : Type} [Field K] [Fintype L] [Fintype R]
    [Fintype L'] [Fintype R'] (B : Matrix L R K) (eL : L' ≃ L) (eR : R' ≃ R) {n : ℕ}
    {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (sort : Fin n ⊕ V → Fin 2) :
    blockGadgetValue (B.submatrix eL eR) G sort =
      renumberLin (Equiv.sumCongr eL eR) n (blockGadgetValue B G sort) := by
  funext x
  simp only [blockGadgetValue, renumberLin_apply]
  refine Fintype.sum_equiv (Equiv.subtypeEquiv ((Equiv.refl _).arrowCongr (Equiv.sumCongr eL eR))
    fun f => forall_congr' fun v => by
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq,
        Equiv.refl_symm, shore_sumCongr]) _ _ fun f => ?_
  simp only [Equiv.subtypeEquiv_apply, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
    id_eq, Equiv.refl_symm, blockTable_submatrix]
  congr 1
  exact Finset.prod_congr rfl fun i _ =>
    if_congr (Equiv.sumCongr eL eR).apply_eq_iff_eq.symm rfl rfl

/-- Finite type of a bipartite block is unchanged by renumbering the colours
of each shore. -/
theorem finiteTypeBlock_submatrix {K L R L' R' : Type} [Field K] [Fintype L] [Fintype R]
    [Fintype L'] [Fintype R'] (B : Matrix L R K) (eL : L' ≃ L) (eR : R' ≃ R) :
    FiniteTypeBlock (B.submatrix eL eR) ↔ FiniteTypeBlock B := by
  have hS : ∀ (m : ℕ) (word : Fin m → Fin 2), blockGadgetValues (B.submatrix eL eR) word =
      renumberLin (Equiv.sumCongr eL eR) m '' blockGadgetValues B word := by
    intro m word
    ext f
    simp only [blockGadgetValues, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨V, E, _, _, G, hG, sort, rfl⟩
      exact ⟨_, ⟨V, E, _, _, G, hG, sort, rfl⟩, (blockGadgetValue_submatrix B eL eR G _).symm⟩
    · rintro ⟨_, ⟨V, E, _, _, G, hG, sort, rfl⟩, rfl⟩
      exact ⟨V, E, _, _, G, hG, sort, (blockGadgetValue_submatrix B eL eR G _).symm⟩
  simp only [FiniteTypeBlock, hS, lines_finite_renumber]

end SymPlGH.Paper
