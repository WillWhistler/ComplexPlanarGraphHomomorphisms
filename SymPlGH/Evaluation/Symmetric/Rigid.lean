module

public import SymPlGH.Decision.Spaces.Rigid

/-!
# Right duals of the generated maps from duals of letters

See Section 15 (the fine cups are native trace cups) and Section 43 (the completion is rigid when the letters have
duals with both cups in the
category). Every letter `a` has a dual letter `ā` with a bijection of coordinates `σ_a`, and
the native cup `Σ e_i ⊗ σ_a e_i` and cap are generated (`LetterDuals`). The dual of a word is
the reversed word of duals; its cup is nested: the cup of `Y` is inserted between the legs of
the cup of `X`, so only rebracketings are used and no flip of letters is needed (`coev_mem'`,
`ev_mem'`). The cup and cap of every word are the native ones, so the snake equations hold
coordinatewise and the generated maps are right rigid (`Obj.rigidOfLetterDuals`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory
open scoped Matrix Kronecker
open OrderedCoordinateMatrix Word

variable {L : Type} (F : Alphabet L)

local notation "I[" X "]" => Index F.dim X

section Nested

variable {IX IY JX JY : Type} [Fintype IX] [Fintype IY] [Fintype JX] [Fintype JY]
  [DecidableEq IX] [DecidableEq IY] [DecidableEq JX] [DecidableEq JY]

/-- The cup of a product word is the cup of the first factor with the cup of the second
inserted between its legs. -/
theorem nested_coev (σX : IX ≃ JX) (σY : IY ≃ JY) :
    coevM ((Equiv.prodComm IX IY).trans (σY.prodCongr σX)) =
      ofEquiv (((Equiv.refl IX).prodCongr (Equiv.prodAssoc IY JY JX)).trans
        (Equiv.prodAssoc IX IY (JY × JX)).symm) *
      (((1 : Matrix IX IX ℂ) ⊗ₖ ((coevM σY ⊗ₖ (1 : Matrix JX JX ℂ)) *
        ofEquiv (Equiv.uniqueProd JX Unit).symm)) * coevM σX) := by
  have hN : ∀ (r : (IY × JY) × JX) (b : JX),
      ((coevM σY ⊗ₖ (1 : Matrix JX JX ℂ)) * ofEquiv (Equiv.uniqueProd JX Unit).symm) r b =
        (if σY r.1.1 = r.1.2 then 1 else 0) * (if r.2 = b then 1 else 0) := by
    intro r b
    rw [mul_ofEquiv]
    rfl
  rw [ofEquiv_mul]
  ext ⟨⟨x, y⟩, ⟨y', x'⟩⟩ u
  change _ = (((1 : Matrix IX IX ℂ) ⊗ₖ ((coevM σY ⊗ₖ (1 : Matrix JX JX ℂ)) *
        ofEquiv (Equiv.uniqueProd JX Unit).symm)) * coevM σX) (x, ((y, y'), x')) u
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x, Finset.sum_eq_single (σX x)]
  · rw [Matrix.kroneckerMap_apply, hN]
    simp only [coevM, Matrix.of_apply, Matrix.one_apply_eq, one_mul, Equiv.trans_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq]
    by_cases h1 : σY y = y' <;> by_cases h2 : σX x = x' <;>
      simp [h1, h2, show (x' = σX x) ↔ (σX x = x') from eq_comm]
  · intro b _ hb
    simp [coevM, hb.symm]
  · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [Matrix.kroneckerMap_apply, ha.symm]
  · simp

/-- The cap of a product word is the cap of the inner pair followed by the cap of the outer
pair. -/
theorem nested_ev (σX : IX ≃ JX) (σY : IY ≃ JY) :
    evM ((Equiv.prodComm IX IY).trans (σY.prodCongr σX)) =
      (evM σY * ((1 : Matrix JY JY ℂ) ⊗ₖ
          (ofEquiv (Equiv.uniqueProd IY Unit) * (evM σX ⊗ₖ (1 : Matrix IY IY ℂ))))) *
        ofEquiv ((Equiv.prodAssoc JY JX (IX × IY)).trans
          ((Equiv.refl JY).prodCongr (Equiv.prodAssoc JX IX IY).symm)) := by
  have hK : ∀ (b : IY) (c : (JX × IX) × IY),
      (ofEquiv (Equiv.uniqueProd IY Unit) * (evM σX ⊗ₖ (1 : Matrix IY IY ℂ))) b c =
        (if c.1.1 = σX c.1.2 then 1 else 0) * (if b = c.2 then 1 else 0) := by
    intro b c
    rw [ofEquiv_mul]
    rfl
  rw [mul_ofEquiv]
  ext u ⟨⟨y', x'⟩, ⟨x, y⟩⟩
  change _ = (evM σY * ((1 : Matrix JY JY ℂ) ⊗ₖ
          (ofEquiv (Equiv.uniqueProd IY Unit) * (evM σX ⊗ₖ (1 : Matrix IY IY ℂ))))) u (y', ((x', x), y))
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y', Finset.sum_eq_single y]
  · rw [Matrix.kroneckerMap_apply, hK]
    simp only [evM, Matrix.of_apply, Matrix.one_apply_eq, one_mul, Equiv.trans_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq]
    by_cases h1 : y' = σY y <;> by_cases h2 : x' = σX x <;> simp [h1, h2]
  · intro b _ hb
    simp [Matrix.kroneckerMap_apply, hK, hb]
  · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [Matrix.kroneckerMap_apply, ha]
  · simp

end Nested

/-- **Native duals of letters**: a dual letter with a bijection of coordinates whose native cup
and cap are generated. -/
structure LetterDuals where
  dual : L → L
  pair : ∀ a, Fin (F.dim a) ≃ Fin (F.dim (dual a))
  coev_mem : ∀ a, coevM (pair a) ∈ F.homSpan .empty (.tensor (.letter a) (.letter (dual a)))
  ev_mem : ∀ a, evM (pair a) ∈ F.homSpan (.tensor (.letter (dual a)) (.letter a)) .empty

namespace LetterDuals

variable {F} (D : LetterDuals F)

/-- The dual of a word: the reversed word of dual letters. -/
def word : Word L → Word L
  | .empty => .empty
  | .letter a => .letter (D.dual a)
  | .tensor X Y => .tensor (word Y) (word X)

/-- The coordinates of a word and of its dual. -/
def equiv : ∀ W : Word L, I[W] ≃ I[D.word W]
  | .empty => Equiv.refl Unit
  | .letter a => D.pair a
  | .tensor X Y => (Equiv.prodComm _ _).trans ((equiv Y).prodCongr (equiv X))

/-- The cup of every word is generated. -/
theorem coev_mem' : ∀ W : Word L, coevM (D.equiv W) ∈ F.homSpan .empty (.tensor W (D.word W))
  | .empty => by
    have e : coevM (D.equiv .empty) = ofEquiv (Equiv.prodUnique Unit Unit).symm := by
      ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
      rfl
    rw [e]
    exact F.ofEquiv_mem_symm (F.unitR_mem .empty)
  | .letter a => D.coev_mem a
  | .tensor X Y => by
    have hX := coev_mem' X
    have hY := coev_mem' Y
    -- insert the cup of `Y` between the legs of the cup of `X`
    let π : I[X] × ((I[Y] × I[D.word Y]) × I[D.word X]) ≃ (I[X] × I[Y]) × (I[D.word Y] × I[D.word X]) :=
      ((Equiv.refl I[X]).prodCongr (Equiv.prodAssoc _ _ _)).trans (Equiv.prodAssoc _ _ _).symm
    have hπ : ofEquiv π ∈ F.homSpan (.tensor X (.tensor (.tensor Y (D.word Y)) (D.word X)))
        (.tensor (.tensor X Y) (.tensor (D.word Y) (D.word X))) :=
      F.ofEquiv_mem_trans (F.ofEquiv_mem_prod (F.ofEquiv_refl_mem _) (F.assoc_mem _ _ _))
        (F.ofEquiv_mem_symm (F.assoc_mem _ _ _))
    have hUnit : ofEquiv (Equiv.uniqueProd I[D.word X] Unit).symm ∈
        F.homSpan (D.word X) (.tensor .empty (D.word X)) :=
      F.ofEquiv_mem_symm (F.unitL_mem _)
    have inner : (coevM (D.equiv Y) ⊗ₖ (1 : Matrix I[D.word X] I[D.word X] ℂ)) *
        ofEquiv (Equiv.uniqueProd I[D.word X] Unit).symm ∈
          F.homSpan (D.word X) (.tensor (.tensor Y (D.word Y)) (D.word X)) :=
      F.comp_mem hUnit (F.tensor_mem hY (F.one_mem _))
    have e : coevM (D.equiv (.tensor X Y)) =
        ofEquiv π * (((1 : Matrix I[X] I[X] ℂ) ⊗ₖ ((coevM (D.equiv Y) ⊗ₖ
          (1 : Matrix I[D.word X] I[D.word X] ℂ)) * ofEquiv (Equiv.uniqueProd I[D.word X] Unit).symm)) *
            coevM (D.equiv X)) := by
      exact nested_coev (D.equiv X) (D.equiv Y)
    rw [e]
    exact F.comp_mem (F.comp_mem hX (F.tensor_mem (F.one_mem _) inner)) hπ

/-- The cap of every word is generated. -/
theorem ev_mem' : ∀ W : Word L, evM (D.equiv W) ∈ F.homSpan (.tensor (D.word W) W) .empty
  | .empty => by
    have e : evM (D.equiv .empty) = ofEquiv (Equiv.prodUnique Unit Unit) := by
      ext ⟨⟩ ⟨⟨⟩, ⟨⟩⟩
      rfl
    rw [e]
    exact F.unitR_mem .empty
  | .letter a => D.ev_mem a
  | .tensor X Y => by
    have hX := ev_mem' X
    have hY := ev_mem' Y
    -- contract the inner pair `Ȳ ⊗ Y` first, then the outer pair `X̄ ⊗ X`
    let π : (I[D.word Y] × I[D.word X]) × (I[X] × I[Y]) ≃ I[D.word Y] × ((I[D.word X] × I[X]) × I[Y]) :=
      (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
    have hπ : ofEquiv π ∈ F.homSpan (.tensor (.tensor (D.word Y) (D.word X)) (.tensor X Y))
        (.tensor (D.word Y) (.tensor (.tensor (D.word X) X) Y)) :=
      F.ofEquiv_mem_trans (F.assoc_mem _ _ _)
        (F.ofEquiv_mem_prod (F.ofEquiv_refl_mem _) (F.ofEquiv_mem_symm (F.assoc_mem _ _ _)))
    have hUnit : ofEquiv (Equiv.uniqueProd I[Y] Unit) ∈ F.homSpan (.tensor .empty Y) Y := F.unitL_mem _
    have inner : ofEquiv (Equiv.uniqueProd I[Y] Unit) * (evM (D.equiv X) ⊗ₖ (1 : Matrix I[Y] I[Y] ℂ)) ∈
        F.homSpan (.tensor (.tensor (D.word X) X) Y) Y :=
      F.comp_mem (F.tensor_mem hX (F.one_mem _)) hUnit
    have e : evM (D.equiv (.tensor X Y)) =
        (evM (D.equiv Y) * ((1 : Matrix I[D.word Y] I[D.word Y] ℂ) ⊗ₖ
          (ofEquiv (Equiv.uniqueProd I[Y] Unit) * (evM (D.equiv X) ⊗ₖ (1 : Matrix I[Y] I[Y] ℂ))))) *
            ofEquiv π := by
      exact nested_ev (D.equiv X) (D.equiv Y)
    rw [e]
    exact F.comp_mem hπ (F.comp_mem (F.tensor_mem (F.one_mem _) inner) hY)

end LetterDuals

namespace Obj

variable {F}

/-- The native cup and cap of a word and its dual. -/
@[instance_reducible]
def letterPairing (D : LetterDuals F) (W : Word L) : ExactPairing (⟨W⟩ : Obj F) ⟨D.word W⟩ where
  coevaluation' := ofMem (coevM (D.equiv W)) (D.coev_mem' W)
  evaluation' := ofMem (evM (D.equiv W)) (D.ev_mem' W)
  coevaluation_evaluation' := by
    apply read_injective
    change ((evM (D.equiv W) ⊗ₖ (1 : Matrix I[D.word W] I[D.word W] ℂ)) *
        (ofEquiv (Equiv.prodAssoc I[D.word W] I[W] I[D.word W]))ᴴ) *
          ((1 : Matrix I[D.word W] I[D.word W] ℂ) ⊗ₖ coevM (D.equiv W)) =
      (ofEquiv (Equiv.uniqueProd I[D.word W] Unit))ᴴ * ofEquiv (Equiv.prodUnique I[D.word W] Unit)
    rw [ofEquiv_adj, ofEquiv_adj]
    exact snake_right (D.equiv W)
  evaluation_coevaluation' := by
    apply read_injective
    change (((1 : Matrix I[W] I[W] ℂ) ⊗ₖ evM (D.equiv W)) *
        ofEquiv (Equiv.prodAssoc I[W] I[D.word W] I[W])) *
          (coevM (D.equiv W) ⊗ₖ (1 : Matrix I[W] I[W] ℂ)) =
      (ofEquiv (Equiv.prodUnique I[W] Unit))ᴴ * ofEquiv (Equiv.uniqueProd I[W] Unit)
    rw [ofEquiv_adj]
    exact snake_left (D.equiv W)

/-- **Rigidity from native duals of letters.** -/
@[instance_reducible]
def rigidOfLetterDuals (D : LetterDuals F) : RightRigidCategory (Obj F) where
  rightDual X := { rightDual := ⟨D.word X.word⟩, exact := letterPairing D X.word }

end Obj

end SymPlGH.Decision.Spaces
