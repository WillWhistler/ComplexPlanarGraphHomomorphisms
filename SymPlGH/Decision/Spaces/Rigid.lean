module

public import SymPlGH.Decision.Spaces.Ordinary

/-!
# Right duals of words in an ordinary reading

See Section 43 (the completion is rigid when the letters have
duals with both cups in the category) and Lemma 43.1 (ordinary cups). The cup and cap
of a word are nested from the letter cups and caps (`coev_mem`, `ev_mem`);
the snake equations hold coordinatewise (`snake_right`, `snake_left`). The
right adjoint mate of a morphism is its transpose (`read_rightAdjointMate`), so
mates commute with the adjoint (`adjoint_rightAdjointMate`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory
open scoped Matrix Kronecker
open OrderedCoordinateMatrix Word

variable {n : ℕ} {G : Word Bool → Word Bool → Type}
  {t : ∀ {X Y : Word Bool}, G X Y → Mat (fun _ => n) X Y}

local notation "I[" X "]" => Index (fun _ : Bool => n) X
local notation "σ" => Word.dualEquiv n

/-- The matrix of the mate of a map is the transposed matrix conjugated by the cups. -/
theorem mate_matrix {IX JX IY JY : Type*} [Fintype IX] [Fintype JX] [Fintype IY] [Fintype JY]
    [DecidableEq IX] [DecidableEq JX] [DecidableEq IY] [DecidableEq JY]
    (σX : IX ≃ JX) (σY : IY ≃ JY) (f : Matrix IY IX ℂ) :
    ((((ofEquiv (Equiv.uniqueProd JX Unit) * (evM σY ⊗ₖ (1 : Matrix JX JX ℂ))) *
        ofEquiv (Equiv.prodAssoc JY IY JX).symm) *
          ((1 : Matrix JY JY ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix JX JX ℂ)))) *
        ((1 : Matrix JY JY ℂ) ⊗ₖ coevM σX)) * ofEquiv (Equiv.prodUnique JY Unit).symm =
      Matrix.of fun a b => f (σY.symm b) (σX.symm a) := by
  rw [ofEquiv_mul, mul_ofEquiv, mul_ofEquiv]
  ext a b
  simp [Matrix.mul_apply, Fintype.sum_prod_type, evM, coevM, Matrix.one_apply, ite_and,
    ← Equiv.symm_apply_eq]

/-- The cup of every word is generated. -/
theorem coev_mem : ∀ W : Word Bool, coevM (σ W) ∈ (ordinary n G t).homSpan .empty (.tensor W (dual W))
  | .empty => by
    have e : coevM (σ .empty) = ofEquiv (Equiv.prodUnique Unit Unit).symm := by
      ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
      rfl
    rw [e]
    exact (ordinary n G t).ofEquiv_mem_symm ((ordinary n G t).unitR_mem .empty)
  | .letter b => (ordinary n G t).read_mem (.gen (Std.coev b))
  | .tensor X Y => by
    have hX := coev_mem X
    have hY := coev_mem Y
    let π : (I[X] × I[dual X]) × (I[Y] × I[dual Y]) ≃ (I[X] × I[Y]) × (I[dual Y] × I[dual X]) :=
      (((Equiv.prodAssoc _ _ _).trans
        ((Equiv.refl I[X]).prodCongr (Equiv.prodComm I[dual X] (I[Y] × I[dual Y])))).trans
        ((Equiv.refl I[X]).prodCongr (Equiv.prodAssoc I[Y] I[dual Y] I[dual X]))).trans
        (Equiv.prodAssoc I[X] I[Y] (I[dual Y] × I[dual X])).symm
    have hπ : ofEquiv π ∈ (ordinary n G t).homSpan (.tensor (.tensor X (dual X)) (.tensor Y (dual Y)))
        (.tensor (.tensor X Y) (.tensor (dual Y) (dual X))) :=
      (ordinary n G t).ofEquiv_mem_trans ((ordinary n G t).ofEquiv_mem_trans ((ordinary n G t).ofEquiv_mem_trans ((ordinary n G t).assoc_mem _ _ _)
        ((ordinary n G t).ofEquiv_mem_prod ((ordinary n G t).ofEquiv_refl_mem _) (Alphabet.flip_mem ordinary_flips _ _)))
        ((ordinary n G t).ofEquiv_mem_prod ((ordinary n G t).ofEquiv_refl_mem _) ((ordinary n G t).assoc_mem _ _ _)))
        ((ordinary n G t).ofEquiv_mem_symm ((ordinary n G t).assoc_mem _ _ _))
    have hU : ofEquiv (Equiv.prodUnique Unit Unit).symm ∈ (ordinary n G t).homSpan .empty (.tensor .empty .empty) :=
      (ordinary n G t).ofEquiv_mem_symm ((ordinary n G t).unitR_mem .empty)
    have e : coevM (σ (.tensor X Y)) =
        ofEquiv π * ((coevM (σ X) ⊗ₖ coevM (σ Y)) * ofEquiv (Equiv.prodUnique Unit Unit).symm) := by
      rw [ofEquiv_mul, mul_ofEquiv]
      ext ⟨⟨x, y⟩, ⟨y', x'⟩⟩ ⟨⟩
      change (if (σ Y y, σ X x) = (y', x') then (1 : ℂ) else 0) =
        (if σ X x = x' then 1 else 0) * (if σ Y y = y' then 1 else 0)
      by_cases h₁ : σ X x = x' <;> by_cases h₂ : σ Y y = y' <;> simp [h₁, h₂]
    rw [e]
    exact (ordinary n G t).comp_mem ((ordinary n G t).comp_mem hU ((ordinary n G t).tensor_mem hX hY)) hπ

/-- The cap of every word is generated. -/
theorem ev_mem : ∀ W : Word Bool, evM (σ W) ∈ (ordinary n G t).homSpan (.tensor (dual W) W) .empty
  | .empty => by
    have e : evM (σ .empty) = ofEquiv (Equiv.prodUnique Unit Unit) := by
      ext ⟨⟩ ⟨⟨⟩, ⟨⟩⟩
      rfl
    rw [e]
    exact (ordinary n G t).unitR_mem .empty
  | .letter b => (ordinary n G t).read_mem (.gen (Std.ev b))
  | .tensor X Y => by
    have hX := ev_mem X
    have hY := ev_mem Y
    let π : (I[dual Y] × I[dual X]) × (I[X] × I[Y]) ≃ (I[dual Y] × I[Y]) × (I[dual X] × I[X]) :=
      (((Equiv.prodAssoc _ _ _).trans
        ((Equiv.refl I[dual Y]).prodCongr (Equiv.prodAssoc I[dual X] I[X] I[Y]).symm)).trans
        ((Equiv.refl I[dual Y]).prodCongr (Equiv.prodComm (I[dual X] × I[X]) I[Y]))).trans
        (Equiv.prodAssoc I[dual Y] I[Y] (I[dual X] × I[X])).symm
    have hπ : ofEquiv π ∈ (ordinary n G t).homSpan (.tensor (.tensor (dual Y) (dual X)) (.tensor X Y))
        (.tensor (.tensor (dual Y) Y) (.tensor (dual X) X)) :=
      (ordinary n G t).ofEquiv_mem_trans ((ordinary n G t).ofEquiv_mem_trans ((ordinary n G t).ofEquiv_mem_trans ((ordinary n G t).assoc_mem _ _ _)
        ((ordinary n G t).ofEquiv_mem_prod ((ordinary n G t).ofEquiv_refl_mem _) ((ordinary n G t).ofEquiv_mem_symm ((ordinary n G t).assoc_mem _ _ _))))
        ((ordinary n G t).ofEquiv_mem_prod ((ordinary n G t).ofEquiv_refl_mem _) (Alphabet.flip_mem ordinary_flips _ _)))
        ((ordinary n G t).ofEquiv_mem_symm ((ordinary n G t).assoc_mem _ _ _))
    have hU : ofEquiv (Equiv.prodUnique Unit Unit) ∈ (ordinary n G t).homSpan (.tensor .empty .empty) .empty :=
      (ordinary n G t).unitR_mem .empty
    have e : evM (σ (.tensor X Y)) =
        ofEquiv (Equiv.prodUnique Unit Unit) * ((evM (σ Y) ⊗ₖ evM (σ X)) * ofEquiv π) := by
      rw [ofEquiv_mul, mul_ofEquiv]
      ext ⟨⟩ ⟨⟨y', x'⟩, ⟨x, y⟩⟩
      change (if (y', x') = (σ Y y, σ X x) then (1 : ℂ) else 0) =
        (if y' = σ Y y then 1 else 0) * (if x' = σ X x then 1 else 0)
      by_cases h₁ : y' = σ Y y <;> by_cases h₂ : x' = σ X x <;> simp [h₁, h₂]
    rw [e]
    exact (ordinary n G t).comp_mem ((ordinary n G t).comp_mem hπ ((ordinary n G t).tensor_mem hY hX)) hU

namespace Obj

/-- The cup and cap of a word and its dual. -/
@[instance_reducible]
def wordPairing (W : Word Bool) : ExactPairing (⟨W⟩ : Obj (ordinary n G t)) ⟨dual W⟩ where
  coevaluation' := ofMem (coevM (σ W)) (coev_mem W)
  evaluation' := ofMem (evM (σ W)) (ev_mem W)
  coevaluation_evaluation' := by
    apply read_injective
    change ((evM (σ W) ⊗ₖ (1 : Matrix I[dual W] I[dual W] ℂ)) *
        (ofEquiv (Equiv.prodAssoc I[dual W] I[W] I[dual W]))ᴴ) *
          ((1 : Matrix I[dual W] I[dual W] ℂ) ⊗ₖ coevM (σ W)) =
      (ofEquiv (Equiv.uniqueProd I[dual W] Unit))ᴴ * ofEquiv (Equiv.prodUnique I[dual W] Unit)
    rw [ofEquiv_adj, ofEquiv_adj]
    exact snake_right (σ W)
  evaluation_coevaluation' := by
    apply read_injective
    change (((1 : Matrix I[W] I[W] ℂ) ⊗ₖ evM (σ W)) *
        ofEquiv (Equiv.prodAssoc I[W] I[dual W] I[W])) *
          (coevM (σ W) ⊗ₖ (1 : Matrix I[W] I[W] ℂ)) =
      (ofEquiv (Equiv.prodUnique I[W] Unit))ᴴ * ofEquiv (Equiv.uniqueProd I[W] Unit)
    rw [ofEquiv_adj]
    exact snake_left (σ W)

/-- **Rigidity** (Lemma 43.1): every word has a right dual. -/
instance rightRigid : RightRigidCategory (Obj (ordinary n G t)) where
  rightDual X := { rightDual := ⟨dual X.word⟩, exact := wordPairing X.word }

/-- The right mate is the transpose in the paired coordinates. -/
theorem read_rightAdjointMate {X Y : Obj (ordinary n G t)} (f : X ⟶ Y) :
    read (fᘁ) = Matrix.of fun a b => read f ((σ Y.word).symm b) ((σ X.word).symm a) := by
  have h := mate_matrix (σ X.word) (σ Y.word) (read f)
  rw [← h]
  rw [← ofEquiv_adj, ← ofEquiv_adj]
  rfl

/-- Mates commute with the adjoint. -/
theorem adjoint_rightAdjointMate {X Y : Obj (ordinary n G t)} (f : X ⟶ Y) :
    adjoint (fᘁ) = (adjoint f)ᘁ := by
  apply read_injective
  rw [read_adjoint, read_rightAdjointMate, read_rightAdjointMate, read_adjoint]
  ext a b
  rfl

end Obj

end SymPlGH.Decision.Spaces
