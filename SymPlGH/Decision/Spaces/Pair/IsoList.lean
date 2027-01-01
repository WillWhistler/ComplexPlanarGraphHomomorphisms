module

public import SymPlGH.Literature.CompactOpeningDaggerKaroubi
public import SymPlGH.Tensor.Symmetry.DirectSum
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Isometric columns of maps

Lemma 43.2 (isometries `e_{ij} : R_i R_j → ⊕ R_k B`) and Lemma 43.6 (`e` is chosen by the remainder
hypothesis; all comparisons are isometries, Section 44). An *isometric
column* on an object `A` is a finite list of maps `A ⟶ T t` into members of a family with
`∑ p p* = 1` (`IsoColumn`). Columns are built from single isometries (`IsoColumn.single`),
orthogonal decompositions (`IsoColumn.ofDecomp`), refinement of each entry by a column on
its target (`IsoColumn.bind`) and tensor products (`IsoColumn.tensor`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.Tensor.Symmetry

universe u v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] (d : MonoidalDagger K)

/-- A list of maps into a family whose range projections add to the identity. -/
def IsoColumn {τ : Type*} {T : τ → K} {A : K} (l : List (Σ t, A ⟶ T t)) : Prop :=
  (l.map fun p => p.2 ≫ d.adjoint p.2).sum = 𝟙 A

variable {d}

/-- Composition distributes over a list sum on the left factor. -/
theorem list_sum_comp' {A B Z : K} {ι : Type*} (l : List ι) (f : ι → (A ⟶ B)) (g : B ⟶ Z) :
    (l.map f).sum ≫ g = (l.map fun i => f i ≫ g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Preadditive.add_comp, ih]

/-- Composition distributes over a list sum on the right factor. -/
theorem comp_list_sum' {A B Z : K} {ι : Type*} (l : List ι) (f : A ⟶ B) (g : ι → (B ⟶ Z)) :
    f ≫ (l.map g).sum = (l.map fun i => f ≫ g i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Preadditive.comp_add, ih]

/-- The sum over a `flatMap` is the sum of the sums over the parts. -/
theorem sum_map_flatMap {ι ι' M : Type*} [AddCommMonoid M] (l : List ι) (g : ι → List ι')
    (f : ι' → M) : ((l.flatMap g).map f).sum = (l.map fun i => ((g i).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- The tensor product distributes over list sums in the right factor. -/
theorem tensor_list_sum' {A B A' B' : K} {ι : Type*} (f : A ⟶ B) (l : List ι) (g : ι → (A' ⟶ B')) :
    f ⊗ₘ (l.map g).sum = (l.map fun i => f ⊗ₘ g i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [MonoidalPreadditive.tensor_add, ih]

/-- The tensor product distributes over list sums in the left factor. -/
theorem list_sum_tensor' {A B A' B' : K} {ι : Type*} (l : List ι) (f : ι → (A ⟶ B)) (g : A' ⟶ B') :
    (l.map f).sum ⊗ₘ g = (l.map fun i => f i ⊗ₘ g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [MonoidalPreadditive.add_tensor, ih]

/-- A single isometry is an isometric column. -/
theorem IsoColumn.single {τ : Type*} {T : τ → K} {A : K} (t : τ) (u : A ⟶ T t)
    (hu : u ≫ d.adjoint u = 𝟙 A) : IsoColumn d [(⟨t, u⟩ : Σ t, A ⟶ T t)] := by
  simp [IsoColumn, hu]

/-- Refine each entry of a column by a column on its target. -/
def bindColumn {τ σ : Type*} {T : τ → K} {T' : σ → K} {A : K} (l : List (Σ t, A ⟶ T t))
    (c : ∀ t, List (Σ s, T t ⟶ T' s)) : List (Σ s, A ⟶ T' s) :=
  l.flatMap fun x => (c x.1).map fun y => ⟨y.1, x.2 ≫ y.2⟩

/-- Composing an isometric column with isometric columns at each entry gives an isometric column. -/
theorem IsoColumn.bind {τ σ : Type*} {T : τ → K} {T' : σ → K} {A : K} {l : List (Σ t, A ⟶ T t)}
    (hl : IsoColumn d l) {c : ∀ t, List (Σ s, T t ⟶ T' s)} (hc : ∀ t, IsoColumn d (c t)) :
    IsoColumn d (bindColumn l c) := by
  unfold IsoColumn bindColumn at *
  rw [sum_map_flatMap]
  rw [← hl]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [List.map_map, Function.comp_def, d.adjoint_comp, Category.assoc]
  have h := hc x.1
  have e : ((c x.1).map fun y => x.2 ≫ y.2 ≫ d.adjoint y.2 ≫ d.adjoint x.2).sum =
      x.2 ≫ ((c x.1).map fun y => y.2 ≫ d.adjoint y.2).sum ≫ d.adjoint x.2 := by
    rw [list_sum_comp', comp_list_sum']
    simp only [Category.assoc]
  rw [e, h, Category.id_comp]

/-- The tensor product of two columns. -/
def tensorColumn {τ σ : Type*} {T : τ → K} {T' : σ → K} {A A' : K} (l : List (Σ t, A ⟶ T t))
    (l' : List (Σ s, A' ⟶ T' s)) : List (Σ p : τ × σ, A ⊗ A' ⟶ T p.1 ⊗ T' p.2) :=
  l.flatMap fun x => l'.map fun y => ⟨(x.1, y.1), x.2 ⊗ₘ y.2⟩

/-- The tensor of two isometric columns is an isometric column. -/
theorem IsoColumn.tensor {τ σ : Type*} {T : τ → K} {T' : σ → K} {A A' : K}
    {l : List (Σ t, A ⟶ T t)} {l' : List (Σ s, A' ⟶ T' s)} (hl : IsoColumn d l)
    (hl' : IsoColumn d l') :
    IsoColumn d (T := fun p : τ × σ => T p.1 ⊗ T' p.2) (tensorColumn l l') := by
  unfold IsoColumn tensorColumn at *
  rw [sum_map_flatMap]
  have e : ∀ x : Σ t, A ⟶ T t,
      ((l'.map fun y => (⟨(x.1, y.1), x.2 ⊗ₘ y.2⟩ : Σ p : τ × σ, A ⊗ A' ⟶ T p.1 ⊗ T' p.2)).map
        fun p => p.2 ≫ d.adjoint p.2).sum = (x.2 ≫ d.adjoint x.2) ⊗ₘ 𝟙 A' := by
    intro x
    rw [← hl', List.map_map, tensor_list_sum']
    congr 1
    apply List.map_congr_left
    intro y _
    simp only [Function.comp_def]
    rw [SymPlGH.ComplexDagger.DaggerKaroubi.adjoint_tensor d, tensorHom_comp_tensorHom]
  simp only [e]
  rw [← list_sum_tensor' l (fun x => x.2 ≫ d.adjoint x.2) (𝟙 A'), hl, id_tensorHom_id]

/-- The column of an orthogonal decomposition: the adjoints of the inclusions. -/
def decompColumn {X : K} {n : ℕ} {A : Fin n → K} (O : OrthDecomp d X n A) : List (Σ j, X ⟶ A j) :=
  (List.finRange n).map fun j => ⟨j, d.adjoint (O.ι j)⟩

/-- The column of an orthogonal decomposition is isometric. -/
theorem IsoColumn.ofDecomp {X : K} {n : ℕ} {A : Fin n → K} (O : OrthDecomp d X n A) :
    IsoColumn d (decompColumn O) := by
  unfold IsoColumn decompColumn
  rw [List.map_map]
  simp only [Function.comp_def, d.adjoint_adjoint]
  rw [← Fin.sum_univ_def]
  exact O.total

end SymPlGH.Decision.Spaces.Pair
