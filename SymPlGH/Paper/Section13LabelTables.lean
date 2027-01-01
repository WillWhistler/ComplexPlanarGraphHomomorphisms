module

public import SymPlGH.Evaluation.Frames.Numerical
public import SymPlGH.Evaluation.Odd.Record.ComplexRays
public import SymPlGH.Problem.CaiChen.CaiChenClosedRecordFamily

/-!
# The closed family of label tables

The construction behind the families of tables of the three evaluators. A *label-table scheme* over
a presentation `P` with labels `Fin d` (`LabelTableScheme`) consists of

* for every number `n` of label legs, a class of plane diagrams with `n` label legs, all led to the
  exterior (`Diagram n`);
* the value of such a diagram, a tensor at the fixed boundary of `n` legs (`value n`), the values at
  every boundary lying on finitely many lines;
* a fixed linear reading of the tensors at that boundary as functions of the numbers of the labels
  on the legs (`read n`: the base point, and the restriction to numberings);
* the four constructions on diagrams of a closed family, each read pointwise: the empty diagram
  (read as `1`), two diagrams side by side (read as the product, the base point being
  multiplicative), a map of legs (identification and permutation of legs, and new unused legs), and
  a leg closed off (read as the sum over its label).

The *table* of a diagram is its reading, with values in `P.K` through the embedding `κ`. The tables
form a closed family (`LabelTableScheme.family`) of finite type: at every arity they lie on finitely
many lines (`LabelTableScheme.family_rays_finite`), because every table is the image of a tensor at
one fixed boundary under one fixed linear map (`finite_rays_image`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.LabelTables

open SymPlGH.Evaluation.Frames SymPlGH.Problem.CaiChen
open scoped BigOperators

variable {d : ℕ}

/-- **A label-table scheme**: diagrams with `n` label legs, their values at the boundary of `n` legs
lying on finitely many lines, a fixed linear reading of those values as functions of the labels on
the legs, and the four constructions of a closed family, each read pointwise. -/
structure LabelTableScheme (d : ℕ) where
  Diagram : ℕ → Type
  V : ℕ → Type
  [addCommGroup : ∀ n, AddCommGroup (V n)]
  [module : ∀ n, Module ℂ (V n)]
  value : ∀ n, Diagram n → V n
  read : ∀ n, V n →ₗ[ℂ] ((Fin n → Fin d) → ℂ)
  finite : ∀ n, (projectiveRay ℂ '' Set.range (value n)).Finite
  empty : ∀ n, ∃ D : Diagram n, read n (value n D) = fun _ => 1
  product : ∀ {n} (D E : Diagram n), ∃ F : Diagram n,
    read n (value n F) = fun t => read n (value n D) t * read n (value n E) t
  relabel : ∀ {n m} (D : Diagram n) (index : Fin n → Fin m), ∃ F : Diagram m,
    read m (value m F) = fun t => read n (value n D) (t ∘ index)
  close : ∀ {n} (D : Diagram (n + 1)), ∃ F : Diagram n,
    read n (value n F) = fun t => ∑ c : Fin d, read (n + 1) (value (n + 1) D) (Fin.snoc t c)

attribute [instance] LabelTableScheme.addCommGroup LabelTableScheme.module

namespace LabelTableScheme

variable (S : LabelTableScheme d) (P : SymPlGH.Statement.Presentation d) (κ : P.K →+* ℂ)

/-- The reading of a diagram, a function of the labels on its legs. -/
def tableC (n : ℕ) (D : S.Diagram n) : (Fin n → Fin d) → ℂ := S.read n (S.value n D)

/-- **The tables of `n` label legs**: the functions with values in `P.K` that `κ` carries to the
reading of a diagram. -/
def tables (n : ℕ) : Set ((Fin n → Fin d) → P.K) :=
  {f | ∃ D : S.Diagram n, (fun t => κ (f t)) = S.tableC n D}

/-- **The tables form a closed family**: the constant `1`, products, relabelling of legs and sums
over the last label are tables. -/
def family : ClosedRecordFamily P where
  functions n := S.tables P κ n
  one n := by
    obtain ⟨D, hD⟩ := S.empty n
    exact ⟨D, by funext t; simp only [map_one]; exact (congrFun hD t).symm⟩
  mul := by
    rintro n f g ⟨D, hD⟩ ⟨E, hE⟩
    obtain ⟨F, hF⟩ := S.product D E
    refine ⟨F, ?_⟩
    funext t
    rw [map_mul, show κ (f t) = S.tableC n D t from congrFun hD t,
      show κ (g t) = S.tableC n E t from congrFun hE t]
    exact (congrFun hF t).symm
  reindex := by
    rintro n m f ⟨D, hD⟩ index
    obtain ⟨F, hF⟩ := S.relabel D index
    refine ⟨F, ?_⟩
    funext t
    rw [show κ (f (t ∘ index)) = S.tableC n D (t ∘ index) from congrFun hD (t ∘ index)]
    exact (congrFun hF t).symm
  sumLast := by
    rintro n f ⟨D, hD⟩
    obtain ⟨F, hF⟩ := S.close D
    refine ⟨F, ?_⟩
    funext t
    rw [map_sum]
    simp only [show ∀ c, κ (f (Fin.snoc t c)) = S.tableC (n + 1) D (Fin.snoc t c) from
      fun c => congrFun hD (Fin.snoc t c)]
    exact (congrFun hF t).symm

/-- The members of the family at arity `n` are the functions whose image under `κ` is the table
of a diagram. -/
theorem mem_family_iff (n : ℕ) (f : (Fin n → Fin d) → P.K) :
    f ∈ (S.family P κ).functions n ↔ ∃ D : S.Diagram n, ∀ t, κ (f t) = S.read n (S.value n D) t :=
  ⟨fun ⟨D, hD⟩ => ⟨D, congrFun hD⟩, fun ⟨D, hD⟩ => ⟨D, funext hD⟩⟩

/-- The readings of the diagrams of `n` legs lie on finitely many lines. -/
theorem tableC_rays_finite (n : ℕ) : (projectiveRay ℂ '' Set.range (S.tableC n)).Finite := by
  have h := finite_rays_image (S.read n) (S.finite n)
  have e : Set.range (S.tableC n) = S.read n '' Set.range (S.value n) := by
    ext v
    constructor
    · rintro ⟨D, rfl⟩
      exact ⟨S.value n D, ⟨D, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨D, rfl⟩, rfl⟩
      exact ⟨D, rfl⟩
  rw [e]
  exact h

/-- **The closed family of label tables has finite type** (13.20): at every arity its members lie on
finitely many lines. -/
theorem family_rays_finite (n : ℕ) : (projectiveRay P.K '' (S.family P κ).functions n).Finite := by
  classical
  let T := projectiveRay ℂ '' Set.range (S.tableC n)
  have hT : T.Finite := S.tableC_rays_finite n
  let g : Submodule ℂ ((Fin n → Fin d) → ℂ) → Submodule P.K ((Fin n → Fin d) → P.K) := fun ρ =>
    if h : ∃ f ∈ S.tables P κ n, ∃ D, (fun t => κ (f t)) = S.tableC n D ∧
      projectiveRay ℂ (S.tableC n D) = ρ
    then projectiveRay P.K (Classical.choose h) else ⊥
  refine (hT.image g).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨D, hD⟩ := hf
  refine ⟨projectiveRay ℂ (S.tableC n D), ⟨S.tableC n D, ⟨D, rfl⟩, rfl⟩, ?_⟩
  have h : ∃ f' ∈ S.tables P κ n, ∃ D', (fun t => κ (f' t)) = S.tableC n D' ∧
      projectiveRay ℂ (S.tableC n D') = projectiveRay ℂ (S.tableC n D) := ⟨f, ⟨D, hD⟩, D, hD, rfl⟩
  show g (projectiveRay ℂ (S.tableC n D)) = projectiveRay P.K f
  simp only [g]
  rw [dite_eq_left h]
  obtain ⟨-, D0, hF0, hN0⟩ := Classical.choose_spec h
  exact SymPlGH.Evaluation.Odd.Record.RecordCodeLegs.projectiveRay_eq_of_complex κ
    (fun v : (Fin n → Fin d) → ℂ => v) (fun _ _ => rfl) hF0 hD hN0

end LabelTableScheme

end SymPlGH.Paper.LabelTables
