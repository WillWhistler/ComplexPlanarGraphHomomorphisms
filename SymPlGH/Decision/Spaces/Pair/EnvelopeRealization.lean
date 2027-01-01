module

public import SymPlGH.Decision.Spaces.Pair.BimSums
public import SymPlGH.Decision.Spaces.Pair.BimFunctor
public import SymPlGH.Evaluation.Odd.Detectors.EnvelopeDagger

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realization of a matrix envelope by orthogonal sums of bimodules

See Sections 44 and 43.

On the orthogonal sums of bimodules indexed by a finite type (`sumBimOf`, with the coordinate inclusions
`inclOf`), the balanced product of two sums is the sum of the balanced products of the summands, by a unitary
isomorphism (`sumTensorIso`).

A realization `G` of a monoidal dagger category `C` in the bimodules extends to the matrix envelope
of `C` (`BimFunctor.envelope`): a finite formal sum is realized by the orthogonal sum of the
realizations of its summands, a matrix of maps by the matrix of their realizations
(`envelope_block`), the tensorator by the decomposition of the balanced product of two sums followed
by the tensorators of `G` (`envelope_μ_block`), and the unit comparison by that of `G` at the single
summand (`envelope_ε`). On one-summand objects the extension is `G` (`envelopeEmbeddingIso`,
`envelope_embedding_map`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.MatrixEnvelope
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors
open BimWordRealization (adj_comp adj_adj adj_tensorHom)
open scoped Classical

universe u v

section Blocks

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  (A : ι → BimCat F) (B : κ → BimCat F)

/-- The adjoint of a finite sum of bimodule maps is the sum of the adjoints. -/
theorem adj_sum {M N : BimCat F} {J : Type} (s : Finset J) (f : J → (M ⟶ N)) :
    adj (∑ j ∈ s, f j) = ∑ j ∈ s, adj (f j) :=
  map_sum (bimDagger (F := F)).adjoint f s

/-- Maps between sums agree if all their blocks agree. -/
theorem sumOf_block_ext {f g : sumBimOf A ⟶ sumBimOf B}
    (h : ∀ i j, inclOf A i ≫ f ≫ adj (inclOf B j) = inclOf A i ≫ g ≫ adj (inclOf B j)) : f = g :=
  sumOf_ext A fun i => sumOf_ext' B fun j => by simpa only [Category.assoc] using h i j

/-- The blocks of a composite. -/
theorem block_comp {ν : Type} [Fintype ν] (Cc : ν → BimCat F)
    (f : sumBimOf A ⟶ sumBimOf B) (g : sumBimOf B ⟶ sumBimOf Cc) (i : ι) (k : ν) :
    inclOf A i ≫ (f ≫ g) ≫ adj (inclOf Cc k) =
      ∑ j, (inclOf A i ≫ f ≫ adj (inclOf B j)) ≫ (inclOf B j ≫ g ≫ adj (inclOf Cc k)) := by
  conv_lhs => rw [← Category.comp_id f, ← inclOf_total B]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]

/-- The map between two sums with given blocks. -/
def sumMap (φ : ∀ i j, A i ⟶ B j) : sumBimOf A ⟶ sumBimOf B :=
  ∑ i, ∑ j, adj (inclOf A i) ≫ φ i j ≫ inclOf B j

/-- The blocks of a sum map are its components. -/
theorem sumMap_block (φ : ∀ i j, A i ⟶ B j) (i : ι) (j : κ) :
    inclOf A i ≫ sumMap A B φ ≫ adj (inclOf B j) = φ i j := by
  have inner : ∀ i', ∑ j', inclOf A i ≫ adj (inclOf A i') ≫ φ i' j' ≫ inclOf B j' ≫ adj (inclOf B j) =
      inclOf A i ≫ adj (inclOf A i') ≫ φ i' j := by
    intro i'
    have h := sum_adj_incl B j (fun j' => inclOf A i ≫ adj (inclOf A i') ≫ φ i' j')
    simpa only [Category.assoc] using h
  simp only [sumMap, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, inner]
  exact sum_incl_adj A i (fun i' => φ i' j)

/-- The adjoint of a sum map is the sum map of the adjoint components. -/
theorem sumMap_adj (φ : ∀ i j, A i ⟶ B j) :
    adj (sumMap A B φ) = sumMap B A (fun j i => adj (φ i j)) := by
  apply sumOf_block_ext B A
  intro j i
  rw [sumMap_block]
  have e := congrArg adj (sumMap_block A B φ i j)
  rw [adj_comp, adj_comp, adj_adj] at e
  simpa only [Category.assoc] using e

end Blocks

section Diagonal

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
variable {ι : Type} [Fintype ι] (A B : ι → BimCat F)

/-- The diagonal map between two sums over the same index. -/
def sumDiag (φ : ∀ i, A i ⟶ B i) : sumBimOf A ⟶ sumBimOf B :=
  ∑ i, adj (inclOf A i) ≫ φ i ≫ inclOf B i

/-- A diagonal sum map restricted to a summand is its component. -/
@[reassoc]
theorem incl_sumDiag (φ : ∀ i, A i ⟶ B i) (i : ι) :
    inclOf A i ≫ sumDiag A B φ = φ i ≫ inclOf B i := by
  rw [sumDiag, Preadditive.comp_sum]
  exact sum_incl_adj A i (fun i' => φ i' ≫ inclOf B i')

/-- The adjoint of a diagonal sum map is the diagonal sum of the adjoints. -/
theorem adj_sumDiag (φ : ∀ i, A i ⟶ B i) :
    adj (sumDiag A B φ) = sumDiag B A (fun i => adj (φ i)) := by
  rw [sumDiag, sumDiag, adj_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adj_comp, adj_comp, adj_adj, Category.assoc]

/-- Diagonal sum maps compose componentwise. -/
theorem sumDiag_comp (Cc : ι → BimCat F) (φ : ∀ i, A i ⟶ B i) (ψ : ∀ i, B i ⟶ Cc i) :
    sumDiag A B φ ≫ sumDiag B Cc ψ = sumDiag A Cc (fun i => φ i ≫ ψ i) := by
  apply sumOf_ext A
  intro i
  simp only [incl_sumDiag_assoc, incl_sumDiag, Category.assoc]

/-- The diagonal sum of identities is the identity. -/
theorem sumDiag_id : sumDiag A A (fun i => 𝟙 (A i)) = 𝟙 (sumBimOf A) := by
  apply sumOf_ext A
  intro i
  rw [incl_sumDiag, Category.id_comp, Category.comp_id]

/-- A family of isomorphisms of the summands as an isomorphism of the sums. -/
def sumDiagIso (e : ∀ i, A i ≅ B i) : sumBimOf A ≅ sumBimOf B where
  hom := sumDiag A B (fun i => (e i).hom)
  inv := sumDiag B A (fun i => (e i).inv)
  hom_inv_id := by
    rw [sumDiag_comp]
    simp only [Iso.hom_inv_id]
    exact sumDiag_id A
  inv_hom_id := by
    rw [sumDiag_comp]
    simp only [Iso.inv_hom_id]
    exact sumDiag_id B

/-- A diagonal sum of unitaries is unitary. -/
theorem adj_sumDiagIso (e : ∀ i, A i ≅ B i) (he : ∀ i, adj (e i).hom = (e i).inv) :
    adj (sumDiagIso A B e).hom = (sumDiagIso A B e).inv := by
  change adj (sumDiag A B fun i => (e i).hom) = sumDiag B A fun i => (e i).inv
  rw [adj_sumDiag]
  simp only [he]

end Diagonal

section TensorSum

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  (A : ι → BimCat F) (B : κ → BimCat F)

/-- The balanced products of the summands of two sums. -/
abbrev tensorSummands : ι × κ → BimCat F := fun p => A p.1 ⊗ B p.2

/-- The decomposition of the balanced product of two sums. -/
def sumTensorHom : sumBimOf A ⊗ sumBimOf B ⟶ sumBimOf (tensorSummands A B) :=
  ∑ p : ι × κ, adj (inclOf A p.1 ⊗ₘ inclOf B p.2) ≫ inclOf (tensorSummands A B) p

/-- The tensor of two summand inclusions followed by the tensor identification is the inclusion of
    the pair. -/
@[reassoc]
theorem tensor_incl_sumTensorHom (i : ι) (j : κ) :
    (inclOf A i ⊗ₘ inclOf B j) ≫ sumTensorHom A B = inclOf (tensorSummands A B) (i, j) := by
  rw [sumTensorHom, Preadditive.comp_sum, Finset.sum_eq_single (i, j)]
  · rw [← Category.assoc, adj_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, inclOf_iso,
      inclOf_iso, MonoidalCategory.id_tensorHom_id, Category.id_comp]
  · rintro ⟨i', j'⟩ _ h
    rw [← Category.assoc, adj_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
    by_cases hi : i = i'
    · subst hi
      have hj : j ≠ j' := fun e => h (by rw [e])
      rw [inclOf_orth B hj, MonoidalPreadditive.tensor_zero, Limits.zero_comp]
    · rw [inclOf_orth A hi, MonoidalPreadditive.zero_tensor, Limits.zero_comp]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The tensor identification followed by the adjoint pair inclusion is the adjoint tensor of the
    inclusions. -/
theorem sumTensorHom_adj_incl (p : ι × κ) :
    sumTensorHom A B ≫ adj (inclOf (tensorSummands A B) p) = adj (inclOf A p.1 ⊗ₘ inclOf B p.2) := by
  have h := sum_adj_incl (tensorSummands A B) p (fun q => adj (inclOf A q.1 ⊗ₘ inclOf B q.2))
  rw [sumTensorHom, Preadditive.sum_comp]
  simpa only [Category.assoc] using h

/-- The pair inclusion followed by the adjoint tensor identification is the tensor of the
    inclusions. -/
@[reassoc]
theorem incl_adj_sumTensorHom (p : ι × κ) :
    inclOf (tensorSummands A B) p ≫ adj (sumTensorHom A B) = inclOf A p.1 ⊗ₘ inclOf B p.2 := by
  have e := congrArg adj (sumTensorHom_adj_incl A B p)
  rwa [adj_comp, adj_adj, adj_adj] at e

/-- Maps out of the balanced product of two sums agree if they agree on all balanced products of
summands. -/
theorem tensor_sumOf_ext {Z : BimCat F} {f g : sumBimOf A ⊗ sumBimOf B ⟶ Z}
    (h : ∀ i j, (inclOf A i ⊗ₘ inclOf B j) ≫ f = (inclOf A i ⊗ₘ inclOf B j) ≫ g) : f = g := by
  have e : 𝟙 (sumBimOf A ⊗ sumBimOf B) =
      ∑ i, ∑ j, (adj (inclOf A i) ⊗ₘ adj (inclOf B j)) ≫ (inclOf A i ⊗ₘ inclOf B j) := by
    rw [← MonoidalCategory.id_tensorHom_id, ← inclOf_total A, ← inclOf_total B, sum_tensor]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tensor_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
  rw [← Category.id_comp f, ← Category.id_comp g, e]
  simp only [Preadditive.sum_comp, Category.assoc, h]

/-- **The balanced product of two sums is the sum of the balanced products of the summands**,
unitarily. -/
def sumTensorIso : sumBimOf A ⊗ sumBimOf B ≅ sumBimOf (tensorSummands A B) where
  hom := sumTensorHom A B
  inv := adj (sumTensorHom A B)
  hom_inv_id := tensor_sumOf_ext A B fun i j => by
    rw [tensor_incl_sumTensorHom_assoc, incl_adj_sumTensorHom, Category.comp_id]
  inv_hom_id := sumOf_ext (tensorSummands A B) fun p => by
    rw [incl_adj_sumTensorHom_assoc, tensor_incl_sumTensorHom, Category.comp_id]

/-- The tensor identification is unitary. -/
theorem adj_sumTensorIso : adj (sumTensorIso A B).hom = (sumTensorIso A B).inv := rfl

end TensorSum

section Envelope

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}


namespace BimFunctor

variable (G : BimFunctor d F)

/-- The realizations of the summands of a finite formal sum. -/
abbrev summ (X : Mat_ C) : X.ι → BimCat F := fun i => G.obj (X.X i)

/-- The realization of a finite formal sum: the orthogonal sum of the realizations of its
summands. -/
abbrev envObj (X : Mat_ C) : BimCat F := sumBimOf (G.summ X)

/-- The realization of a matrix of maps: the matrix of their realizations. -/
def envMap {X Y : Mat_ C} (f : X ⟶ Y) : G.envObj X ⟶ G.envObj Y :=
  sumMap (G.summ X) (G.summ Y) (fun i j => G.map (f i j))

/-- The blocks of the realized map of an envelope map are the realized entries. -/
theorem envMap_block {X Y : Mat_ C} (f : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    inclOf (G.summ X) i ≫ G.envMap f ≫ adj (inclOf (G.summ Y) j) = G.map (f i j) :=
  sumMap_block _ _ _ i j

/-- The realization of a routed matrix sends each summand to its target summand. -/
theorem envMap_route {X Y : Mat_ C} (e : X.ι ≃ Y.ι) (f : ∀ i, X.X i ⟶ Y.X (e i)) (i : X.ι) :
    inclOf (G.summ X) i ≫ G.envMap (route e f) = G.map (f i) ≫ inclOf (G.summ Y) (e i) := by
  apply sumOf_ext' (G.summ Y)
  intro j
  rw [Category.assoc, envMap_block, Category.assoc]
  by_cases h : e i = j
  · subst h
    rw [route_apply, inclOf_iso, Category.comp_id]
  · rw [route_apply_other e f i j h, map_zero, inclOf_orth _ h, Limits.comp_zero]

/-- The realization of matrices of maps, as linear maps. -/
def envMapLin (X Y : Mat_ C) : (X ⟶ Y) →ₗ[ℂ] (G.envObj X ⟶ G.envObj Y) where
  toFun := G.envMap
  map_add' f g := sumOf_block_ext _ _ fun i j => by
    rw [Preadditive.add_comp, Preadditive.comp_add, envMap_block, envMap_block, envMap_block,
      Mat_.add_apply, map_add]
  map_smul' c f := sumOf_block_ext _ _ fun i j => by
    rw [Linear.smul_comp, Linear.comp_smul, envMap_block, envMap_block, RingHom.id_apply]
    exact map_smul G.map c (f i j)

/-- **The tensorator of the realization of the envelope**: the decomposition of the balanced
product of two sums, followed by the tensorators of the realization at the summands. -/
def envμ (X Y : Mat_ C) : G.envObj X ⊗ G.envObj Y ≅ G.envObj (X ⊗ Y) :=
  sumTensorIso (G.summ X) (G.summ Y) ≪≫
    sumDiagIso (tensorSummands (G.summ X) (G.summ Y)) (G.summ (X ⊗ Y))
      (fun p => G.μ (X.X p.1) (Y.X p.2))

/-- The envelope tensorator is unitary. -/
theorem envμ_unitary (X Y : Mat_ C) : adj (G.envμ X Y).hom = (G.envμ X Y).inv := by
  change adj ((sumTensorIso (G.summ X) (G.summ Y)).hom ≫
      (sumDiagIso (tensorSummands (G.summ X) (G.summ Y)) (G.summ (X ⊗ Y))
        (fun p => G.μ (X.X p.1) (Y.X p.2))).hom) =
    (sumDiagIso (tensorSummands (G.summ X) (G.summ Y)) (G.summ (X ⊗ Y))
        (fun p => G.μ (X.X p.1) (Y.X p.2))).inv ≫ (sumTensorIso (G.summ X) (G.summ Y)).inv
  rw [adj_comp, adj_sumDiagIso (tensorSummands (G.summ X) (G.summ Y)) (G.summ (X ⊗ Y))
    (fun p => G.μ (X.X p.1) (Y.X p.2)) (fun p => G.μ_unitary _ _), adj_sumTensorIso]

/-- The adjoint of the inverse envelope tensorator is the tensorator. -/
theorem adj_envμ_inv (X Y : Mat_ C) : adj (G.envμ X Y).inv = (G.envμ X Y).hom := by
  rw [← G.envμ_unitary, adj_adj]

/-- The adjoint of the inverse tensor structure map is the tensor structure map. -/
theorem adj_μ_inv (X Y : C) : adj (G.μ X Y).inv = (G.μ X Y).hom := by
  rw [← G.μ_unitary, adj_adj]

/-- The envelope tensor structure map restricted to a pair of summands is the tensor structure map
    of the summands. -/
@[reassoc]
theorem tensor_incl_envμ_hom (X Y : Mat_ C) (i : X.ι) (j : Y.ι) :
    (inclOf (G.summ X) i ⊗ₘ inclOf (G.summ Y) j) ≫ (G.envμ X Y).hom =
      (G.μ (X.X i) (Y.X j)).hom ≫ inclOf (G.summ (X ⊗ Y)) (i, j) := by
  change (inclOf (G.summ X) i ⊗ₘ inclOf (G.summ Y) j) ≫ sumTensorHom (G.summ X) (G.summ Y) ≫
    sumDiag (tensorSummands (G.summ X) (G.summ Y)) (G.summ (X ⊗ Y))
      (fun p => (G.μ (X.X p.1) (Y.X p.2)).hom) = _
  rw [tensor_incl_sumTensorHom_assoc, incl_sumDiag]

/-- A pair inclusion followed by the inverse envelope tensorator is the inverse tensorator followed
    by the tensor of the inclusions. -/
@[reassoc]
theorem incl_envμ_inv (X Y : Mat_ C) (i : X.ι) (j : Y.ι) :
    inclOf (G.summ (X ⊗ Y)) (i, j) ≫ (G.envμ X Y).inv =
      (G.μ (X.X i) (Y.X j)).inv ≫ (inclOf (G.summ X) i ⊗ₘ inclOf (G.summ Y) j) := by
  change inclOf (G.summ (X ⊗ Y)) (i, j) ≫
    sumDiag (G.summ (X ⊗ Y)) (tensorSummands (G.summ X) (G.summ Y))
      (fun p => (G.μ (X.X p.1) (Y.X p.2)).inv) ≫ adj (sumTensorHom (G.summ X) (G.summ Y)) = _
  rw [incl_sumDiag_assoc, incl_adj_sumTensorHom]

/-- The envelope tensorator followed by an adjoint pair inclusion is the adjoint tensor of the
    inclusions followed by the tensorator. -/
@[reassoc]
theorem envμ_hom_adj_incl (X Y : Mat_ C) (i : X.ι) (j : Y.ι) :
    (G.envμ X Y).hom ≫ adj (inclOf (G.summ (X ⊗ Y)) (i, j)) =
      adj (inclOf (G.summ X) i ⊗ₘ inclOf (G.summ Y) j) ≫ (G.μ (X.X i) (Y.X j)).hom := by
  have e := congrArg adj (G.incl_envμ_inv X Y i j)
  rwa [adj_comp, adj_comp, adj_envμ_inv, adj_μ_inv] at e

/-- **The unit comparison of the realization of the envelope**: the unit comparison of the
realization at the single summand of the unit. -/
def envε : 𝟙_ (BimCat F) ≅ G.envObj (𝟙_ (Mat_ C)) :=
  G.ε ≪≫ @uniqueIso K _ _ _ F _ _ (G.summ (𝟙_ (Mat_ C))) (inferInstanceAs (Unique Unit))

/-- The envelope unit is unitary. -/
theorem envε_unitary : adj G.envε.hom = G.envε.inv := by
  change adj (G.ε.hom ≫ inclOf (G.summ (𝟙_ (Mat_ C))) ()) =
    adj (inclOf (G.summ (𝟙_ (Mat_ C))) ()) ≫ G.ε.inv
  rw [adj_comp, G.ε_unitary]

/-- The blocks of a tensor of maps are the tensors of the blocks. -/
@[reassoc]
theorem tensor_block {X X' Y Y' : Mat_ C} (φ : G.envObj X ⟶ G.envObj Y) (ψ : G.envObj X' ⟶ G.envObj Y')
    (i : X.ι) (k : X'.ι) (j : Y.ι) (l : Y'.ι) :
    (inclOf (G.summ X) i ⊗ₘ inclOf (G.summ X') k) ≫ (φ ⊗ₘ ψ) ≫
        adj (inclOf (G.summ Y) j ⊗ₘ inclOf (G.summ Y') l) =
      (inclOf (G.summ X) i ≫ φ ≫ adj (inclOf (G.summ Y) j)) ⊗ₘ
        (inclOf (G.summ X') k ≫ ψ ≫ adj (inclOf (G.summ Y') l)) := by
  rw [adj_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom]

/-- The realized map of a tensor is the tensor of the realized maps between the envelope
    tensorators. -/
theorem envMap_tensor {X Y X' Y' : Mat_ C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    G.envMap (f ⊗ₘ g) = (G.envμ X X').inv ≫ (G.envMap f ⊗ₘ G.envMap g) ≫ (G.envμ Y Y').hom := by
  apply sumOf_block_ext
  rintro ⟨i, k⟩ ⟨j, l⟩
  rw [envMap_block]
  change G.map (f i j ⊗ₘ g k l) = _
  rw [G.map_tensor]
  simp only [Category.assoc]
  rw [G.incl_envμ_inv_assoc X X' i k, G.envμ_hom_adj_incl Y Y' j l, G.tensor_block_assoc,
    G.envMap_block, G.envMap_block]

/-- The inverse envelope tensorator whiskered on the right restricts to the inverse tensorator on
    summands. -/
@[reassoc]
theorem tensor_incl_whiskerRight_envμ_inv (X Y Z : Mat_ C) (i : X.ι) (j : Y.ι) (k : Z.ι) :
    (inclOf (G.summ (X ⊗ Y)) (i, j) ⊗ₘ inclOf (G.summ Z) k) ≫ ((G.envμ X Y).inv ▷ G.envObj Z) =
      ((G.μ (X.X i) (Y.X j)).inv ▷ G.obj (Z.X k)) ≫
        ((inclOf (G.summ X) i ⊗ₘ inclOf (G.summ Y) j) ⊗ₘ inclOf (G.summ Z) k) := by
  rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, G.incl_envμ_inv,
    Category.comp_id, Category.id_comp]

/-- The envelope tensorator whiskered on the left restricts to the tensorator on summands. -/
@[reassoc]
theorem tensor_incl_whiskerLeft_envμ_hom (X Y Z : Mat_ C) (i : X.ι) (j : Y.ι) (k : Z.ι) :
    (inclOf (G.summ X) i ⊗ₘ (inclOf (G.summ Y) j ⊗ₘ inclOf (G.summ Z) k)) ≫
        (G.envObj X ◁ (G.envμ Y Z).hom) =
      (G.obj (X.X i) ◁ (G.μ (Y.X j) (Z.X k)).hom) ≫
        (inclOf (G.summ X) i ⊗ₘ inclOf (G.summ (Y ⊗ Z)) (j, k)) := by
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    G.tensor_incl_envμ_hom, Category.comp_id, Category.id_comp]

/-- The realized map of an associator is the associator between the envelope tensorators. -/
theorem envMap_associator (X Y Z : Mat_ C) :
    G.envMap (α_ X Y Z).hom = (G.envμ (X ⊗ Y) Z).inv ≫ ((G.envμ X Y).inv ▷ G.envObj Z) ≫
      (α_ (G.envObj X) (G.envObj Y) (G.envObj Z)).hom ≫ (G.envObj X ◁ (G.envμ Y Z).hom) ≫
        (G.envμ X (Y ⊗ Z)).hom := by
  apply sumOf_ext
  rintro ⟨⟨i, j⟩, k⟩
  have h1 : inclOf (G.summ ((X ⊗ Y) ⊗ Z)) ((i, j), k) ≫ G.envMap (α_ X Y Z).hom =
      G.map (α_ (X.X i) (Y.X j) (Z.X k)).hom ≫ inclOf (G.summ (X ⊗ (Y ⊗ Z))) (i, (j, k)) :=
    G.envMap_route (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ (Y ⊗ Z)) (Equiv.prodAssoc X.ι Y.ι Z.ι)
      (fun p : (X.ι × Y.ι) × Z.ι => (α_ (X.X p.1.1) (Y.X p.1.2) (Z.X p.2)).hom) ((i, j), k)
  rw [h1, G.map_associator]
  simp only [Category.assoc]
  rw [G.incl_envμ_inv_assoc (X ⊗ Y) Z (i, j) k, G.tensor_incl_whiskerRight_envμ_inv_assoc,
    MonoidalCategory.associator_naturality_assoc, G.tensor_incl_whiskerLeft_envμ_hom_assoc,
    G.tensor_incl_envμ_hom X (Y ⊗ Z) i (j, k)]
  rfl

/-- The inverse envelope unit whiskered on the right restricts to the inverse unit on summands. -/
@[reassoc]
theorem tensor_incl_whiskerRight_envε_inv (X : Mat_ C) (i : X.ι) :
    (inclOf (G.summ (𝟙_ (Mat_ C))) () ⊗ₘ inclOf (G.summ X) i) ≫ (G.envε.inv ▷ G.envObj X) =
      (G.ε.inv ▷ G.obj (X.X i)) ≫ (𝟙_ (BimCat F) ◁ inclOf (G.summ X) i) := by
  rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  change (inclOf (G.summ (𝟙_ (Mat_ C))) () ≫ adj (inclOf (G.summ (𝟙_ (Mat_ C))) ()) ≫ G.ε.inv) ⊗ₘ
    inclOf (G.summ X) i = _
  rw [← Category.assoc, inclOf_iso, Category.id_comp, MonoidalCategory.tensorHom_def]

/-- The inverse envelope unit whiskered on the left restricts to the inverse unit on summands. -/
@[reassoc]
theorem tensor_incl_whiskerLeft_envε_inv (X : Mat_ C) (i : X.ι) :
    (inclOf (G.summ X) i ⊗ₘ inclOf (G.summ (𝟙_ (Mat_ C))) ()) ≫ (G.envObj X ◁ G.envε.inv) =
      (G.obj (X.X i) ◁ G.ε.inv) ≫ (inclOf (G.summ X) i ▷ 𝟙_ (BimCat F)) := by
  rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  change inclOf (G.summ X) i ⊗ₘ
    (inclOf (G.summ (𝟙_ (Mat_ C))) () ≫ adj (inclOf (G.summ (𝟙_ (Mat_ C))) ()) ≫ G.ε.inv) = _
  rw [← Category.assoc, inclOf_iso, Category.id_comp, MonoidalCategory.tensorHom_def']

/-- The realized map of a left unitor is the left unitor between the envelope tensorator and unit. -/
theorem envMap_leftUnitor (X : Mat_ C) :
    G.envMap (λ_ X).hom = (G.envμ (𝟙_ (Mat_ C)) X).inv ≫ (G.envε.inv ▷ G.envObj X) ≫
      (λ_ (G.envObj X)).hom := by
  apply sumOf_ext
  rintro ⟨⟨⟩, i⟩
  have h1 : inclOf (G.summ (𝟙_ (Mat_ C) ⊗ X)) ((), i) ≫ G.envMap (λ_ X).hom =
      G.map (λ_ (X.X i)).hom ≫ inclOf (G.summ X) i :=
    G.envMap_route (X := 𝟙_ (Mat_ C) ⊗ X) (Y := X) (Equiv.uniqueProd X.ι Unit)
      (fun p : Unit × X.ι => (λ_ (X.X p.2)).hom) ((), i)
  rw [h1, G.map_leftUnitor]
  rw [G.incl_envμ_inv_assoc (𝟙_ (Mat_ C)) X () i, G.tensor_incl_whiskerRight_envε_inv_assoc,
    MonoidalCategory.leftUnitor_naturality]
  simp only [Category.assoc]
  rfl

/-- The realized map of a right unitor is the right unitor between the envelope tensorator and
    unit. -/
theorem envMap_rightUnitor (X : Mat_ C) :
    G.envMap (ρ_ X).hom = (G.envμ X (𝟙_ (Mat_ C))).inv ≫ (G.envObj X ◁ G.envε.inv) ≫
      (ρ_ (G.envObj X)).hom := by
  apply sumOf_ext
  rintro ⟨i, ⟨⟩⟩
  have h1 : inclOf (G.summ (X ⊗ 𝟙_ (Mat_ C))) (i, ()) ≫ G.envMap (ρ_ X).hom =
      G.map (ρ_ (X.X i)).hom ≫ inclOf (G.summ X) i :=
    G.envMap_route (X := X ⊗ 𝟙_ (Mat_ C)) (Y := X) (Equiv.prodUnique X.ι Unit)
      (fun p : X.ι × Unit => (ρ_ (X.X p.1)).hom) (i, ())
  rw [h1, G.map_rightUnitor]
  rw [G.incl_envμ_inv_assoc X (𝟙_ (Mat_ C)) i (), G.tensor_incl_whiskerLeft_envε_inv_assoc,
    MonoidalCategory.rightUnitor_naturality]
  simp only [Category.assoc]
  rfl

/-- **The realization of the matrix envelope** (Sections 44 and 43): finite formal sums by
orthogonal sums of bimodules, matrices of maps by the matrices of their realizations. -/
def envelope : BimFunctor (Envelope.monoidalDagger d) F where
  obj := G.envObj
  map := G.envMapLin _ _
  injective {X Y} f g h := by
    apply Mat_.hom_ext
    intro i j
    apply G.injective
    have e := congrArg (fun φ => inclOf (G.summ X) i ≫ φ ≫ adj (inclOf (G.summ Y) j)) h
    change inclOf (G.summ X) i ≫ G.envMap f ≫ adj (inclOf (G.summ Y) j) =
      inclOf (G.summ X) i ≫ G.envMap g ≫ adj (inclOf (G.summ Y) j) at e
    rwa [envMap_block, envMap_block] at e
  map_id X := by
    change G.envMap (𝟙 X) = 𝟙 (G.envObj X)
    apply sumOf_block_ext
    intro i j
    rw [envMap_block, Category.id_comp]
    by_cases h : i = j
    · subst h
      rw [Mat_.id_apply_self, G.map_id, inclOf_iso]
    · rw [Mat_.id_apply_of_ne _ _ _ h, map_zero, inclOf_orth _ h]
  map_comp f g := by
    change G.envMap (f ≫ g) = G.envMap f ≫ G.envMap g
    apply sumOf_block_ext
    intro i k
    rw [envMap_block, block_comp]
    simp only [envMap_block]
    rw [Mat_.comp_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => G.map_comp _ _
  map_adjoint f := by
    change G.envMap (Envelope.adjointMat d f) = adj (G.envMap f)
    unfold envMap
    rw [sumMap_adj]
    congr 1
    funext j i
    exact G.map_adjoint (f i j)
  μ := G.envμ
  μ_unitary := G.envμ_unitary
  ε := G.envε
  ε_unitary := G.envε_unitary
  map_tensor f g := G.envMap_tensor f g
  map_associator := G.envMap_associator
  map_leftUnitor := G.envMap_leftUnitor
  map_rightUnitor := G.envMap_rightUnitor

/-- **The blocks of the realization of a matrix are the realizations of its entries.** -/
theorem envelope_block {X Y : Mat_ C} (f : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    inclOf (G.summ X) i ≫ G.envelope.map f ≫ adj (inclOf (G.summ Y) j) = G.map (f i j) :=
  G.envMap_block f i j

/-- **On one-summand objects the realization of the envelope is the realization.** -/
def envelopeEmbeddingIso (X : C) : G.envelope.obj ((Mat_.embedding C).obj X) ≅ G.obj X :=
  (@uniqueIso K _ _ _ F _ _ (G.summ ((Mat_.embedding C).obj X)) (inferInstanceAs (Unique PUnit))).symm

/-- The identification of the envelope of an embedded object is unitary. -/
theorem envelopeEmbeddingIso_unitary (X : C) :
    adj (G.envelopeEmbeddingIso X).hom = (G.envelopeEmbeddingIso X).inv := adj_adj _

/-- The envelope of an embedded map, conjugated by the identifications, is the map of the bimodule
    functor. -/
theorem envelope_embedding_map {X Y : C} (f : X ⟶ Y) :
    (G.envelopeEmbeddingIso X).inv ≫ G.envelope.map ((Mat_.embedding C).map f) ≫
      (G.envelopeEmbeddingIso Y).hom = G.map f :=
  G.envMap_block ((Mat_.embedding C).map f) PUnit.unit PUnit.unit

end BimFunctor

end Envelope

end SymPlGH.Decision.Spaces.Pair
