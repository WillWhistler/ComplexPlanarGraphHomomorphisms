module

public import SymPlGH.Decision.Spaces.Pair.TargetSums
public import SymPlGH.Decision.Spaces.Words.PairReduce

/-!
# Isometric embeddings into finite orthogonal sums

Section 44: an object has chain length at most `a` when it embeds isometrically in a finite sum of words of
length at most `a` in the full chains and their duals; ranges preserve this property and products add the
bounds.

An isometric embedding of `A` into an orthogonal sum of objects `F x`, `x` running through a list `xs`, is a
family of maps `f_x : A → F x` with `∑ f_x f_x^* = 1` (`RowIso`). Families compose with isometries
(`RowIso.comp`) and with isometries of the summands (`RowIso.map`), tensor with an object on either side
(`RowIso.whiskerLeft`, `RowIso.whiskerRight`: `⊗` distributes over orthogonal sums), multiply
(`RowIso.tensor`) and substitute into each other (`RowIso.bind`: a sum of sums is a sum). The orthogonal sum
of a list (`sumL`) is iterated from sums of two summands; an isometry into it is a family (`emb_sumL_iff`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-! ### Sums of lists of morphisms -/

/-- Precomposition distributes over list sums. -/
theorem comp_listSum {X Y Z : C} (e : X ⟶ Y) (l : List (Y ⟶ Z)) :
    e ≫ l.sum = (l.map (e ≫ ·)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Preadditive.comp_add, ih]

/-- Postcomposition distributes over list sums. -/
theorem listSum_comp {X Y Z : C} (l : List (X ⟶ Y)) (e : Y ⟶ Z) :
    l.sum ≫ e = (l.map (· ≫ e)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Preadditive.add_comp, ih]

/-- Left whiskering distributes over list sums. -/
theorem whiskerLeft_listSum (Z : C) {X Y : C} (l : List (X ⟶ Y)) :
    Z ◁ l.sum = (l.map (Z ◁ ·)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [MonoidalPreadditive.whiskerLeft_add, ih]

/-- Right whiskering distributes over list sums. -/
theorem listSum_whiskerRight {X Y : C} (l : List (X ⟶ Y)) (Z : C) :
    l.sum ▷ Z = (l.map (· ▷ Z)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [MonoidalPreadditive.add_whiskerRight, ih]

/-- The tensor product distributes over list sums in the right factor. -/
theorem tensorHom_listSum {X Y X' Y' : C} (f : X ⟶ Y) (l : List (X' ⟶ Y')) :
    f ⊗ₘ l.sum = (l.map (f ⊗ₘ ·)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [MonoidalPreadditive.tensor_add, ih]

/-- The tensor product distributes over list sums in the left factor. -/
theorem listSum_tensorHom {X Y X' Y' : C} (l : List (X ⟶ Y)) (f : X' ⟶ Y') :
    l.sum ⊗ₘ f = (l.map (· ⊗ₘ f)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [MonoidalPreadditive.add_tensor, ih]

/-- The sum over a `flatMap` is the sum of the sums over the parts. -/
theorem listSum_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-! ### Families of maps into the summands -/

variable (d : MonoidalDagger C)

/-- The Gram sum `∑ f_x f_x^*` of a family of maps out of `A`. -/
def gram {ι : Type*} {A : C} {F : ι → C} (f : List (Σ x : ι, A ⟶ F x)) : A ⟶ A :=
  (f.map fun p => p.2 ≫ d.adjoint p.2).sum

/-- **An isometric embedding into an orthogonal sum** (Section 44): a family of maps `f_x : A → F x`, one for each
entry `x` of the list `xs`, with `∑ f_x f_x^* = 1`. -/
def RowIso {ι : Type*} (A : C) (F : ι → C) (xs : List ι) : Prop :=
  ∃ f : List (Σ x : ι, A ⟶ F x), f.map Sigma.fst = xs ∧ gram d f = 𝟙 A

variable {d}

/-- The Gram map of the empty list is zero. -/
theorem gram_nil {ι : Type*} {A : C} {F : ι → C} : gram d ([] : List (Σ x : ι, A ⟶ F x)) = 0 := rfl

/-- The Gram map of `p :: f` adds `p ≫ p†` to the Gram map of `f`. -/
theorem gram_cons {ι : Type*} {A : C} {F : ι → C} (p : Σ x : ι, A ⟶ F x) (f : List (Σ x : ι, A ⟶ F x)) :
    gram d (p :: f) = p.2 ≫ d.adjoint p.2 + gram d f := by
  simp [gram]

/-- The Gram sum of a family indexed by the entries of a list. -/
theorem gram_map' {α : Type*} {A : C} {F : α → C} (l : List α) (f : ∀ a, A ⟶ F a) :
    gram d (l.map fun a => (⟨a, f a⟩ : Σ x : α, A ⟶ F x)) = (l.map fun a => f a ≫ d.adjoint (f a)).sum := by
  simp only [gram, List.map_map, Function.comp_def]

/-- The Gram map of a concatenation is the sum of the Gram maps. -/
theorem gram_append {ι : Type*} {A : C} {F : ι → C} (f g : List (Σ x : ι, A ⟶ F x)) :
    gram d (f ++ g) = gram d f + gram d g := by
  simp [gram]

/-- The Gram sum after composing with a map on the left. -/
theorem gram_comp {ι : Type*} {A B : C} {F : ι → C} (e : A ⟶ B) (f : List (Σ x : ι, B ⟶ F x)) :
    gram d (f.map fun p => (⟨p.1, e ≫ p.2⟩ : Σ x : ι, A ⟶ F x)) = e ≫ gram d f ≫ d.adjoint e := by
  simp only [gram, List.map_map, Function.comp_def, listSum_comp, comp_listSum, d.adjoint_comp,
    Category.assoc]

/-- **Composing with an isometry.** -/
theorem RowIso.comp {ι : Type*} {A B : C} {F : ι → C} {xs : List ι} {e : A ⟶ B} (he : IsIsometry d e)
    (h : RowIso d B F xs) : RowIso d A F xs := by
  obtain ⟨f, hf, hs⟩ := h
  refine ⟨f.map fun p => ⟨p.1, e ≫ p.2⟩, ?_, ?_⟩
  · rw [← hf, List.map_map]; rfl
  · rw [gram_comp, hs, Category.id_comp]; exact he

/-- **Isometries of the summands**, and a change of the indices. -/
theorem RowIso.map {ι κ : Type*} {A : C} {F : ι → C} {G : κ → C} {xs : List ι} (h : RowIso d A F xs)
    (σ : ι → κ) (e : ∀ x, F x ⟶ G (σ x)) (he : ∀ x ∈ xs, IsIsometry d (e x)) :
    RowIso d A G (xs.map σ) := by
  obtain ⟨f, hf, hs⟩ := h
  refine ⟨f.map fun p => ⟨σ p.1, p.2 ≫ e p.1⟩, ?_, ?_⟩
  · rw [← hf, List.map_map, List.map_map]; rfl
  · rw [← hs]
    simp only [gram, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have hx : p.1 ∈ xs := hf ▸ List.mem_map_of_mem hp
    simp only [Function.comp_apply, d.adjoint_comp, Category.assoc]
    rw [← Category.assoc (e p.1), he p.1 hx, Category.id_comp]

/-- **Tensoring with an object on the left** distributes over the orthogonal sum. -/
theorem RowIso.whiskerLeft {ι : Type*} {A : C} {F : ι → C} {xs : List ι} (Z : C) (h : RowIso d A F xs) :
    RowIso d (Z ⊗ A) (fun x => Z ⊗ F x) xs := by
  obtain ⟨f, hf, hs⟩ := h
  refine ⟨f.map fun p => ⟨p.1, Z ◁ p.2⟩, ?_, ?_⟩
  · rw [← hf, List.map_map]; rfl
  · have e : gram d (f.map fun p => (⟨p.1, Z ◁ p.2⟩ : Σ x, Z ⊗ A ⟶ Z ⊗ F x)) = Z ◁ gram d f := by
      simp only [gram, List.map_map, Function.comp_def, whiskerLeft_listSum, d.adjoint_whiskerLeft,
        MonoidalCategory.whiskerLeft_comp]
    rw [e, hs, MonoidalCategory.whiskerLeft_id]

/-- **Tensoring with an object on the right** distributes over the orthogonal sum. -/
theorem RowIso.whiskerRight {ι : Type*} {A : C} {F : ι → C} {xs : List ι} (h : RowIso d A F xs) (Z : C) :
    RowIso d (A ⊗ Z) (fun x => F x ⊗ Z) xs := by
  obtain ⟨f, hf, hs⟩ := h
  refine ⟨f.map fun p => ⟨p.1, p.2 ▷ Z⟩, ?_, ?_⟩
  · rw [← hf, List.map_map]; rfl
  · have e : gram d (f.map fun p => (⟨p.1, p.2 ▷ Z⟩ : Σ x, A ⊗ Z ⟶ F x ⊗ Z)) = gram d f ▷ Z := by
      simp only [gram, List.map_map, Function.comp_def, listSum_whiskerRight, d.adjoint_whiskerRight,
        MonoidalCategory.comp_whiskerRight]
    rw [e, hs, MonoidalCategory.id_whiskerRight]

/-- The Gram map of a flat map is the sum of the Gram maps. -/
theorem gram_flatMap {α κ : Type*} {A : C} {G : κ → C} (f : List α) (h : α → List (Σ y : κ, A ⟶ G y)) :
    gram d (f.flatMap h) = (f.map fun p => gram d (h p)).sum := by
  simp only [gram, listSum_flatMap]

/-- **Products of two embeddings into orthogonal sums** embed into the sum of the products. -/
theorem RowIso.tensor {ι κ : Type*} {A B : C} {F : ι → C} {G : κ → C} {xs : List ι} {ys : List κ}
    (h₁ : RowIso d A F xs) (h₂ : RowIso d B G ys) :
    RowIso d (A ⊗ B) (fun p : ι × κ => F p.1 ⊗ G p.2) (xs.flatMap fun x => ys.map fun y => (x, y)) := by
  obtain ⟨f, hf, hs⟩ := h₁
  obtain ⟨g, hg, ht⟩ := h₂
  refine ⟨f.flatMap fun p => g.map fun q => (⟨(p.1, q.1), p.2 ⊗ₘ q.2⟩ : Σ z : ι × κ, A ⊗ B ⟶ F z.1 ⊗ G z.2),
    ?_, ?_⟩
  · rw [← hf, ← hg, List.map_flatMap, List.flatMap_map]
    congr 1; funext p
    rw [List.map_map, List.map_map]; rfl
  · have e : ∀ p : Σ x : ι, A ⟶ F x,
        gram d (g.map fun q => (⟨(p.1, q.1), p.2 ⊗ₘ q.2⟩ : Σ z : ι × κ, A ⊗ B ⟶ F z.1 ⊗ G z.2)) =
          (p.2 ≫ d.adjoint p.2) ⊗ₘ gram d g := by
      intro p
      simp only [gram, List.map_map, Function.comp_def, tensorHom_listSum, adjoint_tensorHom',
        tensorHom_comp_tensorHom]
    rw [gram_flatMap]
    simp only [e, ht]
    have h' : (f.map fun p => (p.2 ≫ d.adjoint p.2) ⊗ₘ 𝟙 B).sum = gram d f ⊗ₘ 𝟙 B := by
      rw [gram, listSum_tensorHom, List.map_map]; rfl
    rw [h', hs, MonoidalCategory.id_tensorHom_id]

/-- **A sum of sums is a sum** (`bind`): substitute an embedding of each summand into a further orthogonal sum,
keeping a property of the new summands. -/
theorem RowIso.bind {ι κ : Type*} {A : C} {F : ι → C} {G : κ → C} {xs : List ι} (Q : κ → Prop)
    (h : RowIso d A F xs) (hb : ∀ x ∈ xs, ∃ ys : List κ, (∀ y ∈ ys, Q y) ∧ RowIso d (F x) G ys) :
    ∃ ys : List κ, (∀ y ∈ ys, Q y) ∧ RowIso d A G ys := by
  obtain ⟨f, hf, hs⟩ := h
  have key : ∀ f' : List (Σ x : ι, A ⟶ F x), (∀ p ∈ f', p.1 ∈ xs) →
      ∃ g : List (Σ y : κ, A ⟶ G y), (∀ q ∈ g, Q q.1) ∧ gram d g = gram d f' := by
    intro f'
    induction f' with
    | nil => exact fun _ => ⟨[], by simp, rfl⟩
    | cons p f' ih =>
      intro hm
      obtain ⟨g', hQ', hg'⟩ := ih fun q hq => hm q (List.mem_cons_of_mem _ hq)
      obtain ⟨ys, hQ, k, hk, hks⟩ := hb p.1 (hm p List.mem_cons_self)
      refine ⟨(k.map fun q => ⟨q.1, p.2 ≫ q.2⟩) ++ g', ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
          exact hQ q'.1 (hk ▸ List.mem_map_of_mem hq')
        · exact hQ' q hq
      · rw [gram_append, gram_comp, hks, Category.id_comp, hg', gram_cons]
  obtain ⟨g, hQ, hg⟩ := key f fun p hp => hf ▸ List.mem_map_of_mem hp
  refine ⟨g.map Sigma.fst, ?_, g, rfl, hg.trans hs⟩
  intro y hy
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
  exact hQ q hq

/-! ### The orthogonal sum of a list -/

variable (d) in
/-- **The orthogonal sum of a list of objects**, iterated from sums of two summands. -/
def sumL (sums : HasOrthSums d) : List C → C
  | [] => (sums 0 Fin.elim0).choose
  | A :: L => (sums 2 ![A, sumL sums L]).choose

/-- The empty sum. -/
def sumLNil (sums : HasOrthSums d) : OrthDecomp d (sumL d sums []) 0 Fin.elim0 :=
  (sums 0 Fin.elim0).choose_spec.some

/-- The sum of a nonempty list, as a sum of two summands. -/
def sumLCons (sums : HasOrthSums d) (A : C) (L : List C) :
    OrthDecomp d (sumL d sums (A :: L)) 2 ![A, sumL d sums L] :=
  (sums 2 ![A, sumL d sums L]).choose_spec.some

/-- The orthogonal sum of no objects has zero identity. -/
theorem sumL_nil_id (sums : HasOrthSums d) : 𝟙 (sumL d sums []) = 0 := by
  rw [← (sumLNil sums).total]; simp

/-- The inclusion of the first summand. -/
def sumLInl (sums : HasOrthSums d) (A : C) (L : List C) : A ⟶ sumL d sums (A :: L) :=
  (sumLCons sums A L).ι 0

/-- The inclusion of the sum of the remaining summands. -/
def sumLInr (sums : HasOrthSums d) (A : C) (L : List C) : sumL d sums L ⟶ sumL d sums (A :: L) :=
  (sumLCons sums A L).ι 1

/-- The first inclusion into an orthogonal sum is an isometry. -/
theorem sumL_inl_iso (sums : HasOrthSums d) (A : C) (L : List C) :
    sumLInl sums A L ≫ d.adjoint (sumLInl sums A L) = 𝟙 A :=
  (sumLCons sums A L).iso 0

/-- The second inclusion into an orthogonal sum is an isometry. -/
theorem sumL_inr_iso (sums : HasOrthSums d) (A : C) (L : List C) :
    sumLInr sums A L ≫ d.adjoint (sumLInr sums A L) = 𝟙 _ :=
  (sumLCons sums A L).iso 1

/-- The two inclusions into an orthogonal sum are orthogonal. -/
theorem sumL_inl_inr (sums : HasOrthSums d) (A : C) (L : List C) :
    sumLInl sums A L ≫ d.adjoint (sumLInr sums A L) = 0 :=
  (sumLCons sums A L).orth 0 1 (by decide)

/-- The two inclusions into an orthogonal sum are orthogonal in the other order. -/
theorem sumL_inr_inl (sums : HasOrthSums d) (A : C) (L : List C) :
    sumLInr sums A L ≫ d.adjoint (sumLInl sums A L) = 0 :=
  (sumLCons sums A L).orth 1 0 (by decide)

/-- The two range projections of an orthogonal sum add up to the identity. -/
theorem sumL_total (sums : HasOrthSums d) (A : C) (L : List C) :
    d.adjoint (sumLInl sums A L) ≫ sumLInl sums A L +
      d.adjoint (sumLInr sums A L) ≫ sumLInr sums A L = 𝟙 _ := by
  rw [← (sumLCons sums A L).total, Fin.sum_univ_two]; rfl

/-- A map into the sum gives a family with the same Gram. -/
theorem family_of_map (sums : HasOrthSums d) {ι : Type*} (F : ι → C) :
    ∀ (xs : List ι) {A : C} (e : A ⟶ sumL d sums (xs.map F)),
      ∃ f : List (Σ x : ι, A ⟶ F x), f.map Sigma.fst = xs ∧ gram d f = e ≫ d.adjoint e
  | [], A, e => by
    refine ⟨[], rfl, ?_⟩
    have : e = 0 := by
      rw [← Category.comp_id e]
      change e ≫ 𝟙 (sumL d sums []) = 0
      rw [sumL_nil_id, Limits.comp_zero]
    rw [this, Limits.zero_comp]; rfl
  | x :: xs, A, e => by
    let e' : A ⟶ sumL d sums (F x :: xs.map F) := e
    obtain ⟨f, hf, hs⟩ := family_of_map sums F xs (e' ≫ d.adjoint (sumLInr sums (F x) (xs.map F)))
    refine ⟨⟨x, e' ≫ d.adjoint (sumLInl sums (F x) (xs.map F))⟩ :: f, by simp [hf], ?_⟩
    rw [gram_cons, hs]
    change (e' ≫ d.adjoint (sumLInl _ _ _)) ≫ d.adjoint (e' ≫ d.adjoint (sumLInl _ _ _)) +
      (e' ≫ d.adjoint (sumLInr _ _ _)) ≫ d.adjoint (e' ≫ d.adjoint (sumLInr _ _ _)) = e' ≫ d.adjoint e'
    simp only [d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
    rw [← Preadditive.comp_add]
    congr 1
    rw [← Category.assoc (d.adjoint (sumLInl _ _ _)), ← Category.assoc (d.adjoint (sumLInr _ _ _)),
      ← Preadditive.add_comp, sumL_total, Category.id_comp]

/-- A family gives a map into the sum with the same Gram. -/
theorem map_of_family (sums : HasOrthSums d) {ι : Type*} (F : ι → C) {A : C} :
    ∀ (f : List (Σ x : ι, A ⟶ F x)) (xs : List ι), f.map Sigma.fst = xs →
      ∃ e : A ⟶ sumL d sums (xs.map F), e ≫ d.adjoint e = gram d f
  | [], xs, hxs => by
    subst hxs
    exact ⟨0, by simp [gram]⟩
  | p :: f, xs, hxs => by
    subst hxs
    obtain ⟨e, he⟩ := map_of_family sums F f _ rfl
    let i₀ := sumLInl sums (F p.1) ((f.map Sigma.fst).map F)
    let i₁ := sumLInr sums (F p.1) ((f.map Sigma.fst).map F)
    refine ⟨p.2 ≫ i₀ + e ≫ i₁, ?_⟩
    rw [gram_cons, ← he]
    have h00 : i₀ ≫ d.adjoint i₀ = 𝟙 _ := sumL_inl_iso _ _ _
    have h11 : i₁ ≫ d.adjoint i₁ = 𝟙 _ := sumL_inr_iso _ _ _
    have h01 : i₀ ≫ d.adjoint i₁ = 0 := sumL_inl_inr _ _ _
    have h10 : i₁ ≫ d.adjoint i₀ = 0 := sumL_inr_inl _ _ _
    simp only [map_add, d.adjoint_comp, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    simp only [← Category.assoc i₀, ← Category.assoc i₁, h00, h11, h01, h10, Category.id_comp,
      Limits.zero_comp, Limits.comp_zero, add_zero, zero_add]

/-- **An isometry into the orthogonal sum of a list is a family of maps with Gram sum one.** -/
theorem emb_sumL_iff (sums : HasOrthSums d) {ι : Type*} {A : C} {F : ι → C} {xs : List ι} :
    (∃ e : A ⟶ sumL d sums (xs.map F), IsIsometry d e) ↔ RowIso d A F xs := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨f, hf, hs⟩ := family_of_map sums F xs e
    exact ⟨f, hf, hs.trans he⟩
  · rintro ⟨f, hf, hs⟩
    obtain ⟨e, he⟩ := map_of_family sums F f xs hf
    exact ⟨e, he.trans hs⟩

end SymPlGH.Decision.Loops.Cut
