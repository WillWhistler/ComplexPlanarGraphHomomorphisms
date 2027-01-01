module

public import SymPlGH.Decision.Loops.Cut.OddGradedParts

/-!
# Dimensions of paths and of products of parts at a sum of corners (Theorem 44.4)

Step 2 of the proof of Theorem 44.4 (*the dimension of a path*): a path of `k ≥ 1` parts has dimension at most
`n_P^k`, and an empty path at most `n_num`; Step 4: a grade wire `s = s₀ ⊕ (e − c_*)N` has dimension at most
`n_P^{l_s} + n_num`, the wire `D` of a relation is a direct sum over the chosen components of paths, and the wire
`A_C` of a carried wire is one path.

* `card_eq_of_iso_obj`: isomorphic objects are realized with the same size;
* `card_le_of_total`: an object whose identity is a sum of maps through finitely many objects is realized with at
  most the sum of their sizes;
* `card_path_le_of_ne`: a nonempty cut path of `n` occurrences realized with at most `p` coordinates each is realized
  with at most `p^n` coordinates (no factor of the reference);
* `flatIso`, `card_flat_iso`: an isomorphism of a corner is flattened to an isomorphism;
* `FlatGood`: a range of a corner that is isomorphic to the unit of the corner or whose flattening has at most `q^n`
  coordinates; closed under products (`FlatGood.tensor`, `FlatGood.rprodL`, `FlatGood.lprodL`), and then realized
  with at most the size of the flattened unit times `q^n` (`FlatGood.card_le`);
* `card_flatUnits_le`: the flattened units of the corners and of the complement of their sum have sizes adding up to
  at most the size of the reference;
* `SumParts.card_le_of_good`: **a range of the sum whose parts are good at `n` has at most `k q^n` coordinates**, `k`
  the size of the reference;
* `card_flat_tensor_le_of_good`: a flattened range of one corner followed by a range with parts.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Bounded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Tensor.Symmetry
open scoped Matrix

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-! ### Sizes in a realized category -/

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **Isomorphic objects are realized with the same size.** -/
theorem card_eq_of_iso_obj {X Y : C} (i : X ≅ Y) :
    Fintype.card (G.obj X).bim.ι = Fintype.card (G.obj Y).bim.ι :=
  card_eq_of_iso ⟨G.map i.hom, G.map i.inv, by rw [← G.map_comp, i.hom_inv_id, G.map_id],
    by rw [← G.map_comp, i.inv_hom_id, G.map_id]⟩

/-- **A sum of maps through finitely many objects equal to the identity** bounds the size by the sum of their
sizes. -/
theorem card_le_of_total {X B : C} {N : ℕ} {A : Fin N → C} (f : ∀ c, X ⟶ A c) (g : ∀ c, A c ⟶ X) (f₀ : X ⟶ B)
    (g₀ : B ⟶ X) (htot : ∑ c, f c ≫ g c + f₀ ≫ g₀ = 𝟙 X) :
    Fintype.card (G.obj X).bim.ι ≤ ∑ c, Fintype.card (G.obj (A c)).bim.ι + Fintype.card (G.obj B).bim.ι := by
  classical
  have e : ∀ (s : Finset (Fin N)) (φ : Fin N → (G.obj X ⟶ G.obj X)),
      mat (∑ c ∈ s, φ c) = ∑ c ∈ s, mat (φ c) := fun s φ => map_sum (matAddHom (M := G.obj X) (N := G.obj X)) φ s
  have h1 : (1 : Matrix (G.obj X).bim.ι (G.obj X).bim.ι ℂ) =
      ∑ c, mat (G.map (g c)) * mat (G.map (f c)) + mat (G.map g₀) * mat (G.map f₀) := by
    have := congrArg (fun φ => mat (G.map φ)) htot
    simp only [map_add, map_sum, G.map_id, mat_id] at this
    rw [← this, mat_add, e]
    simp only [G.map_comp, mat_comp]
  let P : Matrix (G.obj X).bim.ι ((Σ c, (G.obj (A c)).bim.ι) ⊕ (G.obj B).bim.ι) ℂ :=
    Matrix.of fun x y => Sum.elim (fun y : Σ c, (G.obj (A c)).bim.ι => mat (G.map (g y.1)) x y.2)
      (fun b => mat (G.map g₀) x b) y
  let Q : Matrix ((Σ c, (G.obj (A c)).bim.ι) ⊕ (G.obj B).bim.ι) (G.obj X).bim.ι ℂ :=
    Matrix.of fun y x => Sum.elim (fun y : Σ c, (G.obj (A c)).bim.ι => mat (G.map (f y.1)) y.2 x)
      (fun b => mat (G.map f₀) b x) y
  have hPQ : P * Q = 1 := by
    rw [h1]
    ext x x'
    simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_sigma, Sum.elim_inl,
      Sum.elim_inr, Matrix.add_apply, Matrix.sum_apply]
  have := card_le_of_mul_eq_one P Q hPQ
  rwa [Fintype.card_sum, Fintype.card_sigma] at this

end Generic

/-! ### Nonempty cut paths -/

section Paths

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **The dimension of a nonempty path** (Theorem 44.4, Step 2: a path of `k ≥ 1` parts has dimension at most
`n_P^k`): a nonempty cut path whose occurrences are realized with at most `p` coordinates is realized with at most
`p^n` coordinates, `n` its number of occurrences. -/
theorem card_path_le_of_ne {g : LoopGraph} (S : CutSetting g d) {p : ℕ}
    (hp : ∀ t, Fintype.card (G.obj (S.tobj t)).bim.ι ≤ p) :
    ∀ X : List (Tok S.m S.Γ), X ≠ [] → Fintype.card (G.ranges.obj (S.path X)).bim.ι ≤ p ^ X.length
  | [], h => absurd rfl h
  | [t], _ => by
    show Fintype.card (G.ranges.obj (S.obj t ⊗ 𝟙_ _)).bim.ι ≤ p ^ 1
    rw [card_eq_of_iso_obj G.ranges (ρ_ (S.obj t)), pow_one]
    exact (card_ranges_le G _).trans (hp t)
  | t :: t' :: X, _ => by
    refine (card_tensor_obj_le G.ranges _ _).trans ?_
    have h1 : Fintype.card (G.ranges.obj (S.obj t)).bim.ι ≤ p := (card_ranges_le G _).trans (hp t)
    have h2 := card_path_le_of_ne S hp (t' :: X) (List.cons_ne_nil _ _)
    calc _ ≤ p * p ^ (t' :: X).length := Nat.mul_le_mul h1 h2
      _ = p ^ (t :: t' :: X).length := by
        rw [show (t :: t' :: X).length = (t' :: X).length + 1 from rfl, pow_succ, Nat.mul_comm]

end Paths

/-! ### Flattened ranges of corners -/

section Flat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (e : 𝟙_ C ⟶ 𝟙_ C)
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (G : BimFunctor (DaggerKaroubi.monoidalDagger (symDagger d e)) F)
  {ι : Type} {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))]
  (h : ∀ κ (X : TargetRanges d), Absorbs d (o κ) X → SymRange d e X) (κ : ι)

/-- Flattening keeps compositions. -/
theorem flatAtM_comp {Y Y' Y'' : TargetRanges (Corner.dagger (d := d) (o := o κ))} (f : Y ⟶ Y') (f' : Y' ⟶ Y'') :
    flatAtM e h κ (f ≫ f') = flatAtM e h κ f ≫ flatAtM e h κ f' := rfl

/-- Flattening keeps identities. -/
theorem flatAtM_id (Y : TargetRanges (Corner.dagger (d := d) (o := o κ))) :
    flatAtM e h κ (𝟙 Y) = 𝟙 _ := rfl

/-- **An isomorphism of ranges of a corner, flattened.** -/
def flatIso {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o κ))} (i : Y ≅ Y') :
    flatSAt e h κ Y ≅ flatSAt e h κ Y' where
  hom := flatAtM e h κ i.hom
  inv := flatAtM e h κ i.inv
  hom_inv_id := by rw [← flatAtM_comp, i.hom_inv_id, flatAtM_id]
  inv_hom_id := by rw [← flatAtM_comp, i.inv_hom_id, flatAtM_id]

/-- Isomorphic ranges of a corner have flattenings of the same size. -/
theorem card_flat_iso {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o κ))} (i : Y ≅ Y') :
    Fintype.card (G.obj (flatSAt e h κ Y)).bim.ι = Fintype.card (G.obj (flatSAt e h κ Y')).bim.ι :=
  card_eq_of_iso_obj G (flatIso e h κ i)

/-- The flattening of a product of ranges of a corner is realized with at most the product of the sizes. -/
theorem card_flat_tensor_le (Y Y' : TargetRanges (Corner.dagger (d := d) (o := o κ))) :
    Fintype.card (G.obj (flatSAt e h κ (Y ⊗ Y'))).bim.ι ≤
      Fintype.card (G.obj (flatSAt e h κ Y)).bim.ι * Fintype.card (G.obj (flatSAt e h κ Y')).bim.ι :=
  card_tensor_obj_le G (flatSAt e h κ Y) (flatSAt e h κ Y')

/-- **A good range of a corner at `(q, n)`**: isomorphic to the unit of the corner, or with a flattening of at most
`q^n` coordinates. -/
def FlatGood (q n : ℕ) (Y : TargetRanges (Corner.dagger (d := d) (o := o κ))) : Prop :=
  Nonempty (Y ≅ 𝟙_ _) ∨ Fintype.card (G.obj (flatSAt e h κ Y)).bim.ι ≤ q ^ n

variable {e G h κ}

/-- The unit of a corner is good. -/
theorem FlatGood.unit (q n : ℕ) : FlatGood e G h κ q n (𝟙_ _) := Or.inl ⟨Iso.refl _⟩

/-- Goodness is monotone in the exponent. -/
theorem FlatGood.mono {q n n' : ℕ} (hq : 1 ≤ q) (hn : n ≤ n') {Y : TargetRanges (Corner.dagger (d := d) (o := o κ))}
    (hY : FlatGood e G h κ q n Y) : FlatGood e G h κ q n' Y :=
  hY.imp id fun hc => hc.trans (Nat.pow_le_pow_right hq hn)

/-- **A product of good ranges is good**, at the sum of the exponents. -/
theorem FlatGood.tensor {q n n' : ℕ} (hq : 1 ≤ q) {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o κ))}
    (hY : FlatGood e G h κ q n Y) (hY' : FlatGood e G h κ q n' Y') : FlatGood e G h κ q (n + n') (Y ⊗ Y') := by
  rcases hY with ⟨⟨i⟩⟩ | hc
  · rcases hY' with ⟨⟨i'⟩⟩ | hc'
    · exact Or.inl ⟨(i ⊗ᵢ i') ≪≫ λ_ _⟩
    · refine Or.inr ?_
      rw [card_flat_iso e G h κ ((i ⊗ᵢ Iso.refl Y') ≪≫ λ_ Y')]
      exact hc'.trans (Nat.pow_le_pow_right hq (Nat.le_add_left _ _))
  · rcases hY' with ⟨⟨i'⟩⟩ | hc'
    · refine Or.inr ?_
      rw [card_flat_iso e G h κ ((Iso.refl Y ⊗ᵢ i') ≪≫ ρ_ Y)]
      exact hc.trans (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))
    · refine Or.inr ((card_flat_tensor_le e G h κ Y Y').trans ?_)
      rw [pow_add]
      exact Nat.mul_le_mul hc hc'

/-- **A good range is realized with at most the size of the flattened unit times `q^n`.** -/
theorem FlatGood.card_le {q n : ℕ} (hq : 1 ≤ q) {Y : TargetRanges (Corner.dagger (d := d) (o := o κ))}
    (hY : FlatGood e G h κ q n Y) :
    Fintype.card (G.obj (flatSAt e h κ Y)).bim.ι ≤ Fintype.card (G.obj (flatSAt e h κ (𝟙_ _))).bim.ι * q ^ n := by
  rcases hY with ⟨⟨i⟩⟩ | hc
  · rw [card_flat_iso e G h κ i]
    exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hq)
  · rw [← card_flat_iso e G h κ (λ_ Y)]
    exact (card_flat_tensor_le e G h κ _ _).trans (Nat.mul_le_mul_left _ hc)

/-- A right-nested product of good ranges is good, at the sum of the exponents. -/
theorem FlatGood.rprodL {q : ℕ} (hq : 1 ≤ q) {ι' : Type*} {A : ι' → TargetRanges (Corner.dagger (d := d) (o := o κ))}
    {n : ι' → ℕ} (hA : ∀ x, FlatGood e G h κ q (n x) (A x)) :
    ∀ w : List ι', FlatGood e G h κ q (w.map n).sum (Cut.rprodL A w)
  | [] => FlatGood.unit q 0
  | x :: w => by
    rw [List.map_cons, List.sum_cons]
    exact (hA x).tensor hq (FlatGood.rprodL hq hA w)

/-- A left-nested product of good ranges is good, at the sum of the exponents. -/
theorem FlatGood.lprodL {q : ℕ} (hq : 1 ≤ q) {ι' : Type*} {A : ι' → TargetRanges (Corner.dagger (d := d) (o := o κ))}
    {n : ι' → ℕ} (hA : ∀ x, FlatGood e G h κ q (n x) (A x)) :
    ∀ w : List ι', FlatGood e G h κ q (w.map n).sum (Cut.lprodL A w)
  | [] => FlatGood.unit q 0
  | x :: w => by
    rw [List.map_cons, List.sum_cons, Nat.add_comm]
    exact (FlatGood.lprodL hq hA w).tensor hq (hA x)

end Flat

/-! ### Ranges with parts at a sum of corners -/

section Parts

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {e : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d e)]
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (G : BimFunctor (DaggerKaroubi.monoidalDagger (symDagger d e)) F)
  {N : ℕ} {o : Fin N → (𝟙_ C ⟶ 𝟙_ C)} [∀ c, Fact (UnitProj d (o c))]
  {h : ∀ c (X : TargetRanges d), Absorbs d (o c) X → SymRange d e X}
  (horth : ∀ c c', c ≠ c' → o c ≫ o c' = 0) (he : e = ∑ c, o c)

include horth he in
/-- **The flattened units of the corners and of the complement of their sum** have sizes adding up to at most the
size of the reference. -/
theorem card_flatUnits_le :
    ∑ c, Fintype.card (G.obj (flatSAt e h c (𝟙_ _))).bim.ι +
      Fintype.card (G.obj (flatSAt e (restFam_absorbs (Fact.out : UnitProj d e) h) 0 (𝟙_ _))).bim.ι ≤ F.k := by
  have h2 := card_ge_of_orthDecomp G (unitFamDecomp e (restFam_absorbs (Fact.out : UnitProj d e) h)
    (restFam_orth horth (fun c => (Fact.out : UnitProj d (o c)).idem) he) (restFam_sum he))
  rw [card_unit_obj_eq G, Fin.sum_univ_succ] at h2
  rw [Nat.add_comm]
  exact h2

include horth he in
/-- The flattened unit of one corner has at most the size of the reference. -/
theorem card_flatUnit_le (c : Fin N) : Fintype.card (G.obj (flatSAt e h c (𝟙_ _))).bim.ι ≤ F.k := by
  have h1 := card_flatUnits_le G horth he (h := h)
  have h2 : Fintype.card (G.obj (flatSAt e h c (𝟙_ _))).bim.ι ≤
      ∑ c', Fintype.card (G.obj (flatSAt e h c' (𝟙_ _))).bim.ι :=
    Finset.single_le_sum (f := fun c' => Fintype.card (G.obj (flatSAt e h c' (𝟙_ _))).bim.ι)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  omega

include horth he in
/-- **A range of the sum whose parts at the corners are good at `(q, n)`** has at most `k q^n` coordinates, `k` the
size of the reference: its complement part lies in the flattened unit of the complement. -/
theorem SumParts.card_le_of_good {X : TargetRanges (symDagger d e)} (S : SumParts e h X) {q n : ℕ} (hq : 1 ≤ q)
    (hS : ∀ c, FlatGood e G h c q n (S.P c)) : Fintype.card (G.obj X).bim.ι ≤ F.k * q ^ n := by
  set h' := restFam_absorbs (Fact.out : UnitProj d e) h
  let ρ' : X ⟶ flatSAt e h' 0 (𝟙_ _) := S.ρ ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (flatAtUnitι e h' 0)
  have hρ' : ρ' ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint ρ' = S.ρ ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint S.ρ := by
    have hu : (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (flatAtUnitι e h' 0) ≫ flatAtUnitι e h' 0 = uact e (𝟙 _ - e) (𝟙_ _) :=
      flatAtUnit_proj e h' 0
    simp only [ρ', (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint_comp, (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint_adjoint, Category.assoc]
    rw [← Category.assoc ((DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (flatAtUnitι e h' 0)), hu, ← Category.assoc, ← uact_natural, Category.assoc,
      S.hρ, uact_comp, (unitProj_compl (Fact.out : UnitProj d e)).idem]
  have htot : ∑ c, S.π c ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (S.π c) + ρ' ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint ρ' = 𝟙 X := by
    rw [hρ']; exact S.gram he
  refine (card_le_of_total G S.π (fun c => (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (S.π c)) ρ' ((DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint ρ') htot).trans ?_
  have hb := card_flatUnits_le G horth he (h := h)
  have hq' : 1 ≤ q ^ n := Nat.one_le_pow _ _ hq
  calc ∑ c, Fintype.card (G.obj (flatSAt e h c (S.P c))).bim.ι + Fintype.card (G.obj (flatSAt e h' 0 (𝟙_ _))).bim.ι
      ≤ ∑ c, Fintype.card (G.obj (flatSAt e h c (𝟙_ _))).bim.ι * q ^ n +
          Fintype.card (G.obj (flatSAt e h' 0 (𝟙_ _))).bim.ι * q ^ n :=
        Nat.add_le_add (Finset.sum_le_sum fun c _ => (hS c).card_le hq) (Nat.le_mul_of_pos_right _ hq')
    _ = (∑ c, Fintype.card (G.obj (flatSAt e h c (𝟙_ _))).bim.ι +
          Fintype.card (G.obj (flatSAt e h' 0 (𝟙_ _))).bim.ι) * q ^ n := by
        rw [Nat.add_mul, Finset.sum_mul]
    _ ≤ F.k * q ^ n := Nat.mul_le_mul_right _ hb

include horth he in
/-- **A flattened range of one corner followed by a range with parts** has at most `k q^{n + n'}` coordinates when
the range is good at `n` and the part of the corner at `n'`. -/
theorem card_flat_tensor_le_of_good {j : Fin N} (Z : TargetRanges (Corner.dagger (d := d) (o := o j)))
    {V : TargetRanges (symDagger d e)} (S : SumParts e h V) {q n n' : ℕ} (hq : 1 ≤ q)
    (hZ : FlatGood e G h j q n Z) (hV : FlatGood e G h j q n' (S.P j)) :
    Fintype.card (G.obj (flatSAt e h j Z ⊗ V)).bim.ι ≤ F.k * q ^ (n + n') := by
  refine (card_le_of_isometry G _ (isometry_whiskerLeft_part e Z S)).trans ?_
  exact ((hZ.tensor hq hV).card_le hq).trans (Nat.mul_le_mul_right _ (card_flatUnit_le G horth he j))

end Parts

end SymPlGH.Decision.Loops.Cut
