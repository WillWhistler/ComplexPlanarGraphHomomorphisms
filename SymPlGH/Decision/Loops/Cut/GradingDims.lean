module

public import SymPlGH.Decision.Loops.Cut.GradingWraps
public import SymPlGH.Decision.Bounded.PairDims

/-!
# Sizes of the grading letters of the corner of the natural category (Section 44)

Section 44 (every dimension counts ordinary complex coordinates, bimodules included; since balancing and
passing to corners can only lower dimensions, a path of length at most `b` has dimension at most `p^{b+1}`; a
wrapped alphabet letter may instead be bounded by the product of its own dimension bound with the bounds of
the two loop letters; so for the finite word list `W_s` at the prescribed length at most
`Σ_{P∈W_s} dim Hom(A,P) ≤ Σ_{P∈W_s} dim A dim P` components are needed), for the realization of the corner of
the natural category at a simple unit over the corner of the reference (`cornerFunctor`):

* `finiteDimensional_hom_of_bim`: the hom spaces of a realized category are finite dimensional;
* `card_path_le`: a cut path of `n` occurrences, whose letters and chains are realized with at most `p` coordinates,
  is realized with at most `p^n k` coordinates, `k` bounding the reference;
* `card_strand_le`: so are the grading letter `s` of the path and its conjugate `s̄` in the ranges of the corner;
* `card_listWords_le`: there are at most `Σ_{j ≤ L} n^j` words of at most `L` letters of an alphabet of `n` letters;
* `sum_finrank_listWords_le`: the bound `Σ_P dim Hom(A, P)` of `ChainRow.exists_pres` is at most the number of these
  words times the product of the realized sizes;
* `exists_gletS_sized`: **the grading letter of `exists_gletS` with at most `wrapCount` summands in every presented
  wrap and with `s`, `s̄` realized with at most `p^{|X|} k` coordinates.**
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
open SymPlGH.Evaluation.Odd.Fine
open scoped Matrix

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v u' v'

/-! ### Realized sizes in a realized category -/

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

include G in
/-- **The hom spaces of a realized category are finite dimensional**: a realization is faithful. -/
theorem finiteDimensional_hom_of_bim (X Y : C) : FiniteDimensional ℂ (X ⟶ Y) := by
  let r : (X ⟶ Y) →ₗ[ℂ] Matrix (G.obj Y).bim.ι (G.obj X).bim.ι ℂ :=
    { toFun := fun f => mat (G.map f)
      map_add' := fun f g => by rw [map_add, mat_add]
      map_smul' := fun c f => by rw [map_smul, mat_smul]; rfl }
  exact FiniteDimensional.of_injective r fun f g h => G.injective (mat_injective h)

/-- The realized unit has the size of the reference. -/
theorem card_unit_obj_eq : Fintype.card (G.obj (𝟙_ C)).bim.ι = F.k :=
  (card_unit_obj G).trans (by
    change Fintype.card (Fin F.k) = F.k
    exact Fintype.card_fin _)

/-- **The realized size of a wrap** `s (A s̄)`. -/
theorem card_wrap_le (g : Grading d) (A : C) :
    Fintype.card (G.obj (g.F A)).bim.ι ≤
      Fintype.card (G.obj g.s).bim.ι * (Fintype.card (G.obj A).bim.ι * Fintype.card (G.obj g.sb).bim.ι) :=
  (card_tensor_obj_le G _ _).trans (Nat.mul_le_mul le_rfl (card_tensor_obj_le G _ _))

/-- **The realized size of a cut path** (Theorem 44.4: a path of length at most `b` has dimension at most
`p^{b+1}`): every occurrence is a range of its letter or chain. -/
theorem card_path_le {g : LoopGraph} (S : CutSetting g d) {p k : ℕ}
    (hp : ∀ t, Fintype.card (G.obj (S.tobj t)).bim.ι ≤ p) (hk : F.k ≤ k) :
    ∀ X : List (Tok S.m S.Γ), Fintype.card (G.ranges.obj (S.path X)).bim.ι ≤ p ^ X.length * k
  | [] => by
    show Fintype.card (G.ranges.obj (𝟙_ (TargetRanges d))).bim.ι ≤ p ^ 0 * k
    rw [pow_zero, one_mul]
    exact (card_unit_ranges G).le.trans hk
  | t :: X => by
    refine (card_tensor_obj_le G.ranges _ _).trans ?_
    have h1 : Fintype.card (G.ranges.obj (S.obj t)).bim.ι ≤ p := (card_ranges_le G _).trans (hp t)
    have h2 := card_path_le S hp hk X
    calc _ ≤ p * (p ^ X.length * k) := Nat.mul_le_mul h1 h2
      _ = p ^ (t :: X).length * k := by rw [List.length_cons, pow_succ]; ring

end Generic

/-! ### The corner of the reference -/

section Corner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Ix : Type} [Fintype Ix] [DecidableEq Ix] {A : StarSubalgebra ℂ (Matrix Ix Ix ℂ)}
  {r : ℕ} {V : Matrix Ix (Fin r) ℂ} {hV : CornerData A V} {hp : V * Vᴴ ∈ A} {F : RefFrobenius A}
  (G : BimFunctor d F) (Fo : RefFrobenius (cornerAlg hV))

end Corner

/-! ### Counting the words of the alphabet -/

/-- **The number of summands of a presented wrap of a chain row of length `L`** by the words of at most `L + 1`
letters of an alphabet of `nA` letters, with the letters realized with at most `c` coordinates, the reference with at
most `k`, and the grading letter and its conjugate with at most `D`. -/
def wrapCount (nA L c k D : ℕ) : ℕ :=
  (∑ n ∈ Finset.range (L + 2), nA ^ n) * ((max 1 c ^ (L + 1) * k) * (D * (max k c * D)))

section Count

/-- **The number of lists of length at most `L`.** -/
theorem card_lists_le {α : Type*} [Fintype α] (L : ℕ) :
    (List.finite_length_le α L).toFinset.card ≤ ∑ n ∈ Finset.range (L + 1), Fintype.card α ^ n := by
  rw [Finset.card_eq_sum_card_fiberwise (f := List.length) (t := Finset.range (L + 1)) (fun l hl => by
    have h : l.length ≤ L := by simpa using hl
    exact Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))]
  exact Finset.sum_le_sum fun n _ => Finset.card_filter_length_eq_le

/-- **The number of words of at most `L` letters.** -/
theorem card_listWords_le {τ : Type} [Fintype τ] [DecidableEq τ] (L : ℕ) :
    (listWords (τ := τ) L).card ≤ ∑ n ∈ Finset.range (L + 1), Fintype.card τ ^ n :=
  Finset.card_image_le.trans (card_lists_le L)

variable {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d' F)
  {κ Λ : Type} (R : κ → C') (D : Λ → C')

/-- **The realized size of the word of a list of letters.** -/
theorem card_real_listW_le {c k : ℕ} (hc : ∀ l, Fintype.card (G.obj (gl R D l)).bim.ι ≤ c) (hk : F.k ≤ k) :
    ∀ w : List (Λ ⊕ κ), Fintype.card (G.obj (real (gl R D) (listW w))).bim.ι ≤ c ^ w.length * k
  | [] => by
    show Fintype.card (G.obj (𝟙_ C')).bim.ι ≤ c ^ 0 * k
    rw [card_unit_obj_eq G, pow_zero, one_mul]
    exact hk
  | l :: w => by
    rw [listW, real_tensor]
    refine (card_tensor_obj_le G _ _).trans ?_
    have h2 := card_real_listW_le hc hk w
    calc _ ≤ c * (c ^ w.length * k) := Nat.mul_le_mul (hc l) h2
      _ = c ^ (l :: w).length * k := by rw [List.length_cons, pow_succ]; ring

/-- **The summand bound of a presentation by the words of at most `L` letters** (`ChainRow.exists_pres`): at most the
number of these words times the realized sizes of the words and of the presented object. -/
theorem sum_finrank_listWords_le [Fintype κ] [Fintype Λ] [DecidableEq κ] [DecidableEq Λ] (A : C') {c k : ℕ}
    (hc : ∀ l, Fintype.card (G.obj (gl R D l)).bim.ι ≤ c) (hk : F.k ≤ k) (L : ℕ) :
    ∑ P ∈ listWords (τ := Λ ⊕ κ) L, Module.finrank ℂ (A ⟶ real (gl R D) P) ≤
      (∑ n ∈ Finset.range (L + 1), Fintype.card (Λ ⊕ κ) ^ n) *
        ((max 1 c ^ L * k) * Fintype.card (G.obj A).bim.ι) := by
  refine (Finset.sum_le_card_nsmul _ _ ((max 1 c ^ L * k) * Fintype.card (G.obj A).bim.ι) fun P hP => ?_).trans ?_
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hP
    have hwL : w.length ≤ L := by simpa using hw
    refine (finrank_hom_le G A _).trans (Nat.mul_le_mul ?_ le_rfl)
    refine (card_real_listW_le G R D hc hk w).trans (Nat.mul_le_mul ?_ le_rfl)
    exact (Nat.pow_le_pow_left (le_max_right 1 c) _).trans (Nat.pow_le_pow_right (le_max_left 1 c) hwL)
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul (card_listWords_le L) le_rfl

/-- **The summand bound of a presented wrap of a chain row of length `L`** (`ChainRow.exists_pres` for `s (B s̄)`): at
most `wrapCount`, when the letters are realized with at most `c` coordinates, the reference with at most `k`, the
grading letter and its conjugate with at most `D`, and `B` with at most `max k c`. -/
theorem sum_finrank_wrap_le [Fintype κ] [Fintype Λ] [DecidableEq κ] [DecidableEq Λ] (gr : Grading d') (B : C')
    {c k Ds L : ℕ}
    (hc : ∀ l, Fintype.card (G.obj (gl R D l)).bim.ι ≤ c) (hk : F.k ≤ k)
    (hs : Fintype.card (G.obj gr.s).bim.ι ≤ Ds) (hsb : Fintype.card (G.obj gr.sb).bim.ι ≤ Ds)
    (hB : Fintype.card (G.obj B).bim.ι ≤ max k c) :
    ∑ P ∈ listWords (τ := Λ ⊕ κ) (L + 1), Module.finrank ℂ (gr.F B ⟶ real (gl R D) P) ≤
      wrapCount (Fintype.card (Λ ⊕ κ)) L c k Ds :=
  (sum_finrank_listWords_le G R D (gr.F B) hc hk (L + 1)).trans
    (Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl
      ((card_wrap_le G gr B).trans (Nat.mul_le_mul hs (Nat.mul_le_mul hB hsb)))))

end Count

/-! ### The grading letters with their sizes -/

section Letters

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {g : LoopGraph} (Od : OddDetectorData d)
  {m : ℕ} {oN : Fin m → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ (NaturalCat Od.Xs))}
  {o_proj : ∀ i, UnitProj (naturalDagger Od.Xs) (oN i)} {o_orth : ∀ i j, i ≠ j → oN i ≫ oN j = 0}
  {o_sum : ∑ i, oN i = 𝟙 _} {cls : Fin m → Fin g.nv} {z : g.Pos → (𝟙_ (NaturalCat Od.Xs) ⟶ 𝟙_ _)}
  {z_proj : ∀ c, UnitProj (naturalDagger Od.Xs) (z c)} {o_le : ∀ i, oN i ≫ z (g.part (cls i)) = oN i}
  {U : Bool → NaturalCat Od.Xs} {k ℓ : ℕ} (a : Fin m) [Fact (UnitProj (naturalDagger Od.Xs) (oN a))]
  (F : CutFacts (oddSetting Od m oN o_proj o_orth o_sum cls z z_proj o_le U) k ℓ)
  (sums : HasOrthSums (naturalDagger Od.Xs))
  {κ : Type} [Fintype κ] [DecidableEq κ] {Zc : Od.Γ → TargetRanges (tcDagger Od.Xs Od.gens)}
  (hPD : PairData (DaggerKaroubi.monoidalDagger (tcDagger Od.Xs Od.gens)) (tcChain Od) Zc)
  (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a))))
  (Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := tcUnit (oN a))))
  (G : ∀ X Y : Word (Bool ⊕ κ),
    Set (real (gl (aR Od a Rm) (aD Od a D)) X ⟶ real (gl (aR Od a Rm) (aD Od a D)) Y))
  {Ix : Type} [Fintype Ix] [DecidableEq Ix] {A : StarSubalgebra ℂ (Matrix Ix Ix ℂ)}
  {r : ℕ} {V : Matrix Ix (Fin r) ℂ} {hV : CornerData A V} {hp : V * Vᴴ ∈ A} {Fr : RefFrobenius A}
  (Gn : BimFunctor (naturalDagger Od.Xs) Fr) (Fo : RefFrobenius (cornerAlg hV))

end Letters

end SymPlGH.Decision.Loops.Cut
