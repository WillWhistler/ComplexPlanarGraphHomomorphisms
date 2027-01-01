module

public import SymPlGH.Decision.Bounded.PairSumSizes

/-!
# The dimensions of the alphabet of the sum of the corners (Theorem 44.4, Step 1; rows 15, 16)

The letters and remainders of the sum of the corners are orthogonal sums over the corners of the
flattened letters and restricted remainders of the corners. Their dimensions are bounded by the
dimensions **summed over the corners** of the restricted chain words and the restricted central
letters, not by the number of corners times a bound for one corner:

* `card_sum_le_of_orthogonal`: pairwise orthogonal isometries into one object realize at most its
  dimension in total; so the compressions of an object to the corners of a separated family have
  at most its dimension in total (`sum_card_cmpRange_le`);
* `card_sumLetter_le_sum`: a letter of the sum has dimension at most `g Z + g² Z²`, `g = |Γ|`, when
  every central letter has total dimension at most `Z` over the corners;
* `card_sumRem_le_sum`, `card_sumDualRem_le_sum`: a remainder of the sum and its dual have
  dimension at most `max W (g Z W)`, when every restricted chain word of at most `g` letters has
  total dimension at most `W` over the corners.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Compile
open SymPlGH.Decision.Compile.Bal SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-! ### Orthogonal isometries -/

section Orth

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **Pairwise orthogonal isometries into one object** are realized within its dimension in total. -/
theorem card_sum_le_of_orthogonal {ι : Type} [Fintype ι] [DecidableEq ι] {X : C} (A : ι → C)
    (j : ∀ κ, A κ ⟶ X) (hiso : ∀ κ, j κ ≫ d.adjoint (j κ) = 𝟙 _)
    (horth : ∀ κ κ', κ ≠ κ' → j κ ≫ d.adjoint (j κ') = 0) :
    ∑ κ, Fintype.card (G.obj (A κ)).bim.ι ≤ Fintype.card (G.obj X).bim.ι := by
  classical
  let P : Matrix (Σ κ, (G.obj (A κ)).bim.ι) (G.obj X).bim.ι ℂ :=
    Matrix.of fun y x => mat (G.map (d.adjoint (j y.1))) y.2 x
  let Q : Matrix (G.obj X).bim.ι (Σ κ, (G.obj (A κ)).bim.ι) ℂ :=
    Matrix.of fun x y => mat (G.map (j y.1)) x y.2
  have hPQ : P * Q = 1 := by
    ext ⟨κ, a⟩ ⟨κ', a'⟩
    have e : (P * Q) ⟨κ, a⟩ ⟨κ', a'⟩ = mat (G.map (j κ' ≫ d.adjoint (j κ))) a a' := by
      simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, G.map_comp, mat_comp]
    rw [e]
    by_cases h : κ' = κ
    · subst h
      rw [hiso, G.map_id, mat_id]
      by_cases ha : a = a'
      · subst ha; simp
      · rw [Matrix.one_apply_ne ha]
        exact (Matrix.one_apply_ne (fun e => ha (by rw [Sigma.mk.inj_iff] at e; exact eq_of_heq e.2))).symm
    · rw [horth κ' κ h, map_zero, mat_zero, Matrix.zero_apply]
      exact (Matrix.one_apply_ne (fun e => h (by rw [Sigma.mk.inj_iff] at e; exact e.1.symm))).symm
  have := card_le_of_mul_eq_one P Q hPQ
  rwa [Fintype.card_sigma] at this

end Orth

/-! ### The compressions to the corners of a separated family -/

section Cmp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {ι : Type} [Fintype ι] {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))]

theorem cproj_comp_cproj_eq_zero (hsep : CornerSep o) {κ κ' : ι} (hne : κ ≠ κ') (X : TargetRanges d) :
    cproj (o κ) X ≫ cproj (o κ') X = 0 := by
  unfold cproj
  rw [Category.assoc, ← Category.assoc (ract _ X), ← lact_natural (unitK d (o κ')) (ract (unitK d (o κ)) X),
    Category.assoc, ← Category.assoc (lact _ X), lact_comp, unitK_comp, hsep.orth hne, unitK_zero, lact_zero,
    Limits.zero_comp]

theorem cmpι_orth (hsep : CornerSep o) {κ κ' : ι} (hne : κ ≠ κ') (X : TargetRanges d) :
    cmpι (o κ) X ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι (o κ') X) = 0 := by
  have h1 := cmpι_cproj (o := o κ) X
  have h2 : (DaggerKaroubi.monoidalDagger d).adjoint (cmpι (o κ') X) =
      cproj (o κ') X ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι (o κ') X) := by
    conv_lhs => rw [← cmpι_cproj (o := o κ') X]
    rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, cproj_adjoint]
  rw [h2, ← h1, Category.assoc, ← Category.assoc (cproj _ X), cproj_comp_cproj_eq_zero hsep hne,
    Limits.zero_comp, Limits.comp_zero]

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The compressions of an object to the corners of a separated family** have at most its
dimension in total. -/
theorem sum_card_cmpRange_le (hsep : CornerSep o) (G : BimFunctor (DaggerKaroubi.monoidalDagger d) F)
    (X : TargetRanges d) :
    ∑ κ, Fintype.card (G.obj (cmpRange (o κ) X)).bim.ι ≤ Fintype.card (G.obj X).bim.ι := by
  classical
  exact card_sum_le_of_orthogonal G (fun κ => cmpRange (o κ) X) (fun κ => cmpι (o κ) X)
    (fun κ => cmpι_iso X) (fun _ _ h => cmpι_orth hsep h X)

end Cmp

/-! ### The alphabet of the sum -/

section SumDims

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {ι : Type} [Fintype ι] {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))] (hsep : CornerSep o)
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (G : BimFunctor (symDagger d (oSum o)) F)

theorem sum_mul_le_mul_sum {α : Type*} (s : Finset α) (f g : α → ℕ) :
    ∑ x ∈ s, f x * g x ≤ (∑ x ∈ s, f x) * ∑ x ∈ s, g x := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun x hx => Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx)

section Corner

variable (κ : ι) {Λ : Type} {Zl : Λ → TargetRanges d}
  (U : PairSetup (Corner.dagger (d := d) (o := o κ)) (fun l => cmp (o κ) (Zl l)))
  {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums (Corner.dagger (d := d) (o := o κ)))

/-- The dimension of a restricted central letter of the corner of `o_κ`, read in the sum. -/
abbrev cornerLetterDim (a : Λ) : ℕ := Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl a)))).bim.ι

theorem card_flatS_summand_le' (k : Fin (Fintype.card (Γ ⊕ (Γ × Γ)))) :
    Fintype.card (G.ranges.obj (flatS o hsep κ (U.summand lt k))).bim.ι ≤
      Sum.elim (fun g => cornerLetterDim hsep G κ (Zl := Zl) (lt g))
        (fun p => cornerLetterDim hsep G κ (Zl := Zl) (lt p.1) * cornerLetterDim hsep G κ (Zl := Zl) (lt p.2))
        ((PairSetup.pieceEquiv (Γ := Γ)).symm k) := by
  change Fintype.card (G.ranges.obj
    (flatS o hsep κ (realizeObj U.Z (U.piece lt ((PairSetup.pieceEquiv (Γ := Γ)).symm k))))).bim.ι ≤ _
  refine (card_ranges_le G _).trans ?_
  rcases (PairSetup.pieceEquiv (Γ := Γ)).symm k with g | ⟨g, g'⟩
  · exact le_rfl
  · exact card_cornerS_tensor_le hsep G κ _ _

theorem card_flatS_summandBar_le' (k : Fin (Fintype.card (Γ ⊕ (Γ × Γ)))) :
    Fintype.card (G.ranges.obj (flatS o hsep κ (U.summandBar lt k))).bim.ι ≤
      Sum.elim (fun g => cornerLetterDim hsep G κ (Zl := Zl) (U.Q.conj (lt g)))
        (fun p => cornerLetterDim hsep G κ (Zl := Zl) (U.Q.conj (lt p.2)) * cornerLetterDim hsep G κ (Zl := Zl) (U.Q.conj (lt p.1)))
        ((PairSetup.pieceEquiv (Γ := Γ)).symm k) := by
  let _ := U.rigid
  have e := card_obj_eq G.ranges (flatSIso hsep κ
    (realizeIso (Y := (U.piece lt ((PairSetup.pieceEquiv (Γ := Γ)).symm k))ᘁ)
      (rightDualIso (U.piecePair lt ((PairSetup.pieceEquiv (Γ := Γ)).symm k)).exactPairing inferInstance)))
  change Fintype.card (G.ranges.obj (flatS o hsep κ (realizeObj U.Z (U.piecePair lt _).dual))).bim.ι ≤ _
  rw [e]
  refine (card_ranges_le G _).trans ?_
  rcases (PairSetup.pieceEquiv (Γ := Γ)).symm k with g | ⟨g, g'⟩
  · exact le_rfl
  · exact card_cornerS_tensor_le hsep G κ _ _

/-- The letter maps of a corner: the central letters for `D`, their conjugates for `D̄`. -/
def letterIdx (b : Bool) (a : Λ) : Λ := if b then a else U.Q.conj a

/-- **A flattened letter of a corner** is realized within `Σ_g z(g) + Σ_{g,g'} z(g) z(g')`, with
the conjugate letters for `D̄`. -/
theorem card_flatS_letter_le' (b : Bool) :
    Fintype.card (G.ranges.obj (flatS o hsep κ (U.letter lt sums b))).bim.ι ≤
      ∑ g, cornerLetterDim hsep G κ (Zl := Zl) (letterIdx κ U b (lt g)) +
        ∑ p : Γ × Γ, cornerLetterDim hsep G κ (Zl := Zl) (letterIdx κ U b (lt p.1)) *
          cornerLetterDim hsep G κ (Zl := Zl) (letterIdx κ U b (lt p.2)) := by
  have key : ∀ f : Γ ⊕ (Γ × Γ) → ℕ,
      ∑ k : Fin (Fintype.card (Γ ⊕ (Γ × Γ))), f ((PairSetup.pieceEquiv (Γ := Γ)).symm k) =
        ∑ g, f (.inl g) + ∑ p, f (.inr p) := fun f => by
    rw [Equiv.sum_comp (PairSetup.pieceEquiv (Γ := Γ)).symm f, Fintype.sum_sum_type]
  cases b
  · refine (card_flatS_orthDecomp hsep G κ (U.letterBarDecomp lt sums)).trans
      ((Finset.sum_le_sum fun k _ => card_flatS_summandBar_le' hsep G κ U lt k).trans ?_)
    rw [key]
    simp only [Sum.elim_inl, Sum.elim_inr, letterIdx, Bool.false_eq_true, ite_false]
    refine Nat.add_le_add le_rfl (le_of_eq ?_)
    rw [← Equiv.sum_comp (Equiv.prodComm Γ Γ)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp
  · refine (card_flatS_orthDecomp hsep G κ (U.letterDecomp lt sums)).trans
      ((Finset.sum_le_sum fun k _ => card_flatS_summand_le' hsep G κ U lt k).trans ?_)
    rw [key]
    simp only [Sum.elim_inl, Sum.elim_inr, letterIdx, ite_true]
    exact le_rfl

/-- **The flattened `L` of a corner** is realized within `Σ_g z(g)`. -/
theorem card_flatS_L_le' :
    Fintype.card (G.ranges.obj (flatS o hsep κ (U.Lobj lt sums))).bim.ι ≤ ∑ g, cornerLetterDim hsep G κ (Zl := Zl) (lt g) := by
  refine (card_flatS_orthDecomp hsep G κ (U.Ldecomp lt sums)).trans ?_
  rw [← Equiv.sum_comp (PairSetup.letterEquiv (Γ := Γ)).symm]
  refine Finset.sum_le_sum fun k _ => ?_
  change Fintype.card (G.ranges.obj
    (flatS o hsep κ (realizeObj U.Z (U.negObj (lt ((PairSetup.letterEquiv (Γ := Γ)).symm k)))))).bim.ι ≤ _
  exact card_ranges_le G _

/-- **The flattened conjugate of `L` of a corner** is realized within `Σ_g z(ḡ)`. -/
theorem card_flatS_Lbar_le' :
    Fintype.card (G.ranges.obj (flatS o hsep κ (U.Lpair lt sums true).dual)).bim.ι ≤
      ∑ g, cornerLetterDim hsep G κ (Zl := Zl) (letterIdx κ U false (lt g)) := by
  refine (card_flatS_orthDecomp hsep G κ (U.exists_Lbar lt sums).choose_spec.some).trans ?_
  rw [← Equiv.sum_comp (PairSetup.letterEquiv (Γ := Γ)).symm]
  refine Finset.sum_le_sum fun k _ => ?_
  let _ := U.rigid
  change Fintype.card (G.ranges.obj (flatS o hsep κ (realizeObj U.Z (U.negObj (lt _))ᘁ))).bim.ι ≤ _
  exact card_ranges_le G _

end Corner


section Sum

variable (sums : HasOrthSums d) {Λ : Type} {Zl : Λ → TargetRanges d}
  (U : ∀ κ, PairSetup (Corner.dagger (d := d) (o := o κ)) (fun l => cmp (o κ) (Zl l)))
  {Γ : Type} [Fintype Γ] (lt : Γ → Λ)

/-- **A letter of the sum** has dimension at most `g Z + g² Z²` when every central letter (and every
conjugate letter) has dimension at most `Z` in total over the corners, `g = |Γ|`. -/
theorem card_sumLetter_le_sum {Z : ℕ} (b : Bool)
    (hzS : ∀ a, ∑ κ, cornerLetterDim hsep G κ (Zl := Zl) (letterIdx κ (U κ) b a) ≤ Z) :
    Fintype.card (G.ranges.obj (sumLetter hsep sums U lt b)).bim.ι ≤
      Fintype.card Γ * Z + Fintype.card Γ ^ 2 * Z ^ 2 := by
  refine (card_le_of_orthDecomp G.ranges (sumLetterDecomp hsep sums U lt b)).trans ?_
  rw [Equiv.sum_comp (cornerEnum ι) (fun κ => Fintype.card (G.ranges.obj
    (flatS o hsep κ ((U κ).letter lt (corner_has_orth_sums sums) b))).bim.ι)]
  refine (Finset.sum_le_sum fun κ _ => card_flatS_letter_le' hsep G κ (U κ) lt (corner_has_orth_sums sums) b).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset (Γ × Γ)))]
  refine Nat.add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun g _ => hzS (lt g)).trans ?_
    simp
  · refine (Finset.sum_le_sum fun p _ => (sum_mul_le_mul_sum _ _ _).trans
      (Nat.mul_le_mul (hzS (lt p.1)) (hzS (lt p.2)))).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
    ring_nf
    exact le_rfl

variable [LinearOrder Γ] (Pc : Γ → TargetRanges d) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))

/-- The dimension of a restricted chain word of the corner of `o_κ`, read in the sum. -/
abbrev wc (κ : ι) (w : List Γ) : ℕ := Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (listObj Pc w)))).bim.ι

theorem card_flatS_cword_le (κ : ι) (w : List Γ) :
    Fintype.card (G.ranges.obj (flatS o hsep κ (PairSetup.cword (o κ) Pc w))).bim.ι ≤ wc hsep G Pc κ w :=
  card_ranges_le G _

theorem card_flatS_cwordDual_le (κ : ι) (w : List Γ) :
    Fintype.card (G.ranges.obj (flatS o hsep κ (PairSetup.cwordPair (o κ) Pc selfDual w).dual)).bim.ι ≤
      wc hsep G Pc κ w.reverse := by
  obtain ⟨f, hf⟩ := PairSetup.exists_listPairT_dual Pc selfDual w
  exact (card_ranges_le G _).trans (card_cornerS_isometry hsep G κ (cmpMap (o κ) f) (cmpMap_isometry hf))

/-- **A remainder of the sum** has dimension at most `max k ((1 + g Z) W)` when every central letter
has dimension at most `Z` and every chain word of at most `g = |Γ|` letters at most `W` in total over
the corners. -/
theorem card_sumRem_le_sum {Z W : ℕ} (hzS : ∀ a, ∑ κ, cornerLetterDim hsep G κ (Zl := Zl) a ≤ Z)
    (hwS : ∀ w : List Γ, w.length ≤ Fintype.card Γ → ∑ κ, wc hsep G Pc κ w ≤ W)
    (i : Option (Finset Γ × Bool)) :
    Fintype.card (G.ranges.obj (rem (sumRem hsep sums U lt Pc) i)).bim.ι ≤ max F.k ((1 + Fintype.card Γ * Z) * W) := by
  rcases i with _ | ⟨S, ε⟩
  · exact (card_unit_ranges G).le.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  refine (card_le_of_orthDecomp G.ranges (sumRemDecomp hsep sums U lt Pc (S, ε))).trans ?_
  rw [Equiv.sum_comp (cornerEnum ι) (fun κ => Fintype.card (G.ranges.obj
    (flatS o hsep κ ((U κ).remObjO lt (corner_has_orth_sums sums) Pc (S, ε)))).bim.ι)]
  have hS : (S.sort (· ≤ ·)).length ≤ Fintype.card Γ := by
    rw [Finset.length_sort]; exact Finset.card_le_univ S
  have hL : ∑ κ, ∑ g, cornerLetterDim hsep G κ (Zl := Zl) (lt g) ≤ Fintype.card Γ * Z := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun g _ => hzS (lt g)).trans ?_
    simp
  cases ε
  · have e : ∀ κ, Fintype.card (G.ranges.obj
        (flatS o hsep κ ((U κ).remObjO lt (corner_has_orth_sums sums) Pc (S, false)))).bim.ι ≤
        wc hsep G Pc κ (S.sort (· ≤ ·)) := fun κ =>
      (le_of_eq (card_obj_eq G.ranges (flatSIso hsep κ (λ_ _)))).trans (card_flatS_cword_le hsep G Pc κ _)
    refine (Finset.sum_le_sum fun κ _ => e κ).trans ((hwS _ hS).trans ?_)
    exact Nat.le_mul_of_pos_left _ (by omega)
  · have e : ∀ κ, Fintype.card (G.ranges.obj
        (flatS o hsep κ ((U κ).remObjO lt (corner_has_orth_sums sums) Pc (S, true)))).bim.ι ≤
        (∑ g, cornerLetterDim hsep G κ (Zl := Zl) (lt g)) * wc hsep G Pc κ (S.sort (· ≤ ·)) := fun κ =>
      (card_tensor_obj_le G.ranges (flatS o hsep κ ((U κ).Lpow lt (corner_has_orth_sums sums) true))
        (flatS o hsep κ (PairSetup.cword (o κ) Pc (S.sort (· ≤ ·))))).trans (Nat.mul_le_mul
        (card_flatS_L_le' hsep G κ (U κ) lt (corner_has_orth_sums sums)) (card_flatS_cword_le hsep G Pc κ _))
    refine (Finset.sum_le_sum fun κ _ => e κ).trans ((sum_mul_le_mul_sum _ _ _).trans ?_)
    refine (Nat.mul_le_mul hL (hwS _ hS)).trans ?_
    exact Nat.mul_le_mul_right _ (by omega)

/-- **The dual of a remainder of the sum** has dimension at most `max k ((1 + g Z) W)`. -/
theorem card_sumDualRem_le_sum {Z W : ℕ} (hzC : ∀ a, ∑ κ, cornerLetterDim hsep G κ (Zl := Zl) (letterIdx κ (U κ) false a) ≤ Z)
    (hwS : ∀ w : List Γ, w.length ≤ Fintype.card Γ → ∑ κ, wc hsep G Pc κ w ≤ W)
    (i : Option (Finset Γ × Bool)) :
    Fintype.card (G.ranges.obj (sumDualRem hsep sums U lt Pc selfDual i)).bim.ι ≤
      max F.k ((1 + Fintype.card Γ * Z) * W) := by
  rcases i with _ | ⟨S, ε⟩
  · exact (card_unit_ranges G).le.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  refine (card_le_of_orthDecomp G.ranges (cornerSumDecomp o sums fun κ =>
    flatS o hsep κ ((U κ).dualRemO lt (corner_has_orth_sums sums) Pc selfDual (some (S, ε))))).trans ?_
  rw [Equiv.sum_comp (cornerEnum ι) (fun κ => Fintype.card (G.ranges.obj
    (flatS o hsep κ ((U κ).dualRemO lt (corner_has_orth_sums sums) Pc selfDual (some (S, ε))))).bim.ι)]
  have hS : (S.sort (· ≤ ·)).reverse.length ≤ Fintype.card Γ := by
    rw [List.length_reverse, Finset.length_sort]; exact Finset.card_le_univ S
  have hL : ∑ κ, ∑ g, cornerLetterDim hsep G κ (Zl := Zl) (letterIdx κ (U κ) false (lt g)) ≤ Fintype.card Γ * Z := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun g _ => hzC (lt g)).trans ?_
    simp
  cases ε
  · have e : ∀ κ, Fintype.card (G.ranges.obj
        (flatS o hsep κ ((U κ).dualRemO lt (corner_has_orth_sums sums) Pc selfDual (some (S, false))))).bim.ι ≤
        wc hsep G Pc κ (S.sort (· ≤ ·)).reverse := fun κ =>
      (le_of_eq (card_obj_eq G.ranges (flatSIso hsep κ (ρ_ _)))).trans (card_flatS_cwordDual_le hsep G Pc selfDual κ _)
    refine (Finset.sum_le_sum fun κ _ => e κ).trans ((hwS _ hS).trans ?_)
    exact Nat.le_mul_of_pos_left _ (by omega)
  · have e : ∀ κ, Fintype.card (G.ranges.obj
        (flatS o hsep κ ((U κ).dualRemO lt (corner_has_orth_sums sums) Pc selfDual (some (S, true))))).bim.ι ≤
        wc hsep G Pc κ (S.sort (· ≤ ·)).reverse * ∑ g, cornerLetterDim hsep G κ (Zl := Zl) (letterIdx κ (U κ) false (lt g)) :=
      fun κ => (card_tensor_obj_le G.ranges
        (flatS o hsep κ (PairSetup.cwordPair (o κ) Pc selfDual (S.sort (· ≤ ·))).dual)
        (flatS o hsep κ ((U κ).Lpair lt (corner_has_orth_sums sums) true).dual)).trans
          (Nat.mul_le_mul (card_flatS_cwordDual_le hsep G Pc selfDual κ _)
            (card_flatS_Lbar_le' hsep G κ (U κ) lt (corner_has_orth_sums sums)))
    refine (Finset.sum_le_sum fun κ _ => e κ).trans ((sum_mul_le_mul_sum _ _ _).trans ?_)
    refine (Nat.mul_le_mul (hwS _ hS) hL).trans ?_
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)

end Sum

end SumDims

end SymPlGH.Decision.Bounded
