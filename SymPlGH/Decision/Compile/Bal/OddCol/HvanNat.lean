module

public import SymPlGH.Decision.Compile.Bal.OddCol.NatComp

@[expose] public section

attribute [local simp] Function.swap

/-!
# The blocks of a realized map as maps between the products of the cut letters

See Section 44. The block of a realized map of the graded table at the cut letters
is a realized map (`block_gNat`): it is built from the map, the bridges and the coherence maps. Its preimage in the
ranges of the natural category is a map between the products of the cut letters read on the names
(`real_word_cutLc`), nonzero when the block is (`exists_natBlock`); a product with a zero cut letter is a zero object
(`real_LcN_zero`), so the cut letters of both paths of a nonzero block are nonzero (`exists_natBlock_nz`). The products
and the cut letters along a word depend only on the indices (`idxPw`, `idxCuts`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### Products and cut letters over an index type -/

section Idx

variable {Λ κ I : Type}

/-- **The product word of the cut letters along a word with given end and inner indices**, over an index type. -/
def idxPw : List (Λ ⊕ κ) → I → I → List I → Word (((Λ ⊕ κ) × I × I) ⊕ (I × I))
  | [], i, k, _ => .letter (.inr (i, k))
  | [x], i, k, _ => .letter (.inl (x, i, k))
  | x :: x' :: w, i, k, p => match p with
    | [] => .letter (.inl (x, i, k))
    | j :: p => .tensor (.letter (.inl (x, i, j))) (idxPw (x' :: w) j k p)

/-- **The cut letters along a word with given end and inner indices**, over an index type. -/
def idxCuts : List (Λ ⊕ κ) → I → I → List I → List (((Λ ⊕ κ) × I × I) ⊕ (I × I))
  | [], i, k, _ => [.inr (i, k)]
  | [x], i, k, _ => [.inl (x, i, k)]
  | x :: x' :: w, i, k, p => match p with
    | [] => [.inl (x, i, k)]
    | j :: p => .inl (x, i, j) :: idxCuts (x' :: w) j k p

end Idx

section Br

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κo Λo : Type} {Ro : κo → C} {Do : Λo → C} (br : Bridges d Ro Do)

/-- The product word of the cut letters depends only on the indices. -/
theorem PwI_eq_idxPw : ∀ (w : List (Λo ⊕ κo)) (i k : br.I) (p : List br.I), GradRd.PwI br w i k p = idxPw w i k p
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | _ :: _ :: _, _, _, [] => rfl
  | x :: x' :: w, i, k, j :: p => by
    show Word.tensor (.letter (.inl (x, i, j))) (GradRd.PwI br (x' :: w) j k p) =
      Word.tensor (.letter (.inl (x, i, j))) (idxPw (x' :: w) j k p)
    rw [PwI_eq_idxPw (x' :: w) j k p]

/-- The cut letters along a word depend only on the indices. -/
theorem cutLsI_eq_idxCuts : ∀ (w : List (Λo ⊕ κo)) (i k : br.I) (p : List br.I),
    GradRd.cutLsI br w i k p = idxCuts w i k p
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | _ :: _ :: _, _, _, [] => rfl
  | x :: x' :: w, i, k, j :: p => by
    show .inl (x, i, j) :: GradRd.cutLsI br (x' :: w) j k p = .inl (x, i, j) :: idxCuts (x' :: w) j k p
    rw [cutLsI_eq_idxCuts (x' :: w) j k p]


/-- **A product with a zero cut letter is a zero object**, for any reading of the cut letters. -/
theorem real_PwI_zero {C' : Type*} [Category C'] [MonoidalCategory C'] [Preadditive C'] [MonoidalPreadditive C']
    (Lam : Cut.CL br → C') (Z : Cut.CL br → Prop) (hz : ∀ t, ¬ Z t → 𝟙 (Lam t) = 0) :
    ∀ (w : List (Λo ⊕ κo)) (i k : br.I) (p : List br.I),
      (∃ t ∈ GradRd.cutLsI br w i k p, ¬ Z t) → 𝟙 (real Lam (GradRd.PwI br w i k p)) = 0
  | [], i, k, _, ⟨t, ht, hn⟩ => by
    obtain rfl : t = .inr (i, k) := List.mem_singleton.1 ht
    exact hz _ hn
  | [x], i, k, _, ⟨t, ht, hn⟩ => by
    obtain rfl : t = .inl (x, i, k) := List.mem_singleton.1 ht
    exact hz _ hn
  | x :: _ :: _, i, k, [], ⟨t, ht, hn⟩ => by
    obtain rfl : t = .inl (x, i, k) := List.mem_singleton.1 ht
    exact hz _ hn
  | x :: x' :: w, i, k, l :: p, ⟨t, ht, hn⟩ => by
    show 𝟙 (Lam (.inl (x, i, l)) ⊗ real Lam (GradRd.PwI br (x' :: w) l k p)) = 0
    rcases List.mem_cons.1 ht with rfl | ht
    · rw [← id_tensorHom_id, hz _ hn, MonoidalPreadditive.zero_tensor]
    · rw [← id_tensorHom_id, real_PwI_zero Lam Z hz (x' :: w) l k p ⟨t, ht, hn⟩, MonoidalPreadditive.tensor_zero]

end Br

/-- A map between identifications of objects with its source and target vanishes only when the map does. -/
theorem eq_zero_of_eqToHom_conj {C' : Type*} [Category C'] [Preadditive C'] {X X' Y Y' : C'} (a : X = X')
    (b : Y' = Y) {f : X' ⟶ Y'} (h : eqToHom a ≫ f ≫ eqToHom b = 0) : f = 0 := by
  subst a b
  simpa using h

/-! ### The blocks of a realized map -/

section Blocks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  (Wc : Bool → natRanges Od) (Oc : Bool → BimCat F)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b) (hcv : ∀ b, adj (cv b).hom = (cv b).inv)

/-- **The product of the cut letters read on its codes** in the ranges of the natural category is the product of the
cut letters read on the names. -/
theorem real_word_cutLc : ∀ W : Word (CLu Od UB),
    real (natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp (brObs Od UB)))
        (real (Cut.Lc (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv)) W).word =
      real (LcN Od G₀ e R D z Gs gc inp Wc UB) W
  | .empty => rfl
  | .letter (.inl (.inl _, _, _)) => rfl
  | .letter (.inl (.inr x, _, _)) => x.elim
  | .letter (.inr _) => rfl
  | .tensor U V => congrArg₂ (· ⊗ ·) (real_word_cutLc U) (real_word_cutLc V)

/-- **The bridges carried into the balanced data are realized maps.** -/
theorem gBridges_a_gNat (i : UB.I) : GNat Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv
    ((gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv).a i) :=
  natB_tm_natExtΦ Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv _ _ _

variable (og : OrigGen (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))))

/-- **The block of a realized original generator is a realized map** (Section 44, `f̃ = J_Y L(f) J_X^*`). -/
theorem block_gNat (hgN : GNat Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv og.φ) (i k : UB.I)
    (p q : List UB.I) :
    GNat Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv
      (GradRd.tildeI (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) i k p q
        (Cut.listc (d := BalObj.monoidalDagger (gEA Od G₀ e R D z Gs gc inp Oc (brObs Od UB))) og.φ)) := by
  have hD := (NatB.map_closed (Gk := natReal Od G₀)
    (Λ := natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp (brObs Od UB)))
    (vs := natLetterIso Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp (brObs Od UB)) cv)
    (hv := natLetterIso_unitary Od G₀ e R D z Wc Oc (gOb Od e R D Gs gc inp (brObs Od UB)) cv hcv)).dag_closed
  have ha := gBridges_a_gNat Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv
  have hJ1 := JI_in hD (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) ha (Cut.flatW (rnest og.lx)) i k p
  have hJ2 := JI_in hD (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) ha (Cut.flatW (rnest og.ly)) i k q
  have hL := hD.comp (hD.adjoint (phiW_in hD
    (Ro := woR (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))))
    (Do := woD (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB)))) (rnest og.lx)))
    (hD.comp hgN (phiW_in hD (rnest og.ly)))
  have hM := hD.whiskerLeft ((gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv).Db' i)
    (hD.whiskerRight hL ((gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv).Db k))
  exact hD.comp (hD.adjoint hJ1) (hD.comp hM hJ2)

/-- **A nonzero block of a realized original generator is the image of a nonzero map between the products of the
cut letters read on the names** in the ranges of the natural category. -/
theorem exists_natBlock (hgN : GNat Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv og.φ) (i k : UB.I)
    (p q : List UB.I)
    (h : GradRd.tildeI (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) i k p q
      (Cut.listc (d := BalObj.monoidalDagger (gEA Od G₀ e R D z Gs gc inp Oc (brObs Od UB))) og.φ) ≠ 0) :
    ∃ f : real (LcN Od G₀ e R D z Gs gc inp Wc UB)
        (GradRd.PwI (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) (Cut.flatW (rnest og.lx)) i k p) ⟶
      real (LcN Od G₀ e R D z Gs gc inp Wc UB)
        (GradRd.PwI (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) (Cut.flatW (rnest og.ly)) i k q),
      f ≠ 0 := by
  have hN := block_gNat Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv og hgN i k p q
  obtain ⟨f, hf⟩ := hN
  refine ⟨eqToHom (real_word_cutLc Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv _).symm ≫ f ≫
    eqToHom (real_word_cutLc Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv _), fun h0 => h ?_⟩
  have hf0 := eq_zero_of_eqToHom_conj _ _ h0
  subst hf0
  exact eq_zero_of_eqToHom_conj _ _ ((map_zero _).symm.trans hf).symm

variable (NZc : CLu Od UB → Prop) (hz₀ : ∀ t, ¬ NZc t → 𝟙 (LcN Od G₀ e R D z Gs gc inp Wc UB t) = 0)
include hz₀

/-- **The cut letters of both paths of a nonzero block of a realized original generator are nonzero**, and the
block is the image of a nonzero map between the products of the cut letters read on the names. -/
theorem exists_natBlock_nz (hgN : GNat Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv og.φ) (i k : UB.I)
    (p q : List UB.I)
    (h : GradRd.tildeI (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) i k p q
      (Cut.listc (d := BalObj.monoidalDagger (gEA Od G₀ e R D z Gs gc inp Oc (brObs Od UB))) og.φ) ≠ 0) :
    ∃ f : real (LcN Od G₀ e R D z Gs gc inp Wc UB)
        (GradRd.PwI (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) (Cut.flatW (rnest og.lx)) i k p) ⟶
      real (LcN Od G₀ e R D z Gs gc inp Wc UB)
        (GradRd.PwI (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) (Cut.flatW (rnest og.ly)) i k q),
      f ≠ 0 ∧
      (∀ t ∈ GradRd.cutLsI (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) (Cut.flatW (rnest og.lx)) i k p,
        NZc t) ∧
      ∀ t ∈ GradRd.cutLsI (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv) (Cut.flatW (rnest og.ly)) i k q,
        NZc t := by
  obtain ⟨f, hf⟩ := exists_natBlock Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv og hgN i k p q h
  refine ⟨f, hf, fun t ht => ?_, fun t ht => ?_⟩
  · by_contra hn
    have h0 := real_PwI_zero (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv)
      (LcN Od G₀ e R D z Gs gc inp Wc UB) NZc hz₀ _ i k p ⟨t, ht, hn⟩
    exact hf (((Limits.IsZero.iff_id_eq_zero _).2 h0).eq_zero_of_src f)
  · by_contra hn
    have h0 := real_PwI_zero (gBridges Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv)
      (LcN Od G₀ e R D z Gs gc inp Wc UB) NZc hz₀ _ i k q ⟨t, ht, hn⟩
    exact hf (((Limits.IsZero.iff_id_eq_zero _).2 h0).eq_zero_of_tgt f)

end Blocks

end SymPlGH.Decision.Compile.Bal.OddCol
