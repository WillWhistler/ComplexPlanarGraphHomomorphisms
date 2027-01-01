module

public import SymPlGH.Evaluation.Symmetric.OpenedReaders

/-!
# The routed reader of the odd strand pinned at a tag

See Lemma 17.27. The reader of the total grade on `X` is routed: the grade
readers on both strands of the pair, the second code leg passed back across the first strand, and the
group-law coupon of the code (`Palette.readXM`). Read at the opened point `k`:

* the group law pinned at `k` is the sum over `g + h = k` of the two points pinned at `g` and `h`
  (`addCostate_of_grouplike`, from `p_g ⊗ p_h ↦ p_(g+h)` and the orthonormality and completeness
  of the points);
* the passage of the second code leg back across the first strand, pinned at `h`, is the identity
  (`route_pin`, from the centrality of the point);

so the routed reader pinned at `k` is the compression through the chart of `X` of
`Σ_(g+h=k) R_g ⊗ R_h` (`pinned_routed`). This is the hypothesis of
`GeneratedReading.readerSupport_routed`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word OrderedCoordinateMatrix

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

/-- The routing of two code legs: `(K ⊗ A) ⊗ (K ⊗ A) → (K ⊗ K) ⊗ (A ⊗ A)`, passing the second code
leg back across the first strand by `hb : A ⊗ K → K ⊗ A`. -/
def routeCode {K A : Q} (hb : A ⊗ K ⟶ K ⊗ A) : (K ⊗ A) ⊗ (K ⊗ A) ⟶ (K ⊗ K) ⊗ (A ⊗ A) :=
  (α_ K A (K ⊗ A)).hom ≫ (K ◁ (α_ A K A).inv) ≫ (K ◁ (hb ▷ A)) ≫ (K ◁ (α_ K A A).hom) ≫
    (α_ K K (A ⊗ A)).inv

/-- **The routing pinned at two costates is the tensor product of the pinned legs**, when the
passage back is the identity at the second costate: `hb ≫ (q ▷ A) = (A ◁ q) ≫ ρ ≫ λ⁻¹`. -/
theorem route_pin {K A : Q} (hb : A ⊗ K ⟶ K ⊗ A) (p q : K ⟶ 𝟙_ Q)
    (hq : hb ≫ (q ▷ A) = (A ◁ q) ≫ (ρ_ A).hom ≫ (λ_ A).inv) :
    routeCode hb ≫ (((p ⊗ₘ q) ≫ (λ_ (𝟙_ Q)).hom) ▷ (A ⊗ A)) ≫ (λ_ (A ⊗ A)).hom =
      ((p ▷ A) ⊗ₘ (q ▷ A)) ≫ ((λ_ A).hom ⊗ₘ (λ_ A).hom) := by
  unfold routeCode
  rw [tensorHom_def' p q, comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  rw [← associator_inv_naturality_middle_assoc]
  have h1 : K ◁ (α_ K A A).hom ≫ K ◁ (q ▷ (A ⊗ A)) = K ◁ ((q ▷ A) ▷ A) ≫ K ◁ (α_ (𝟙_ Q) A A).hom := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← associator_naturality_left,
      MonoidalCategory.whiskerLeft_comp]
  have h2 : K ◁ (hb ▷ A) ≫ K ◁ ((q ▷ A) ▷ A) = K ◁ (((A ◁ q) ≫ (ρ_ A).hom ≫ (λ_ A).inv) ▷ A) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, hq]
  rw [reassoc_of% h1, reassoc_of% h2, tensorHom_def' (p ▷ A) (q ▷ A)]
  monoidal

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]

/-- **The group law pinned at a point** (Lemma 17.15): if the group law `μ : K ⊗ K → K` sends
`p_g ⊗ p_h` to `p_(g+h)`, then `μ ≫ p_k† = Σ_(g+h=k) (p_g† ⊗ p_h†) ≫ λ`. -/
theorem OpenedPoints.addCostate_of_grouplike {d : MonoidalDagger Q} {K : Q} {D : ℕ}
    (O : OpenedPoints d K D) (μ : K ⊗ K ⟶ K) (add : Fin D → Fin D → Fin D)
    (hadd : ∀ g h, (λ_ (𝟙_ Q)).inv ≫ (O.pt g ⊗ₘ O.pt h) ≫ μ = O.pt (add g h)) (k : Fin D) :
    μ ≫ d.adjoint (O.pt k) =
      ∑ gh ∈ Finset.univ.filter (fun gh : Fin D × Fin D => add gh.1 gh.2 = k),
        (d.adjoint (O.pt gh.1) ⊗ₘ d.adjoint (O.pt gh.2)) ≫ (λ_ (𝟙_ Q)).hom := by
  have one : 𝟙 (K ⊗ K) = ∑ gh : Fin D × Fin D,
      ((d.adjoint (O.pt gh.1) ⊗ₘ d.adjoint (O.pt gh.2)) ≫ (λ_ (𝟙_ Q)).hom) ≫
        ((λ_ (𝟙_ Q)).inv ≫ (O.pt gh.1 ⊗ₘ O.pt gh.2)) := by
    rw [← id_tensorHom_id, ← O.complete, CategoryTheory.sum_tensor, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [CategoryTheory.tensor_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]
  calc μ ≫ d.adjoint (O.pt k) = 𝟙 (K ⊗ K) ≫ μ ≫ d.adjoint (O.pt k) := (Category.id_comp _).symm
    _ = ∑ gh : Fin D × Fin D, if add gh.1 gh.2 = k then
          (d.adjoint (O.pt gh.1) ⊗ₘ d.adjoint (O.pt gh.2)) ≫ (λ_ (𝟙_ Q)).hom else 0 := by
        rw [one, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun gh _ => ?_
        rw [Category.assoc, show ((λ_ (𝟙_ Q)).inv ≫ (O.pt gh.1 ⊗ₘ O.pt gh.2)) ≫ μ ≫ d.adjoint (O.pt k) =
          O.pt (add gh.1 gh.2) ≫ d.adjoint (O.pt k) by rw [Category.assoc, reassoc_of% (hadd gh.1 gh.2)], O.orth]
        split_ifs with h1 h2 h2
        · rw [Category.comp_id]
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · simp
    _ = _ := by rw [Finset.sum_filter]

/-- **The passage back of a central code is the identity at every opened point**: the adjoint of the
half-braiding satisfies `(c_(K,A))† ≫ (p_h† ▷ A) = (A ◁ p_h†) ≫ ρ ≫ λ⁻¹`, the adjoint of the
centrality of `p_h`. -/
theorem CentralPoints.adjoint_half_pt {d : MonoidalDagger Q} {K : Q} {D : ℕ} (Z : CentralPoints d K D)
    (A : Q) (h : Fin D) :
    d.adjoint (Z.half A).hom ≫ (d.adjoint (Z.pt h) ▷ A) =
      (A ◁ d.adjoint (Z.pt h)) ≫ (ρ_ A).hom ≫ (λ_ A).inv := by
  have e := congrArg d.adjoint (Z.pt_central h A)
  have hl : d.adjoint (λ_ A).hom = (λ_ A).inv := d.adjoint_leftUnitor A
  have hr : d.adjoint (ρ_ A).inv = (ρ_ A).hom := by rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, hl, hr,
    Category.assoc] at e
  exact e

end SymPlGH.Evaluation.Symmetric

namespace SymPlGH.Evaluation.Symmetric.GeneratedReading

universe u v

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {ι : Type} {F : Alphabet (Option ι)} (R : GeneratedReading d F) {D : ℕ}
  (O : OpenedPoints d (R.w (.letter none)) D)

/-- **The routed reader of the odd strand, pinned at a tag, is the compression of the tensor products
of the pinned grade readers** (Lemma 17.27). The hypotheses are what the palette gives:
the reader of `X` read through the chart `ι₁` of `X` in the pair of strands is the grade readers on
both strands, the second code leg passed back across the first strand by `hb` (`routeCode`), the group
law `μ` and the coisometry `ι₂` back to `X` (`hfun`); the passage back is the identity at every
opened point (`hb_pt`); the group law sends `p_g ⊗ p_h` to `p_(g+h)` (`hadd`). -/
theorem pinned_routed {x s : ι}
    (rdX : F.homSpan (.letter (some x)) (.tensor (.letter none) (.letter (some x))))
    (rdA : F.homSpan (.letter (some s)) (.tensor (.letter none) (.letter (some s))))
    (ι₁ : R.w (.letter (some x)) ⟶ R.w (.letter (some s)) ⊗ R.w (.letter (some s)))
    (ι₂ : R.w (.letter (some s)) ⊗ R.w (.letter (some s)) ⟶ R.w (.letter (some x)))
    (hb : R.w (.letter (some s)) ⊗ R.w (.letter none) ⟶ R.w (.letter none) ⊗ R.w (.letter (some s)))
    (μ : R.w (.letter none) ⊗ R.w (.letter none) ⟶ R.w (.letter none)) (add : Fin D → Fin D → Fin D)
    (hfun : R.G rdX ≫ (R.e (.letter none) (.letter (some x))).hom =
      ι₁ ≫ ((R.G rdA ≫ (R.e (.letter none) (.letter (some s))).hom) ⊗ₘ
        (R.G rdA ≫ (R.e (.letter none) (.letter (some s))).hom)) ≫ routeCode hb ≫
        (μ ▷ (R.w (.letter (some s)) ⊗ R.w (.letter (some s)))) ≫ (R.w (.letter none) ◁ ι₂))
    (hb_pt : ∀ h, hb ≫ (d.adjoint (O.pt h) ▷ R.w (.letter (some s))) =
      (R.w (.letter (some s)) ◁ d.adjoint (O.pt h)) ≫ (ρ_ _).hom ≫ (λ_ _).inv)
    (hadd : ∀ g h, (λ_ (𝟙_ Q)).inv ≫ (O.pt g ⊗ₘ O.pt h) ≫ μ = O.pt (add g h)) (k : Fin D) :
    R.pinned O rdX k = ι₁ ≫
      (∑ gh ∈ Finset.univ.filter (fun gh : Fin D × Fin D => add gh.1 gh.2 = k),
        R.pinned O rdA gh.1 ⊗ₘ R.pinned O rdA gh.2) ≫ ι₂ := by
  unfold pinned
  rw [reassoc_of% hfun, whisker_exchange_assoc, leftUnitor_naturality, ← comp_whiskerRight_assoc,
    O.addCostate_of_grouplike μ add hadd k, CategoryTheory.sum_whiskerRight]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun gh _ => ?_
  rw [reassoc_of% (route_pin hb _ _ (hb_pt gh.2))]
  simp only [tensorHom_comp_tensorHom_assoc, Category.assoc]

end SymPlGH.Evaluation.Symmetric.GeneratedReading
