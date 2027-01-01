module

public import SymPlGH.Evaluation.Odd.Chains.MateNatural
public import SymPlGH.Evaluation.Odd.Chains.ChainPassage
public import SymPlGH.Evaluation.Odd.Chains.WireCancel
public import SymPlGH.Evaluation.Odd.Chains.EndLaws
public import SymPlGH.Evaluation.Odd.Chains.MoritaWire

/-!
# The genuine mate of the chain is unitary (in the proof of Lemma 15.16)

See Lemma 15.16 and its proof (`R` is natural for the product, coproduct, unit and counit of `P`,
with unitary genuine mates, since `b` and `χ` are. The genuine mates are verified separately; `χ` is
a unitary Morita factor whose cable through `M Mᵛ` is
`c_p`).

The genuine mate of a unitary passage need not be unitary (for `P = W = ℂ²` the identity matrix read
as `P ⊗ W → W ⊗ P` is unitary with a mate of rank one). For the chain `R` the mate is unitary
because it is the restriction, through the split dual `Wᵛ = Mᵛ ⊗_A pN`, of the passage of `P`
through `Mᵛ ⊗ N` made of the mate of the corner passage and of `b`:

* `eq_of_bendCup`, `bendCup_injective`: a passage through `Wᵛ` is determined by its bend along the
  cup;
* `cupPass_restrict`, `restrict_dualComm`, `wireMate_restrict`: if the cups of `W` and of `Z` are
  compatible along isometries `ι : W → Z`, `ιd : Wᵛ → Zᵛ`, the mate of the restriction of `β` is the
  restriction of a passage `βd` passing the cup of `Z` with `β`;
* `splitCup`, `splitCap`, `splitCup_snake`, `cupPass_split`: the duality of `X ⊗ V` with `Vᵛ ⊗ Xᵛ`,
  and the passage of its cup by `pass2`;
* `chi_cable`: bending the `E`-linearity of `χ` gives `c (χ ⊗ 1) = 1_M ⊗ χ'` for the mate `χ'` of
  `χ` along the evaluation and unit of `E = M Mᵛ` (`evMate`); `evMate_chi_unitary`: `χ'` is
  unitary, since `c` and `χ` are and `d d^* = 1`; `cornerPass_mate_unitary`: so is the mate of the
  corner passage through `Mᵛ` (with `Mᵛ p = Mᵛ`, `unitRight_Md`);
* `frobenius_snake`, `b_cupPass`: `N` is self-dual by its Frobenius cup, and `b` is its own mate;
* `chain_mate_unitary`: the genuine mate of the chain is unitary (the field `mate_unitary` of
  `ChainSquares`), given the split dual `ιd` of the wire with its two cup identities.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section Bend

variable {W Wd : C} (cup : 𝟙_ C ⟶ Wd ⊗ W) (cap : W ⊗ Wd ⟶ 𝟙_ C)

/-- A map `Y ⊗ Wᵛ ⟶ Wᵛ ⊗ Y` is recovered from its bend along the cup. -/
theorem eq_of_bendCup
    (snake_Wd : (λ_ Wd).inv ≫ (cup ▷ Wd) ≫ (α_ Wd W Wd).hom ≫ (Wd ◁ cap) ≫ (ρ_ Wd).hom = 𝟙 Wd)
    {Y : C} (rd : Y ⊗ Wd ⟶ Wd ⊗ Y) :
    rd = (((ρ_ Y).inv ≫ (Y ◁ cup) ≫ (α_ Y Wd W).inv ≫ (rd ▷ W)) ▷ Wd) ≫
      (α_ (Wd ⊗ Y) W Wd).hom ≫ ((Wd ⊗ Y) ◁ cap) ≫ (ρ_ (Wd ⊗ Y)).hom := by
  calc rd = (Y ◁ ((λ_ Wd).inv ≫ (cup ▷ Wd) ≫ (α_ Wd W Wd).hom ≫ (Wd ◁ cap) ≫ (ρ_ Wd).hom)) ≫
        rd := by rw [snake_Wd, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = (Y ◁ (λ_ Wd).inv) ≫ (Y ◁ (cup ▷ Wd)) ≫ (Y ◁ (α_ Wd W Wd).hom) ≫
          (α_ Y Wd (W ⊗ Wd)).inv ≫ ((Y ⊗ Wd) ◁ cap) ≫ (rd ▷ 𝟙_ C) ≫ (ρ_ (Wd ⊗ Y)).hom := by
        rw [MonoidalCategory.rightUnitor_naturality]; monoidal
    _ = (Y ◁ (λ_ Wd).inv) ≫ (Y ◁ (cup ▷ Wd)) ≫ (Y ◁ (α_ Wd W Wd).hom) ≫
          (α_ Y Wd (W ⊗ Wd)).inv ≫ (rd ▷ (W ⊗ Wd)) ≫ ((Wd ⊗ Y) ◁ cap) ≫
          (ρ_ (Wd ⊗ Y)).hom := by rw [MonoidalCategory.whisker_exchange_assoc]
    _ = _ := by monoidal

/-- **Bending along the cup is injective.** -/
theorem bendCup_injective
    (snake_Wd : (λ_ Wd).inv ≫ (cup ▷ Wd) ≫ (α_ Wd W Wd).hom ≫ (Wd ◁ cap) ≫ (ρ_ Wd).hom = 𝟙 Wd)
    {Y : C} {r₁ r₂ : Y ⊗ Wd ⟶ Wd ⊗ Y}
    (h : (ρ_ Y).inv ≫ (Y ◁ cup) ≫ (α_ Y Wd W).inv ≫ (r₁ ▷ W) =
      (ρ_ Y).inv ≫ (Y ◁ cup) ≫ (α_ Y Wd W).inv ≫ (r₂ ▷ W)) : r₁ = r₂ := by
  rw [eq_of_bendCup cup cap snake_Wd r₁, eq_of_bendCup cup cap snake_Wd r₂, h]

end Bend

section Restrict

variable {W Wd Z Zd Y : C} (cup : 𝟙_ C ⟶ Wd ⊗ W) (cupZ : 𝟙_ C ⟶ Zd ⊗ Z)
  (ι : W ⟶ Z) (ιd : Wd ⟶ Zd) (β : Y ⊗ Z ⟶ Z ⊗ Y) (βd : Y ⊗ Zd ⟶ Zd ⊗ Y)

/-- Passing of a cup restricts to a corner, given an isometry onto the corner compatible with the
    cups and commuting with the passage. -/
theorem cupPass_restrict (iso : ι ≫ d.adjoint ι = 𝟙 W)
    (hc1 : cup ≫ (ιd ▷ W) = cupZ ≫ (Zd ◁ d.adjoint ι))
    (hc2 : cupZ ≫ (d.adjoint ιd ▷ Z) = cup ≫ (Wd ◁ ι))
    (comm : (Y ◁ (d.adjoint ι ≫ ι)) ≫ β = β ≫ ((d.adjoint ι ≫ ι) ▷ Y))
    (hcp : CupPass cupZ βd β) :
    CupPass cup (restrictSplit d ιd βd) (restrictSplit d ι β) := by
  unfold CupPass at *
  unfold restrictSplit
  have e1 : d.adjoint ι ≫ ι ≫ d.adjoint ι = d.adjoint ι := by rw [iso, Category.comp_id]
  have hcomm' : (Y ◁ (d.adjoint ι ≫ ι)) ≫ β ≫ (d.adjoint ι ▷ Y) = β ≫ (d.adjoint ι ▷ Y) := by
    rw [reassoc_of% comm, ← MonoidalCategory.comp_whiskerRight, Category.assoc, e1]
  calc (ρ_ Y).inv ≫ (Y ◁ cup) ≫ (α_ Y Wd W).inv ≫ (((Y ◁ ιd) ≫ βd ≫ (d.adjoint ιd ▷ Y)) ▷ W) ≫
        (α_ Wd Y W).hom ≫ (Wd ◁ ((Y ◁ ι) ≫ β ≫ (d.adjoint ι ▷ Y))) ≫ (α_ Wd W Y).inv
      = (ρ_ Y).inv ≫ (Y ◁ (cup ≫ (ιd ▷ W))) ≫ (α_ Y Zd W).inv ≫ (βd ▷ W) ≫
        ((d.adjoint ιd ▷ Y) ▷ W) ≫ (α_ Wd Y W).hom ≫ (Wd ◁ ((Y ◁ ι) ≫ β ≫ (d.adjoint ι ▷ Y))) ≫
        (α_ Wd W Y).inv := by monoidal
    _ = (ρ_ Y).inv ≫ (Y ◁ cupZ) ≫ (α_ Y Zd Z).inv ≫ (((Y ⊗ Zd) ◁ d.adjoint ι) ≫ (βd ▷ W)) ≫
        ((d.adjoint ιd ▷ Y) ▷ W) ≫ (α_ Wd Y W).hom ≫ (Wd ◁ ((Y ◁ ι) ≫ β ≫ (d.adjoint ι ▷ Y))) ≫
        (α_ Wd W Y).inv := by rw [hc1]; monoidal
    _ = (ρ_ Y).inv ≫ (Y ◁ cupZ) ≫ (α_ Y Zd Z).inv ≫ (βd ▷ Z) ≫
        (((Zd ⊗ Y) ◁ d.adjoint ι) ≫ ((d.adjoint ιd ▷ Y) ▷ W)) ≫ (α_ Wd Y W).hom ≫
        (Wd ◁ ((Y ◁ ι) ≫ β ≫ (d.adjoint ι ▷ Y))) ≫ (α_ Wd W Y).inv := by
        rw [MonoidalCategory.whisker_exchange]; simp only [Category.assoc]
    _ = (ρ_ Y).inv ≫ (Y ◁ cupZ) ≫ (α_ Y Zd Z).inv ≫ (βd ▷ Z) ≫
        ((d.adjoint ιd ▷ Y) ▷ Z) ≫ (α_ Wd Y Z).hom ≫
        (Wd ◁ ((Y ◁ (d.adjoint ι ≫ ι)) ≫ β ≫ (d.adjoint ι ▷ Y))) ≫ (α_ Wd W Y).inv := by
        rw [MonoidalCategory.whisker_exchange]; monoidal
    _ = (ρ_ Y).inv ≫ (Y ◁ cupZ) ≫ (α_ Y Zd Z).inv ≫ (βd ▷ Z) ≫
        ((d.adjoint ιd ▷ Y) ▷ Z) ≫ (α_ Wd Y Z).hom ≫ (Wd ◁ β) ≫ (Wd ◁ (d.adjoint ι ▷ Y)) ≫
        (α_ Wd W Y).inv := by rw [hcomm']; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = ((ρ_ Y).inv ≫ (Y ◁ cupZ) ≫ (α_ Y Zd Z).inv ≫ (βd ▷ Z) ≫ (α_ Zd Y Z).hom ≫ (Zd ◁ β) ≫
        (α_ Zd Z Y).inv) ≫ (((d.adjoint ιd ▷ Z) ≫ (Wd ◁ d.adjoint ι)) ▷ Y) := by
        have ex : (d.adjoint ιd ▷ (Y ⊗ Z)) ≫ (Wd ◁ β) = (Zd ◁ β) ≫ (d.adjoint ιd ▷ (Z ⊗ Y)) :=
          (MonoidalCategory.whisker_exchange _ _).symm
        calc _ = (ρ_ Y).inv ≫ (Y ◁ cupZ) ≫ (α_ Y Zd Z).inv ≫ (βd ▷ Z) ≫ (α_ Zd Y Z).hom ≫
              ((d.adjoint ιd ▷ (Y ⊗ Z)) ≫ (Wd ◁ β)) ≫ (Wd ◁ (d.adjoint ι ▷ Y)) ≫
              (α_ Wd W Y).inv := by monoidal
          _ = _ := by rw [ex]; monoidal
    _ = ((λ_ Y).inv ≫ (cupZ ▷ Y)) ≫ (((d.adjoint ιd ▷ Z) ≫ (Wd ◁ d.adjoint ι)) ▷ Y) := by rw [hcp]
    _ = (λ_ Y).inv ≫ ((cupZ ≫ (d.adjoint ιd ▷ Z) ≫ (Wd ◁ d.adjoint ι)) ▷ Y) := by
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = (λ_ Y).inv ≫ (cup ▷ Y) := by
        rw [reassoc_of% hc2, ← MonoidalCategory.whiskerLeft_comp, iso,
          MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- A unitary passage commuting with the corner projection restricts to the dual corner, compatibly
    with the cup and cap of the corner. -/
theorem restrict_dualComm {capZ : Z ⊗ Zd ⟶ 𝟙_ C}
    (snake_Zd : (λ_ Zd).inv ≫ (cupZ ▷ Zd) ≫ (α_ Zd Z Zd).hom ≫ (Zd ◁ capZ) ≫ (ρ_ Zd).hom = 𝟙 Zd)
    (hc1 : cup ≫ (ιd ▷ W) = cupZ ≫ (Zd ◁ d.adjoint ι))
    (hc2 : cupZ ≫ (d.adjoint ιd ▷ Z) = cup ≫ (Wd ◁ ι))
    (comm : (Y ◁ (d.adjoint ι ≫ ι)) ≫ β = β ≫ ((d.adjoint ι ≫ ι) ▷ Y))
    (hβ : β ≫ d.adjoint β = 𝟙 _)
    (hcp : CupPass cupZ βd β) :
    (Y ◁ (d.adjoint ιd ≫ ιd)) ≫ βd = βd ≫ ((d.adjoint ιd ≫ ιd) ▷ Y) := by
  unfold CupPass at hcp
  have T : cupZ ≫ ((d.adjoint ιd ≫ ιd) ▷ Z) = cupZ ≫ (Zd ◁ (d.adjoint ι ≫ ι)) := by
    rw [MonoidalCategory.comp_whiskerRight, reassoc_of% hc2, MonoidalCategory.whisker_exchange,
      reassoc_of% hc1, ← MonoidalCategory.whiskerLeft_comp]
  have commA : d.adjoint β ≫ (Y ◁ (d.adjoint ι ≫ ι)) = ((d.adjoint ι ≫ ι) ▷ Y) ≫ d.adjoint β := by
    have := congrArg d.adjoint comm
    simpa [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
      Category.assoc] using this
  have B : (ρ_ Y).inv ≫ (Y ◁ cupZ) ≫ (α_ Y Zd Z).inv ≫ (βd ▷ Z) =
      (λ_ Y).inv ≫ (cupZ ▷ Y) ≫ (α_ Zd Z Y).hom ≫ (Zd ◁ d.adjoint β) ≫ (α_ Zd Y Z).inv := by
    rw [← reassoc_of% hcp]
    simp only [Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hβ, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  apply bendCup_injective cupZ capZ snake_Zd
  calc (ρ_ Y).inv ≫ (Y ◁ cupZ) ≫ (α_ Y Zd Z).inv ≫ (((Y ◁ (d.adjoint ιd ≫ ιd)) ≫ βd) ▷ Z)
      = (ρ_ Y).inv ≫ (Y ◁ (cupZ ≫ ((d.adjoint ιd ≫ ιd) ▷ Z))) ≫ (α_ Y Zd Z).inv ≫ (βd ▷ Z) := by
        monoidal
    _ = (ρ_ Y).inv ≫ (Y ◁ cupZ) ≫ (α_ Y Zd Z).inv ≫ (((Y ⊗ Zd) ◁ (d.adjoint ι ≫ ι)) ≫ (βd ▷ Z)) := by
        rw [T]; monoidal
    _ = ((ρ_ Y).inv ≫ (Y ◁ cupZ) ≫ (α_ Y Zd Z).inv ≫ (βd ▷ Z)) ≫
          ((Zd ⊗ Y) ◁ (d.adjoint ι ≫ ι)) := by
        rw [MonoidalCategory.whisker_exchange]; simp only [Category.assoc]
    _ = (λ_ Y).inv ≫ (cupZ ▷ Y) ≫ (α_ Zd Z Y).hom ≫
          (Zd ◁ (d.adjoint β ≫ (Y ◁ (d.adjoint ι ≫ ι)))) ≫ (α_ Zd Y Z).inv := by
        rw [B]; monoidal
    _ = (λ_ Y).inv ≫ ((cupZ ≫ (Zd ◁ (d.adjoint ι ≫ ι))) ▷ Y) ≫ (α_ Zd Z Y).hom ≫
          (Zd ◁ d.adjoint β) ≫ (α_ Zd Y Z).inv := by
        rw [commA]; monoidal
    _ = (λ_ Y).inv ≫ (cupZ ▷ Y) ≫ (α_ Zd Z Y).hom ≫
          (((d.adjoint ιd ≫ ιd) ▷ (Z ⊗ Y)) ≫ (Zd ◁ d.adjoint β)) ≫ (α_ Zd Y Z).inv := by
        rw [← T]; monoidal
    _ = ((λ_ Y).inv ≫ (cupZ ▷ Y) ≫ (α_ Zd Z Y).hom ≫ (Zd ◁ d.adjoint β) ≫ (α_ Zd Y Z).inv) ≫
          (((d.adjoint ιd ≫ ιd) ▷ Y) ▷ Z) := by
        rw [← MonoidalCategory.whisker_exchange]; monoidal
    _ = (ρ_ Y).inv ≫ (Y ◁ cupZ) ≫ (α_ Y Zd Z).inv ≫ ((βd ≫ ((d.adjoint ιd ≫ ιd) ▷ Y)) ▷ Z) := by
        rw [← B]; simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]

/-- **The genuine mate of a restricted passage is the restriction of the mate through the split dual** (in the
proof of Lemma 15.16, where `R` is natural for the structure of `P` since `b` and `χ` are, with a separate
verification for genuine mates). -/
theorem wireMate_restrict {cap : W ⊗ Wd ⟶ 𝟙_ C} {capZ : Z ⊗ Zd ⟶ 𝟙_ C}
    (snake_Wd : (λ_ Wd).inv ≫ (cup ▷ Wd) ≫ (α_ Wd W Wd).hom ≫ (Wd ◁ cap) ≫ (ρ_ Wd).hom = 𝟙 Wd)
    (snake_Zd : (λ_ Zd).inv ≫ (cupZ ▷ Zd) ≫ (α_ Zd Z Zd).hom ≫ (Zd ◁ capZ) ≫ (ρ_ Zd).hom = 𝟙 Zd)
    (iso : ι ≫ d.adjoint ι = 𝟙 W) (isod : ιd ≫ d.adjoint ιd = 𝟙 Wd)
    (hc1 : cup ≫ (ιd ▷ W) = cupZ ≫ (Zd ◁ d.adjoint ι))
    (hc2 : cupZ ≫ (d.adjoint ιd ▷ Z) = cup ≫ (Wd ◁ ι))
    (comm : (Y ◁ (d.adjoint ι ≫ ι)) ≫ β = β ≫ ((d.adjoint ι ≫ ι) ▷ Y))
    (hβ : β ≫ d.adjoint β = 𝟙 _ ∧ d.adjoint β ≫ β = 𝟙 _)
    (hβd : βd ≫ d.adjoint βd = 𝟙 _ ∧ d.adjoint βd ≫ βd = 𝟙 _)
    (hcp : CupPass cupZ βd β) :
    wireMate (d := d) cup cap (restrictSplit d ι β) = restrictSplit d ιd βd ∧
      (restrictSplit d ιd βd ≫ d.adjoint (restrictSplit d ιd βd) = 𝟙 _ ∧
        d.adjoint (restrictSplit d ιd βd) ≫ restrictSplit d ιd βd = 𝟙 _) := by
  refine ⟨?_, restrictSplit_unitary ιd βd isod
    (restrict_dualComm cup cupZ ι ιd β βd snake_Zd hc1 hc2 comm hβ.1 hcp) hβd⟩
  exact (wireMate_unique cup cap snake_Wd (restrictSplit d ι β)
    (restrictSplit_unitary ι β iso comm hβ).1 (restrictSplit d ιd βd)
    (cupPass_restrict cup cupZ ι ιd β βd iso hc1 hc2 comm hcp)).symm

end Restrict

section Nest

variable {P X V Xd Vd : C} (cupX : 𝟙_ C ⟶ Xd ⊗ X) (cupV : 𝟙_ C ⟶ Vd ⊗ V)
  (capX : X ⊗ Xd ⟶ 𝟙_ C) (capV : V ⊗ Vd ⟶ 𝟙_ C)

/-- The cup of `X ⊗ V` with the dual `Vᵛ ⊗ Xᵛ`: the cup of `X` nested in the cup of `V`. -/
def splitCup : 𝟙_ C ⟶ (Vd ⊗ Xd) ⊗ (X ⊗ V) :=
  cupV ≫ (Vd ◁ (λ_ V).inv) ≫ (Vd ◁ (cupX ▷ V)) ≫ (Vd ◁ (α_ Xd X V).hom) ≫ (α_ Vd Xd (X ⊗ V)).inv

/-- The cap of `X ⊗ V` with the dual `Vᵛ ⊗ Xᵛ`. -/
def splitCap : (X ⊗ V) ⊗ (Vd ⊗ Xd) ⟶ 𝟙_ C :=
  (α_ X V (Vd ⊗ Xd)).hom ≫ (X ◁ (α_ V Vd Xd).inv) ≫ (X ◁ (capV ▷ Xd)) ≫ (X ◁ (λ_ Xd).hom) ≫ capX

/-- The split cup of two snake pairs satisfies the snake identity. -/
theorem splitCup_snake
    (snake_Xd : (λ_ Xd).inv ≫ (cupX ▷ Xd) ≫ (α_ Xd X Xd).hom ≫ (Xd ◁ capX) ≫ (ρ_ Xd).hom = 𝟙 Xd)
    (snake_Vd : (λ_ Vd).inv ≫ (cupV ▷ Vd) ≫ (α_ Vd V Vd).hom ≫ (Vd ◁ capV) ≫ (ρ_ Vd).hom = 𝟙 Vd) :
    (λ_ (Vd ⊗ Xd)).inv ≫ (splitCup cupX cupV ▷ (Vd ⊗ Xd)) ≫ (α_ (Vd ⊗ Xd) (X ⊗ V) (Vd ⊗ Xd)).hom ≫
      ((Vd ⊗ Xd) ◁ splitCap capX capV) ≫ (ρ_ (Vd ⊗ Xd)).hom = 𝟙 (Vd ⊗ Xd) := by
  unfold splitCup splitCap
  calc _ = ((λ_ Vd).inv ▷ Xd) ≫ ((cupV ▷ Vd) ▷ Xd) ≫ ((α_ Vd V Vd).hom ▷ Xd) ≫
        (((ρ_ Vd).inv ▷ (V ⊗ Vd)) ▷ Xd) ≫
        ((((Vd ◁ cupX) ▷ (V ⊗ Vd)) ≫ ((Vd ⊗ (Xd ⊗ X)) ◁ capV)) ▷ Xd) ≫
        ((ρ_ (Vd ⊗ (Xd ⊗ X))).hom ▷ Xd) ≫ (α_ Vd (Xd ⊗ X) Xd).hom ≫
        (Vd ◁ (α_ Xd X Xd).hom) ≫ (Vd ◁ (Xd ◁ capX)) ≫ (Vd ◁ (ρ_ Xd).hom) := by monoidal
    _ = ((λ_ Vd).inv ▷ Xd) ≫ ((cupV ▷ Vd) ▷ Xd) ≫ ((α_ Vd V Vd).hom ▷ Xd) ≫
        (((ρ_ Vd).inv ▷ (V ⊗ Vd)) ▷ Xd) ≫
        ((((Vd ⊗ 𝟙_ C) ◁ capV) ≫ ((Vd ◁ cupX) ▷ 𝟙_ C)) ▷ Xd) ≫
        ((ρ_ (Vd ⊗ (Xd ⊗ X))).hom ▷ Xd) ≫ (α_ Vd (Xd ⊗ X) Xd).hom ≫
        (Vd ◁ (α_ Xd X Xd).hom) ≫ (Vd ◁ (Xd ◁ capX)) ≫ (Vd ◁ (ρ_ Xd).hom) := by
        rw [MonoidalCategory.whisker_exchange]
    _ = (((λ_ Vd).inv ≫ (cupV ▷ Vd) ≫ (α_ Vd V Vd).hom ≫ (Vd ◁ capV) ≫ (ρ_ Vd).hom) ▷ Xd) ≫
        (Vd ◁ ((λ_ Xd).inv ≫ (cupX ▷ Xd) ≫ (α_ Xd X Xd).hom ≫ (Xd ◁ capX) ≫ (ρ_ Xd).hom)) := by
        monoidal
    _ = _ := by rw [snake_Vd, snake_Xd]; simp

variable {x : P ⊗ X ⟶ X ⊗ P} {v : P ⊗ V ⟶ V ⊗ P} {xd : P ⊗ Xd ⟶ Xd ⊗ P} {vd : P ⊗ Vd ⟶ Vd ⊗ P}

/-- Cup passing is preserved by splitting cups. -/
theorem cupPass_split (hX : CupPass cupX xd x) (hV : CupPass cupV vd v) :
    CupPass (splitCup cupX cupV) (pass2 vd xd) (pass2 x v) := by
  unfold CupPass at *
  unfold splitCup pass2
  calc _ = (ρ_ P).inv ≫ (P ◁ cupV) ≫ (α_ P Vd V).inv ≫ ((ρ_ (P ⊗ Vd)).inv ▷ V) ≫
        ((((P ⊗ Vd) ◁ cupX) ≫ (vd ▷ (Xd ⊗ X))) ▷ V) ≫
        (α_ (Vd ⊗ P) (Xd ⊗ X) V).hom ≫ (α_ Vd P ((Xd ⊗ X) ⊗ V)).hom ≫
        (Vd ◁ ((α_ P (Xd ⊗ X) V).inv ≫ (((α_ P Xd X).inv ≫ (xd ▷ X) ≫ (α_ Xd P X).hom ≫
          (Xd ◁ x) ≫ (α_ Xd X P).inv) ▷ V) ≫ (α_ (Xd ⊗ X) P V).hom ≫ ((Xd ⊗ X) ◁ v))) ≫
        (Vd ◁ (α_ Xd X (V ⊗ P)).hom) ≫
        (Vd ◁ (Xd ◁ (α_ X V P).inv)) ≫ (α_ Vd Xd ((X ⊗ V) ⊗ P)).inv ≫
        (α_ (Vd ⊗ Xd) (X ⊗ V) P).inv := by monoidal
    _ = (ρ_ P).inv ≫ (P ◁ cupV) ≫ (α_ P Vd V).inv ≫ (vd ▷ V) ≫ (α_ Vd P V).hom ≫
        (Vd ◁ (((ρ_ P).inv ≫ (P ◁ cupX) ≫ (α_ P Xd X).inv ≫ (xd ▷ X) ≫ (α_ Xd P X).hom ≫
          (Xd ◁ x) ≫ (α_ Xd X P).inv) ▷ V)) ≫
        (Vd ◁ (α_ (Xd ⊗ X) P V).hom) ≫ (Vd ◁ ((Xd ⊗ X) ◁ v)) ≫
        (Vd ◁ (α_ Xd X (V ⊗ P)).hom) ≫
        (Vd ◁ (Xd ◁ (α_ X V P).inv)) ≫ (α_ Vd Xd ((X ⊗ V) ⊗ P)).inv ≫
        (α_ (Vd ⊗ Xd) (X ⊗ V) P).inv := by
        rw [MonoidalCategory.whisker_exchange]; monoidal
    _ = (ρ_ P).inv ≫ (P ◁ cupV) ≫ (α_ P Vd V).inv ≫ (vd ▷ V) ≫ (α_ Vd P V).hom ≫
        (Vd ◁ (((λ_ P).inv ≫ (cupX ▷ P)) ▷ V)) ≫
        (Vd ◁ (α_ (Xd ⊗ X) P V).hom) ≫ (Vd ◁ ((Xd ⊗ X) ◁ v)) ≫
        (Vd ◁ (α_ Xd X (V ⊗ P)).hom) ≫
        (Vd ◁ (Xd ◁ (α_ X V P).inv)) ≫ (α_ Vd Xd ((X ⊗ V) ⊗ P)).inv ≫
        (α_ (Vd ⊗ Xd) (X ⊗ V) P).inv := by rw [hX]
    _ = ((ρ_ P).inv ≫ (P ◁ cupV) ≫ (α_ P Vd V).inv ≫ (vd ▷ V) ≫ (α_ Vd P V).hom ≫
        (Vd ◁ v) ≫ (α_ Vd V P).inv) ≫ (α_ Vd V P).hom ≫ (Vd ◁ (λ_ (V ⊗ P)).inv) ≫
        (Vd ◁ (cupX ▷ (V ⊗ P))) ≫ (Vd ◁ (α_ Xd X (V ⊗ P)).hom) ≫
        (Vd ◁ (Xd ◁ (α_ X V P).inv)) ≫ (α_ Vd Xd ((X ⊗ V) ⊗ P)).inv ≫
        (α_ (Vd ⊗ Xd) (X ⊗ V) P).inv := by
        have ex : ((cupX ▷ P) ▷ V) ≫ (α_ (Xd ⊗ X) P V).hom ≫ ((Xd ⊗ X) ◁ v) =
            (α_ (𝟙_ C) P V).hom ≫ (𝟙_ C ◁ v) ≫ (cupX ▷ (V ⊗ P)) := by
          rw [MonoidalCategory.associator_naturality_left_assoc, MonoidalCategory.whisker_exchange]
        calc _ = (ρ_ P).inv ≫ (P ◁ cupV) ≫ (α_ P Vd V).inv ≫ (vd ▷ V) ≫ (α_ Vd P V).hom ≫
              (Vd ◁ ((λ_ P).inv ▷ V)) ≫ (Vd ◁ (((cupX ▷ P) ▷ V) ≫ (α_ (Xd ⊗ X) P V).hom ≫
                ((Xd ⊗ X) ◁ v))) ≫
              (Vd ◁ (α_ Xd X (V ⊗ P)).hom) ≫
              (Vd ◁ (Xd ◁ (α_ X V P).inv)) ≫ (α_ Vd Xd ((X ⊗ V) ⊗ P)).inv ≫
              (α_ (Vd ⊗ Xd) (X ⊗ V) P).inv := by monoidal
          _ = _ := by rw [ex]; monoidal
    _ = ((λ_ P).inv ≫ (cupV ▷ P)) ≫ (α_ Vd V P).hom ≫ (Vd ◁ (λ_ (V ⊗ P)).inv) ≫
        (Vd ◁ (cupX ▷ (V ⊗ P))) ≫ (Vd ◁ (α_ Xd X (V ⊗ P)).hom) ≫
        (Vd ◁ (Xd ◁ (α_ X V P).inv)) ≫ (α_ Vd Xd ((X ⊗ V) ⊗ P)).inv ≫
        (α_ (Vd ⊗ Xd) (X ⊗ V) P).inv := by rw [hV]
    _ = _ := by monoidal

end Nest

section CutMate

variable {A : EndAlgebra d}

/-- The mate of a passage through `M` along the evaluation and the unit of `E = M Mᵛ`. -/
def evMate {Y Y' : C} (r : Y ⊗ A.M ⟶ A.M ⊗ Y') : A.Md ⊗ Y ⟶ Y' ⊗ A.Md :=
  (ρ_ (A.Md ⊗ Y)).inv ≫ ((A.Md ⊗ Y) ◁ A.unit) ≫ (α_ (A.Md ⊗ Y) A.M A.Md).inv ≫
    ((α_ A.Md Y A.M).hom ▷ A.Md) ≫ ((A.Md ◁ r) ▷ A.Md) ≫ ((α_ A.Md A.M Y').inv ▷ A.Md) ≫
    ((A.ev ▷ Y') ▷ A.Md) ≫ ((λ_ Y').hom ▷ A.Md)

/-- The genuine mate through `Mᵛ` along `(ev^*, unit^*)` is the adjoint of `evMate`. -/
theorem adjoint_wireMate_ev {Y : C} (r : Y ⊗ A.M ⟶ A.M ⊗ Y) :
    d.adjoint (wireMate (d := d) (d.adjoint A.ev) (d.adjoint A.unit) r) = evMate r := by
  have hl : ∀ X : C, d.adjoint (λ_ X).inv = (λ_ X).hom := fun X => by
    rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  unfold wireMate evMate
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
    d.adjoint_associator, adjoint_associator_inv, d.adjoint_rightUnitor, hl, Category.assoc]
  monoidal

/-- The evaluation mate of `g` followed by `r` is the composite of the mates. -/
theorem evMate_comp_left {Y₀ Y Y' : C} (g : Y₀ ⟶ Y) (r : Y ⊗ A.M ⟶ A.M ⊗ Y') :
    evMate (A := A) ((g ▷ A.M) ≫ r) = (A.Md ◁ g) ≫ evMate r := by
  unfold evMate
  have e : (A.Md ◁ g) ≫ (ρ_ (A.Md ⊗ Y)).inv ≫ ((A.Md ⊗ Y) ◁ A.unit) =
      (ρ_ (A.Md ⊗ Y₀)).inv ≫ ((A.Md ⊗ Y₀) ◁ A.unit) ≫ ((A.Md ◁ g) ▷ (A.M ⊗ A.Md)) := by
    rw [MonoidalCategory.rightUnitor_inv_naturality_assoc, ← MonoidalCategory.whisker_exchange]
  rw [reassoc_of% e]
  monoidal

/-- `E` acts trivially on its own unit: `(1 ⊗ η)(act ⊗ 1) = 1` on `E = M Mᵛ` (the dual snake). -/
theorem unit_wireAct (hsd : A.SnakeDual) :
    (ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ A.unit) ≫ (α_ (A.M ⊗ A.Md) A.M A.Md).inv ≫
      (A.wireAct ▷ A.Md) = 𝟙 _ := by
  unfold EndAlgebra.SnakeDual at hsd
  unfold EndAlgebra.wireAct
  calc _ = A.M ◁ ((ρ_ A.Md).inv ≫ (A.Md ◁ A.unit) ≫ (α_ A.Md A.M A.Md).inv ≫ (A.ev ▷ A.Md) ≫
        (λ_ A.Md).hom) := by monoidal
    _ = _ := by rw [hsd, MonoidalCategory.whiskerLeft_id]

variable {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- **The cable of `χ` through `M Mᵛ` is the host passage** (Lemma 15.16: the map `χ := b_0^*` is a
unitary Morita factor whose cable through `M Mᵛ` is `c_p`): bending the `E`-linearity of `χ`. -/
theorem chi_cable (hsd : A.SnakeDual) :
    X.c.map ≫ (α_ X.DF.obj A.M A.Md).inv ≫ (X.chiL ▷ A.Md) ≫ (α_ A.M X.P A.Md).hom =
      (α_ A.M A.Md X.DF.obj).hom ≫ (A.M ◁ evMate X.chiL) := by
  have lin := X.chiL_linear
  have ua := unit_wireAct (A := A) hsd
  unfold transportRaw EndAlgebra.FrobeniusProbe.wireOn at lin
  calc X.c.map ≫ (α_ X.DF.obj A.M A.Md).inv ≫ (X.chiL ▷ A.Md) ≫ (α_ A.M X.P A.Md).hom
      = X.c.map ≫ (X.DF.obj ◁ ((ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ A.unit) ≫
          (α_ (A.M ⊗ A.Md) A.M A.Md).inv ≫ (A.wireAct ▷ A.Md))) ≫ (α_ X.DF.obj A.M A.Md).inv ≫
          (X.chiL ▷ A.Md) ≫ (α_ A.M X.P A.Md).hom := by
        rw [ua, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = ((ρ_ ((A.M ⊗ A.Md) ⊗ X.DF.obj)).inv ≫ (((A.M ⊗ A.Md) ⊗ X.DF.obj) ◁ A.unit) ≫
          (X.c.map ▷ (A.M ⊗ A.Md))) ≫ (α_ (X.DF.obj ⊗ (A.M ⊗ A.Md)) A.M A.Md).inv ≫
          ((α_ X.DF.obj (A.M ⊗ A.Md) A.M).hom ▷ A.Md) ≫ ((X.DF.obj ◁ A.wireAct) ▷ A.Md) ≫
          (X.chiL ▷ A.Md) ≫ (α_ A.M X.P A.Md).hom := by
        rw [MonoidalCategory.whisker_exchange, ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
        monoidal
    _ = (ρ_ ((A.M ⊗ A.Md) ⊗ X.DF.obj)).inv ≫ (((A.M ⊗ A.Md) ⊗ X.DF.obj) ◁ A.unit) ≫
          (α_ ((A.M ⊗ A.Md) ⊗ X.DF.obj) A.M A.Md).inv ≫
          ((α_ (A.M ⊗ A.Md) X.DF.obj A.M).hom ▷ A.Md) ≫
          (((α_ (A.M ⊗ A.Md) X.DF.obj A.M).inv ≫ (X.c.map ▷ A.M) ≫
            (α_ X.DF.obj (A.M ⊗ A.Md) A.M).hom ≫ (X.DF.obj ◁ A.wireAct) ≫ X.chiL) ▷ A.Md) ≫
          (α_ A.M X.P A.Md).hom := by monoidal
    _ = (ρ_ ((A.M ⊗ A.Md) ⊗ X.DF.obj)).inv ≫ (((A.M ⊗ A.Md) ⊗ X.DF.obj) ◁ A.unit) ≫
          (α_ ((A.M ⊗ A.Md) ⊗ X.DF.obj) A.M A.Md).inv ≫
          ((α_ (A.M ⊗ A.Md) X.DF.obj A.M).hom ▷ A.Md) ≫
          ((((A.M ⊗ A.Md) ◁ X.chiL) ≫ (α_ (A.M ⊗ A.Md) A.M X.P).inv ≫ (A.wireAct ▷ X.P)) ▷ A.Md) ≫
          (α_ A.M X.P A.Md).hom := by
        simp only [Category.assoc] at lin ⊢
        rw [lin]
    _ = _ := by unfold evMate EndAlgebra.wireAct; monoidal

/-- A map whose whiskering by `M` is an isometry is an isometry (`d d^* = 1`). -/
theorem isometry_of_whiskerLeft (he : A.EvNorm) {Y Z : C} (f : Y ⟶ Z)
    (h : (A.M ◁ f) ≫ d.adjoint (A.M ◁ f) = 𝟙 _) : f ≫ d.adjoint f = 𝟙 _ := by
  rw [← A.cancel_whiskerLeft he (f ≫ d.adjoint f), MonoidalCategory.whiskerLeft_comp,
    ← d.adjoint_whiskerLeft, h, ← MonoidalCategory.whiskerLeft_id, A.cancel_whiskerLeft he]

/-- **The mate of `χ` through `Mᵛ` is unitary**, from the unitarity of the host passage and of `χ`. -/
theorem evMate_chi_unitary (hsd : A.SnakeDual) (he : A.EvNorm) :
    evMate X.chiL ≫ d.adjoint (evMate X.chiL) = 𝟙 _ ∧
      d.adjoint (evMate X.chiL) ≫ evMate X.chiL = 𝟙 _ := by
  have key := chi_cable X hsd
  have hK : A.M ◁ evMate X.chiL = (α_ A.M A.Md X.DF.obj).inv ≫ X.c.map ≫
      (α_ X.DF.obj A.M A.Md).inv ≫ (X.chiL ▷ A.Md) ≫ (α_ A.M X.P A.Md).hom := by
    rw [key, Iso.inv_hom_id_assoc]
  have c1 := X.c.unitary_left
  have c2 := X.c.unitary_right
  have x1 := X.chiL_unitary.1
  have x2 := X.chiL_unitary.2
  have a1 : (X.chiL ▷ A.Md) ≫ (d.adjoint X.chiL ▷ A.Md) = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, x1, MonoidalCategory.id_whiskerRight]
  have a2 : (d.adjoint X.chiL ▷ A.Md) ≫ (X.chiL ▷ A.Md) = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, x2, MonoidalCategory.id_whiskerRight]
  have adjK : d.adjoint (A.M ◁ evMate X.chiL) = (α_ A.M X.P A.Md).inv ≫
      (d.adjoint X.chiL ▷ A.Md) ≫ (α_ X.DF.obj A.M A.Md).hom ≫ d.adjoint X.c.map ≫
      (α_ A.M A.Md X.DF.obj).hom := by
    rw [hK]
    simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_associator, adjoint_associator_inv,
      Category.assoc]
  constructor
  · apply isometry_of_whiskerLeft he
    rw [adjK, hK]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, reassoc_of% a1,
      reassoc_of% c1, Iso.inv_hom_id]
  · have h2 : (A.M ◁ d.adjoint (evMate X.chiL)) ≫ (A.M ◁ evMate X.chiL) = 𝟙 _ := by
      rw [← d.adjoint_whiskerLeft, adjK, hK]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% c2, reassoc_of% a2,
        Iso.inv_hom_id]
    have := isometry_of_whiskerLeft he (d.adjoint (evMate X.chiL)) (by
      rw [d.adjoint_whiskerLeft, d.adjoint_adjoint]
      exact h2)
    rwa [d.adjoint_adjoint] at this

/-- The right action of the position on `Mᵛ` is trivial when its left action on `M` is. -/
theorem unitRight_Md (hsd : A.SnakeDual) {p : 𝟙_ C ⟶ 𝟙_ C} (M_supp : unitLeft p A.M = 𝟙 A.M) :
    unitRight p A.Md = 𝟙 A.Md := by
  unfold EndAlgebra.SnakeDual at hsd
  have ev : (unitRight p A.Md ▷ A.M) ≫ A.ev = A.ev := by
    rw [MoritaWire.unitRight_whisker, M_supp, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  calc unitRight p A.Md = unitRight p A.Md ≫ ((ρ_ A.Md).inv ≫ (A.Md ◁ A.unit) ≫
        (α_ A.Md A.M A.Md).inv ≫ (A.ev ▷ A.Md) ≫ (λ_ A.Md).hom) := by rw [hsd, Category.comp_id]
    _ = (ρ_ A.Md).inv ≫ (A.Md ◁ A.unit) ≫ (α_ A.Md A.M A.Md).inv ≫
        ((((unitRight p A.Md) ▷ A.M) ≫ A.ev) ▷ A.Md) ≫ (λ_ A.Md).hom := by
        rw [MonoidalCategory.rightUnitor_inv_naturality_assoc, ← MonoidalCategory.whisker_exchange_assoc,
          MonoidalCategory.associator_inv_naturality_left_assoc]
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = 𝟙 A.Md := by rw [ev, hsd]

variable (G : X.SeedData)

/-- **The genuine mate of the corner passage through `Mᵛ` is unitary** (Lemma 15.16). -/
theorem cornerPass_mate_unitary (hsd : A.SnakeDual) (he : A.EvNorm)
    (M_supp : unitLeft G.p A.M = 𝟙 A.M) :
    wireMate (d := d) (d.adjoint A.ev) (d.adjoint A.unit) G.cornerPass ≫
        d.adjoint (wireMate (d := d) (d.adjoint A.ev) (d.adjoint A.unit) G.cornerPass) = 𝟙 _ ∧
      d.adjoint (wireMate (d := d) (d.adjoint A.ev) (d.adjoint A.unit) G.cornerPass) ≫
        wireMate (d := d) (d.adjoint A.ev) (d.adjoint A.unit) G.cornerPass = 𝟙 _ := by
  have e : wireMate (d := d) (d.adjoint A.ev) (d.adjoint A.unit) G.cornerPass =
      d.adjoint ((A.Md ◁ d.adjoint G.gauge) ≫ evMate X.chiL) := by
    rw [← evMate_comp_left, ← adjoint_wireMate_ev, d.adjoint_adjoint]
    rfl
  have u := evMate_chi_unitary X hsd he
  have md := unitRight_Md hsd M_supp
  rw [e, d.adjoint_adjoint]
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_adjoint, Category.assoc]
  constructor
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, G.gauge_isometry, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, u.2]
  · rw [reassoc_of% u.1, ← MonoidalCategory.whiskerLeft_comp, G.gauge_range,
      ← MoritaWire.unitRight_whisker, md, MonoidalCategory.id_whiskerRight]

end CutMate

section Scale

variable {W Wd Y : C}

/-- Cup passing is preserved by scaling the cup. -/
theorem cupPass_smul (s : ℂ) {cup : 𝟙_ C ⟶ Wd ⊗ W} {rd : Y ⊗ Wd ⟶ Wd ⊗ Y} {r : Y ⊗ W ⟶ W ⊗ Y}
    (h : CupPass cup rd r) : CupPass (s • cup) rd r := by
  unfold CupPass at *
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, h]

/-- Scaling the cup by `s ≠ 0` and the cap by `s⁻¹` keeps the snake identity. -/
theorem snake_smul {s : ℂ} (hs0 : s ≠ 0) {cup : 𝟙_ C ⟶ Wd ⊗ W} {cap : W ⊗ Wd ⟶ 𝟙_ C}
    (h : (λ_ Wd).inv ≫ (cup ▷ Wd) ≫ (α_ Wd W Wd).hom ≫ (Wd ◁ cap) ≫ (ρ_ Wd).hom = 𝟙 Wd) :
    (λ_ Wd).inv ≫ ((s • cup) ▷ Wd) ≫ (α_ Wd W Wd).hom ≫ (Wd ◁ (s⁻¹ • cap)) ≫ (ρ_ Wd).hom =
      𝟙 Wd := by
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul, h]

end Scale

section ChainMate

/-- **The Frobenius snake**: `N` is its own dual through the cup `m^* η` and the cap `η^* m`. -/
theorem frobenius_snake (N : FrobeniusAlgebra d) :
    (λ_ N.obj).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ N.obj) ≫ (α_ N.obj N.obj N.obj).hom ≫
      (N.obj ◁ (N.mul ≫ d.adjoint N.unit)) ≫ (ρ_ N.obj).hom = 𝟙 N.obj := by
  have h := congrArg d.adjoint N.mul_unit
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_id, Category.assoc] at h
  rw [← d.adjoint_rightUnitor, d.adjoint_adjoint] at h
  calc (λ_ N.obj).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ N.obj) ≫ (α_ N.obj N.obj N.obj).hom ≫
        (N.obj ◁ (N.mul ≫ d.adjoint N.unit)) ≫ (ρ_ N.obj).hom
      = ((λ_ N.obj).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ N.obj) ≫ (α_ N.obj N.obj N.obj).hom ≫
        (N.obj ◁ N.mul)) ≫ (N.obj ◁ d.adjoint N.unit) ≫ (ρ_ N.obj).hom := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = 𝟙 N.obj := by rw [copUnit_left]; simpa only [Category.assoc] using h

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs}

/-- The adjoint form of the snake identity on `M`. -/
theorem snake_M_adj (hs' : A.Snake) :
    (ρ_ A.M).inv ≫ (A.M ◁ d.adjoint A.ev) ≫ (α_ A.M A.Md A.M).inv ≫ (d.adjoint A.unit ▷ A.M) ≫
      (λ_ A.M).hom = 𝟙 A.M := by
  have h := congrArg d.adjoint hs'
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    d.adjoint_rightUnitor, d.adjoint_id, Category.assoc] at h
  rw [← d.adjoint_leftUnitor, d.adjoint_adjoint] at h
  exact h

/-- The adjoint form of the dual snake identity on `Mᵛ`. -/
theorem snake_Md_adj (hsd : A.SnakeDual) :
    (λ_ A.Md).inv ≫ (d.adjoint A.ev ▷ A.Md) ≫ (α_ A.Md A.M A.Md).hom ≫ (A.Md ◁ d.adjoint A.unit) ≫
      (ρ_ A.Md).hom = 𝟙 A.Md := by
  have h := congrArg d.adjoint hsd
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, adjoint_associator_inv,
    d.adjoint_leftUnitor, d.adjoint_id, Category.assoc] at h
  rw [← d.adjoint_rightUnitor, d.adjoint_adjoint] at h
  exact h

variable (G : X.SeedData) (Rd : X.RightActionData)

/-- **`b` is its own mate through `N`** (natural for the coproduct and the unit of `N`). -/
theorem b_cupPass (hu : Rd.b ≫ d.adjoint Rd.b = 𝟙 _ ∧ d.adjoint Rd.b ≫ Rd.b = 𝟙 _) :
    CupPass (Rd.N.unit ≫ d.adjoint Rd.N.mul) Rd.b Rd.b := by
  unfold CupPass
  have hc := Rd.b_comulN hu
  have hn := Rd.b_unitN
  unfold pass2 at hc
  calc (ρ_ X.P).inv ≫ (X.P ◁ (Rd.N.unit ≫ d.adjoint Rd.N.mul)) ≫ (α_ X.P Rd.N.obj Rd.N.obj).inv ≫
        (Rd.b ▷ Rd.N.obj) ≫ (α_ Rd.N.obj X.P Rd.N.obj).hom ≫ (Rd.N.obj ◁ Rd.b) ≫
        (α_ Rd.N.obj Rd.N.obj X.P).inv
      = (ρ_ X.P).inv ≫ (X.P ◁ Rd.N.unit) ≫ ((X.P ◁ d.adjoint Rd.N.mul) ≫
        (α_ X.P Rd.N.obj Rd.N.obj).inv ≫ (Rd.b ▷ Rd.N.obj) ≫ (α_ Rd.N.obj X.P Rd.N.obj).hom ≫
        (Rd.N.obj ◁ Rd.b) ≫ (α_ Rd.N.obj Rd.N.obj X.P).inv) := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = ((ρ_ X.P).inv ≫ (X.P ◁ Rd.N.unit) ≫ Rd.b) ≫ (d.adjoint Rd.N.mul ▷ X.P) := by
        rw [← hc]; simp only [Category.assoc]
    _ = _ := by rw [hn]; simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]

/-- **The genuine mate of the chain is unitary** (Lemma 15.16 and its proof: `R` has unitary genuine mates,
and is natural for the structure of `P` since `b` and `χ` are, with a separate verification for genuine
mates). The dual of the wire splits as `Wᵛ = Mᵛ ⊗_A pN` through an isometry `ιd` into
`Mᵛ ⊗ N`, compatible with the cups of `W` and of `N ⊗ M` (`hc₁`, `hc₂`); the mate of `b` through `N`
is `b`, the mate of the corner passage through `Mᵛ` is unitary because `χ` is `E`-linear for the
unitary host passage (`chi_cable`). -/
theorem chain_mate_unitary (Wi : EndAlgebra.FrobeniusProbe.WireData d) (hsd : A.SnakeDual) (he : A.EvNorm)
    (pP : UnitCommutes G.p X.P) (M_supp : unitLeft G.p A.M = 𝟙 A.M)
    (hu : Rd.b ≫ d.adjoint Rd.b = 𝟙 _ ∧ d.adjoint Rd.b ≫ Rd.b = 𝟙 _)
    (Γ : Rd.N.obj ⊗ A.M ⟶ A.M)
    (hΓ : (X.P ◁ Γ) ≫ G.cornerPass = (α_ X.P Rd.N.obj A.M).inv ≫ (Rd.b ▷ A.M) ≫
      (α_ Rd.N.obj X.P A.M).hom ≫ (Rd.N.obj ◁ G.cornerPass) ≫ (α_ Rd.N.obj A.M X.P).inv ≫
      (Γ ▷ X.P))
    (ι : Wi.W ⟶ Rd.N.obj ⊗ A.M) (ι_iso : ι ≫ d.adjoint ι = 𝟙 Wi.W) (h : ℂ)
    (ι_range : d.adjoint ι ≫ ι = h • EndAlgebra.FrobeniusProbe.balN G Rd Γ)
    (ιd : Wi.Wd ⟶ A.Md ⊗ Rd.N.obj) (ιd_iso : ιd ≫ d.adjoint ιd = 𝟙 Wi.Wd) {s : ℂ} (hs0 : s ≠ 0)
    (hc₁ : Wi.cup ≫ (ιd ▷ Wi.W) = (s • splitCup (Rd.N.unit ≫ d.adjoint Rd.N.mul) (d.adjoint A.ev)) ≫
      ((A.Md ⊗ Rd.N.obj) ◁ d.adjoint ι))
    (hc₂ : (s • splitCup (Rd.N.unit ≫ d.adjoint Rd.N.mul) (d.adjoint A.ev)) ≫
      (d.adjoint ιd ▷ (Rd.N.obj ⊗ A.M)) = Wi.cup ≫ (Wi.Wd ◁ ι)) :
    wireMate (d := d) Wi.cup Wi.cap (EndAlgebra.FrobeniusProbe.chainMap G Rd ι) ≫
        d.adjoint (wireMate (d := d) Wi.cup Wi.cap (EndAlgebra.FrobeniusProbe.chainMap G Rd ι)) =
          𝟙 _ ∧
      d.adjoint (wireMate (d := d) Wi.cup Wi.cap (EndAlgebra.FrobeniusProbe.chainMap G Rd ι)) ≫
        wireMate (d := d) Wi.cup Wi.cap (EndAlgebra.FrobeniusProbe.chainMap G Rd ι) = 𝟙 _ := by
  let B : BalancedPassageData d :=
    { A := Rd.N, P := X.P, X := Rd.N.obj, Y := A.M, ra := EndAlgebra.FrobeniusProbe.cornerMul G Rd,
      la := Γ, βX := Rd.b, βY := G.cornerPass, t := Rd.b,
      hX := EndAlgebra.FrobeniusProbe.b_cornerMul pP, hY := hΓ, t_unit := Rd.b_unitN,
      t_comul := by rw [Rd.b_comulN hu]; rfl }
  have comm : (X.P ◁ (d.adjoint ι ≫ ι)) ≫ EndAlgebra.FrobeniusProbe.chainPass G Rd =
      EndAlgebra.FrobeniusProbe.chainPass G Rd ≫ ((d.adjoint ι ≫ ι) ▷ X.P) := by
    have c : (X.P ◁ EndAlgebra.FrobeniusProbe.balN G Rd Γ) ≫ EndAlgebra.FrobeniusProbe.chainPass G Rd =
        EndAlgebra.FrobeniusProbe.chainPass G Rd ≫ (EndAlgebra.FrobeniusProbe.balN G Rd Γ ▷ X.P) :=
      B.balancedPass_comm
    rw [ι_range, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, c]
  have hcp := G.cornerPass_unitary pP M_supp
  have hmate := cornerPass_mate_unitary X G hsd he M_supp
  have hβ := pass2_unitary hu hcp
  have hβd := pass2_unitary hmate hu
  have hcupM : CupPass (d.adjoint A.ev)
      (wireMate (d := d) (d.adjoint A.ev) (d.adjoint A.unit) G.cornerPass) G.cornerPass :=
    wireMate_cup (d := d) (d.adjoint A.ev) (d.adjoint A.unit) (snake_M_adj hs) G.cornerPass hcp.2
  have hsplit := cupPass_smul s (cupPass_split (Rd.N.unit ≫ d.adjoint Rd.N.mul) (d.adjoint A.ev)
    (b_cupPass Rd hu) hcupM)
  have snZ := snake_smul hs0 (splitCup_snake (Rd.N.unit ≫ d.adjoint Rd.N.mul) (d.adjoint A.ev)
    (Rd.N.mul ≫ d.adjoint Rd.N.unit) (d.adjoint A.unit) (frobenius_snake Rd.N) (snake_Md_adj hsd))
  obtain ⟨e, un⟩ := wireMate_restrict Wi.cup
    (s • splitCup (Rd.N.unit ≫ d.adjoint Rd.N.mul) (d.adjoint A.ev)) ι ιd
    (EndAlgebra.FrobeniusProbe.chainPass G Rd)
    (pass2 (wireMate (d := d) (d.adjoint A.ev) (d.adjoint A.unit) G.cornerPass) Rd.b)
    Wi.snake_Wd snZ ι_iso ιd_iso hc₁ hc₂ comm hβ hβd hsplit
  unfold EndAlgebra.FrobeniusProbe.chainMap
  rw [e]
  exact un

end ChainMate

end SymPlGH.Evaluation.Odd.Chains
