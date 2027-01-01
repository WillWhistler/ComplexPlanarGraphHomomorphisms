module

public import SymPlGH.Evaluation.Odd.Fine.PadPairCable
public import SymPlGH.Evaluation.Odd.Fine.HostTwist
public import SymPlGH.Evaluation.Frames.CoordCategory

/-!
# The passage of two presented pairs through a host, in coordinates (Section 15)

Lemma 15.17 (the passage of `X_t ⊗ X_f` through the host `C = P_t ⊗ P_f`; only the passage
of a pair through the third letter is used), Lemma 15.16 (the lifts of `P_DD` and the padding),
Lemma 15.16 (the passages agree on the total-zero words).

Two pairs `X ⊗ X` and `Y ⊗ Y` presented by isometries `u_X`, `u_Y` onto the ranges of projections `Π_X`, `Π_Y` pass a
host `X ⊗ Y` letter by letter. When each letter passage, read in the presentations, is the cable of a passage `E` of
the strand through the letter compressed by `Π` on both sides, the passage of the two presented pairs, brought to
`(X ⊗ Y) ⊗ (X ⊗ Y)` by the presentations and the inverse of a twist, is the passage of the two pairs of strands through
the host, compressed by `Π_X ⊗ Π_Y` and conjugated by the twist (`coord_pairJoin`).

* `adjoint_tensorHom_coord`: the adjoint of a tensor product of coordinate maps;
* `tensorHom_whisker_comp`: a tensor product followed by the two whiskerings;
* `coord_pairJoin`: the passage of the two presented pairs through the host.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Chains (padPair)

local notation "adjC" => Coord.dagger.adjoint

/-- The adjoint of a tensor product of coordinate maps is the tensor product of the adjoints. -/
theorem adjoint_tensorHom_coord {X₁ Y₁ X₂ Y₂ : Coord} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    adjC (f ⊗ₘ g) = adjC f ⊗ₘ adjC g := by
  rw [MonoidalCategory.tensorHom_def, Coord.dagger.adjoint_comp, Coord.dagger.adjoint_whiskerLeft,
    Coord.dagger.adjoint_whiskerRight, whisker_exchange, MonoidalCategory.tensorHom_def]

/-- A tensor product followed by a whiskering on each side is the tensor product of the composites. -/
theorem tensorHom_whisker_comp {C : Type*} [Category C] [MonoidalCategory C] {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (h : Y₂ ⟶ Y₃) (k : Y₁ ⟶ X₃) :
    (f ⊗ₘ g) ≫ (Y₁ ◁ h) ≫ (k ▷ Y₃) = (f ≫ k) ⊗ₘ (g ≫ h) := by
  rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
  simp

/-- Two whiskerings followed by a tensor product is the tensor product of the composites. -/
theorem whisker_tensorHom_comp {C : Type*} [Category C] [MonoidalCategory C] {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C}
    (k : X₁ ⟶ Y₁) (h : X₂ ⟶ Y₂) (f : Y₁ ⟶ X₃) (g : Y₂ ⟶ Y₃) :
    (k ▷ X₂) ≫ (Y₁ ◁ h) ≫ (f ⊗ₘ g) = (k ≫ f) ⊗ₘ (h ≫ g) := by
  rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
  simp

variable {Q P Lt Lf : Coord}

/-- A coordinate isometry `u : L → X ⊗ (X ⊗ 𝟙)` with the trailing unit removed, and its adjoint. -/
abbrev presV {L X : Coord} (u : L ⟶ X ⊗ (X ⊗ 𝟙_ Coord)) : L ⟶ X ⊗ X := u ≫ (X ◁ (ρ_ X).hom)

/-- The adjoint of `presV u`. -/
abbrev presV' {L X : Coord} (u : L ⟶ X ⊗ (X ⊗ 𝟙_ Coord)) : X ⊗ X ⟶ L := (X ◁ (ρ_ X).inv) ≫ adjC u

/-- The adjoint of the presentation map is the dual presentation map. -/
theorem presV_adj {L X : Coord} (u : L ⟶ X ⊗ (X ⊗ 𝟙_ Coord)) : adjC (presV u) = presV' u := by
  rw [presV, presV', Coord.dagger.adjoint_comp, Coord.dagger.adjoint_whiskerLeft, Coord.dagger.adjoint_rightUnitor]

/-- The dual presentation followed by the presentation is the junction projection. -/
theorem presV_junction {L X : Coord} (u : L ⟶ X ⊗ (X ⊗ 𝟙_ Coord)) (pr : X ⊗ X ⟶ X ⊗ X)
    (hu : adjC u ≫ u = (X ◁ (ρ_ X).hom) ≫ pr ≫ (X ◁ (ρ_ X).inv)) : presV' u ≫ presV u = pr := by
  simp only [presV, presV', Category.assoc]
  rw [reassoc_of% hu]
  simp only [MonoidalCategory.whiskerLeft_inv_hom, MonoidalCategory.whiskerLeft_inv_hom_assoc, Category.comp_id]

/-- A letter passage read in a presentation `u`, with the trailing unit removed. -/
theorem presV_letter {L X Z : Coord} (u : L ⟶ X ⊗ (X ⊗ 𝟙_ Coord)) (t : (X ⊗ (X ⊗ 𝟙_ Coord)) ⊗ Z ⟶
    Z ⊗ (X ⊗ (X ⊗ 𝟙_ Coord))) :
    (u ▷ Z) ≫ t ≫ (Z ◁ adjC u) = (presV u ▷ Z) ≫ (((X ◁ (ρ_ X).inv) ▷ Z) ≫ t ≫ (Z ◁ (X ◁ (ρ_ X).hom))) ≫
      (Z ◁ presV' u) := by
  calc (u ▷ Z) ≫ t ≫ (Z ◁ adjC u) = (u ▷ Z) ≫ (((X ◁ (ρ_ X).hom) ≫ (X ◁ (ρ_ X).inv)) ▷ Z) ≫ t ≫
        (Z ◁ ((X ◁ (ρ_ X).hom) ≫ (X ◁ (ρ_ X).inv))) ≫ (Z ◁ adjC u) := by
        simp only [MonoidalCategory.whiskerLeft_hom_inv, MonoidalCategory.id_whiskerRight,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = _ := by
        simp only [presV, presV', MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]

/-- **The passage of two presented pairs through a host, in coordinates.** For isometries `u_t`, `u_f` onto the ranges
of projections `Π_t`, `Π_f` (with trailing units), and letter readings `T_xc` whose unit-free forms are the cables
`padPair E_xc E_xc` compressed by `Π_x`, the second letters commuting with `Π_x`: the passage of the two presented
pairs through `Q ⊗ P`, brought to the host letters by `Φ = (u_t ⊗ u_f) τ_w^*`, is the passage of the two pairs of
strands through the host compressed by `Π_t ⊗ Π_f` and conjugated by the twist `τ_w`. -/
theorem coord_pairJoin (ut : Lt ⟶ Q ⊗ (Q ⊗ 𝟙_ Coord)) (uf : Lf ⟶ P ⊗ (P ⊗ 𝟙_ Coord))
    (pt : Q ⊗ Q ⟶ Q ⊗ Q) (pf : P ⊗ P ⟶ P ⊗ P)
    (hut : adjC ut ≫ ut = (Q ◁ (ρ_ Q).hom) ≫ pt ≫ (Q ◁ (ρ_ Q).inv))
    (huf : adjC uf ≫ uf = (P ◁ (ρ_ P).hom) ≫ pf ≫ (P ◁ (ρ_ P).inv))
    (hpt : pt ≫ pt = pt) (hpf : pf ≫ pf = pf)
    (Ett : Q ⊗ Q ⟶ Q ⊗ Q) (Etf : Q ⊗ P ⟶ P ⊗ Q) (Eft : P ⊗ Q ⟶ Q ⊗ P) (Eff : P ⊗ P ⟶ P ⊗ P)
    (Ttt : (Q ⊗ (Q ⊗ 𝟙_ Coord)) ⊗ Q ⟶ Q ⊗ (Q ⊗ (Q ⊗ 𝟙_ Coord)))
    (Ttf : (Q ⊗ (Q ⊗ 𝟙_ Coord)) ⊗ P ⟶ P ⊗ (Q ⊗ (Q ⊗ 𝟙_ Coord)))
    (Tft : (P ⊗ (P ⊗ 𝟙_ Coord)) ⊗ Q ⟶ Q ⊗ (P ⊗ (P ⊗ 𝟙_ Coord)))
    (Tff : (P ⊗ (P ⊗ 𝟙_ Coord)) ⊗ P ⟶ P ⊗ (P ⊗ (P ⊗ 𝟙_ Coord)))
    (htt : ((Q ◁ (ρ_ Q).inv) ▷ Q) ≫ Ttt ≫ (Q ◁ (Q ◁ (ρ_ Q).hom)) = (pt ▷ Q) ≫ padPair Ett Ett ≫ (Q ◁ pt))
    (htf : ((Q ◁ (ρ_ Q).inv) ▷ P) ≫ Ttf ≫ (P ◁ (Q ◁ (ρ_ Q).hom)) = (pt ▷ P) ≫ padPair Etf Etf ≫ (P ◁ pt))
    (hft : ((P ◁ (ρ_ P).inv) ▷ Q) ≫ Tft ≫ (Q ◁ (P ◁ (ρ_ P).hom)) = (pf ▷ Q) ≫ padPair Eft Eft ≫ (Q ◁ pf))
    (hff : ((P ◁ (ρ_ P).inv) ▷ P) ≫ Tff ≫ (P ◁ (P ◁ (ρ_ P).hom)) = (pf ▷ P) ≫ padPair Eff Eff ≫ (P ◁ pf))
    (ctf : (pt ▷ P) ≫ padPair Etf Etf = padPair Etf Etf ≫ (P ◁ pt))
    (cff : (pf ▷ P) ≫ padPair Eff Eff = padPair Eff Eff ≫ (P ◁ pf))
    (tw : (Q ⊗ P) ⊗ (Q ⊗ P) ⟶ (Q ⊗ Q) ⊗ (P ⊗ P)) :
    (adjC ((presV ut ⊗ₘ presV uf) ≫ adjC tw) ▷ (Q ⊗ P)) ≫
        padPair (cablePass' ((ut ▷ Q) ≫ Ttt ≫ (Q ◁ adjC ut)) ((ut ▷ P) ≫ Ttf ≫ (P ◁ adjC ut)))
          (cablePass' ((uf ▷ Q) ≫ Tft ≫ (Q ◁ adjC uf)) ((uf ▷ P) ≫ Tff ≫ (P ◁ adjC uf))) ≫
        ((Q ⊗ P) ◁ ((presV ut ⊗ₘ presV uf) ≫ adjC tw)) =
      (tw ▷ (Q ⊗ P)) ≫ ((pt ⊗ₘ pf) ▷ (Q ⊗ P)) ≫
        padPair (padPair (cablePass' Ett Etf) (cablePass' Ett Etf))
          (padPair (cablePass' Eft Eff) (cablePass' Eft Eff)) ≫
        ((Q ⊗ P) ◁ (pt ⊗ₘ pf)) ≫ ((Q ⊗ P) ◁ adjC tw) := by
  -- the junctions of the presentations are the projections
  have jt := presV_junction ut pt hut
  have jf := presV_junction uf pf huf
  -- one strand: the presented pair through the host
  have strand : ∀ {X : Coord} {L : Coord} (u : L ⟶ X ⊗ (X ⊗ 𝟙_ Coord)) (pr : X ⊗ X ⟶ X ⊗ X)
      (hpr : pr ≫ pr = pr) (j : presV' u ≫ presV u = pr)
      (Ea : X ⊗ Q ⟶ Q ⊗ X) (Eb : X ⊗ P ⟶ P ⊗ X)
      (Ta : (X ⊗ (X ⊗ 𝟙_ Coord)) ⊗ Q ⟶ Q ⊗ (X ⊗ (X ⊗ 𝟙_ Coord)))
      (Tb : (X ⊗ (X ⊗ 𝟙_ Coord)) ⊗ P ⟶ P ⊗ (X ⊗ (X ⊗ 𝟙_ Coord)))
      (ha : ((X ◁ (ρ_ X).inv) ▷ Q) ≫ Ta ≫ (Q ◁ (X ◁ (ρ_ X).hom)) = (pr ▷ Q) ≫ padPair Ea Ea ≫ (Q ◁ pr))
      (hb : ((X ◁ (ρ_ X).inv) ▷ P) ≫ Tb ≫ (P ◁ (X ◁ (ρ_ X).hom)) = (pr ▷ P) ≫ padPair Eb Eb ≫ (P ◁ pr))
      (cb : (pr ▷ P) ≫ padPair Eb Eb = padPair Eb Eb ≫ (P ◁ pr)),
      cablePass' ((u ▷ Q) ≫ Ta ≫ (Q ◁ adjC u)) ((u ▷ P) ≫ Tb ≫ (P ◁ adjC u)) =
        ((presV u ≫ pr) ▷ (Q ⊗ P)) ≫ padPair (cablePass' Ea Eb) (cablePass' Ea Eb) ≫
          ((Q ⊗ P) ◁ (pr ≫ presV' u)) := by
    intro X L u pr hpr j Ea Eb Ta Tb ha hb cb
    rw [presV_letter u Ta, presV_letter u Tb, ha, hb]
    have hb' : ((presV' u ≫ presV u) ▷ P) ≫ ((pr ▷ P) ≫ padPair Eb Eb ≫ (P ◁ pr)) =
        (pr ▷ P) ≫ padPair Eb Eb ≫ (P ◁ pr) := by
      rw [j, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hpr]
    rw [cablePass'_conj _ _ _ _ hb', cablePass'_proj pr hpr _ _ cb, ← padPair_cablePass']
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [strand ut pt hpt jt Ett Etf Ttt Ttf htt htf ctf, strand uf pf hpf jf Eft Eff Tft Tff hft hff cff,
    padPair_conj_right, padPair_conj_left]
  rw [Coord.dagger.adjoint_comp, Coord.dagger.adjoint_adjoint, adjoint_tensorHom_coord, presV_adj, presV_adj]
  have hin : (presV' ut ⊗ₘ presV' uf) ≫ (Lt ◁ (presV uf ≫ pf)) ≫ ((presV ut ≫ pt) ▷ (P ⊗ P)) = pt ⊗ₘ pf := by
    rw [tensorHom_whisker_comp, ← Category.assoc, jt, hpt, ← Category.assoc, jf, hpf]
  have hout : ((pt ≫ presV' ut) ▷ (P ⊗ P)) ≫ (Lt ◁ (pf ≫ presV' uf)) ≫ (presV ut ⊗ₘ presV uf) = pt ⊗ₘ pf := by
    rw [whisker_tensorHom_comp, Category.assoc, jt, hpt, Category.assoc, jf, hpf]
  calc _ = ((tw ≫ ((presV' ut ⊗ₘ presV' uf) ≫ (Lt ◁ (presV uf ≫ pf)) ≫ ((presV ut ≫ pt) ▷ (P ⊗ P)))) ▷ (Q ⊗ P)) ≫
        padPair (padPair (cablePass' Ett Etf) (cablePass' Ett Etf))
          (padPair (cablePass' Eft Eff) (cablePass' Eft Eff)) ≫
        ((Q ⊗ P) ◁ ((((pt ≫ presV' ut) ▷ (P ⊗ P)) ≫ (Lt ◁ (pf ≫ presV' uf)) ≫ (presV ut ⊗ₘ presV uf)) ≫
          adjC tw)) := by
        simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by
        rw [hin, hout]
        simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]

end SymPlGH.Evaluation.Odd.Fine
