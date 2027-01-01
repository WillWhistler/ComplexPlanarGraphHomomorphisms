module

public import SymPlGH.Evaluation.Odd.Chains.ChainMate
public import SymPlGH.Evaluation.Odd.Chains.CornerPassage
public import SymPlGH.Evaluation.Odd.Chains.CornerSplitIso
public import SymPlGH.Evaluation.Odd.Chains.BimEnd
public import SymPlGH.Evaluation.Odd.Chains.BimSplitDual
public import SymPlGH.Evaluation.Odd.Chains.BimHostIso
public import SymPlGH.Evaluation.Odd.Fine.OpenedDualUnitary
public import SymPlGH.Evaluation.Odd.Detectors.Lifts
public import SymPlGH.Evaluation.Odd.Record.ChainLiftCharts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cable of the chain through `M Mᵛ` on the seed gauge is the inverse host passage (Section 15)

See Lemma 15.16 and its proof (the map `χ := b_0^*` is a unitary Morita factor whose cable through `M Mᵛ` is
`c_p`: bending the `E`-linearity square of `χ` by the unit of `E = M M^v` gives `c_p (chi (x) 1) = 1_M (x) chi'`;
in the host version, through the left action embedding into `M M^v`, the passage is the restriction of the
S-host).

For a descended probe `X` with seed data `G` (the seed gauge `u : D → P`, the corner passage `(u^* ⊗ 1) χ` of `P`
through `M`):

* `cornerPass_mate_eq`: the genuine mate of the corner passage through `Mᵛ` along `(ev^*, unit^*)` is
  `χ'^* (1 ⊗ u)`, `χ'` the mate of `χ` along the evaluation and the unit of `E = M Mᵛ`;
* `gauge_cornerCable`: **the cable of the corner passage and its mate through `M Mᵛ`, on the seed gauge, is the
  inverse host passage `c^*` followed by the seed gauge**;
* `wireMate_pad`: the genuine mate of a passage through a wire, restricted to a sub-wire whose cup and cap are those of
  the wire cut by the inclusions, is the genuine mate of the restricted passage.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section HostCable

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs} (G : X.SeedData)

/-- **The genuine mate of the corner passage through `Mᵛ`** along `(ev^*, unit^*)`: `χ'^* (1 ⊗ u)`. -/
theorem cornerPass_mate_eq :
    wireMate (d := d) (d.adjoint A.ev) (d.adjoint A.unit) G.cornerPass =
      d.adjoint (evMate X.chiL) ≫ (A.Md ◁ G.gauge) := by
  rw [← d.adjoint_adjoint (wireMate (d := d) (d.adjoint A.ev) (d.adjoint A.unit) G.cornerPass),
    adjoint_wireMate_ev]
  unfold EndAlgebra.FrobeniusProbe.SeedData.cornerPass
  rw [evMate_comp_left, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_adjoint]

/-- **The cable of the corner passage and its mate through `E = M Mᵛ`, on the seed gauge, is the inverse host
passage followed by the seed gauge** (Lemma 15.16). -/
theorem gauge_cornerCable (hsd : A.SnakeDual) :
    (G.gauge ▷ (A.M ⊗ A.Md)) ≫ (α_ X.P A.M A.Md).inv ≫ (G.cornerPass ▷ A.Md) ≫ (α_ A.M X.P A.Md).hom ≫
        (A.M ◁ wireMate (d := d) (d.adjoint A.ev) (d.adjoint A.unit) G.cornerPass) ≫
        (α_ A.M A.Md X.P).inv =
      d.adjoint X.c.map ≫ ((A.M ⊗ A.Md) ◁ G.gauge) := by
  have key := chi_cable X hsd
  set K := (α_ X.DF.obj A.M A.Md).inv ≫ (X.chiL ▷ A.Md) ≫ (α_ A.M X.P A.Md).hom with hK
  have hKu : K ≫ d.adjoint K = 𝟙 _ := by
    rw [hK]
    simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_associator, adjoint_associator_inv,
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, X.chiL_unitary.1, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id]
  have hev : A.M ◁ evMate X.chiL = (α_ A.M A.Md X.DF.obj).inv ≫ X.c.map ≫ K := by
    rw [hK, key, Iso.inv_hom_id_assoc]
  have hev' : A.M ◁ d.adjoint (evMate X.chiL) = d.adjoint K ≫ d.adjoint X.c.map ≫ (α_ A.M A.Md X.DF.obj).hom := by
    rw [← d.adjoint_whiskerLeft, hev]
    simp only [d.adjoint_comp, adjoint_associator_inv, Category.assoc]
  have hg : (G.gauge ▷ A.M) ≫ G.cornerPass = X.chiL := by
    unfold EndAlgebra.FrobeniusProbe.SeedData.cornerPass
    rw [← MonoidalCategory.comp_whiskerRight_assoc, G.gauge_isometry, MonoidalCategory.id_whiskerRight,
      Category.id_comp]
  rw [cornerPass_mate_eq G, MonoidalCategory.whiskerLeft_comp, hev']
  have e1 : (G.gauge ▷ (A.M ⊗ A.Md)) ≫ (α_ X.P A.M A.Md).inv ≫ (G.cornerPass ▷ A.Md) ≫ (α_ A.M X.P A.Md).hom =
      K := by
    rw [hK, MonoidalCategory.associator_inv_naturality_left_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hg]
  simp only [Category.assoc]
  rw [reassoc_of% e1, reassoc_of% hKu, MonoidalCategory.associator_inv_naturality_right, Iso.hom_inv_id_assoc]

/-- **On the seed gauge and a host square, the cable through `M Mᵛ` is the adjoint corner** (in the proof of
Lemma 15.16, where the passage is the restriction of the S-host): if `jA : D → M Mᵛ` carries the
host passage `c` to `g` on `D ⊗ D`
(`(jA ⊗ 1) c = g (1 ⊗ jA)`) with `g` coisometric, the cable of the corner passage and its mate on `u ⊗ jA` is
`g^* (jA ⊗ u)`. -/
theorem gauge_host_cornerCable (hsd : A.SnakeDual) (jA : X.DF.obj ⟶ A.M ⊗ A.Md)
    (g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj) (hjA : (jA ▷ X.DF.obj) ≫ X.c.map = g ≫ (X.DF.obj ◁ jA))
    (hg : d.adjoint g ≫ g = 𝟙 _) :
    (G.gauge ⊗ₘ jA) ≫ (α_ X.P A.M A.Md).inv ≫ (G.cornerPass ▷ A.Md) ≫ (α_ A.M X.P A.Md).hom ≫
        (A.M ◁ wireMate (d := d) (d.adjoint A.ev) (d.adjoint A.unit) G.cornerPass) ≫
        (α_ A.M A.Md X.P).inv =
      d.adjoint g ≫ (jA ⊗ₘ G.gauge) := by
  have h1 : (X.DF.obj ◁ jA) ≫ d.adjoint X.c.map = d.adjoint g ≫ (jA ▷ X.DF.obj) := by
    calc (X.DF.obj ◁ jA) ≫ d.adjoint X.c.map = d.adjoint g ≫ (g ≫ (X.DF.obj ◁ jA)) ≫ d.adjoint X.c.map := by
          rw [Category.assoc, ← Category.assoc (d.adjoint g), hg, Category.id_comp]
      _ = d.adjoint g ≫ (jA ▷ X.DF.obj) := by
          rw [← hjA, Category.assoc, X.c.unitary_left, Category.comp_id]
  rw [MonoidalCategory.tensorHom_def', Category.assoc, gauge_cornerCable G hsd, reassoc_of% h1,
    ← MonoidalCategory.tensorHom_def]

end HostCable

section MatePad

variable {P W Wd M Md : C}

/-- **The genuine mate restricted to a sub-wire** (in the proof of Lemma 15.16): if a unitary passage `r` of `P`
through `W` commutes with the range of `ι : M → W` and restricts along `ι` to `rM`, and the cups of `M` and `W` are
compatible along `ι`, `ιd`, then the genuine mate of `r` restricted along `ιd` is the genuine mate of `rM`. -/
theorem wireMate_pad (cup : 𝟙_ C ⟶ Wd ⊗ W) (cap : W ⊗ Wd ⟶ 𝟙_ C) (cupM : 𝟙_ C ⟶ Md ⊗ M) (capM : M ⊗ Md ⟶ 𝟙_ C)
    (snake_Md : (λ_ Md).inv ≫ (cupM ▷ Md) ≫ (α_ Md M Md).hom ≫ (Md ◁ capM) ≫ (ρ_ Md).hom = 𝟙 Md)
    (snake_Wd : (λ_ Wd).inv ≫ (cup ▷ Wd) ≫ (α_ Wd W Wd).hom ≫ (Wd ◁ cap) ≫ (ρ_ Wd).hom = 𝟙 Wd)
    (r : P ⊗ W ⟶ W ⊗ P) (rM : P ⊗ M ⟶ M ⊗ P) (ι : M ⟶ W) (ιd : Md ⟶ Wd)
    (iso : ι ≫ d.adjoint ι = 𝟙 M) (isod : ιd ≫ d.adjoint ιd = 𝟙 Md)
    (hc1 : cupM ≫ (ιd ▷ M) = cup ≫ (Wd ◁ d.adjoint ι))
    (hc2 : cup ≫ (d.adjoint ιd ▷ W) = cupM ≫ (Md ◁ ι))
    (h : (P ◁ ι) ≫ r = rM ≫ (ι ▷ P))
    (comm : (P ◁ (d.adjoint ι ≫ ι)) ≫ r = r ≫ ((d.adjoint ι ≫ ι) ▷ P))
    (hr : r ≫ d.adjoint r = 𝟙 _ ∧ d.adjoint r ≫ r = 𝟙 _)
    (hrd : wireMate (d := d) cup cap r ≫ d.adjoint (wireMate (d := d) cup cap r) = 𝟙 _ ∧
      d.adjoint (wireMate (d := d) cup cap r) ≫ wireMate (d := d) cup cap r = 𝟙 _)
    (hcp : CupPass cup (wireMate (d := d) cup cap r) r) :
    (P ◁ ιd) ≫ wireMate (d := d) cup cap r = wireMate (d := d) cupM capM rM ≫ (ιd ▷ P) := by
  have hres : restrictSplit d ι r = rM := by
    unfold restrictSplit
    rw [reassoc_of% h, ← MonoidalCategory.comp_whiskerRight, iso, MonoidalCategory.id_whiskerRight,
      Category.comp_id]
  have hm := (wireMate_restrict (cap := capM) cupM cup ι ιd r (wireMate (d := d) cup cap r) snake_Md snake_Wd iso
    isod hc1 hc2 comm hr hrd hcp).1
  have hdc := restrict_dualComm cupM cup ι ιd r (wireMate (d := d) cup cap r) snake_Wd hc1 hc2 comm hr.1 hcp
  rw [hres] at hm
  rw [hm]
  unfold restrictSplit
  have e : ιd ≫ d.adjoint ιd ≫ ιd = ιd := by rw [← Category.assoc, isod, Category.id_comp]
  calc (P ◁ ιd) ≫ wireMate (d := d) cup cap r
      = (P ◁ ιd) ≫ (P ◁ (d.adjoint ιd ≫ ιd)) ≫ wireMate (d := d) cup cap r := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, e]
    _ = _ := by
        rw [hdc, Category.assoc, Category.assoc, ← MonoidalCategory.comp_whiskerRight]

/-- The genuine mate is linear in the cup and in the cap. -/
theorem wireMate_smul (s t : ℂ) (cup : 𝟙_ C ⟶ Wd ⊗ W) (cap : W ⊗ Wd ⟶ 𝟙_ C) (r : P ⊗ W ⟶ W ⊗ P) :
    wireMate (d := d) (s • cup) (t • cap) r = (s * t) • wireMate (d := d) cup cap r := by
  unfold wireMate
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, smul_smul, mul_comm t s]

/-- **A cable of passages restricted along two sub-wires is the cable of the restrictions.** -/
theorem cable_pad {Z₁ Z₂ Y₁ Y₂ : C} {r₁ : P ⊗ Z₁ ⟶ Z₁ ⊗ P} {r₂ : P ⊗ Z₂ ⟶ Z₂ ⊗ P} {s₁ : P ⊗ Y₁ ⟶ Y₁ ⊗ P}
    {s₂ : P ⊗ Y₂ ⟶ Y₂ ⊗ P} {ι₁ : Y₁ ⟶ Z₁} {ι₂ : Y₂ ⟶ Z₂} (h₁ : (P ◁ ι₁) ≫ r₁ = s₁ ≫ (ι₁ ▷ P))
    (h₂ : (P ◁ ι₂) ≫ r₂ = s₂ ≫ (ι₂ ▷ P)) :
    (P ◁ (ι₁ ⊗ₘ ι₂)) ≫ (α_ P Z₁ Z₂).inv ≫ (r₁ ▷ Z₂) ≫ (α_ Z₁ P Z₂).hom ≫ (Z₁ ◁ r₂) ≫ (α_ Z₁ Z₂ P).inv =
      ((α_ P Y₁ Y₂).inv ≫ (s₁ ▷ Y₂) ≫ (α_ Y₁ P Y₂).hom ≫ (Y₁ ◁ s₂) ≫ (α_ Y₁ Y₂ P).inv) ≫ ((ι₁ ⊗ₘ ι₂) ▷ P) := by
  calc (P ◁ (ι₁ ⊗ₘ ι₂)) ≫ (α_ P Z₁ Z₂).inv ≫ (r₁ ▷ Z₂) ≫ (α_ Z₁ P Z₂).hom ≫ (Z₁ ◁ r₂) ≫ (α_ Z₁ Z₂ P).inv
      = (α_ P Y₁ Y₂).inv ≫ ((P ◁ ι₁) ▷ Y₂) ≫ ((P ⊗ Z₁) ◁ ι₂) ≫ (r₁ ▷ Z₂) ≫ (α_ Z₁ P Z₂).hom ≫
        (Z₁ ◁ r₂) ≫ (α_ Z₁ Z₂ P).inv := by rw [MonoidalCategory.tensorHom_def]; monoidal
    _ = (α_ P Y₁ Y₂).inv ≫ ((P ◁ ι₁) ▷ Y₂) ≫ (r₁ ▷ Y₂) ≫ ((Z₁ ⊗ P) ◁ ι₂) ≫ (α_ Z₁ P Z₂).hom ≫
        (Z₁ ◁ r₂) ≫ (α_ Z₁ Z₂ P).inv := by rw [whisker_exchange_assoc]
    _ = (α_ P Y₁ Y₂).inv ≫ (((P ◁ ι₁) ≫ r₁) ▷ Y₂) ≫ (α_ Z₁ P Y₂).hom ≫ (Z₁ ◁ ((P ◁ ι₂) ≫ r₂)) ≫
        (α_ Z₁ Z₂ P).inv := by monoidal
    _ = (α_ P Y₁ Y₂).inv ≫ (s₁ ▷ Y₂) ≫ (α_ Y₁ P Y₂).hom ≫ (ι₁ ▷ (P ⊗ Y₂)) ≫ (Z₁ ◁ s₂) ≫
        (Z₁ ◁ (ι₂ ▷ P)) ≫ (α_ Z₁ Z₂ P).inv := by rw [h₁, h₂]; monoidal
    _ = (α_ P Y₁ Y₂).inv ≫ (s₁ ▷ Y₂) ≫ (α_ Y₁ P Y₂).hom ≫ (Y₁ ◁ s₂) ≫ (ι₁ ▷ (Y₂ ⊗ P)) ≫
        (Z₁ ◁ (ι₂ ▷ P)) ≫ (α_ Z₁ Z₂ P).inv := by rw [← whisker_exchange_assoc]
    _ = _ := by rw [MonoidalCategory.tensorHom_def]; monoidal

end MatePad

section ShoreCable

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs} (G : X.SeedData)

/-- **The cable of a chain and its mate through `W Wᵛ` on the seed gauge and the host chart of the own fine
subalgebra** (in the proof of Lemma 15.16: through the left action embedding into `M M^v`, the passage is the
restriction of the S-host). If passages `R`, `Rv` of `P` through `W`, `Wᵛ`
restrict on the pads `j : M → W`, `jd : Mᵛ → Wᵛ` to the corner passage and its mate, and `jA : D → M Mᵛ` carries the
host passage to a coisometry `g`, then on `u ⊗ jA (j ⊗ jd)` the cable of `R` and `Rv` is `g^* (jA (j ⊗ jd) ⊗ u)`. -/
theorem gauge_host_cable (hsd : A.SnakeDual) {W Wd : C} {j : A.M ⟶ W} {jd : A.Md ⟶ Wd}
    (R : X.P ⊗ W ⟶ W ⊗ X.P) (Rv : X.P ⊗ Wd ⟶ Wd ⊗ X.P)
    (hR : (X.P ◁ j) ≫ R = G.cornerPass ≫ (j ▷ X.P))
    (hM : (X.P ◁ jd) ≫ Rv = wireMate (d := d) (d.adjoint A.ev) (d.adjoint A.unit) G.cornerPass ≫ (jd ▷ X.P))
    (jA : X.DF.obj ⟶ A.M ⊗ A.Md) (g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj)
    (hjA : (jA ▷ X.DF.obj) ≫ X.c.map = g ≫ (X.DF.obj ◁ jA)) (hg : d.adjoint g ≫ g = 𝟙 _) :
    (G.gauge ⊗ₘ (jA ≫ (j ⊗ₘ jd))) ≫
        ((α_ X.P W Wd).inv ≫ (R ▷ Wd) ≫ (α_ W X.P Wd).hom ≫ (W ◁ Rv) ≫ (α_ W Wd X.P).inv) =
      d.adjoint g ≫ ((jA ≫ (j ⊗ₘ jd)) ⊗ₘ G.gauge) := by
  have hc := cable_pad hR hM
  have e : (G.gauge ⊗ₘ (jA ≫ (j ⊗ₘ jd))) = (G.gauge ⊗ₘ jA) ≫ (X.P ◁ (j ⊗ₘ jd)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [e, Category.assoc, hc, ← Category.assoc, gauge_host_cornerCable G hsd jA g hjA hg, Category.assoc,
    ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

end ShoreCable

section HostChart

variable {A : EndAlgebra d} (H : ShoreHost A)

/-- **The host chart of the corner lands in the corner of the host**: the curry `k ρ⁻¹ (1 ⊗ u) φ s^*` of the left
action of the corner followed by `s` is `k ρ⁻¹ (1 ⊗ u) φ` (the hypothesis of the host square `ShoreHost.host_RL`). -/
theorem ShoreHost.chart_s {A' : C} (uA : 𝟙_ C ⟶ A') (φ : H.cA.obj ⊗ A' ⟶ H.Z.obj) :
    (H.k ≫ (ρ_ H.cA.obj).inv ≫ (H.cA.obj ◁ uA) ≫ φ ≫ d.adjoint H.s) ≫ H.s =
      H.k ≫ (ρ_ H.cA.obj).inv ≫ (H.cA.obj ◁ uA) ≫ φ := by
  have hk : H.k ≫ unitLeft H.p H.cA.obj = H.k := by
    rw [← H.krange, ← Category.assoc, H.kiso, Category.id_comp]
  calc (H.k ≫ (ρ_ H.cA.obj).inv ≫ (H.cA.obj ◁ uA) ≫ φ ≫ d.adjoint H.s) ≫ H.s
      = (H.k ≫ (ρ_ H.cA.obj).inv ≫ (H.cA.obj ◁ uA) ≫ φ) ≫ unitLeft H.p H.Z.obj := by
        simp only [Category.assoc, H.srange]
    _ = unitLeft H.p H.E ≫ H.k ≫ (ρ_ H.cA.obj).inv ≫ (H.cA.obj ◁ uA) ≫ φ := (unitLeft_natural _ _).symm
    _ = (H.k ≫ unitLeft H.p H.cA.obj) ≫ (ρ_ H.cA.obj).inv ≫ (H.cA.obj ◁ uA) ≫ φ := by
        rw [← Category.assoc, unitLeft_natural]
    _ = _ := by rw [hk]


end HostChart

section CornerCompress

/-- **The compression of a map of `Z Z` along the isometry `k : D → Z` of the corner `pZ`, read on the corner `eZ`
through `i_D = j_Z k^* e`** (Lemma 15.16: `eP = Pe = e calA`): for `e` below `p`, it is the cut of the map by the
inclusion `j_Z` of `eZ`. -/
theorem corner_compress {D Z A : C} {e p : 𝟙_ C ⟶ 𝟙_ C} (k : D ⟶ Z) (jZ : A ⟶ Z) (R : Z ⊗ Z ⟶ Z ⊗ Z)
    (hkr : d.adjoint k ≫ k = unitLeft p Z) (hpe : p ≫ e = e) (he : e ≫ e = e)
    (hjZ : d.adjoint jZ ≫ jZ = unitLeft e Z) (hjiso : jZ ≫ d.adjoint jZ = 𝟙 A) (hZ : UnitCommutes e Z) :
    ((jZ ≫ d.adjoint k ≫ unitLeft e D) ⊗ₘ (jZ ≫ d.adjoint k ≫ unitLeft e D)) ≫
        ((k ⊗ₘ k) ≫ R ≫ (d.adjoint k ⊗ₘ d.adjoint k)) =
      ((jZ ⊗ₘ jZ) ≫ R ≫ (d.adjoint jZ ⊗ₘ d.adjoint jZ)) ≫
        ((jZ ≫ d.adjoint k ≫ unitLeft e D) ⊗ₘ (jZ ≫ d.adjoint k ≫ unitLeft e D)) := by
  have hjz : jZ ≫ unitLeft e Z = jZ := by rw [← hjZ, ← Category.assoc, hjiso, Category.id_comp]
  have h1 : (jZ ≫ d.adjoint k ≫ unitLeft e D) ≫ k = jZ := by
    rw [Category.assoc, Category.assoc, unitLeft_natural, ← Category.assoc (d.adjoint k), hkr, unitLeft_comp, hpe,
      hjz]
  have h2 : d.adjoint jZ ≫ jZ ≫ d.adjoint k ≫ unitLeft e D = d.adjoint k ≫ unitLeft e D := by
    rw [← Category.assoc, hjZ, ← Category.assoc, unitLeft_natural, Category.assoc, unitLeft_idem' he]
  have h3 : (unitLeft e Z ⊗ₘ unitLeft e Z) = unitLeft e (Z ⊗ Z) := by
    rw [MonoidalCategory.tensorHom_def, unitLeft_whiskerRight, ← MoritaWire.unitRight_whisker,
      ← unitLeft_eq_unitRight hZ, unitLeft_whiskerRight, unitLeft_idem' he]
  have h4 : (jZ ⊗ₘ jZ) ≫ unitLeft e (Z ⊗ Z) = jZ ⊗ₘ jZ := by
    rw [← h3, MonoidalCategory.tensorHom_comp_tensorHom, hjz]
  calc ((jZ ≫ d.adjoint k ≫ unitLeft e D) ⊗ₘ (jZ ≫ d.adjoint k ≫ unitLeft e D)) ≫
        ((k ⊗ₘ k) ≫ R ≫ (d.adjoint k ⊗ₘ d.adjoint k))
      = (jZ ⊗ₘ jZ) ≫ R ≫ (d.adjoint k ⊗ₘ d.adjoint k) := by
        rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, h1]
    _ = (jZ ⊗ₘ jZ) ≫ unitLeft e (Z ⊗ Z) ≫ R ≫ (d.adjoint k ⊗ₘ d.adjoint k) := by
        rw [← Category.assoc (jZ ⊗ₘ jZ) (unitLeft e (Z ⊗ Z)), h4]
    _ = (jZ ⊗ₘ jZ) ≫ R ≫ ((unitLeft e Z ⊗ₘ unitLeft e Z) ≫ (d.adjoint k ⊗ₘ d.adjoint k)) := by
        rw [← Category.assoc (unitLeft e (Z ⊗ Z)), unitLeft_natural, Category.assoc, h3]
    _ = _ := by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, unitLeft_natural]
        simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
        rw [h2]

/-- **A cable read on the gauge and a host chart as the adjoint corner reads on the corners as the cut**: if
`inc = (j_Z k^* e) u` and `(u ⊗ a) Cw = g^* (a ⊗ u)` with `g^* = (k ⊗ k) R (k ⊗ k)^*`, then on `inc ⊗ (j_Z k^* e) a`
the map `Cw` is the cut of `R` by `j_Z` followed by `(j_Z k^* e) a ⊗ inc`. -/
theorem cable_corner_of_host {D Z A Pp Y : C} {e p : 𝟙_ C ⟶ 𝟙_ C} (k : D ⟶ Z) (jZ : A ⟶ Z) (R : Z ⊗ Z ⟶ Z ⊗ Z)
    (u : D ⟶ Pp) (a : D ⟶ Y) (inc : A ⟶ Pp) (Cw : Pp ⊗ Y ⟶ Y ⊗ Pp) (g : D ⊗ D ⟶ D ⊗ D)
    (hkr : d.adjoint k ≫ k = unitLeft p Z) (hpe : p ≫ e = e) (he : e ≫ e = e)
    (hjZ : d.adjoint jZ ≫ jZ = unitLeft e Z) (hjiso : jZ ≫ d.adjoint jZ = 𝟙 A) (hZ : UnitCommutes e Z)
    (hinc : inc = (jZ ≫ d.adjoint k ≫ unitLeft e D) ≫ u)
    (hc : (u ⊗ₘ a) ≫ Cw = d.adjoint g ≫ (a ⊗ₘ u))
    (hg : d.adjoint g = (k ⊗ₘ k) ≫ R ≫ (d.adjoint k ⊗ₘ d.adjoint k)) :
    (inc ⊗ₘ ((jZ ≫ d.adjoint k ≫ unitLeft e D) ≫ a)) ≫ Cw =
      ((jZ ⊗ₘ jZ) ≫ R ≫ (d.adjoint jZ ⊗ₘ d.adjoint jZ)) ≫ (((jZ ≫ d.adjoint k ≫ unitLeft e D) ≫ a) ⊗ₘ inc) := by
  have hcor := corner_compress k jZ R hkr hpe he hjZ hjiso hZ
  calc (inc ⊗ₘ ((jZ ≫ d.adjoint k ≫ unitLeft e D) ≫ a)) ≫ Cw
      = ((jZ ≫ d.adjoint k ≫ unitLeft e D) ⊗ₘ (jZ ≫ d.adjoint k ≫ unitLeft e D)) ≫ ((u ⊗ₘ a) ≫ Cw) := by
        rw [hinc, tensorHom_comp_tensorHom_assoc]
    _ = (((jZ ≫ d.adjoint k ≫ unitLeft e D) ⊗ₘ (jZ ≫ d.adjoint k ≫ unitLeft e D)) ≫
          ((k ⊗ₘ k) ≫ R ≫ (d.adjoint k ⊗ₘ d.adjoint k))) ≫ (a ⊗ₘ u) := by
        rw [hc, hg]; simp only [Category.assoc]
    _ = _ := by
        rw [hcor, Category.assoc, tensorHom_comp_tensorHom, hinc]

end CornerCompress

section ProbeFineGauge

open EndAlgebra EndAlgebra.FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs} (he : A.EvNorm)
  (G : X.SeedData) {Z : FrobeniusAlgebra d} {k : X.DF.obj ⟶ Z.obj} {e : 𝟙_ C ⟶ 𝟙_ C}
  (SD : CentralSplit X.DF) (SP : CentralSplit (X.toFrobeniusP' he)) (SZ : CentralSplit Z)

/-- **The corner `e Z` read into the descended probe factors through the seed gauge** (Lemma 15.16: `eP = Pe =
e calA`): the inclusion of `e Z` is `j_Z k^*` cut by `e` on `D`, followed by the seed gauge `u : D → P`. -/
theorem probeFineIncl_eq_gauge (rD : d.adjoint SD.j ≫ SD.j = unitLeft e X.DF.obj)
    (rP : d.adjoint SP.j ≫ SP.j = unitLeft e X.P) :
    probeFineIncl he G SD SP SZ (k := k) = (SZ.j ≫ d.adjoint k ≫ d.adjoint SD.j ≫ SD.j) ≫ G.gauge := by
  have rP' : d.adjoint SP.j ≫ SP.j = unitLeft e (X.toFrobeniusP' he).obj := rP
  let g' : X.DF.obj ⟶ (X.toFrobeniusP' he).obj := G.gauge
  have e1 : probeFineIncl he G SD SP SZ (k := k) =
      SZ.j ≫ d.adjoint k ≫ d.adjoint SD.j ≫ SD.j ≫ g' ≫ d.adjoint SP.j ≫ SP.j := by
    unfold probeFineIncl probeFineIso splitIso
    simp only [d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
    exact congrArg (fun t => SZ.j ≫ d.adjoint k ≫ d.adjoint SD.j ≫ SD.j ≫ t)
      (Category.assoc g' (d.adjoint SP.j) SP.j)
  rw [e1, rP', ← unitLeft_natural, ← rD]
  simp only [Category.assoc]
  rw [← Category.assoc SD.j, SD.iso, Category.id_comp]
  rfl

end ProbeFineGauge

namespace BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The genuine mate along the cup and cap of `E = M Mᵛ` with `d = c⁻¹ ev_M`, unit `c coev_M` is the genuine mate
along the genuine-dual cup and cap. -/
theorem wireMate_dualEnd {M P : BimCat F} {c : ℂ} (hc : c ≠ 0) (r : P ⊗ M ⟶ M ⊗ P) :
    wireMate (d := bimMonoidalDagger (F := F)) (adj (M.dualEnd c).ev) (adj (M.dualEnd c).unit) r =
      wireMate (d := bimMonoidalDagger (F := F)) (adj M.dualEv) (adj M.dualCoev) r := by
  change wireMate (d := bimMonoidalDagger (F := F)) (adj (c⁻¹ • M.dualEv)) (adj (c • M.dualCoev)) r = _
  rw [adj_smul_bim, adj_smul_bim, wireMate_smul, star_inv₀, inv_mul_cancel₀ (star_ne_zero.2 hc), one_smul]

/-- **The genuine mate on the conjugate of a sub-wire** (in the proof of Lemma 15.16): for an isometry
`j : M → Y` whose range projection a unitary passage `r` through `Y` keeps, restricting to `rM` on `M`, the genuine
mate of `r` on the conjugate `jᵛ : Mᵛ → Yᵛ` is the genuine mate of `rM`. -/
theorem wireMate_conj_pad {M Y P : BimCat F} (r : P ⊗ Y ⟶ Y ⊗ P) (rM : P ⊗ M ⟶ M ⊗ P) (j : M ⟶ Y)
    (hj : j ≫ adj j = 𝟙 M) (h : (P ◁ j) ≫ r = rM ≫ (j ▷ P))
    (comm : (P ◁ (adj j ≫ j)) ≫ r = r ≫ ((adj j ≫ j) ▷ P))
    (hr : r ≫ adj r = 𝟙 _ ∧ adj r ≫ r = 𝟙 _)
    (hrd : wireMate (d := bimMonoidalDagger (F := F)) (adj Y.dualEv) (adj Y.dualCoev) r ≫
        adj (wireMate (d := bimMonoidalDagger (F := F)) (adj Y.dualEv) (adj Y.dualCoev) r) = 𝟙 _ ∧
      adj (wireMate (d := bimMonoidalDagger (F := F)) (adj Y.dualEv) (adj Y.dualCoev) r) ≫
        wireMate (d := bimMonoidalDagger (F := F)) (adj Y.dualEv) (adj Y.dualCoev) r = 𝟙 _)
    (hcp : CupPass (adj Y.dualEv) (wireMate (d := bimMonoidalDagger (F := F)) (adj Y.dualEv) (adj Y.dualCoev) r) r) :
    (P ◁ conjHom j) ≫ wireMate (d := bimMonoidalDagger (F := F)) (adj Y.dualEv) (adj Y.dualCoev) r =
      wireMate (d := bimMonoidalDagger (F := F)) (adj M.dualEv) (adj M.dualCoev) rM ≫ (conjHom j ▷ P) := by
  have hc1 : adj M.dualEv ≫ (conjHom j ▷ M) = adj Y.dualEv ≫ (dualObj Y ◁ adj j) := by
    have e := congrArg adj (conjHom_dualEv (adj j))
    simp only [adj_comp_bim', adj_whiskerLeft_bim, adj_whiskerRight_bim, adj_adj_host, adj_conjHom] at e
    exact e
  have hc2 : adj Y.dualEv ≫ (adj (conjHom j) ▷ Y) = adj M.dualEv ≫ (dualObj M ◁ j) := by
    have e := congrArg adj (conjHom_dualEv j)
    simp only [adj_comp_bim', adj_whiskerLeft_bim, adj_whiskerRight_bim, adj_adj_host] at e
    exact e
  exact wireMate_pad (adj Y.dualEv) (adj Y.dualCoev) (adj M.dualEv) (adj M.dualCoev) M.dual_snake_cupD
    Y.dual_snake_cupD r rM j (conjHom j) hj (conjHom_iso j hj) hc1 hc2 h comm hr hrd hcp

end BimCat

end SymPlGH.Evaluation.Odd.Chains
