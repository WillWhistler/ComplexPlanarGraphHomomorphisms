module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCode

/-!
# The block dimension of the components of the twisted host is bounded by the Gram of its unit (Lemma 15.17)

Lemma 15.17 (in omega the graded-simple blocks B_i, i in a finite set I, of the vacuum
B = C_0 all have one dimension d_B, since the squared norm of the unit of a block is its dimension), Section 15 (the
host at e is the cut opening of C_0 over eK⁺; the units of the probes, of positive scalar squared norm).

* `lact_ne_zero_of_gram`: a nonzero closed arrow acts nonzero on an object with a point of nonzero scalar Gram;
* `one_le_of_smul_eq_add`: if `x o = o + g g†` for a nonzero self-adjoint idempotent closed arrow `o` and a real `x`,
  a faithful positive state gives `1 ≤ x`;
* `RangeCentre.dB_le_of_unitGram`: **`d_B ≤ c` for a range vacuum on a component `o` whose unit has the Gram `c o`**:
  the column identity sandwiched by the unit reads `d_B⁻¹ c o = w (1 ⊗ Z) w†`, with `w = u m†` and `Z` the centre
  projection; the projection `P = c⁻¹ u† u` onto the unit line lies under `Z`, `w (1 ⊗ P) w† = o` by the unit law,
  and `w (1 ⊗ (Z - P)) w† = g g†` for `g = w (1 ⊗ (Z - P))`.

For two vacuum lifts with the native twist:

* `liftVacuum_unit_gram`, `liftHostUnit₀_gram`, `liftHost_unit_gram`: the unit of a probe read in the letter of its
  lift has the Gram of the unit of the probe, so the unit of the twisted host has the Gram `|k|² n_t n_f` when the
  units of the two probes have the scalar Grams `n_t`, `n_f`;
* `LiftCentres.exists_lact_ne_zero`: a component acts nonzero on the host when `e` does;
* `LiftCentres.dB_le`: **`d_B ≤ c` when the unit of the host has the Gram `c`**, from the range vacuum of a component
  acting nonzero on the host, whose centre projection is the cut of the loop projection of the host.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Symmetric (sepMorW)

universe u v

/-! ### Closed arrows against a point of scalar Gram and a faithful positive state -/

section Gram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A nonzero closed arrow acts nonzero on an object with a point of nonzero scalar Gram**: `e u = u (e ·)`, so the
action vanishing would give `c e = e u u† = 0`. -/
theorem lact_ne_zero_of_gram {Y : C} (u : 𝟙_ C ⟶ Y) {c : ℂ} (hc : c ≠ 0) (hu : u ≫ d.adjoint u = c • 𝟙 (𝟙_ C))
    {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≠ 0) : lact e Y ≠ 0 := by
  intro h
  apply he
  have h1 : e ≫ u = u ≫ lact e Y := by rw [← lact_natural, lact_unit]
  have h3 : c • e = 0 := by
    calc c • e = e ≫ u ≫ d.adjoint u := by rw [hu, Linear.comp_smul, Category.comp_id]
      _ = 0 := by rw [← Category.assoc, h1, h, Limits.comp_zero, Limits.zero_comp]
  exact (smul_eq_zero.mp h3).resolve_left hc

/-- **A faithful positive state bounds a sum of a closed projection and a positive closed arrow** (Lemma 15.17: positive
traces of actual projections): if `x o = o + g g†` for a nonzero self-adjoint idempotent closed arrow `o` and a real
`x`, then `1 ≤ x`. -/
theorem one_le_of_smul_eq_add (φ : d.toComplexDagger.RowState (𝟙_ C)) {o : 𝟙_ C ⟶ 𝟙_ C} (ho : UnitProj d o)
    (h0 : o ≠ 0) {Y : C} (g : 𝟙_ C ⟶ Y) {x : ℝ} (h : (x : ℂ) • o = o + g ≫ d.adjoint g) : 1 ≤ x := by
  have hoo : o ≫ d.adjoint o = o := by rw [ho.sa, ho.idem]
  have hφ := congrArg φ.functional h
  rw [map_add, map_smul, smul_eq_mul] at hφ
  have hreal : star (φ.functional o) = φ.functional o := by
    have h' := φ.hermitian o
    change φ.functional (d.adjoint o) = star (φ.functional o) at h'
    rw [ho.sa] at h'
    exact h'.symm
  have hpos : 0 ≤ (φ.functional o).re := by
    have h' := φ.positive _ o
    change 0 ≤ (φ.functional (o ≫ d.adjoint o)).re at h'
    rwa [hoo] at h'
  have hne : φ.functional o ≠ 0 := fun h' => h0 (φ.faithful _ o (by rw [hoo]; exact h'))
  have him : (φ.functional o).im = 0 := by
    have h' := congrArg Complex.im hreal
    rw [Complex.star_def, Complex.conj_im] at h'
    linarith
  have hre : 0 < (φ.functional o).re := by
    rcases hpos.lt_or_eq with h' | h'
    · exact h'
    · exact absurd (Complex.ext h'.symm him) hne
  have hg : 0 ≤ (φ.functional (g ≫ d.adjoint g)).re := φ.positive _ g
  have hre_eq := congrArg Complex.re hφ
  rw [Complex.add_re, Complex.re_ofReal_mul] at hre_eq
  by_contra hx
  have hneg : (x - 1) * (φ.functional o).re < 0 := mul_neg_of_neg_of_pos (by linarith [not_le.mp hx]) hre
  nlinarith

/-- **The block dimension of a range vacuum on a component is at most the Gram of its unit** (Lemma 15.17: the
squared norm of its unit is its dimension): for a range vacuum whose unit lives on a nonzero self-adjoint idempotent
closed arrow `o`, has the Gram `c o`, and is fixed by the idempotent centre projection `Z`, the column identity
`m^* (1 ⊗ Z) m = d_B⁻¹ e` sandwiched by the unit gives `d_B⁻¹ c o = o + g g†`, hence `d_B ≤ c`. -/
theorem RangeCentre.dB_le_of_unitGram {H : C} (B : RangeCentre d H) (φ : d.toComplexDagger.RowState (𝟙_ C))
    {o : 𝟙_ C ⟶ 𝟙_ C} (ho : UnitProj d o) (h0 : o ≠ 0) {c : ℝ} (hc : 0 < c)
    (hou : o ≫ B.unit = B.unit) (hgram : B.unit ≫ d.adjoint B.unit = (c : ℂ) • o)
    (hZZ : sepMorW d B.mul B.unit B.self ≫ sepMorW d B.mul B.unit B.self = sepMorW d B.mul B.unit B.self)
    (huZ : B.unit ≫ sepMorW d B.mul B.unit B.self = B.unit) : B.dB ≤ c := by
  have hZadj0 := B.centre_adjoint
  have hcol0 := B.centre_column
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = sepMorW d B.mul B.unit B.self := ⟨_, rfl⟩
  rw [← hZd] at hZZ huZ hZadj0 hcol0
  have hr : d.adjoint (ρ_ H).inv = (ρ_ H).hom := by rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  -- the column sandwiched by the unit
  obtain ⟨w, hw⟩ : ∃ w, w = B.unit ≫ d.adjoint B.mul := ⟨_, rfl⟩
  have hwadj : d.adjoint w = B.mul ≫ d.adjoint B.unit := by rw [hw, d.adjoint_comp, d.adjoint_adjoint]
  have hwZ : w ≫ (H ◁ Z) ≫ d.adjoint w = (((B.dB : ℂ))⁻¹ * c) • o := by
    rw [hwadj, hw]
    calc (B.unit ≫ d.adjoint B.mul) ≫ (H ◁ Z) ≫ B.mul ≫ d.adjoint B.unit
        = B.unit ≫ (d.adjoint B.mul ≫ (H ◁ Z) ≫ B.mul) ≫ d.adjoint B.unit := by simp only [Category.assoc]
      _ = B.unit ≫ (((B.dB : ℂ))⁻¹ • B.e) ≫ d.adjoint B.unit := by rw [hcol0]
      _ = ((B.dB : ℂ))⁻¹ • ((B.unit ≫ B.e) ≫ d.adjoint B.unit) := by
          rw [Linear.smul_comp, Linear.comp_smul, Category.assoc]
      _ = _ := by rw [B.unit_supp, hgram, smul_smul]
  -- the unit law read through the adjoint
  have hmu : d.adjoint B.mul ≫ (H ◁ d.adjoint B.unit) = B.e ≫ (ρ_ H).inv := by
    have h := congrArg d.adjoint B.mul_unit
    rw [B.e_adj, d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, hr] at h
    calc d.adjoint B.mul ≫ (H ◁ d.adjoint B.unit)
        = ((d.adjoint B.mul ≫ (H ◁ d.adjoint B.unit)) ≫ (ρ_ H).hom) ≫ (ρ_ H).inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = B.e ≫ (ρ_ H).inv := by rw [h]
  have hwu : w ≫ (H ◁ d.adjoint B.unit) = B.unit ≫ (ρ_ H).inv := by
    rw [hw, Category.assoc, hmu, ← Category.assoc, B.unit_supp]
  have huw : (H ◁ B.unit) ≫ d.adjoint w = (ρ_ H).hom ≫ d.adjoint B.unit := by
    have h := congrArg d.adjoint hwu
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_adjoint, hr] at h
    exact h
  -- the projection onto the unit line
  have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  obtain ⟨P, hPd⟩ : ∃ P, P = ((c : ℂ))⁻¹ • (d.adjoint B.unit ≫ B.unit) := ⟨_, rfl⟩
  have hwP : w ≫ (H ◁ P) ≫ d.adjoint w = o := by
    rw [hPd, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_comp, Linear.smul_comp,
      Linear.comp_smul, Category.assoc, huw, ← Category.assoc, hwu, Category.assoc,
      ← Category.assoc (ρ_ H).inv, Iso.inv_hom_id, Category.id_comp, hgram, smul_smul, inv_mul_cancel₀ hcne,
      one_smul]
  have hPadj : d.adjoint P = P := by
    rw [hPd, LinearMap.map_smulₛₗ, d.adjoint_comp, d.adjoint_adjoint, map_inv₀, Complex.conj_ofReal]
  have hPZ : P ≫ Z = P := by rw [hPd, Linear.smul_comp, Category.assoc, huZ]
  have hZP : Z ≫ P = P := by
    have h := congrArg d.adjoint hPZ
    rwa [d.adjoint_comp, hZadj0, hPadj] at h
  have hPP : P ≫ P = P := by
    have h2 : (d.adjoint B.unit ≫ B.unit) ≫ (d.adjoint B.unit ≫ B.unit) =
        (c : ℂ) • (d.adjoint B.unit ≫ B.unit) := by
      calc (d.adjoint B.unit ≫ B.unit) ≫ (d.adjoint B.unit ≫ B.unit)
          = d.adjoint B.unit ≫ (B.unit ≫ d.adjoint B.unit) ≫ B.unit := by simp only [Category.assoc]
        _ = d.adjoint B.unit ≫ ((c : ℂ) • o) ≫ B.unit := by rw [hgram]
        _ = (c : ℂ) • (d.adjoint B.unit ≫ o ≫ B.unit) := by rw [Linear.smul_comp, Linear.comp_smul]
        _ = (c : ℂ) • (d.adjoint B.unit ≫ B.unit) := by rw [hou]
    rw [hPd, Linear.smul_comp, Linear.comp_smul, smul_smul, h2, smul_smul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    field_simp
  -- the difference of the two projections
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = Z - P := ⟨_, rfl⟩
  have hZPQ : Z = P + Q := by rw [hQd, add_sub_cancel]
  have hQQ : Q ≫ Q = Q := by
    rw [hQd, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, hZZ, hZP, hPZ, hPP]
    abel
  have hQadj : d.adjoint Q = Q := by rw [hQd, map_sub, hZadj0, hPadj]
  obtain ⟨g, hgd⟩ : ∃ g, g = w ≫ (H ◁ Q) := ⟨_, rfl⟩
  have hgg : g ≫ d.adjoint g = w ≫ (H ◁ Q) ≫ d.adjoint w := by
    rw [hgd, d.adjoint_comp, d.adjoint_whiskerLeft, hQadj, Category.assoc, ← Category.assoc (H ◁ Q) (H ◁ Q),
      ← MonoidalCategory.whiskerLeft_comp, hQQ]
  have hsplit : w ≫ (H ◁ Z) ≫ d.adjoint w = w ≫ (H ◁ P) ≫ d.adjoint w + w ≫ (H ◁ Q) ≫ d.adjoint w := by
    rw [hZPQ, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
  have hsum : (((B.dB)⁻¹ * c : ℝ) : ℂ) • o = o + g ≫ d.adjoint g := by
    calc (((B.dB)⁻¹ * c : ℝ) : ℂ) • o = (((B.dB : ℂ))⁻¹ * c) • o := by push_cast; rfl
      _ = w ≫ (H ◁ Z) ≫ d.adjoint w := hwZ.symm
      _ = o + g ≫ d.adjoint g := by rw [hsplit, hwP, hgg]
  have h1 := one_le_of_smul_eq_add φ ho h0 g hsum
  rwa [le_inv_mul_iff₀ B.dB_pos, mul_one] at h1

end Gram

/-! ### The Gram of the unit of the twisted host -/

section HostGram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C)
  {side : Bool → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (V : ∀ x, LiftVacuum X x) (symm : LiftSymm real X)

/-- **The unit of a probe read in the letter of its lift has the Gram of the unit of the probe** (Section 15), in the
base category: the vacuum of the probe fixes its unit, so `(u ι†)(u ι†)† = u ι† ι u† = u u†`. -/
theorem liftVacuum_unit_gram₀ (x : Bool) {n : ℂ}
    (hn : (S (side x)).probe.unit ≫ d.adjoint (S (side x)).probe.unit = n • 𝟙 (𝟙_ C)) :
    ((S (side x)).probe.unit ≫ d.adjoint (V x).ι) ≫ d.adjoint ((S (side x)).probe.unit ≫ d.adjoint (V x).ι) =
      n • 𝟙 (𝟙_ C) := by
  rw [d.adjoint_comp, d.adjoint_adjoint, (V x).unit]
  calc lstate X (.inr (.inr x)) ≫ (V x).ι ≫ d.adjoint (S (side x)).probe.unit
      = (lstate X (.inr (.inr x)) ≫ (V x).ι) ≫ d.adjoint (S (side x)).probe.unit := (Category.assoc _ _ _).symm
    _ = n • 𝟙 (𝟙_ C) := by rw [(V x).state, hn]

/-- **The unscaled unit of the host has the product of the Grams of the units of the two probes.** -/
theorem liftHostUnit₀_gram {nt nf : ℂ}
    (ht : (S (side true)).probe.unit ≫ d.adjoint (S (side true)).probe.unit = nt • 𝟙 (𝟙_ C))
    (hf : (S (side false)).probe.unit ≫ d.adjoint (S (side false)).probe.unit = nf • 𝟙 (𝟙_ C)) :
    liftHostUnit₀ real ru X hru fix hut law V symm ≫
        (AWords.dagger d (lobj X)).adjoint (liftHostUnit₀ real ru X hru fix hut law V symm) =
      (nt * nf) • 𝟙 (𝟙_ (AWords (lobj X))) := by
  have ha := liftVacuum_unit_gram₀ X V true ht
  have hb := liftVacuum_unit_gram₀ X V false hf
  have hl : d.adjoint (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).hom := by rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  have htens : ∀ {W₁ X₁ Y₁ Z₁ : C} (f : W₁ ⟶ X₁) (g : Y₁ ⟶ Z₁), d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g :=
    fun f g => by
      rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
        ← MonoidalCategory.tensorHom_def']
  apply InducedCategory.hom_ext
  change ((λ_ (𝟙_ C)).inv ≫ (((S (side true)).probe.unit ≫ d.adjoint (V true).ι) ⊗ₘ
      ((S (side false)).probe.unit ≫ d.adjoint (V false).ι))) ≫
      d.adjoint ((λ_ (𝟙_ C)).inv ≫ (((S (side true)).probe.unit ≫ d.adjoint (V true).ι) ⊗ₘ
        ((S (side false)).probe.unit ≫ d.adjoint (V false).ι))) = (nt * nf) • 𝟙 (𝟙_ C)
  rw [d.adjoint_comp, htens, hl]
  simp only [Category.assoc]
  rw [← Category.assoc (_ ⊗ₘ _) (_ ⊗ₘ _), tensorHom_comp_tensorHom, ha, hb, Record.smul_tensorHom_smul,
    Linear.smul_comp, Linear.comp_smul, MonoidalCategory.id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]

/-- **The unit of the twisted host has the Gram `|k|² n_t n_f`**, `k` the product of the square roots of the scales of
the two vacua and `n_t`, `n_f` the scalar Grams of the units of the two probes. -/
theorem liftHost_unit_gram {nt nf : ℂ}
    (ht : (S (side true)).probe.unit ≫ d.adjoint (S (side true)).probe.unit = nt • 𝟙 (𝟙_ C))
    (hf : (S (side false)).probe.unit ≫ d.adjoint (S (side false)).probe.unit = nf • 𝟙 (𝟙_ C)) :
    (liftHost real ru X hru fix hut law V symm).unit ≫
        (AWords.dagger d (lobj X)).adjoint (liftHost real ru X hru fix hut law V symm).unit =
      ((RangeClosure.k' (V true).s * RangeClosure.k' (V false).s) *
        (starRingEnd ℂ) (RangeClosure.k' (V true).s * RangeClosure.k' (V false).s) * (nt * nf)) •
        𝟙 (𝟙_ (AWords (lobj X))) := by
  rw [liftHost_unit_eq, LinearMap.map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, smul_smul,
    liftHostUnit₀_gram real ru X hru fix hut law V symm ht hf, smul_smul]

end HostGram

/-! ### The block dimension of the components -/

section Components

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  {real : ∀ b, ProbeRealization D (S b)} {ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C}
  {side : Bool → Pk} {X : ∀ x, TotalZeroLift (S (side x))}
  {hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _}
  {fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n}
  {hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent ((S b).probe.unit ≫ (real b).incl)}
  {law : ∀ x, AnchorLaw (X x).wordPassage} {V : ∀ x, LiftVacuum X x} {symm : LiftSymm real X}
  {e : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))}

namespace LiftCentres

variable (Cn : LiftCentres real ru X hru fix hut law V symm e)

/-- **A component acts nonzero on the host when `e` does**: the actions of the components sum to that of `e`. -/
theorem exists_lact_ne_zero (he : lact e (liftHost real ru X hru fix hut law V symm).obj ≠ 0) :
    ∃ i, lact (Cn.o i) (liftHost real ru X hru fix hut law V symm).obj ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact he (by rw [Cn.cover]; exact Finset.sum_eq_zero fun i _ => hcon i)

/-- **The block dimension is at most the Gram of the unit of the host** (Lemma 15.17: the squared norm of its unit is
its dimension): on a component `o` acting nonzero on the host, the range vacuum of `o` has the unit `u (o ·)` of
Gram `c o`, fixed by its centre projection, the cut `(o ·) L` of the loop projection `L` of the host
(`lift_rangeCentre_centre`); `RangeCentre.dB_le_of_unitGram` gives `d_B ≤ c`. -/
theorem dB_le (φ : (AWords.dagger d (lobj X)).toComplexDagger.RowState (𝟙_ (AWords (lobj X)))) {c : ℝ}
    (hc : 0 < c)
    (hgram : (liftHost real ru X hru fix hut law V symm).unit ≫
        (AWords.dagger d (lobj X)).adjoint (liftHost real ru X hru fix hut law V symm).unit =
      (c : ℂ) • 𝟙 (𝟙_ (AWords (lobj X))))
    (i : Fin Cn.k) (hi : lact (Cn.o i) (liftHost real ru X hru fix hut law V symm).obj ≠ 0) :
    (Cn.dB : ℝ) ≤ c := by
  have ho0 : Cn.o i ≠ 0 := fun h0 => hi (by rw [h0]; simp [lact])
  have hP : UnitProj (AWords.dagger d (lobj X)) (Cn.o i) := Cn.proj i
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = lact (Cn.o i) (liftHost real ru X hru fix hut law V symm).obj := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (liftHost real ru X hru fix hut law V symm).regular.loopProj := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (liftHost real ru X hru fix hut law V symm).unit := ⟨_, rfl⟩
  have hlo_idem : lo ≫ lo = lo := by rw [hlo]; exact lact_idem_of hP.idem _
  have hlo_adj : (AWords.dagger d (lobj X)).adjoint lo = lo := by rw [hlo]; exact adjoint_lact_of hP.sa _
  have hLL : L ≫ L = L := by rw [hL]; exact (liftHost real ru X hru fix hut law V symm).regular.loopProj_idem
  have huL : u ≫ L = u := by rw [hu, hL]; exact (liftHost real ru X hru fix hut law V symm).unit_loopProj
  have hLlo : lo ≫ L = L ≫ lo := by rw [hlo]; exact lact_natural _ _
  have hnu : Cn.o i ≫ u = u ≫ lo := by rw [hu, hlo, ← lact_natural, lact_unit]
  have hgram' : u ≫ (AWords.dagger d (lobj X)).adjoint u = (c : ℂ) • 𝟙 (𝟙_ (AWords (lobj X))) := by
    rw [hu]; exact hgram
  have hVu : (Cn.Vr i).unit = u ≫ lo := by rw [hu, hlo]; exact Cn.unit_eq i
  have hZ0 : sepMorW (AWords.dagger d (lobj X)) (Cn.Vr i).mul (Cn.Vr i).unit (Cn.Vr i).self = lo ≫ L := by
    rw [hlo, hL]
    exact lift_rangeCentre_centre real ru X hru fix hut law V symm hP (Cn.natural i) (Cn.Vr i) (Cn.mul_eq i)
      (Cn.unit_eq i) (Cn.self_eq i)
  have hou : Cn.o i ≫ (Cn.Vr i).unit = (Cn.Vr i).unit := by
    rw [hVu, ← Category.assoc, hnu, Category.assoc, hlo_idem]
  have hgo : (Cn.Vr i).unit ≫ (AWords.dagger d (lobj X)).adjoint (Cn.Vr i).unit = (c : ℂ) • Cn.o i := by
    rw [hVu, (AWords.dagger d (lobj X)).adjoint_comp, hlo_adj]
    calc (u ≫ lo) ≫ lo ≫ (AWords.dagger d (lobj X)).adjoint u
        = u ≫ (lo ≫ lo) ≫ (AWords.dagger d (lobj X)).adjoint u := by simp only [Category.assoc]
      _ = (u ≫ lo) ≫ (AWords.dagger d (lobj X)).adjoint u := by rw [hlo_idem, Category.assoc]
      _ = (Cn.o i ≫ u) ≫ (AWords.dagger d (lobj X)).adjoint u := by rw [hnu]
      _ = (c : ℂ) • Cn.o i := by rw [Category.assoc, hgram', Linear.comp_smul, Category.comp_id]
  have hZZ : (lo ≫ L) ≫ (lo ≫ L) = lo ≫ L := by
    calc (lo ≫ L) ≫ (lo ≫ L) = lo ≫ (L ≫ lo) ≫ L := by simp only [Category.assoc]
      _ = lo ≫ (lo ≫ L) ≫ L := by rw [hLlo]
      _ = (lo ≫ lo) ≫ (L ≫ L) := by simp only [Category.assoc]
      _ = lo ≫ L := by rw [hlo_idem, hLL]
  have huZ : (u ≫ lo) ≫ (lo ≫ L) = u ≫ lo := by
    calc (u ≫ lo) ≫ (lo ≫ L) = u ≫ (lo ≫ lo) ≫ L := by simp only [Category.assoc]
      _ = u ≫ L ≫ lo := by rw [hlo_idem, hLlo]
      _ = u ≫ lo := by rw [← Category.assoc, huL]
  have h := RangeCentre.dB_le_of_unitGram (Cn.Vr i) φ hP ho0 hc hou hgo (by rw [hZ0]; exact hZZ)
    (by rw [hZ0, hVu]; exact huZ)
  rwa [Cn.dB_eq i, Cn.one i hi] at h

end LiftCentres

end Components

end SymPlGH.Evaluation.Odd.Detectors.Alpha
