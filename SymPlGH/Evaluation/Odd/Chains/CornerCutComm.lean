module

public import SymPlGH.Evaluation.Odd.Chains.PassageCornerProbe
public import SymPlGH.Evaluation.Odd.Chains.ProbeDescentTwo
public import SymPlGH.Evaluation.Odd.Chains.MateCable

/-!
# A map passing the uncut S-host passes its corner (Lemma 15.16)

See Lemma 15.16 and its proof: `P_B` passes the S-host and the seed cables, so in the representative of the
descended probe it induces a projection by acting on the probe in the middle; the `p`-corner of `F(c^S)` is a
passage of `P_p := p calA` through `E_p`.

At a corner `P` of a passage `c` of `Z` through `D'` (`PassageCorner`, the corner at `E = M Mᵛ` by the
retract `s` and at the probe by the isometry `k`, with `π = k^* k`):

* `PassageCorner.map_cut_comm`: a map `f` of `D'` commuting with `c` and with `π` gives the map `k f k^*`
  of the probe commuting with the corner passage;
* `mateCable_comm_left`, `mateCable_comm_right`, `mateCable_comm_tensor`: maps commuting with two passages
  commute with their cable;
* `PassageCorner.mateCable_map`: the cable of the corner over two letters is the corner of the cable,
  `(s ⊗ k ⊗ k) (cable of c) (k^* ⊗ k^* ⊗ r)`;
* `PassageCorner.cable_cut_comm`: a map `f` of `D' ⊗ D'` commuting with the cable of `c` and with
  `π ⊗ π` gives `(k ⊗ k) f (k^* ⊗ k^*)` commuting with the cable of the corner;
* `HostCorner.hostComm_cut`, `HostCorner.hostComm₂_cut`: the same at the descended probe of a host corner,
  as `HostComm` and `HostComm₂`.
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

namespace PassageCorner

variable {Z : FrobeniusAlgebra d} {R : FrobeniusRetract Z} {D' : C} {c : Passage d Z.obj D'}
  (P : PassageCorner R c)

/-- **A map of `D'` commuting with the passage and with the cut projection passes the corner**:
`k f k^*` commutes with the corner of the passage at `E` and at `D`. -/
theorem map_cut_comm {f : D' ⟶ D'} (hc : (Z.obj ◁ f) ≫ c.map = c.map ≫ (f ▷ Z.obj))
    (hπ : f ≫ (d.adjoint P.k ≫ P.k) = (d.adjoint P.k ≫ P.k) ≫ f) :
    (R.E ◁ (P.k ≫ f ≫ d.adjoint P.k)) ≫ P.map = P.map ≫ ((P.k ≫ f ≫ d.adjoint P.k) ▷ R.E) := by
  have kf : P.k ≫ f ≫ d.adjoint P.k ≫ P.k = P.k ≫ f := by
    rw [hπ, ← Category.assoc, P.k_pi]
  have lhs : (R.E ◁ (P.k ≫ f ≫ d.adjoint P.k)) ≫ P.map =
      (R.s ▷ P.D) ≫ P.c0 ≫ ((f ≫ d.adjoint P.k) ▷ R.E) := by
    unfold map c0
    calc (R.E ◁ (P.k ≫ f ≫ d.adjoint P.k)) ≫ (R.s ▷ P.D) ≫ ((Z.obj ◁ P.k) ≫ c.map ≫ (D' ◁ R.r)) ≫
          (d.adjoint P.k ▷ R.E)
        = (R.s ▷ P.D) ≫ (Z.obj ◁ ((P.k ≫ f ≫ d.adjoint P.k) ≫ P.k)) ≫ c.map ≫ (D' ◁ R.r) ≫
            (d.adjoint P.k ▷ R.E) := by
          rw [whisker_exchange_assoc]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = (R.s ▷ P.D) ≫ (Z.obj ◁ P.k) ≫ ((Z.obj ◁ f) ≫ c.map) ≫ (D' ◁ R.r) ≫ (d.adjoint P.k ▷ R.E) := by
          rw [show (P.k ≫ f ≫ d.adjoint P.k) ≫ P.k = P.k ≫ f by simp only [Category.assoc]; exact kf]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = (R.s ▷ P.D) ≫ (Z.obj ◁ P.k) ≫ c.map ≫ ((f ▷ Z.obj) ≫ (D' ◁ R.r)) ≫ (d.adjoint P.k ▷ R.E) := by
          rw [hc]; simp only [Category.assoc]
      _ = (R.s ▷ P.D) ≫ ((Z.obj ◁ P.k) ≫ c.map ≫ (D' ◁ R.r)) ≫ ((f ≫ d.adjoint P.k) ▷ R.E) := by
          rw [← whisker_exchange]; simp only [comp_whiskerRight, Category.assoc]
  have rhs : P.map ≫ ((P.k ≫ f ≫ d.adjoint P.k) ▷ R.E) =
      (R.s ▷ P.D) ≫ P.c0 ≫ ((f ≫ d.adjoint P.k) ▷ R.E) := by
    unfold map
    simp only [Category.assoc]
    rw [← comp_whiskerRight, ← Category.assoc (d.adjoint P.k) P.k, comp_whiskerRight, ← Category.assoc P.c0,
      P.c0_pi]
  rw [lhs, rhs]

end PassageCorner


section CableComm

variable {H Y₁ Y₂ : C}

/-- The cable of mates commutes with a map on the first factor commuting with the first mate. -/
theorem mateCable_comm_left {s₁ : H ⊗ Y₁ ⟶ Y₁ ⊗ H} (s₂ : H ⊗ Y₂ ⟶ Y₂ ⊗ H) {a : Y₁ ⟶ Y₁}
    (h₁ : (H ◁ a) ≫ s₁ = s₁ ≫ (a ▷ H)) :
    (H ◁ (a ▷ Y₂)) ≫ mateCable s₁ s₂ = mateCable s₁ s₂ ≫ ((a ▷ Y₂) ▷ H) := by
  unfold mateCable
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h₁, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]
  simp only [Category.assoc]

/-- The cable of mates commutes with a map on the second factor commuting with the second mate. -/
theorem mateCable_comm_right (s₁ : H ⊗ Y₁ ⟶ Y₁ ⊗ H) {s₂ : H ⊗ Y₂ ⟶ Y₂ ⊗ H} {b : Y₂ ⟶ Y₂}
    (h₂ : (H ◁ b) ≫ s₂ = s₂ ≫ (b ▷ H)) :
    (H ◁ (Y₁ ◁ b)) ≫ mateCable s₁ s₂ = mateCable s₁ s₂ ≫ ((Y₁ ◁ b) ▷ H) := by
  unfold mateCable
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h₂, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_middle]
  simp only [Category.assoc]

/-- **Maps commuting with two passages commute with their cable.** -/
theorem mateCable_comm_tensor {s₁ : H ⊗ Y₁ ⟶ Y₁ ⊗ H} {s₂ : H ⊗ Y₂ ⟶ Y₂ ⊗ H} {a : Y₁ ⟶ Y₁} {b : Y₂ ⟶ Y₂}
    (h₁ : (H ◁ a) ≫ s₁ = s₁ ≫ (a ▷ H)) (h₂ : (H ◁ b) ≫ s₂ = s₂ ≫ (b ▷ H)) :
    (H ◁ (a ⊗ₘ b)) ≫ mateCable s₁ s₂ = mateCable s₁ s₂ ≫ ((a ⊗ₘ b) ▷ H) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc, mateCable_comm_right s₁ h₂,
    ← Category.assoc, mateCable_comm_left s₂ h₁, Category.assoc, ← comp_whiskerRight]

end CableComm

namespace PassageCorner

variable {Z : FrobeniusAlgebra d} {R : FrobeniusRetract Z} {D' : C} {c : Passage d Z.obj D'}
  (P : PassageCorner R c)

/-- The retraction absorbs the idempotent `r ≫ s`. -/
theorem r_s_r : (R.r ≫ R.s) ≫ R.r = R.r :=
  SymPlGH.Evaluation.Odd.Chains.FrobeniusRetract.pi_r ..

/-- **The cable of the corner is the corner of the cable**: through two letters, the corner of the
passage cabled is `(s ⊗ k ⊗ k) (cable c) (k^* ⊗ k^* ⊗ r)`. -/
theorem mateCable_map :
    mateCable P.map P.map = (R.s ▷ (P.D ⊗ P.D)) ≫ (Z.obj ◁ (P.k ⊗ₘ P.k)) ≫ mateCable c.map c.map ≫
      ((D' ⊗ D') ◁ R.r) ≫ ((d.adjoint P.k ⊗ₘ d.adjoint P.k) ▷ R.E) := by
  have commZ' : ((R.r ≫ R.s) ▷ D') ≫ c.map = c.map ≫ (D' ◁ (R.r ≫ R.s)) := P.commZ
  calc mateCable P.map P.map
      = (α_ R.E P.D P.D).inv ≫ (((R.s ▷ P.D) ≫ (Z.obj ◁ P.k) ≫ c.map ≫ (D' ◁ R.r)) ▷ P.D) ≫
          ((d.adjoint P.k ▷ R.E) ▷ P.D) ≫ (α_ P.D R.E P.D).hom ≫
          (P.D ◁ ((R.s ▷ P.D) ≫ (Z.obj ◁ P.k) ≫ c.map ≫ (D' ◁ R.r))) ≫ (P.D ◁ (d.adjoint P.k ▷ R.E)) ≫
          (α_ P.D P.D R.E).inv := by
        unfold mateCable map c0
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (α_ R.E P.D P.D).inv ≫ (((R.s ▷ P.D) ≫ (Z.obj ◁ P.k) ≫ c.map ≫ (D' ◁ R.r)) ▷ P.D) ≫
          (α_ D' R.E P.D).hom ≫ (D' ◁ ((R.s ▷ P.D) ≫ (Z.obj ◁ P.k) ≫ c.map ≫ (D' ◁ R.r))) ≫
          (d.adjoint P.k ▷ (D' ⊗ R.E)) ≫ (P.D ◁ (d.adjoint P.k ▷ R.E)) ≫ (α_ P.D P.D R.E).inv := by
        rw [associator_naturality_left_assoc,
          ← whisker_exchange_assoc (d.adjoint P.k) ((R.s ▷ P.D) ≫ (Z.obj ◁ P.k) ≫ c.map ≫ (D' ◁ R.r))]
    _ = (α_ R.E P.D P.D).inv ≫ (((R.s ▷ P.D) ≫ (Z.obj ◁ P.k) ≫ c.map) ▷ P.D) ≫ (α_ D' Z.obj P.D).hom ≫
          (D' ◁ (((R.r ≫ R.s) ▷ P.D) ≫ (Z.obj ◁ P.k))) ≫ (D' ◁ (c.map ≫ (D' ◁ R.r))) ≫
          (d.adjoint P.k ▷ (D' ⊗ R.E)) ≫ (P.D ◁ (d.adjoint P.k ▷ R.E)) ≫ (α_ P.D P.D R.E).inv := by
        monoidal
    _ = (α_ R.E P.D P.D).inv ≫ (((R.s ▷ P.D) ≫ (Z.obj ◁ P.k) ≫ c.map) ▷ P.D) ≫ (α_ D' Z.obj P.D).hom ≫
          (D' ◁ ((Z.obj ◁ P.k) ≫ c.map ≫ (D' ◁ ((R.r ≫ R.s) ≫ R.r)))) ≫
          (d.adjoint P.k ▷ (D' ⊗ R.E)) ≫ (P.D ◁ (d.adjoint P.k ▷ R.E)) ≫ (α_ P.D P.D R.E).inv := by
        have aux : (((R.r ≫ R.s) ▷ P.D) ≫ (Z.obj ◁ P.k)) ≫ c.map ≫ (D' ◁ R.r) =
            (Z.obj ◁ P.k) ≫ c.map ≫ (D' ◁ ((R.r ≫ R.s) ≫ R.r)) := by
          rw [← whisker_exchange, Category.assoc, reassoc_of% commZ', ← MonoidalCategory.whiskerLeft_comp]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, aux]
    _ = (α_ R.E P.D P.D).inv ≫ (((R.s ▷ P.D) ≫ (Z.obj ◁ P.k) ≫ c.map) ▷ P.D) ≫ (α_ D' Z.obj P.D).hom ≫
          (D' ◁ ((Z.obj ◁ P.k) ≫ c.map ≫ (D' ◁ R.r))) ≫
          (d.adjoint P.k ▷ (D' ⊗ R.E)) ≫ (P.D ◁ (d.adjoint P.k ▷ R.E)) ≫ (α_ P.D P.D R.E).inv := by
        rw [r_s_r]
    _ = (R.s ▷ (P.D ⊗ P.D)) ≫ (α_ Z.obj P.D P.D).inv ≫ ((Z.obj ◁ P.k) ▷ P.D) ≫
          ((Z.obj ⊗ D') ◁ P.k) ≫ (c.map ▷ D') ≫ (α_ D' Z.obj D').hom ≫ (D' ◁ c.map) ≫ (D' ◁ (D' ◁ R.r)) ≫
          (d.adjoint P.k ▷ (D' ⊗ R.E)) ≫ (P.D ◁ (d.adjoint P.k ▷ R.E)) ≫ (α_ P.D P.D R.E).inv := by
        have ex : (c.map ▷ P.D) ≫ (α_ D' Z.obj P.D).hom ≫ (D' ◁ (Z.obj ◁ P.k)) =
            ((Z.obj ⊗ D') ◁ P.k) ≫ (c.map ▷ D') ≫ (α_ D' Z.obj D').hom := by
          rw [← associator_naturality_right, whisker_exchange_assoc]
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [reassoc_of% ex]
        monoidal
    _ = _ := by
        unfold mateCable
        rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
        monoidal

/-- **A map of `D' ⊗ D'` commuting with the cable of the passage and with the cut projections passes the
cable of the corner.** -/
theorem cable_cut_comm {f : D' ⊗ D' ⟶ D' ⊗ D'}
    (hc : (Z.obj ◁ f) ≫ mateCable c.map c.map = mateCable c.map c.map ≫ (f ▷ Z.obj))
    (hπ : f ≫ ((d.adjoint P.k ≫ P.k) ⊗ₘ (d.adjoint P.k ≫ P.k)) =
      ((d.adjoint P.k ≫ P.k) ⊗ₘ (d.adjoint P.k ≫ P.k)) ≫ f) :
    (R.E ◁ ((P.k ⊗ₘ P.k) ≫ f ≫ (d.adjoint P.k ⊗ₘ d.adjoint P.k))) ≫ mateCable P.map P.map =
      mateCable P.map P.map ≫ (((P.k ⊗ₘ P.k) ≫ f ≫ (d.adjoint P.k ⊗ₘ d.adjoint P.k)) ▷ R.E) := by
  have kk : (P.k ⊗ₘ P.k) ≫ ((d.adjoint P.k ≫ P.k) ⊗ₘ (d.adjoint P.k ≫ P.k)) = P.k ⊗ₘ P.k := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, P.k_pi]
  have kf : (P.k ⊗ₘ P.k) ≫ f ≫ (d.adjoint P.k ⊗ₘ d.adjoint P.k) ≫ (P.k ⊗ₘ P.k) = (P.k ⊗ₘ P.k) ≫ f := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, hπ, ← Category.assoc, kk]
  have cπ : (Z.obj ◁ ((d.adjoint P.k ≫ P.k) ⊗ₘ (d.adjoint P.k ≫ P.k))) ≫ mateCable c.map c.map =
      mateCable c.map c.map ≫ (((d.adjoint P.k ≫ P.k) ⊗ₘ (d.adjoint P.k ≫ P.k)) ▷ Z.obj) :=
    mateCable_comm_tensor P.commD P.commD
  have c0π : (Z.obj ◁ (P.k ⊗ₘ P.k)) ≫ mateCable c.map c.map ≫ ((D' ⊗ D') ◁ R.r) ≫
      (((d.adjoint P.k ≫ P.k) ⊗ₘ (d.adjoint P.k ≫ P.k)) ▷ R.E) =
      (Z.obj ◁ (P.k ⊗ₘ P.k)) ≫ mateCable c.map c.map ≫ ((D' ⊗ D') ◁ R.r) := by
    rw [whisker_exchange, ← reassoc_of% cπ, ← MonoidalCategory.whiskerLeft_comp_assoc, kk]
  rw [P.mateCable_map]
  calc (R.E ◁ ((P.k ⊗ₘ P.k) ≫ f ≫ (d.adjoint P.k ⊗ₘ d.adjoint P.k))) ≫ (R.s ▷ (P.D ⊗ P.D)) ≫
        (Z.obj ◁ (P.k ⊗ₘ P.k)) ≫ mateCable c.map c.map ≫ ((D' ⊗ D') ◁ R.r) ≫
        ((d.adjoint P.k ⊗ₘ d.adjoint P.k) ▷ R.E)
      = (R.s ▷ (P.D ⊗ P.D)) ≫ (Z.obj ◁ ((P.k ⊗ₘ P.k) ≫ f ≫ (d.adjoint P.k ⊗ₘ d.adjoint P.k) ≫ (P.k ⊗ₘ P.k))) ≫
          mateCable c.map c.map ≫ ((D' ⊗ D') ◁ R.r) ≫ ((d.adjoint P.k ⊗ₘ d.adjoint P.k) ▷ R.E) := by
        rw [whisker_exchange_assoc]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (R.s ▷ (P.D ⊗ P.D)) ≫ (Z.obj ◁ (P.k ⊗ₘ P.k)) ≫ ((Z.obj ◁ f) ≫ mateCable c.map c.map) ≫
          ((D' ⊗ D') ◁ R.r) ≫ ((d.adjoint P.k ⊗ₘ d.adjoint P.k) ▷ R.E) := by
        rw [kf]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (R.s ▷ (P.D ⊗ P.D)) ≫ (Z.obj ◁ (P.k ⊗ₘ P.k)) ≫ mateCable c.map c.map ≫
          ((f ▷ Z.obj) ≫ ((D' ⊗ D') ◁ R.r)) ≫ ((d.adjoint P.k ⊗ₘ d.adjoint P.k) ▷ R.E) := by
        rw [hc]; simp only [Category.assoc]
    _ = (R.s ▷ (P.D ⊗ P.D)) ≫ (Z.obj ◁ (P.k ⊗ₘ P.k)) ≫ mateCable c.map c.map ≫ ((D' ⊗ D') ◁ R.r) ≫
          ((f ≫ (d.adjoint P.k ⊗ₘ d.adjoint P.k)) ▷ R.E) := by
        rw [← whisker_exchange]; simp only [comp_whiskerRight, Category.assoc]
    _ = _ := by
        symm
        simp only [Category.assoc]
        rw [← comp_whiskerRight, ← Category.assoc (d.adjoint P.k ⊗ₘ d.adjoint P.k) (P.k ⊗ₘ P.k),
          MonoidalCategory.tensorHom_comp_tensorHom,
          comp_whiskerRight ((d.adjoint P.k ≫ P.k) ⊗ₘ (d.adjoint P.k ≫ P.k))
            (f ≫ (d.adjoint P.k ⊗ₘ d.adjoint P.k)) R.E, reassoc_of% c0π]

end PassageCorner

namespace HostCorner

variable {A : EndAlgebra d} (H : HostCorner A)

/-- **The S-host passes the cut of a map of `D'` commuting with the passage and the cut projection.** -/
theorem hostComm_cut (hl : A.Laws) (hs : A.Snake) (P : C) (ι : P ⟶ A.Md ⊗ (H.DF.obj ⊗ A.M))
    (iso : ι ≫ d.adjoint ι = 𝟙 P)
    (range : d.adjoint ι ≫ ι = EndAlgebra.balancing ((A.wireModule hl hs).transport H.host
      (H.host_mul hl) (H.host_unit hl) (H.host_comul hl)))
    {f : H.D' ⟶ H.D'} (hc : (H.Z.obj ◁ f) ≫ H.c.map = H.c.map ≫ (f ▷ H.Z.obj))
    (hπ : f ≫ (d.adjoint H.k ≫ H.k) = (d.adjoint H.k ≫ H.k) ≫ f) :
    (H.toProbe hl hs P ι iso range).HostComm (H.k ≫ f ≫ d.adjoint H.k) :=
  H.corner.map_cut_comm hc hπ

/-- **The S-host cabled through two letters passes the cut of a map of `D' ⊗ D'` commuting with the cabled
passage and the cut projections.** -/
theorem hostComm₂_cut (hl : A.Laws) (hs : A.Snake) (P : C) (ι : P ⟶ A.Md ⊗ (H.DF.obj ⊗ A.M))
    (iso : ι ≫ d.adjoint ι = 𝟙 P)
    (range : d.adjoint ι ≫ ι = EndAlgebra.balancing ((A.wireModule hl hs).transport H.host
      (H.host_mul hl) (H.host_unit hl) (H.host_comul hl)))
    {f : H.D' ⊗ H.D' ⟶ H.D' ⊗ H.D'}
    (hc : (H.Z.obj ◁ f) ≫ mateCable H.c.map H.c.map = mateCable H.c.map H.c.map ≫ (f ▷ H.Z.obj))
    (hπ : f ≫ ((d.adjoint H.k ≫ H.k) ⊗ₘ (d.adjoint H.k ≫ H.k)) =
      ((d.adjoint H.k ≫ H.k) ⊗ₘ (d.adjoint H.k ≫ H.k)) ≫ f) :
    (H.toProbe hl hs P ι iso range).HostComm₂ ((H.k ⊗ₘ H.k) ≫ f ≫ (d.adjoint H.k ⊗ₘ d.adjoint H.k)) :=
  H.corner.cable_cut_comm hc hπ

end HostCorner

end SymPlGH.Evaluation.Odd.Chains
