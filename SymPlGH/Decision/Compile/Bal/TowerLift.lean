module

public import SymPlGH.Decision.Compile.Bal.TowerGen

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lifts of maps of the component to a corner

Section 43 (the concrete category over the frame, its ranges, the component and its corner; the
free images of the specified maps) and Section 44.

A map `φ` of `Tc` between the objects under two ranges `P`, `Q` of a corner of the component of a detector ambient
lifts to a map of ranges of the corner (`cornerLift`): `φ` sandwiched between the projections of the ranges of `Tc`
under `P` and `Q` and between the projections of `P` and `Q` (`cornerProjT`). When these four projections are realized
as left multiplication by the projection `p` of the link, the realized lift is the realized `φ` followed by left
multiplication by `p`, since left multiplication by `p` is natural and idempotent (`mat_map_leftP_sandwich`). In the
charts of the corner the realized entry of the lift is then the realized entry of `φ` followed by left multiplication by
`p` on the realization of the summand (`mat_towerHom_cornerLift`). A chart of the corner absorbs left multiplication by
`p` when the projection of the range of `Tc` under it is realized as left multiplication by `p`
(`towerChart_mul_leftP`).

At a central unit projection `o`, on the words in the compression `L = cmp o Y` of a whole object `Y` of `Tc`, all these
projections are realized as left multiplication by `p`. The projection of `L` is the compression `cproj o Y`
(`map_cproj_central`). The projection of the unit of the corner is `o`, realized as `p` by the link
(`towerR_map_unitProj`). On products the balanced classes move `p` across the joins (`map_tensor_leftP`,
`iso_tensor_leftP_two`). The projections of the words in `L` are those of the ranges of `Tc` under them (`real_cmp_p`,
`towerR_map_cmp_real`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Matrix Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.MatrixEnvelope
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Compile SymPlGH.Decision.Diagram
open scoped Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v u' v'

section Lift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {Z : DetectorPassage (Envelope.monoidalDagger d)}
  {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger Z)} {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]

/-- **A map of ranges of the corner from a map of `Tc` between the objects under them**: the map sandwiched between
the projections of the ranges of `Tc` under the two ranges and between the projections of the two ranges. -/
def cornerLift {P Q : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
    (φ : (cornerUnder P).obj.X ⟶ (cornerUnder Q).obj.X) : P ⟶ Q :=
  ObjectProperty.homMk
    ⟨P.obj.p ≫ ObjectProperty.homMk (ObjectProperty.homMk
      ⟨(cornerUnder P).obj.p ≫ φ ≫ (cornerUnder Q).obj.p, by
        simp only [← Category.assoc, (cornerUnder P).obj.idem]
        simp only [Category.assoc, (cornerUnder Q).obj.idem]⟩) ≫ Q.obj.p, by
      simp only [← Category.assoc, P.obj.idem]
      simp only [Category.assoc, Q.obj.idem]⟩

/-- **The projection of a range of the corner as a map of `Tc`** between the objects under it. -/
def cornerProjT (P : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) :
    (cornerUnder P).obj.X ⟶ (cornerUnder P).obj.X :=
  P.obj.p.hom.hom.f

end Lift

section Sandwich

variable {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData A V} {hp : V * Vᴴ ∈ A} {F : RefFrobenius A}

/-- **Two products of left multiplications by the projection carried by an isomorphism** are left multiplication by
the projection, when the projection acts in the same way on both sides of the first factor. -/
theorem iso_tensor_leftP_two {M M' N : BimCat F} (e : M ⊗ M' ≅ N)
    (hM : mat (CornerBim.leftP M hp hV) = mat (CornerBim.rightP M hp hV)) :
    e.inv ≫ (CornerBim.leftP M hp hV ⊗ₘ CornerBim.leftP M' hp hV) ≫ e.hom = CornerBim.leftP N hp hV := by
  rw [leftP_tensor_leftP hM, ← comp_leftP e.hom, Iso.inv_hom_id_assoc]

variable {E : Type u'} [Category.{v'} E] [MonoidalCategory E] [Preadditive E] [Linear ℂ E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] {e : MonoidalDagger E} (H : BimFunctor e F)

/-- **A realized map sandwiched between projections realized as left multiplication by the projection** is the map
followed by left multiplication on its source. -/
theorem mat_map_leftP_sandwich {Y₁ Y₂ : E} (a b : Y₁ ⟶ Y₁) (φ : Y₁ ⟶ Y₂) (c e' : Y₂ ⟶ Y₂)
    (ha : H.map a = CornerBim.leftP (H.obj Y₁) hp hV) (hb : H.map b = CornerBim.leftP (H.obj Y₁) hp hV)
    (hc : H.map c = CornerBim.leftP (H.obj Y₂) hp hV) (he : H.map e' = CornerBim.leftP (H.obj Y₂) hp hV) :
    mat (H.map (a ≫ (b ≫ φ ≫ c) ≫ e')) = mat (H.map φ) ⬝ mat (CornerBim.leftP (H.obj Y₁) hp hV) := by
  have key : CornerBim.leftP (H.obj Y₁) hp hV ≫ ((CornerBim.leftP (H.obj Y₁) hp hV ≫ H.map φ ≫
      CornerBim.leftP (H.obj Y₂) hp hV) ≫ CornerBim.leftP (H.obj Y₂) hp hV) =
      CornerBim.leftP (H.obj Y₁) hp hV ≫ H.map φ := by
    rw [Category.assoc, Category.assoc, leftP_idem, comp_leftP, ← Category.assoc, ← Category.assoc, leftP_idem,
      leftP_idem]
  rw [H.map_comp, H.map_comp, H.map_comp, H.map_comp, ha, hb, hc, he, key]
  exact mat_comp _ _

/-- **A product of two maps realized as left multiplication by the projection** is realized as left multiplication by
the projection, when the projection acts in the same way on both sides of the realization of the first factor. -/
theorem map_tensor_leftP {Y₁ Y₂ : E} {p₁ : Y₁ ⟶ Y₁} {p₂ : Y₂ ⟶ Y₂} (h₁ : H.map p₁ = CornerBim.leftP (H.obj Y₁) hp hV)
    (h₂ : H.map p₂ = CornerBim.leftP (H.obj Y₂) hp hV)
    (hM : mat (CornerBim.leftP (H.obj Y₁) hp hV) = mat (CornerBim.rightP (H.obj Y₁) hp hV)) :
    H.map (p₁ ⊗ₘ p₂) = CornerBim.leftP (H.obj (Y₁ ⊗ Y₂)) hp hV := by
  rw [H.map_tensor, h₁, h₂]
  exact iso_tensor_leftP_two _ hM

end Sandwich

section Tower

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)} {F : RefFrobenius A}
  (G : BimFunctor d F) {Z : DetectorPassage (Envelope.monoidalDagger d)}
  {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger Z)} {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData A V} {hp : V * Vᴴ ∈ A} (Fo : RefFrobenius (cornerAlg hV))
  (hl : CornerLink (towerR G Z Xs gens) o hp)

/-- A sandwich commuting a projection past a chart. -/
theorem sandwich_comm_step {a b c e : Type*} [Fintype a] [Fintype b] [Fintype c] {K₁ : Matrix b e ℂ}
    {M : Matrix b a ℂ} {Pz : Matrix a a ℂ} {κ : Matrix a c ℂ} {Λ : Matrix c c ℂ} (h : Pz ⬝ κ = κ ⬝ Λ) :
    K₁ᴴ ⬝ (M ⬝ Pz) ⬝ κ = (K₁ᴴ ⬝ M ⬝ κ) ⬝ Λ := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc M, h, ← Matrix.mul_assoc M, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- **The entry of a lifted map of `Tc`**: in the charts of the corner, the realized entry of the lift of a map of
`Tc` between the objects under two ranges of the corner is the realized entry of the map followed by left
multiplication by the projection, when the projections of the two ranges and of the ranges of `Tc` under them are
realized as left multiplication by the projection. -/
theorem mat_towerHom_cornerLift {P Q : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
    (φ : (cornerUnder P).obj.X ⟶ (cornerUnder Q).obj.X)
    (hPp : (towerR G Z Xs gens).map (cornerProjT P) =
      CornerBim.leftP ((towerR G Z Xs gens).obj (cornerUnder P).obj.X) hp hV)
    (hP : (towerR G Z Xs gens).map (cornerUnder P).obj.p =
      CornerBim.leftP ((towerR G Z Xs gens).obj (cornerUnder P).obj.X) hp hV)
    (hQ : (towerR G Z Xs gens).map (cornerUnder Q).obj.p =
      CornerBim.leftP ((towerR G Z Xs gens).obj (cornerUnder Q).obj.X) hp hV)
    (hQp : (towerR G Z Xs gens).map (cornerProjT Q) =
      CornerBim.leftP ((towerR G Z Xs gens).obj (cornerUnder Q).obj.X) hp hV)
    (i : (towerSum Xs gens o P).ι) (j : (towerSum Xs gens o Q).ι) :
    mat (G.map (towerHom (Xs := Xs) (gens := gens) (o := o) (cornerLift φ) i j)) =
      mat (G.map (natRangeUnd φ.hom.hom i j)) ⬝
        mat (CornerBim.leftP (G.obj ((towerSum Xs gens o P).X i)) hp hV) := by
  have h1 := (tcChartT_map G (cornerUnderHom (cornerLift φ)) i j).symm.trans
    (rmap_chart (towerR G Z Xs gens) (cornerUnderHom (cornerLift φ)) (envChartT G (tcUnder (cornerUnder P)) i)
      (envChartT G (tcUnder (cornerUnder Q)) j))
  have h2 : mat ((towerR G Z Xs gens).map (cornerUnderHom (cornerLift φ)).hom.f) =
      mat ((towerR G Z Xs gens).map φ) ⬝
        mat (CornerBim.leftP ((towerR G Z Xs gens).obj (cornerUnder P).obj.X) hp hV) :=
    mat_map_leftP_sandwich (towerR G Z Xs gens) (cornerProjT P) (cornerUnder P).obj.p φ (cornerUnder Q).obj.p
      (cornerProjT Q) hPp hP hQ hQp
  have hκ : mat (CornerBim.leftP ((towerR G Z Xs gens).obj (cornerUnder P).obj.X) hp hV) ⬝
      envChartT G (tcUnder (cornerUnder P)) i =
      envChartT G (tcUnder (cornerUnder P)) i ⬝ mat (CornerBim.leftP (G.obj ((towerSum Xs gens o P).X i)) hp hV) :=
    comm_two_step (leftP_mat_comm (hV := hV) (hp := hp) (adj (G.envelope.rι (tcUnder (cornerUnder P)))))
      (leftP_mat_comm (hV := hV) (hp := hp) (inclOf (G.summ (tcUnder (cornerUnder P)).obj.X) i))
  rw [h2] at h1
  exact h1.trans ((sandwich_comm_step hκ).trans (congrArg (· ⬝ _)
    (envChartT_map G φ.hom.hom.hom i j)))

/-- A chart through a range absorbing a projection that commutes past the last chart. -/
theorem chart_absorb {a b c e : Type*} [Fintype b] [Fintype c] [Fintype e] {Ac : Matrix a b ℂ} {B : Matrix b c ℂ}
    {κ : Matrix c e ℂ} {Pz : Matrix c c ℂ} {Λ : Matrix e e ℂ} (hB : B ⬝ Pz = B) (hκ : Pz ⬝ κ = κ ⬝ Λ) :
    Ac ⬝ (B ⬝ κ) ⬝ Λ = Ac ⬝ (B ⬝ κ) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hκ, ← Matrix.mul_assoc B, hB]

/-- **The chart of a range of the corner absorbs left multiplication by the projection** on the realization of each
summand, when the projection of the range of `Tc` under it is realized as left multiplication by the projection. -/
theorem towerChart_mul_leftP (P : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o)))
    (hP : (towerR G Z Xs gens).map (cornerUnder P).obj.p =
      CornerBim.leftP ((towerR G Z Xs gens).obj (cornerUnder P).obj.X) hp hV)
    (i : (towerSum Xs gens o P).ι) :
    towerChart G Fo hl P i ⬝ mat (CornerBim.leftP (G.obj ((towerSum Xs gens o P).X i)) hp hV) =
      towerChart G Fo hl P i := by
  have hκ : mat (CornerBim.leftP ((towerR G Z Xs gens).obj (cornerUnder P).obj.X) hp hV) ⬝
      envChartT G (tcUnder (cornerUnder P)) i =
      envChartT G (tcUnder (cornerUnder P)) i ⬝ mat (CornerBim.leftP (G.obj ((towerSum Xs gens o P).X i)) hp hV) :=
    comm_two_step (leftP_mat_comm (hV := hV) (hp := hp) (adj (G.envelope.rι (tcUnder (cornerUnder P)))))
      (leftP_mat_comm (hV := hV) (hp := hp) (inclOf (G.summ (tcUnder (cornerUnder P)).obj.X) i))
  have hr : mat (adj ((towerR G Z Xs gens).rι (cornerUnder P))) ⬝
      mat (CornerBim.leftP ((towerR G Z Xs gens).obj (cornerUnder P).obj.X) hp hV) =
      mat (adj ((towerR G Z Xs gens).rι (cornerUnder P))) := by
    rw [← hP, ← mat_comp]
    exact congrArg mat ((towerR G Z Xs gens).rq_rιadj (cornerUnder P))
  exact chart_absorb hr hκ

include hl in
/-- **The realized unit projection is left multiplication by the projection** on the realization of the unit. -/
theorem towerR_map_unitProj :
    (towerR G Z Xs gens).map o = CornerBim.leftP ((towerR G Z Xs gens).obj (𝟙_ (NaturalComponent Xs gens))) hp hV := by
  apply BimHom.ext
  have hε : mat ((towerR G Z Xs gens).ε.hom) ⬝ mat ((towerR G Z Xs gens).ε.inv) = 1 := by
    rw [← mat_comp, Iso.inv_hom_id, mat_id]
  have hc := leftP_mat_comm (hV := hV) (hp := hp) ((towerR G Z Xs gens).ε.hom)
  have hlink : mat ((towerR G Z Xs gens).ε.inv) ⬝ mat ((towerR G Z Xs gens).map o) ⬝
      mat ((towerR G Z Xs gens).ε.hom) = mat (CornerBim.leftP (𝟙_ (BimCat F)) hp hV) := hl.link
  change mat ((towerR G Z Xs gens).map o) = mat (CornerBim.leftP ((towerR G Z Xs gens).obj (𝟙_ _)) hp hV)
  calc mat ((towerR G Z Xs gens).map o)
      = (mat ((towerR G Z Xs gens).ε.hom) ⬝ mat ((towerR G Z Xs gens).ε.inv)) ⬝
          mat ((towerR G Z Xs gens).map o) ⬝
          (mat ((towerR G Z Xs gens).ε.hom) ⬝ mat ((towerR G Z Xs gens).ε.inv)) := by
        rw [hε, Matrix.one_mul, Matrix.mul_one]
    _ = mat ((towerR G Z Xs gens).ε.hom) ⬝ (mat ((towerR G Z Xs gens).ε.inv) ⬝ mat ((towerR G Z Xs gens).map o) ⬝
          mat ((towerR G Z Xs gens).ε.hom)) ⬝ mat ((towerR G Z Xs gens).ε.inv) := by
        simp only [Matrix.mul_assoc]
    _ = mat (CornerBim.leftP ((towerR G Z Xs gens).obj (𝟙_ _)) hp hV) ⬝
          (mat ((towerR G Z Xs gens).ε.hom) ⬝ mat ((towerR G Z Xs gens).ε.inv)) := by
        rw [hlink, ← hc, Matrix.mul_assoc]
    _ = _ := by rw [hε, Matrix.mul_one]

variable (o) in
/-- The projections of the words in a whole compressed object of `Tc` are the projections of the ranges of `Tc` under
them. -/
theorem real_cmp_p (Y : NaturalComponent Xs gens) {Λ : Type} :
    ∀ W : Word Λ, cornerProjT (real (fun _ : Λ => incl (Corner.dagger (d := tcDagger Xs gens) (o := o))
        (Pair.cmp o (incl (tcDagger Xs gens) Y))) W) =
      (cornerUnder (real (fun _ : Λ => incl (Corner.dagger (d := tcDagger Xs gens) (o := o))
        (Pair.cmp o (incl (tcDagger Xs gens) Y))) W)).obj.p := by
  intro W
  induction W with
  | empty => rfl
  | letter _ => rfl
  | tensor W₁ W₂ h₁ h₂ => exact congrArg₂ (· ⊗ₘ ·) h₁ h₂

include hl in
/-- **The realized projections of the ranges of `Tc` under the words in a whole compressed object of `Tc` are left
multiplication by the projection**, at a central unit projection. -/
theorem towerR_map_cmp_real (hc : IsCentralUnit o) (Y : NaturalComponent Xs gens) {Λ : Type} :
    ∀ W : Word Λ, (towerR G Z Xs gens).map (cornerUnder (real (fun _ : Λ =>
        incl (Corner.dagger (d := tcDagger Xs gens) (o := o)) (Pair.cmp o (incl (tcDagger Xs gens) Y))) W)).obj.p =
      CornerBim.leftP ((towerR G Z Xs gens).obj (cornerUnder (real (fun _ : Λ =>
        incl (Corner.dagger (d := tcDagger Xs gens) (o := o)) (Pair.cmp o (incl (tcDagger Xs gens) Y))) W)).obj.X)
        hp hV := by
  intro W
  induction W with
  | empty => exact towerR_map_unitProj (o := o) G hl
  | letter _ => exact map_cproj_central G hl hc Y
  | tensor W₁ W₂ h₁ h₂ =>
    exact map_tensor_leftP (towerR G Z Xs gens) h₁ h₂ (congrArg mat (leftP_eq_rightP_tc G hl hc _))

end Tower

end SymPlGH.Decision.Compile.Bal
