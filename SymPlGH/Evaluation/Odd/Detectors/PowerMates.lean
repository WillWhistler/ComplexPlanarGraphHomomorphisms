module

public import SymPlGH.Evaluation.Odd.Detectors.PaddedVacuum
public import SymPlGH.Evaluation.Odd.Detectors.PaddedHost
public import SymPlGH.Evaluation.Odd.Detectors.BentCable

/-!
# The genuine mates of the ordinary passages of the powers and of the lifts (Lemma 15.16, Step 1)

The proof of Lemma 15.16 for (o): the cable `R : D ⊗ C → C ⊗ D` of `c` and of its genuine
mate is formed from unitary passages, so the genuine mates of the ordinary passages of the powers
`Pⁿ` and of the lifts are unitary; Section 13 (a passage with checkerboard block projections has a unitary genuine
mate).

* `MateUnitary`: the genuine mate of a passage of coordinate spaces, for the standard dualities, is unitary;
  `MateUnitary.of_blocks`: so it is for checkerboard block projections (`blockMate`);
* `coordConj_comp`, `coordConj_adjoint`, `coordConj_id`: the entrywise conjugate is a functor commuting with the
  adjoint;
* `coord_adjoint_coiso`, `coord_ofMat_iso`, `coord_comp_proj`: isometries of coordinate spaces, their adjoints, and
  the projections onto their ranges;
* `CarrierReduces.self_of_coisometry`, `MateUnitary.of_reduces`: a passage to which a passage reduces along a
  coisometry commutes with the range projection of the coisometry, and the genuine mate of the reduced passage is
  unitary when that of the other is;
* `PaddingPresentations.powerMate_unitary`: the genuine mates of the ordinary passages of the powers `Pⁿ` through the
  powers of a passage are unitary when that of the probe is (the cable of the mates, `mateMap_tensorLeft`);
* `PaddingPresentations.lift_mate_unitary`: **the genuine mates of the ordinary passages of a lift through the words
  are unitary**, the hypotheses `mate_left`, `mate_right` of `lift_densityPasses_of_vacuum`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors.LiftDagger

/-! ### Unitary genuine mates of passages of coordinate spaces -/

/-- **The genuine mate of a passage of coordinate spaces is unitary**, for the standard dualities. -/
def MateUnitary {Xo Z : Coord} (r : Passage Coord.dagger Xo Z) : Prop :=
  mateMap (coordCup Z) (coordCap Z) r ≫ Coord.dagger.adjoint (mateMap (coordCup Z) (coordCap Z) r) = 𝟙 _ ∧
    Coord.dagger.adjoint (mateMap (coordCup Z) (coordCap Z) r) ≫ mateMap (coordCup Z) (coordCap Z) r = 𝟙 _

/-- **A passage with checkerboard block projections has a unitary genuine mate** (Section 13). -/
theorem MateUnitary.of_blocks {Xo Z : Coord} {r : Passage Coord.dagger Xo Z}
    (h : CheckerboardBlockProjections (Coord.mat r.map)) : MateUnitary r :=
  ⟨(blockMate r h).unitary_left, (blockMate r h).unitary_right⟩

/-- Coordinate conjugation preserves composites. -/
theorem coordConj_comp {X Y Z : Coord} (f : X ⟶ Y) (g : Y ⟶ Z) :
    coordConj (f ≫ g) = coordConj f ≫ coordConj g := by
  ext i k
  simp only [coordConj, Coord.mat_ofMat, Coord.mat_comp, Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul']

/-- Coordinate conjugation commutes with adjoints. -/
theorem coordConj_adjoint {X Y : Coord} (f : X ⟶ Y) :
    coordConj (Coord.dagger.adjoint f) = Coord.dagger.adjoint (coordConj f) := by
  ext i k
  simp only [coordConj, Coord.mat_ofMat, mat_dagger_adjoint, Matrix.map_apply, Matrix.conjTranspose_apply,
    star_star]

/-- Coordinate conjugation fixes identities. -/
theorem coordConj_id (X : Coord) : coordConj (𝟙 X) = 𝟙 X := by
  ext i k
  simp only [coordConj, Coord.mat_ofMat, Coord.mat_id, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The adjoint of an isometry of coordinate spaces is a coisometry. -/
theorem coord_adjoint_coiso {A B : Coord} {F : A ⟶ B} (h : F ≫ Coord.dagger.adjoint F = 𝟙 A) :
    Coord.dagger.adjoint (Coord.dagger.adjoint F) ≫ Coord.dagger.adjoint F = 𝟙 A := by
  rw [Coord.dagger.adjoint_adjoint]
  exact h

/-- A matrix with orthonormal columns is an isometry of coordinate spaces. -/
theorem coord_ofMat_iso {A B : Coord} {X : Matrix B.ι A.ι ℂ} (h : Xᴴ * X = 1) :
    Coord.ofMat (X := A) (Y := B) X ≫ Coord.dagger.adjoint (Coord.ofMat (X := A) (Y := B) X) = 𝟙 A :=
  Coord.hom_ext (by rw [Coord.mat_comp, mat_dagger_adjoint, Coord.mat_ofMat, Coord.mat_id]; exact h)

/-- An isometry onto the range of a projection is fixed by the projection. -/
theorem coord_comp_proj {A B : Coord} {u : A ⟶ B} {P : B ⟶ B} (hiso : u ≫ Coord.dagger.adjoint u = 𝟙 A)
    (hproj : Coord.dagger.adjoint u ≫ u = P) : u ≫ P = u := by
  rw [← hproj, ← Category.assoc, hiso, Category.id_comp]

/-- **A passage to which a passage reduces along a coisometry commutes with the range projection of the
coisometry.** -/
theorem CarrierReduces.self_of_coisometry {Xo Z K : Coord} {rA : Passage Coord.dagger Xo K}
    {r : Passage Coord.dagger Xo Z} {J : Z ⟶ K} (h : CarrierReduces rA.map r.map J) :
    CarrierReduces r.map r.map (J ≫ Coord.dagger.adjoint J) := by
  have e := congrArg Coord.dagger.adjoint h
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight'] at e
  have ha : (Xo ◁ Coord.dagger.adjoint J) ≫ r.map = rA.map ≫ (Coord.dagger.adjoint J ▷ Xo) := by
    calc (Xo ◁ Coord.dagger.adjoint J) ≫ r.map
        = (rA.map ≫ Coord.dagger.adjoint rA.map) ≫ (Xo ◁ Coord.dagger.adjoint J) ≫ r.map := by
          rw [rA.unitary_left, Category.id_comp]
      _ = rA.map ≫ (Coord.dagger.adjoint J ▷ Xo) ≫ Coord.dagger.adjoint r.map ≫ r.map := by
          rw [Category.assoc, reassoc_of% e]
      _ = rA.map ≫ (Coord.dagger.adjoint J ▷ Xo) := by rw [r.unitary_right, Category.comp_id]
  unfold CarrierReduces at h ⊢
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ha, reassoc_of% h, comp_whiskerRight]

/-- **The genuine mate of a reduced passage is unitary when that of the passage it reduces to is**, the reduction
along a coisometry `J` (`J Jᴴ = 1`). -/
theorem MateUnitary.of_reduces {Xo Z K : Coord} {rA : Passage Coord.dagger Xo K}
    {r : Passage Coord.dagger Xo Z} {J : Z ⟶ K} (h : CarrierReduces rA.map r.map J)
    (hJ : Coord.dagger.adjoint J ≫ J = 𝟙 K) (hr : MateUnitary r) : MateUnitary rA := by
  have h1 : (Xo ◁ coordConj J) ≫ mateMap (coordCup K) (coordCap K) rA =
      mateMap (coordCup Z) (coordCap Z) r ≫ (coordConj J ▷ Xo) := CarrierReduces.mateMap h
  have h2 : (Xo ◁ (coordConj J ≫ Coord.dagger.adjoint (coordConj J))) ≫ mateMap (coordCup Z) (coordCap Z) r =
      mateMap (coordCup Z) (coordCap Z) r ≫ ((coordConj J ≫ Coord.dagger.adjoint (coordConj J)) ▷ Xo) := by
    have e := CarrierReduces.mateMap (CarrierReduces.self_of_coisometry h)
    rw [coordConj_comp, coordConj_adjoint] at e
    exact e
  have h2' : Coord.dagger.adjoint (mateMap (coordCup Z) (coordCap Z) r) ≫
      (Xo ◁ (coordConj J ≫ Coord.dagger.adjoint (coordConj J))) =
      ((coordConj J ≫ Coord.dagger.adjoint (coordConj J)) ▷ Xo) ≫
        Coord.dagger.adjoint (mateMap (coordCup Z) (coordCap Z) r) := by
    have e := congrArg Coord.dagger.adjoint h2
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint'] at e
    exact e
  have hJc : Coord.dagger.adjoint (coordConj J) ≫ coordConj J = 𝟙 K := by
    rw [← coordConj_adjoint, ← coordConj_comp, hJ, coordConj_id]
  have hP : Coord.dagger.adjoint (coordConj J) ≫ (coordConj J ≫ Coord.dagger.adjoint (coordConj J)) ≫ coordConj J =
      𝟙 K := by
    simp only [Category.assoc, reassoc_of% hJc, hJc]
  have ha : mateMap (coordCup K) (coordCap K) rA =
      (Xo ◁ Coord.dagger.adjoint (coordConj J)) ≫ mateMap (coordCup Z) (coordCap Z) r ≫ (coordConj J ▷ Xo) := by
    rw [← h1, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hJc, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  unfold MateUnitary
  constructor
  · rw [ha]
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint', Category.assoc]
    rw [← comp_whiskerRight_assoc, ← reassoc_of% h2, reassoc_of% hr.1, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, hP, MonoidalCategory.whiskerLeft_id]
  · rw [ha]
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint', Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h2', reassoc_of% hr.2, ← comp_whiskerRight,
      ← comp_whiskerRight, hP, MonoidalCategory.id_whiskerRight]

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace PaddingPresentations

variable {κ : PadCoordReading d} {M H : C}

/-- **The genuine mate of the ordinary passage of the unit is unitary**: it is the unitor passage. -/
theorem unit_mateUnitary (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) (Z : C) :
    MateUnitary ((unit (κ := κ) lc rc).toPaddingData.ordinaryPassage (Passage.ofUnit Z)) := by
  have hmate : mateMap (coordCup _) (coordCap _)
      ((unit (κ := κ) lc rc).toPaddingData.ordinaryPassage (Passage.ofUnit Z)) =
      (λ_ (κ.obj ((M ⊗ Z) ⊗ H))).hom ≫ (ρ_ (κ.obj ((M ⊗ Z) ⊗ H))).inv := by
    rw [mateMap_eq_mateBend, unit_ordinaryPassage_map]
    change mateBend (coordCup (κ.obj ((M ⊗ Z) ⊗ H))) (coordCap _)
      (Coord.dagger.adjoint ((λ_ (κ.obj ((M ⊗ Z) ⊗ H))).hom ≫ (ρ_ (κ.obj ((M ⊗ Z) ⊗ H))).inv)) = _
    simp only [adjoint_comp', adjoint_leftUnitor_hom, adjoint_rightUnitor_inv]
    exact mateBend_unitors _ _ (coord_zag _)
  have ha : Coord.dagger.adjoint ((λ_ (κ.obj ((M ⊗ Z) ⊗ H))).hom ≫ (ρ_ (κ.obj ((M ⊗ Z) ⊗ H))).inv) =
      (ρ_ (κ.obj ((M ⊗ Z) ⊗ H))).hom ≫ (λ_ (κ.obj ((M ⊗ Z) ⊗ H))).inv := by
    rw [adjoint_comp', adjoint_leftUnitor_hom, adjoint_rightUnitor_inv]
  have e1 : ((λ_ (κ.obj ((M ⊗ Z) ⊗ H))).hom ≫ (ρ_ (κ.obj ((M ⊗ Z) ⊗ H))).inv) ≫
      Coord.dagger.adjoint ((λ_ (κ.obj ((M ⊗ Z) ⊗ H))).hom ≫ (ρ_ (κ.obj ((M ⊗ Z) ⊗ H))).inv) = 𝟙 _ := by
    rw [ha, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  have e2 : Coord.dagger.adjoint ((λ_ (κ.obj ((M ⊗ Z) ⊗ H))).hom ≫ (ρ_ (κ.obj ((M ⊗ Z) ⊗ H))).inv) ≫
      (λ_ (κ.obj ((M ⊗ Z) ⊗ H))).hom ≫ (ρ_ (κ.obj ((M ⊗ Z) ⊗ H))).inv = 𝟙 _ := by
    rw [ha, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  unfold MateUnitary
  rw [hmate]
  exact ⟨e1, e2⟩

/-- **The genuine mates of the ordinary passages of the powers are unitary** (Lemma 15.16, on `Pⁿ`): the
genuine mate of the ordinary passage of `Pⁿ⁺¹ = P Pⁿ` through the power of a passage is the cable of the genuine mates
of `P` and of `Pⁿ`, when the presentations of the probe commute with themselves. -/
theorem powerMate_unitary {act : ActualClass d} {D : ChainData d act} (s : D.ProbeSide)
    (Pr : PaddingPresentations κ M H s.probe.obj) (hPP : PresCommute Pr Pr) {Z : C} (c : Passage d s.probe.obj Z)
    (hc : MateUnitary (Pr.toPaddingData.ordinaryPassage c)) :
    ∀ n, MateUnitary ((power s Pr n).toPaddingData.ordinaryPassage (s.powerThrough c n))
  | 0 => unit_mateUnitary Pr.left_cancel Pr.right_cancel Z
  | n + 1 => by
      have ih := powerMate_unitary s Pr hPP c hc n
      have hro : ((power s Pr (n + 1)).toPaddingData.ordinaryPassage (s.powerThrough c (n + 1))).map =
          tensorLeftMap (Pr.toPaddingData.ordinaryPassage c).map
            ((power s Pr n).toPaddingData.ordinaryPassage (s.powerThrough c n)).map :=
        tensor_readSq Pr (power s Pr n) (presCommute_power s Pr hPP n) _ _
      have hmate := mateMap_tensorLeft (coordCup _) (coordCap _) (coord_zig _) _ _ _ hro
      unfold MateUnitary
      exact ⟨(congrArg (fun x => x ≫ Coord.dagger.adjoint x) hmate).trans
          (Passage.tensorLeft (⟨_, hc.1, hc.2⟩ : Passage Coord.dagger Pr.Xo _)
            (⟨_, ih.1, ih.2⟩ : Passage Coord.dagger (power s Pr n).Xo _)).unitary_left,
        (congrArg (fun x => Coord.dagger.adjoint x ≫ x) hmate).trans
          (Passage.tensorLeft (⟨_, hc.1, hc.2⟩ : Passage Coord.dagger Pr.Xo _)
            (⟨_, ih.1, ih.2⟩ : Passage Coord.dagger (power s Pr n).Xo _)).unitary_right⟩

variable {act : ActualClass d} {D : ChainData d act} {s : D.ProbeSide} (Pr : PaddingPresentations κ M H s.probe.obj)
  (X : TotalZeroLift s) {Xo : Coord} (u : Xo ⟶ (power s Pr X.n).Xo) (uiso : u ≫ Coord.dagger.adjoint u = 𝟙 Xo)
  (hL : ∀ A, κ.map ((M ◁ (X.proj ▷ A)) ▷ H) =
    ((power s Pr X.n).presL A).hom ≫ ((Coord.dagger.adjoint u ≫ u) ▷ _) ≫ ((power s Pr X.n).presL A).inv)
  (hR : ∀ A, κ.map ((M ◁ (A ◁ X.proj)) ▷ H) =
    ((power s Pr X.n).presR A).hom ≫ (_ ◁ (Coord.dagger.adjoint u ≫ u)) ≫ ((power s Pr X.n).presR A).inv)

/-- **The genuine mates of the ordinary passages of a lift through the words are unitary** (Lemma 15.16, at the
lift): the restriction along the isometry `u` of the unitary genuine mate of the power, which commutes with the range
projection `u^* u`; the hypotheses `mate_left`, `mate_right` of `lift_densityPasses_of_vacuum`. -/
theorem lift_mate_unitary (hPP : PresCommute Pr Pr)
    (hm : ∀ T, MateUnitary (Pr.toPaddingData.ordinaryPassage (D.cablePassage s.letterPassage T))) (T : List Bool) :
    (lift Pr X u uiso hL hR).toPaddingData.ordinaryMate (X.wordPassage T) ≫
        Coord.dagger.adjoint ((lift Pr X u uiso hL hR).toPaddingData.ordinaryMate (X.wordPassage T)) = 𝟙 _ ∧
      Coord.dagger.adjoint ((lift Pr X u uiso hL hR).toPaddingData.ordinaryMate (X.wordPassage T)) ≫
        (lift Pr X u uiso hL hR).toPaddingData.ordinaryMate (X.wordPassage T) = 𝟙 _ := by
  have hm' : MateUnitary (powerOrdinary Pr X.n T) :=
    powerMate_unitary s Pr hPP (D.cablePassage s.letterPassage T) (hm T) X.n
  have hc := powerMate_comm Pr X u hL hR T
  have hc' : Coord.dagger.adjoint (mateMap (coordCup _) (coordCap _) (powerOrdinary Pr X.n T)) ≫
      ((Coord.dagger.adjoint u ≫ u) ▷ _) =
      (_ ◁ (Coord.dagger.adjoint u ≫ u)) ≫ Coord.dagger.adjoint (mateMap (coordCup _) (coordCap _)
        (powerOrdinary Pr X.n T)) := by
    have e := congrArg Coord.dagger.adjoint hc
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint'] at e
    exact e
  have hu : u ≫ (Coord.dagger.adjoint u ≫ u) ≫ Coord.dagger.adjoint u = 𝟙 Xo := by
    simp only [← Category.assoc, uiso, Category.id_comp]
  have e1 : ((u ▷ _) ≫ mateMap (coordCup _) (coordCap _) (powerOrdinary Pr X.n T) ≫
      (_ ◁ Coord.dagger.adjoint u)) ≫ Coord.dagger.adjoint ((u ▷ _) ≫
        mateMap (coordCup _) (coordCap _) (powerOrdinary Pr X.n T) ≫ (_ ◁ Coord.dagger.adjoint u)) = 𝟙 _ := by
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint', Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← reassoc_of% hc, reassoc_of% hm'.1, ← comp_whiskerRight,
      ← comp_whiskerRight, hu, MonoidalCategory.id_whiskerRight]
  have e2 : Coord.dagger.adjoint ((u ▷ _) ≫ mateMap (coordCup _) (coordCap _) (powerOrdinary Pr X.n T) ≫
      (_ ◁ Coord.dagger.adjoint u)) ≫ (u ▷ _) ≫ mateMap (coordCup _) (coordCap _) (powerOrdinary Pr X.n T) ≫
        (_ ◁ Coord.dagger.adjoint u) = 𝟙 _ := by
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint', Category.assoc]
    rw [← comp_whiskerRight_assoc, reassoc_of% hc', reassoc_of% hm'.2, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, hu, MonoidalCategory.whiskerLeft_id]
  rw [lift_ordinaryMate_map Pr X u uiso hL hR T]
  exact ⟨e1, e2⟩

end PaddingPresentations

end SymPlGH.Evaluation.Odd.Detectors
