module

public import SymPlGH.Tensor.Symmetry.FixedColumns
public import SymPlGH.Decision.Spaces.FixedTensorsCoordinates
public import SymPlGH.Decision.Spaces.Joint

/-!
# Fixed tensors of an ordinary reading

Theorem 13.32: in `FW`, the vectors fixed by every unitary tensor automorphism
of `F` are exactly `F(Hom(1,W))`; if `ξ` is fixed, `v_W(ξ)` agrees with the constant column `ξ`
at all characters of Lemma 13.33. By separation it agrees over `B`. The unit-sector projection is applied (Lemma 13.33).

At a multiplicative functional on the opened scalars commuting with the adjoint, the matrix of
the columns on a word is unitary, natural for the generated maps and monoidal (`FixedColumns`),
trivial on the empty word (`charMat_empty`), conjugate on `D̄` by the cup (`charMat_eq_act`), so it
is `act u` for a unitary `u` carrying the reading to itself (`charMat_carries`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open OrderedCoordinateMatrix SymPlGH.ComplexDagger SymPlGH.NeutralReconstruction
open scoped Matrix Kronecker

variable {n : ℕ} {G : Word Bool → Word Bool → Type}
  (t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n) X Y)

/-- A generated matrix as an arrow between word ranges. -/
def rangeHom {X Y : Word Bool} (m : Word.Mat (fun _ => n) X Y)
    (hm : m ∈ (ordinary n G t).homSpan X Y) :
    wordRange (ordinaryRange t) X ⟶ wordRange (ordinaryRange t) Y :=
  ObjectProperty.homMk ⟨⟨m, hm⟩, by erw [Category.id_comp, Category.comp_id]⟩

/-- The matrix of a range hom is the original matrix. -/
theorem genMat_rangeHom {X Y : Word Bool} (m : Word.Mat (fun _ => n) X Y)
    (hm : m ∈ (ordinary n G t).homSpan X Y) : genMat (rangeHom t m hm) = m := rfl

section General

variable {t} (ρ : CoordReading t)
  (ψ : Hom (centralImage (realCentral (readingReal ρ))) (General.fibre (ordinaryRange t))
  (𝟙_ (OldRanges (Obj.monoidalDagger (allMatrices n))))
  (𝟙_ (OldRanges (Obj.monoidalDagger (allMatrices n)))) →ₗ[ℂ] ℂ)
  (hone : ψ (source (𝟙 (𝟙_ (OldRanges (Obj.monoidalDagger (allMatrices n)))))) = 1)
  (hmul : ∀ a b, ψ (comp a b) = ψ a * ψ b)
  (hstar : ∀ a, ψ ((realDaggerFibre (readingReal ρ)).daggerOpened.adjoint a) = star (ψ a))

include hone hmul hstar in
/-- The matrix of a character on the empty word is the identity. -/
theorem charMat_empty : charMat ρ ψ .empty = 1 := by
  have hnat := charMat_natural ρ ψ (rangeHom t _ ((ordinary n G t).unitL_mem .empty))
  rw [genMat_rangeHom, show phiMat ρ (rangeHom t _ ((ordinary n G t).unitL_mem .empty)) =
    ofEquiv (Equiv.uniqueProd (Word.Index (fun _ => n) Word.empty) Unit) from
      ρ.map_leftUnitor ⟨.empty⟩, charMat_tensor ρ ψ hmul] at hnat
  have hu := charMat_unitary ρ ψ hone hmul hstar .empty
  have e := congrFun (congrFun hnat ()) ((), ())
  have eu := congrFun (congrFun hu ()) ()
  simp only [Matrix.mul_apply, ofEquiv_apply, Fintype.univ_unit, Finset.sum_singleton,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Equiv.uniqueProd_apply, ite_true,
    mul_one, one_mul, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at e eu
  set c := charMat ρ ψ .empty () ()
  have hc : c ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at eu
    exact zero_ne_one eu
  have hc1 : c = 1 := by
    have : c * (c - 1) = 0 := by rw [mul_sub, mul_one, ← e]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc
    · exact sub_eq_zero.mp h
  ext ⟨⟩ ⟨⟩
  exact hc1

include hone hmul hstar in
/-- The cup forces the matrix on `D̄` to be the conjugate of the matrix on `D`. -/
theorem charMat_false :
    charMat ρ ψ (.letter false) = (charMat ρ ψ (.letter true)).map star := by
  have hmem : coevM (Equiv.refl (Fin n)) ∈
      (ordinary n G t).homSpan .empty (.tensor (.letter true) (.letter false)) :=
    (ordinary n G t).read_mem (.gen (Std.coev true))
  have hnat := charMat_natural ρ ψ (rangeHom t _ hmem)
  rw [genMat_rangeHom, show phiMat ρ (rangeHom t _ hmem) = coevM (Equiv.refl (Fin n)) from
      ρ.map_coev true, charMat_tensor ρ ψ hmul, charMat_empty ρ ψ hone hmul hstar,
    Matrix.mul_one] at hnat
  have hv := cup_transpose _ _ hnat
  have hu : (charMat ρ ψ (.letter true))ᴴ * charMat ρ ψ (.letter true) = 1 :=
    charMat_unitary ρ ψ hone hmul hstar _
  have hT : (charMat ρ ψ (.letter false))ᵀ = (charMat ρ ψ (.letter true))ᴴ := by
    calc (charMat ρ ψ (.letter false))ᵀ
        = ((charMat ρ ψ (.letter true))ᴴ * charMat ρ ψ (.letter true)) *
            (charMat ρ ψ (.letter false))ᵀ := by rw [hu, Matrix.one_mul]
      _ = (charMat ρ ψ (.letter true))ᴴ := by rw [Matrix.mul_assoc, hv, Matrix.mul_one]
  ext i j
  have := congrFun (congrFun hT j) i
  simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply] at this
  rw [this]
  rfl

include hone hmul hstar in
/-- **The matrix of a character on a word is `act u`** for its matrix `u` on `D`. -/
theorem charMat_eq_act : ∀ W : Word Bool,
    charMat ρ ψ W = act id (charMat ρ ψ (.letter true)) W
  | .empty => charMat_empty ρ ψ hone hmul hstar
  | .letter true => by simp [act]
  | .letter false => by rw [charMat_false ρ ψ hone hmul hstar]; simp [act]
  | .tensor X Y => by
    rw [charMat_tensor ρ ψ hmul, charMat_eq_act X, charMat_eq_act Y]
    rfl

include hone hmul hstar in
/-- **The matrix of a character on `D` carries the reading to itself.** -/
theorem charMat_carries : Carries (pos := id) (charMat ρ ψ (.letter true)) G t
    (fun g => ρ.φ (Obj.ofMem _ (given_mem g))) := by
  intro X Y g
  have h := charMat_natural ρ ψ (rangeHom t (t g) (given_mem g))
  rwa [genMat_rangeHom, charMat_eq_act ρ ψ hone hmul hstar Y,
    charMat_eq_act ρ ψ hone hmul hstar X] at h

end General

/-! ## The column of a fixed vector -/

/-- A vector followed by a covector is the coordinate times the identity. -/
theorem oldVec_comp_oldCov {X : Word Bool} (w : Word.Index (fun _ => n) X → ℂ)
    (j : Word.Index (fun _ => n) X) :
    oldVec (inclusionReading t) w ≫ oldCov (inclusionReading t) j = w j • 𝟙 (𝟙_ (OldRanges (Obj.monoidalDagger (allMatrices n)))) :=
  DaggerKaroubi.underlying_injective _ (Subtype.ext (rowVec_mul_colVec j w))

/-- The vector of a word with given coordinates. -/
def wordVec (W : Word Bool) (w : Word.Index (fun _ => n) W → ℂ) :
    (General.fibre (ordinaryRange t)).obj (wordRange (ordinaryRange t) W) :=
  ⟨w, ⟨w, Matrix.one_mulVec w⟩⟩

set_option maxHeartbeats 370000 in
/-- **The column of a vector fixed by the stabilizer is its constant column** (Theorem 13.32: by
separation of the opened scalars by characters). -/
theorem sectorState_eq_of_fixed (W : Word Bool) (w : Word.Index (fun _ => n) W → ℂ)
    (hfix : ∀ u ∈ Matrix.unitaryGroup (Fin n) ℂ, Carries (pos := id) u G t t →
      act id u W *ᵥ w = w) :
    sectorState (I := centralImage (realCentral (readingReal (inclusionReading t))))
        (wordRange (ordinaryRange t) W) (wordVec t W w) = source (oldVec (inclusionReading t) w) := by
  set x := sectorState (I := centralImage (realCentral (readingReal (inclusionReading t))))
    (wordRange (ordinaryRange t) W) (wordVec t W w) - source (oldVec (inclusionReading t) w) with hx
  have hb : ∀ j, comp x (source (oldCov (inclusionReading t) j)) = 0 := by
    intro j
    by_contra hne
    obtain ⟨ψ, hone, hmul, hstar, hψ⟩ := exists_realFunctional (readingReal (inclusionReading t))
      (allMatrices_unitary n) (fun X => Fibres.traceRowState (allMatrices n) X)
      (fun X Y => inferInstance) _ hne
    apply hψ
    have hu : charMat (inclusionReading t) ψ (.letter true) ∈ Matrix.unitaryGroup (Fin n) ℂ :=
      Matrix.mem_unitaryGroup_iff'.mpr (charMat_unitary (inclusionReading t) ψ hone hmul hstar _)
    have hW := hfix _ hu (charMat_carries (inclusionReading t) ψ hone hmul hstar)
    rw [← charMat_eq_act (inclusionReading t) ψ hone hmul hstar W] at hW
    have h1 := psi_sectorState_cov (inclusionReading t) ψ (wordVec t W w) j
    have h2 : ψ (comp (source (oldVec (inclusionReading t) w)) (source (oldCov (inclusionReading t) j))) = w j := by
      rw [source_comp, oldVec_comp_oldCov, source_smul, map_smul, hone, smul_eq_mul, mul_one]
    rw [hx, map_sub, LinearMap.sub_apply, map_sub, h1, h2]
    have := congrFun hW j
    rw [Matrix.mulVec, dotProduct] at this
    rw [sub_eq_zero, ← this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hx0 : x = 0 := by
    have e := comp_sum_between (comp (source (𝟙 (𝟙_ (OldRanges (Obj.monoidalDagger (allMatrices n)))))) x)
      (fun j => source (oldCov (inclusionReading t) j)) (fun j => source (oldVec (inclusionReading t) (Pi.single j 1)))
      (source (𝟙 _))
    rw [sum_oldCov_oldVec, id_comp, comp_id, comp_id] at e
    rw [e]
    exact Finset.sum_eq_zero fun j _ => by rw [hb j]; simp
  exact sub_eq_zero.mp hx0

/-! ## The unit-sector projection -/

/-- The matrix of an old arrow from the unit to a word. -/
def readOld (W : Word Bool) :
    (𝟙_ (OldRanges (Obj.monoidalDagger (allMatrices n))) ⟶
      (centralImage (realCentral (readingReal (inclusionReading t)))).obj (wordRange (ordinaryRange t) W)) →ₗ[ℂ]
      Word.Mat (fun _ => n) .empty W where
  toFun m := Obj.read (DaggerKaroubi.underlying _ m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The old arrows whose matrix is a generated state. -/
abbrev genStates (W : Word Bool) :=
  ((ordinary n G t).homSpan .empty W).comap (readOld t W)

/-- The unit followed by a mapped morphism is a generated state. -/
theorem unit_comp_map_mem {W : Word Bool}
    (g : 𝟙_ (Ranges (ordinaryRange t)) ⟶ wordRange (ordinaryRange t) W) :
    Functor.LaxMonoidal.ε (centralImage (realCentral (readingReal (inclusionReading t)))) ≫
      (centralImage (realCentral (readingReal (inclusionReading t)))).map g ∈ genStates t W := by
  have e : readOld t W (Functor.LaxMonoidal.ε (centralImage (realCentral (readingReal (inclusionReading t)))) ≫
      (centralImage (realCentral (readingReal (inclusionReading t)))).map g) =
      (g.hom.f.1 : Word.Mat (fun _ => n) .empty W) := by
    change Obj.read (DaggerKaroubi.underlying _
      (Functor.LaxMonoidal.ε (centralImage (realCentral (readingReal (inclusionReading t))))) ≫
        (readingFunctor (inclusionReading t)).map g.hom.f) = _
    rw [underlying_ε]
    exact Matrix.mul_one _
  have hm : readOld t W (Functor.LaxMonoidal.ε (centralImage (realCentral (readingReal (inclusionReading t)))) ≫
      (centralImage (realCentral (readingReal (inclusionReading t)))).map g) ∈ (ordinary n G t).homSpan .empty W := by
    rw [e]
    exact g.hom.f.2
  exact hm

/-- Whiskering by the unit cancels against the unitors. -/
theorem lunit_whisker {C : Type*} [Category C] [MonoidalCategory C] {A Z : C} (e : 𝟙_ C ⟶ A)
    (m : A ⟶ Z) : ((λ_ (𝟙_ C)).inv ≫ e ▷ 𝟙_ C) ≫ (m ▷ 𝟙_ C ≫ (ρ_ Z).hom) = e ≫ m := by
  rw [Category.assoc, ← comp_whiskerRight_assoc, rightUnitor_naturality, unitors_inv_equal,
    Iso.inv_hom_id_assoc]

/-- The expectation at the unit sector of a generated state is generated. -/
theorem expect_unit_mem {W : Word Bool} (j : SimpleSector (Ranges (ordinaryRange t)))
    (hj : j = realUnitSector) (c : SimpleSector.obj j ⟶ wordRange (ordinaryRange t) W)
    (y : (General.fibre (ordinaryRange t)).obj (SimpleSector.obj j)) :
    expect (I := centralImage (realCentral (readingReal (inclusionReading t)))) (realSectors (A := ordinaryRange t))
        (SimpleSector.ofScalarSimpleIso _ General.unit_scalarSimple).symm
        (of (SimpleSector.obj j) (((centralImage (realCentral (readingReal (inclusionReading t)))).map c ▷ _) ≫
          (ρ_ _).hom) y) ∈ genStates t W := by
  subst hj
  rw [expect_of_unit]
  refine Submodule.smul_mem _ _ ?_
  change ((λ_ _).inv ≫ (Functor.LaxMonoidal.ε (centralImage (realCentral (readingReal (inclusionReading t)))) ≫
    (centralImage (realCentral (readingReal (inclusionReading t)))).map _) ▷ _) ≫ _ ∈ _
  refine (congrArg (· ∈ genStates t W) (lunit_whisker _ _)).mpr ?_
  rw [Category.assoc, ← Functor.map_comp]
  exact unit_comp_map_mem t _

/-- **The unit-sector projection of a column is a generated state.** -/
theorem expect_sectorState_mem (W : Word Bool)
    (x : (General.fibre (ordinaryRange t)).obj (wordRange (ordinaryRange t) W)) :
    expect (I := centralImage (realCentral (readingReal (inclusionReading t)))) (realSectors (A := ordinaryRange t))
        (SimpleSector.ofScalarSimpleIso _ General.unit_scalarSimple).symm
        (sectorState (wordRange (ordinaryRange t) W) x) ∈ genStates t W := by
  rw [sectorState, of_eq_sum_sectors (realSectors (A := ordinaryRange t)), map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : (realSectors (A := ordinaryRange t)).sector (wordRange (ordinaryRange t) W) k =
    realUnitSector
  · exact expect_unit_mem t _ hk _ _
  · rw [expect_of_other _ _ hk]
    exact Submodule.zero_mem _

/-- **Fixed tensors** (Theorem 13.32): a coordinate vector of a word fixed by every
unitary carrying an ordinary reading to itself is the value of a generated state. -/
theorem fixedTensorsStatement : FixedTensorsStatement := by
  intro G n t W w hfix
  have hcol := sectorState_eq_of_fixed t W w hfix
  have hmem := expect_sectorState_mem t W (wordVec t W w)
  rw [hcol, expect_source] at hmem
  exact hmem

end SymPlGH.Tensor.Symmetry
