module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumCall
public import SymPlGH.Decision.Compile.Bal.OddCol.NatCut
public import SymPlGH.Decision.Compile.Bal.OddCol.NatCarrier

/-!
# The cut letters of the corner read on their cut paths (Section 44)

Section 44, with the new input
letters `Z` at `o` the objects `L(X) = D'_i X D_j` for a cut letter or a unit path `X : i → j`: the object of a nonzero
cut letter of
the graded table, read in the ranges of the natural category, is unitarily the identity range of its cut path, of the
range of its chosen unit for a unit path at a chosen unit.

* `natUnitTensorIso`, `natUnitIso`: the identity ranges of products and of unitary isomorphisms;
* `inCorner_obj`: the corner object of a nonempty cut path is the cut path;
* `lcIsoCut`, `lcIsoUnit`, `lcIsoPath`: the unitaries of the cut letters of `W` and `Wᵛ`, of the unit paths at
  chosen units and at other units, built from their re-presentations (`cutRepIso`, `unitRepIso`, `unitPathIso`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Compile SymPlGH.Decision.Branch SymPlGH.Decision.Run

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-! ### Identity ranges -/

section Units

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Od : OddDetectorData d)

/-- **The identity ranges of two ranges of the natural category multiply to the identity range of their product.** -/
def natUnitTensorIso (Y Y' : TargetRanges (naturalDagger Od.Xs)) : natUnit Od Y ⊗ natUnit Od Y' ≅ natUnit Od (Y ⊗ Y') :=
  rangeIsoOfUnitary (inclTensor (dK := symDagger (naturalDagger Od.Xs) (𝟙 (𝟙_ (NaturalCat Od.Xs))))
    (⟨Y, symRange_one Y⟩ : SymRanges (naturalDagger Od.Xs) (𝟙 _)) ⟨Y', symRange_one Y'⟩) (inclTensor_unitary _ _)

/-- The tensor comparison of natural units is unitary. -/
theorem natUnitTensorIso_unitary (Y Y' : TargetRanges (naturalDagger Od.Xs)) :
    (natRangesDagger Od).adjoint (natUnitTensorIso Od Y Y').hom = (natUnitTensorIso Od Y Y').inv := rfl

/-- **The identity ranges of a unitary isomorphism of ranges of the natural category.** -/
def natUnitIso {Y Y' : TargetRanges (naturalDagger Od.Xs)} (e : Y ≅ Y')
    (he : (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)).adjoint e.hom = e.inv) :
    natUnit Od Y ≅ natUnit Od Y' :=
  rangeIsoOfUnitary (natUnitMap Od e.hom) ⟨by
    rw [← natUnitMap_adjoint, he, ← natUnitMap_comp, e.hom_inv_id, natUnitMap_id], by
    rw [← natUnitMap_adjoint, he, ← natUnitMap_comp, e.inv_hom_id, natUnitMap_id]⟩

/-- **The identity ranges of a unitary map of ranges of the natural category are unitary.** -/
theorem natUnitMap_unitary {Y Y' : TargetRanges (naturalDagger Od.Xs)} {f : Y ⟶ Y'}
    (hf : IsUnitary (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)) f) :
    IsUnitary (natRangesDagger Od) (natUnitMap Od f) :=
  ⟨by rw [← natUnitMap_adjoint, ← natUnitMap_comp, hf.1, natUnitMap_id],
    by rw [← natUnitMap_adjoint, ← natUnitMap_comp, hf.2, natUnitMap_id]⟩

end Units

/-! ### Corner objects of cut paths -/

section Corner

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d' : MonoidalDagger C} {g : LoopGraph} (S : CutSetting g d')

/-- **The corner object of a nonempty cut path is the cut path.** -/
theorem inCorner_obj (a : Fin S.m) [Fact (UnitProj d' (S.o a))] :
    ∀ (X : List (Tok S.m S.Γ)) (hX : S.FitsFrom a a X), X ≠ [] → (S.inCorner a X hX).obj = S.path X
  | [], _, h => absurd rfl h
  | _ :: _, _, _ => rfl

/-- **The corner object of the empty cut path is the range of the simple unit.** -/
theorem inCorner_obj_nil (a : Fin S.m) [Fact (UnitProj d' (S.o a))] :
    ∀ (X : List (Tok S.m S.Γ)) (hX : S.FitsFrom a a X), X = [] →
      (S.inCorner a X hX).obj = unitObj (Fact.out : UnitProj d' (S.o a))
  | [], _, _ => rfl
  | _ :: _, _, h => absurd h (List.cons_ne_nil _ _)

end Corner

/-! ### The cut letters on the corner objects of their cut paths -/

section CornerPaths

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Od : OddDetectorData d)
  {hL hR : ℕ} (W : OddW Od hL hR) (Us : UnitSplit (naturalDagger Od.Xs)) (ℓ : ℕ)
  (τ : (naturalDagger Od.Xs).toComplexDagger.RowState (𝟙_ (NaturalCat Od.Xs)))
  (org : Fin Us.m → Fin Us.m) (horg : ∀ a, (fullGraph W.toLetterData Us).Reachable a (org a))
  (hfix : ∀ a, org (org a) = org a) [∀ j, Fact (UnitProj (naturalDagger Od.Xs) (Us.o j))]

/-- The unit path at a unit other than its chosen unit is a nonempty cut path. -/
theorem unitToks_ne_nil {i : Fin Us.m} (ho : org i ≠ i) : unitToks W.toLetterData Us org horg i ≠ [] := by
  intro h
  have hb : brToks W.toLetterData Us org horg i = [] := (List.append_eq_nil_iff.1 h).2
  have hf := brToks_fits W.toLetterData Us org horg i
  rw [hb] at hf
  have hf' : i = org i := hf
  exact ho hf'.symm

/-- **The corner object of the cut path of a cut letter is the cut path.** -/
theorem cornerObj_cut (b : Bool) (i k : Fin Us.m)
    (hX : (W.toLetterData.setting Us ℓ).FitsFrom (org i) (org i) (cutToks W.toLetterData Us org horg i (!b) k)) :
    ((W.toLetterData.setting Us ℓ).inCorner (org i) _ hX).obj =
      (W.toLetterData.joinSetting Us).path (cutToks W.toLetterData Us org horg i (!b) k) :=
  (inCorner_obj _ _ _ hX (by simp [cutToks])).trans
    (W.toLetterData.path_settingR Us (W.toLetterData.rels Us ℓ) _)

/-- **The corner object of the unit path at a chosen unit is the range of its simple unit.** -/
theorem cornerObj_unit (i : Fin Us.m) (ho : org i = i)
    (hX : (W.toLetterData.setting Us ℓ).FitsFrom (org i) (org i) (unitToks W.toLetterData Us org horg i)) :
    ((W.toLetterData.setting Us ℓ).inCorner (org i) _ hX).obj = unitObj ((W.toLetterData.joinSetting Us).o_proj i) := by
  refine (inCorner_obj_nil _ _ _ hX (unitToks_eq_nil W.toLetterData Us org horg ho)).trans ?_
  have key : ∀ j : Fin Us.m, j = i → ∀ p : UnitProj (naturalDagger Od.Xs) (Us.o j),
      unitObj p = unitObj ((W.toLetterData.joinSetting Us).o_proj i) := by
    rintro j rfl p
    rfl
  exact key _ ho _

/-- **The corner object of the unit path at another unit is its cut path.** -/
theorem cornerObj_path (i : Fin Us.m) (ho : org i ≠ i)
    (hX : (W.toLetterData.setting Us ℓ).FitsFrom (org i) (org i) (unitToks W.toLetterData Us org horg i)) :
    ((W.toLetterData.setting Us ℓ).inCorner (org i) _ hX).obj =
      (W.toLetterData.joinSetting Us).path (unitToks W.toLetterData Us org horg i) :=
  (inCorner_obj _ _ _ hX (unitToks_ne_nil Od W Us org horg ho)).trans
    (W.toLetterData.path_settingR Us (W.toLetterData.rels Us ℓ) _)

/-- **A unit path with equal ends onto the corner object of its cut path**: at a chosen unit by the range of its
simple unit, at another unit by its cut path. -/
def lcUnitMap (i : Fin Us.m)
    (hX : (W.toLetterData.setting Us ℓ).FitsFrom (org i) (org i) (unitToks W.toLetterData Us org horg i)) :
    natUnit Od (Cut.Lc (cutBr W.toLetterData Us τ org horg hfix) (.inr (i, i))) ⟶
      natUnit Od ((W.toLetterData.setting Us ℓ).inCorner (org i) (unitToks W.toLetterData Us org horg i) hX).obj :=
  if ho : org i = i then natUnitMap Od (unitRepIso W.toLetterData Us τ org horg hfix i ho).hom ≫
    eqToHom (congrArg (natUnit Od) (cornerObj_unit Od W Us ℓ org horg i ho hX).symm)
  else natUnitMap Od (unitPathIso W.toLetterData Us τ org horg hfix i ho).hom ≫
    eqToHom (congrArg (natUnit Od) (cornerObj_path Od W Us ℓ org horg i ho hX).symm)

/-- The unit map of a cut letter is unitary. -/
theorem lcUnitMap_unitary (i : Fin Us.m)
    (hX : (W.toLetterData.setting Us ℓ).FitsFrom (org i) (org i) (unitToks W.toLetterData Us org horg i)) :
    IsUnitary (natRangesDagger Od) (lcUnitMap Od W Us ℓ τ org horg hfix i hX) := by
  unfold lcUnitMap
  split
  · exact LetterPassages.isUnitary_comp (natUnitMap_unitary Od (LetterPassages.isUnitary_iso_hom _
      (unitRepIso_unitary W.toLetterData Us τ org horg hfix i _))) (isUnitary_eqToHom_ranges _)
  · exact LetterPassages.isUnitary_comp (natUnitMap_unitary Od (LetterPassages.isUnitary_iso_hom _
      (unitPathIso_unitary W.toLetterData Us τ org horg hfix i _))) (isUnitary_eqToHom_ranges _)

/-- **A nonzero cut letter onto the corner object of its cut path**: a cut letter by its re-presentation, a unit path
by `lcUnitMap`. -/
def lcCornerMap : ∀ (t : Cut.CL (cutBr W.toLetterData Us τ org horg hfix)), NZc W.toLetterData Us τ org horg hfix t →
    ∀ hX : (W.toLetterData.setting Us ℓ).FitsFrom (org (clEnds W.toLetterData Us τ org horg hfix t).1)
      (org (clEnds W.toLetterData Us τ org horg hfix t).1) (toksOf W.toLetterData Us τ org horg hfix t),
    natUnit Od (Cut.Lc (cutBr W.toLetterData Us τ org horg hfix) t) ⟶
      natUnit Od ((W.toLetterData.setting Us ℓ).inCorner _ (toksOf W.toLetterData Us τ org horg hfix t) hX).obj
  | .inl (.inl b, i, k), _, hX => natUnitMap Od (cutRepIso W.toLetterData Us τ org horg hfix i (!b) k).hom ≫
      eqToHom (congrArg (natUnit Od) (cornerObj_cut Od W Us ℓ org horg b i k hX).symm)
  | .inl (.inr x, _, _), _, _ => x.elim
  | .inr (i, k), h, hX =>
    eqToHom (congrArg (fun k' => natUnit Od (Cut.Lc (cutBr W.toLetterData Us τ org horg hfix) (.inr (i, k'))))
        (show i = k from h).symm) ≫ lcUnitMap Od W Us ℓ τ org horg hfix i hX

/-- The corner map of every nonzero cut letter is unitary. -/
theorem lcCornerMap_unitary : ∀ (t : Cut.CL (cutBr W.toLetterData Us τ org horg hfix))
    (h : NZc W.toLetterData Us τ org horg hfix t)
    (hX : (W.toLetterData.setting Us ℓ).FitsFrom (org (clEnds W.toLetterData Us τ org horg hfix t).1)
      (org (clEnds W.toLetterData Us τ org horg hfix t).1) (toksOf W.toLetterData Us τ org horg hfix t)),
    IsUnitary (natRangesDagger Od) (lcCornerMap Od W Us ℓ τ org horg hfix t h hX)
  | .inl (.inl b, i, k), _, _ => LetterPassages.isUnitary_comp (natUnitMap_unitary Od
      (LetterPassages.isUnitary_iso_hom _ (cutRepIso_unitary W.toLetterData Us τ org horg hfix i (!b) k)))
      (isUnitary_eqToHom_ranges _)
  | .inl (.inr x, _, _), _, _ => x.elim
  | .inr (i, _), _, hX => LetterPassages.isUnitary_comp (isUnitary_eqToHom_ranges _)
      (lcUnitMap_unitary Od W Us ℓ τ org horg hfix i hX)

end CornerPaths

/-! ### The cut letters on their cut paths -/

section Lc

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
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)
  (Us : UnitSplit (naturalDagger Od.Xs))
  (τ : (naturalDagger Od.Xs).toComplexDagger.RowState (𝟙_ (NaturalCat Od.Xs)))
  (org : Fin Us.m → Fin Us.m) (horg : ∀ a, (fullGraph I.W.toLetterData Us).Reachable a (org a))
  (hfix : ∀ a, org (org a) = org a)

/-- The carrier letter of the names is the carrier. -/
theorem natLetter_car (Ob : List (natRanges Od)) (b : Bool) :
    natLetter Od G₀ e R D z (natCarrier I) Ob ((bimDims (tcSymReal Od G₀ e) R D z).length + b.toNat) =
      natCarrier I b := by
  cases b
  · exact natLetter_carCode I e R D z Ob false
  · exact natLetter_carCode I e R D z Ob true

/-- **The object of a cut letter of `W` or `Wᵛ` read on the names**: the identity ranges of its bridges and of its
carrier. -/
theorem lcN_cut (b : Bool) (i k : (allBridges I.W.toLetterData Us τ org horg hfix).I) :
    LcN Od G₀ e R D z Gs gc inp (natCarrier I) (allBridges I.W.toLetterData Us τ org horg hfix)
        (.inl (.inl b, i, k)) =
      natUnit Od ((allBridges I.W.toLetterData Us τ org horg hfix).Db' i) ⊗
        ((natCarrier I b ⊗ 𝟙_ (natRanges Od)) ⊗
          natUnit Od ((allBridges I.W.toLetterData Us τ org horg hfix).Db k)) := by
  unfold LcN cutWord
  simp only [real, natLetter_car]
  rw [natLetter_bridgeCode' Od G₀ e R D z Gs gc inp (natCarrier I) _ i,
    natLetter_bridgeCode Od G₀ e R D z Gs gc inp (natCarrier I) _ k]

/-- **The object of a unit path read on the names**: the identity ranges of its bridges. -/
theorem lcN_unit (i k : (allBridges I.W.toLetterData Us τ org horg hfix).I) :
    LcN Od G₀ e R D z Gs gc inp (natCarrier I) (allBridges I.W.toLetterData Us τ org horg hfix) (.inr (i, k)) =
      natUnit Od ((allBridges I.W.toLetterData Us τ org horg hfix).Db' i) ⊗
        (𝟙_ (natRanges Od) ⊗ natUnit Od ((allBridges I.W.toLetterData Us τ org horg hfix).Db k)) := by
  unfold LcN cutWord
  simp only [real]
  rw [natLetter_bridgeCode' Od G₀ e R D z Gs gc inp (natCarrier I) _ i,
    natLetter_bridgeCode Od G₀ e R D z Gs gc inp (natCarrier I) _ k]

/-- The unitary map of the object of a cut letter of `W` or `Wᵛ` read on the names onto the identity range of the
cut letter. -/
def lcNMapCut (b : Bool) (i k : (allBridges I.W.toLetterData Us τ org horg hfix).I) :
    LcN Od G₀ e R D z Gs gc inp (natCarrier I) (allBridges I.W.toLetterData Us τ org horg hfix)
        (.inl (.inl b, i, k)) ⟶
      natUnit Od (Cut.Lc (cutBr I.W.toLetterData Us τ org horg hfix) (.inl (.inl b, i, k))) :=
  eqToHom (lcN_cut Od G₀ e R D z Gs gc inp I Us τ org horg hfix b i k) ≫
    (natUnit Od ((allBridges I.W.toLetterData Us τ org horg hfix).Db' i) ◁
      ((natUnitTensorIso Od (incl (naturalDagger Od.Xs) (I.W.U (!b))) (𝟙_ _)).hom ▷
          natUnit Od ((allBridges I.W.toLetterData Us τ org horg hfix).Db k) ≫
        (natUnitTensorIso Od _ _).hom)) ≫ (natUnitTensorIso Od _ _).hom

/-- The natural map of every cut letter between bridges is unitary. -/
theorem lcNMapCut_unitary (b : Bool) (i k : (allBridges I.W.toLetterData Us τ org horg hfix).I) :
    IsUnitary (natRangesDagger Od) (lcNMapCut Od G₀ e R D z Gs gc inp I Us τ org horg hfix b i k) :=
  LetterPassages.isUnitary_comp (isUnitary_eqToHom_ranges _) (LetterPassages.isUnitary_comp
    (LetterPassages.isUnitary_whiskerLeft _ (LetterPassages.isUnitary_comp
      (LetterPassages.isUnitary_whiskerRight (LetterPassages.isUnitary_iso_hom _ (natUnitTensorIso_unitary Od _ _)) _)
      (LetterPassages.isUnitary_iso_hom _ (natUnitTensorIso_unitary Od _ _))))
    (LetterPassages.isUnitary_iso_hom _ (natUnitTensorIso_unitary Od _ _)))

/-- The unitary map of the object of a unit path read on the names onto the identity range of the unit path. -/
def lcNMapUnit (i k : (allBridges I.W.toLetterData Us τ org horg hfix).I) :
    LcN Od G₀ e R D z Gs gc inp (natCarrier I) (allBridges I.W.toLetterData Us τ org horg hfix) (.inr (i, k)) ⟶
      natUnit Od (Cut.Lc (cutBr I.W.toLetterData Us τ org horg hfix) (.inr (i, k))) :=
  eqToHom (lcN_unit Od G₀ e R D z Gs gc inp I Us τ org horg hfix i k) ≫
    (natUnit Od ((allBridges I.W.toLetterData Us τ org horg hfix).Db' i) ◁ (natUnitTensorIso Od _ _).hom) ≫
      (natUnitTensorIso Od _ _).hom

/-- The natural map of every unit cut letter is unitary. -/
theorem lcNMapUnit_unitary (i k : (allBridges I.W.toLetterData Us τ org horg hfix).I) :
    IsUnitary (natRangesDagger Od) (lcNMapUnit Od G₀ e R D z Gs gc inp I Us τ org horg hfix i k) :=
  LetterPassages.isUnitary_comp (isUnitary_eqToHom_ranges _) (LetterPassages.isUnitary_comp
    (LetterPassages.isUnitary_whiskerLeft _ (LetterPassages.isUnitary_iso_hom _ (natUnitTensorIso_unitary Od _ _)))
    (LetterPassages.isUnitary_iso_hom _ (natUnitTensorIso_unitary Od _ _)))

/-- **The object of a cut letter read on the names is unitarily the identity range of the cut letter.** -/
def lcNIso : ∀ t : CLu Od (allBridges I.W.toLetterData Us τ org horg hfix),
    LcN Od G₀ e R D z Gs gc inp (natCarrier I) (allBridges I.W.toLetterData Us τ org horg hfix) t ≅
      natUnit Od (Cut.Lc (cutBr I.W.toLetterData Us τ org horg hfix) t)
  | .inl (.inl b, i, k) => rangeIsoOfUnitary _ (lcNMapCut_unitary Od G₀ e R D z Gs gc inp I Us τ org horg hfix b i k)
  | .inl (.inr x, _, _) => x.elim
  | .inr (i, k) => rangeIsoOfUnitary _ (lcNMapUnit_unitary Od G₀ e R D z Gs gc inp I Us τ org horg hfix i k)

/-- The natural isomorphism of every cut letter is unitary. -/
theorem lcNIso_unitary : ∀ t : CLu Od (allBridges I.W.toLetterData Us τ org horg hfix),
    (natRangesDagger Od).adjoint (lcNIso Od G₀ e R D z Gs gc inp I Us τ org horg hfix t).hom =
      (lcNIso Od G₀ e R D z Gs gc inp I Us τ org horg hfix t).inv
  | .inl (.inl _, _, _) => rfl
  | .inl (.inr x, _, _) => x.elim
  | .inr (_, _) => rfl

/-- **The name of a carried input letter is the input letter, widened.** -/
theorem natLetter_Z (Wc : Bool → natRanges Od) (Ob' : List (natRanges Od)) (y : inp.ι) :
    natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob')
        (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (Z_mem_objList gc inp y)))) = widen (inp.Z y) := by
  show natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp Ob')
      ((bimDims (tcSymReal Od G₀ e) R D z).length + ((objFin gc inp (Z_mem_objList gc inp y) : ℕ) + 2)) = _
  rw [natLetter_obj, objV_objFin]
  rfl

/-- **A zero cut letter read on the names is a zero object.** -/
theorem lcN_zero (t : CLu Od (allBridges I.W.toLetterData Us τ org horg hfix))
    (h : ¬ NZc I.W.toLetterData Us τ org horg hfix t) :
    𝟙 (LcN Od G₀ e R D z Gs gc inp (natCarrier I) (allBridges I.W.toLetterData Us τ org horg hfix) t) = 0 := by
  have h0 : 𝟙 (natUnit Od (Cut.Lc (cutBr I.W.toLetterData Us τ org horg hfix) t)) = 0 :=
    (congrArg (natUnitMap Od) (Lc_zero I.W.toLetterData Us τ org horg hfix t h)).trans (natUnitMap_zero Od)
  calc 𝟙 _ = (lcNIso Od G₀ e R D z Gs gc inp I Us τ org horg hfix t).hom ≫ 𝟙 _ ≫
        (lcNIso Od G₀ e R D z Gs gc inp I Us τ org horg hfix t).inv := by
        rw [Category.id_comp, Iso.hom_inv_id]
    _ = 0 := by rw [h0, Limits.zero_comp, Limits.comp_zero]

variable (ℓ : ℕ) [∀ j, Fact (UnitProj (naturalDagger Od.Xs) (Us.o j))]
  (hcomp : ∀ a b, (fullGraph I.W.toLetterData Us).Reachable a b → org a = org b)
  (eJ : inp.ι ≃ {t : CLu Od (allBridges I.W.toLetterData Us τ org horg hfix) //
    NZc I.W.toLetterData Us τ org horg hfix t})
  (hZ : ∀ y, widen (inp.Z y) = natUnit Od (((I.W.toLetterData.setting Us ℓ).inCorner _
    (toksOf I.W.toLetterData Us τ org horg hfix (eJ y).1)
      (toksOf_fits_actual I.W Us τ org horg hfix hcomp ℓ (eJ y))).obj))

/-- The unitary map of a chosen cut letter read on the names onto the name of its input letter. -/
def cutRzMap (y : inp.ι) :
    LcN Od G₀ e R D z Gs gc inp (natCarrier I) (allBridges I.W.toLetterData Us τ org horg hfix) (eJ y).1 ⟶
      natLetter Od G₀ e R D z (natCarrier I)
        (gOb Od e R D Gs gc inp (brObs Od (allBridges I.W.toLetterData Us τ org horg hfix)))
        (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (Z_mem_objList gc inp y)))) :=
  (lcNIso Od G₀ e R D z Gs gc inp I Us τ org horg hfix (eJ y).1).hom ≫
    lcCornerMap Od I.W Us ℓ τ org horg hfix (eJ y).1 (eJ y).2
      (toksOf_fits_actual I.W Us τ org horg hfix hcomp ℓ (eJ y)) ≫
    eqToHom ((hZ y).symm.trans (natLetter_Z Od G₀ e R D z Gs gc inp (natCarrier I) _ y).symm)

/-- The realization map of every input letter is unitary. -/
theorem cutRzMap_unitary (y : inp.ι) :
    IsUnitary (natRangesDagger Od) (cutRzMap Od G₀ e R D z Gs gc inp I Us τ org horg hfix ℓ hcomp eJ hZ y) :=
  LetterPassages.isUnitary_comp
    (LetterPassages.isUnitary_iso_hom _ (lcNIso_unitary Od G₀ e R D z Gs gc inp I Us τ org horg hfix _))
    (LetterPassages.isUnitary_comp (lcCornerMap_unitary Od I.W Us ℓ τ org horg hfix _ _ _)
      (isUnitary_eqToHom_ranges _))

/-- **The unitary of a chosen cut letter read on the names onto the name of its input letter** (Section 44,
`L(X) = D'_i X D_j`): the identity range of the cut letter, the corner object of its cut path, the input letter of
the graded data. -/
def cutRz (y : inp.ι) :
    LcN Od G₀ e R D z Gs gc inp (natCarrier I) (allBridges I.W.toLetterData Us τ org horg hfix) (eJ y).1 ≅
      natLetter Od G₀ e R D z (natCarrier I)
        (gOb Od e R D Gs gc inp (brObs Od (allBridges I.W.toLetterData Us τ org horg hfix)))
        (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (Z_mem_objList gc inp y)))) :=
  rangeIsoOfUnitary _ (cutRzMap_unitary Od G₀ e R D z Gs gc inp I Us τ org horg hfix ℓ hcomp eJ hZ y)

/-- The cut identification `cutRz` at every input letter is unitary. -/
theorem cutRz_unitary (y : inp.ι) :
    (natRangesDagger Od).adjoint (cutRz Od G₀ e R D z Gs gc inp I Us τ org horg hfix ℓ hcomp eJ hZ y).hom =
      (cutRz Od G₀ e R D z Gs gc inp I Us τ org horg hfix ℓ hcomp eJ hZ y).inv := rfl

end Lc

end SymPlGH.Decision.Compile.Bal.OddCol
