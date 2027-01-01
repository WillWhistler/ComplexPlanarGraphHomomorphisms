module

public import SymPlGH.Decision.Compile.Bal.OddCol.AllBridge
public import SymPlGH.Decision.Spaces.Pair.Remainders

/-!
# Cut letters read between the bridges as cut paths

Section 44 (the bridges are cut paths `D_i` from `o` to `i` of length at most `k−1`, their duals `D'_i` and
the normalized cups, an empty bridge being allowed; the new input letters `Z` at `o` are `L(X) = D'_i X D_j`
for a cut letter `X` or a unit path; for each `i` the bimodules `D_i` from `i` to `o` and `D'_i` from `o` to
`i` specify left and right supports, and an empty path at `i` is `e_i K`), at the bridges of all simple units
(`allBridges`).

The bridge of a simple unit `i` is the cut path `brToks i` from `i` to its chosen unit, empty at a chosen unit. A cut
letter `o_i U o_k` read between the bridges at its two ends is the cut path `D'_i (o_i U o_k) D_k` (`cutToks`), and
the unit path at `i` is the cut path `D'_i D_i` (`unitToks`).

* `cutRepIso`: **`D'_i (U ⊗ 1) D_k` is the cut path `cutToks i u k`**, by a unitary, for every cut letter: the dual
  bridge absorbs the left cut by `o_i` and the bridge the right cut by `o_k`, so the full letter between them is its
  cut (`cutAbsorb_unitary`); an empty bridge, the range of `o_i`, is absorbed by the cut letter next to it
  (`unitOut_whiskerRight_unitary`, `unitOut_whiskerLeft_unitary`); the products are reassociated along the word
  (`listObjAppend`).
* `cutToks_fits`, `cutToks_nz`, `cutToks_length`: for a nonzero cut letter the path fits from the chosen unit to
  itself through nonzero occurrences, and has length at most `2m − 1`, `m` the number of simple units (each bridge has
  length at most `m − 1`).
* `cutRep_zero`: a zero cut letter reads as a zero object.
* `unitRepIso`, `unitPathIso`: the unit path at a chosen unit is the range `e_i K` of its simple unit; at any other
  unit it is the cut path `unitToks i`, by a unitary (`unitToks_fits`, `unitToks_nz`, `unitToks_length`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Loops.Cut

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### Unit actions fixing an object -/

section Actions

variable {K : Type*} [Category K] [MonoidalCategory K] {o : 𝟙_ K ⟶ 𝟙_ K}

/-- An endomorphism of the unit fixing an object by its left action is the identity whiskered by the object. -/
theorem whiskerRight_eq_id_of_lact {Y : K} (hY : lact o Y = 𝟙 Y) : o ▷ Y = 𝟙 _ := by
  have e : o ▷ Y = (λ_ Y).hom ≫ lact o Y ≫ (λ_ Y).inv := by simp [lact]
  rw [e, hY, Category.id_comp, Iso.hom_inv_id]

/-- An endomorphism of the unit fixing an object by its right action is the identity whiskered by the object. -/
theorem whiskerLeft_eq_id_of_ract {Y : K} (hY : ract o Y = 𝟙 Y) : Y ◁ o = 𝟙 _ := by
  have e : Y ◁ o = (ρ_ Y).hom ≫ ract o Y ≫ (ρ_ Y).inv := by simp [ract]
  rw [e, hY, Category.id_comp, Iso.hom_inv_id]

/-- An object fixed by the left action of `o` stays fixed after the unit in front. -/
theorem lact_unit_tensor_of {Y : K} (hY : lact o Y = 𝟙 Y) : lact o (𝟙_ K ⊗ Y) = 𝟙 _ := by
  rw [lact_tensor, lact_unit]
  exact whiskerRight_eq_id_of_lact hY

end Actions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### Unitary maps of ranges -/

/-- **The isomorphism of a unitary map of ranges**, with the adjoint as its inverse. -/
def rangeIsoOfUnitary {X Y : TargetRanges d} (f : X ⟶ Y) (hf : IsUnitary (DaggerKaroubi.monoidalDagger d) f) :
    X ≅ Y where
  hom := f
  inv := (DaggerKaroubi.monoidalDagger d).adjoint f
  hom_inv_id := hf.1
  inv_hom_id := hf.2

/-- The identity of a range is unitary. -/
theorem isUnitary_id_ranges (X : TargetRanges d) : IsUnitary (DaggerKaroubi.monoidalDagger d) (𝟙 X) := by
  refine ⟨?_, ?_⟩ <;> rw [(DaggerKaroubi.monoidalDagger d).adjoint_id, Category.id_comp]

/-- The identification between equal target ranges is unitary. -/
theorem isUnitary_eqToHom_ranges {X Y : TargetRanges d} (h : X = Y) :
    IsUnitary (DaggerKaroubi.monoidalDagger d) (eqToHom h) := by
  subst h
  rw [eqToHom_refl]
  exact isUnitary_id_ranges X

/-- The adjoint of a unitary map of ranges is unitary. -/
theorem isUnitary_adjoint_ranges {X Y : TargetRanges d} {f : X ⟶ Y}
    (hf : IsUnitary (DaggerKaroubi.monoidalDagger d) f) :
    IsUnitary (DaggerKaroubi.monoidalDagger d) ((DaggerKaroubi.monoidalDagger d).adjoint f) :=
  ⟨by rw [(DaggerKaroubi.monoidalDagger d).adjoint_adjoint]; exact hf.2,
    by rw [(DaggerKaroubi.monoidalDagger d).adjoint_adjoint]; exact hf.1⟩

/-! ### Absorbing the range of a unit projection -/

/-- **The range of `o` in front of an object supported on the left by `o` is absorbed** (Section 44: an empty path
at `i` is `e_i K`): `e_o K ⊗ Y → 1 ⊗ Y`, the adjoint of the inclusion of the unit into the range of `o`, is unitary. -/
theorem unitOut_whiskerRight_unitary {o : 𝟙_ C ⟶ 𝟙_ C} (ho : UnitProj d o) {Y : TargetRanges d}
    (hY : lact (unitK d o) Y = 𝟙 Y) :
    IsUnitary (DaggerKaroubi.monoidalDagger d) ((DaggerKaroubi.monoidalDagger d).adjoint (unitIn ho) ▷ Y) := by
  refine ⟨?_, ?_⟩
  · rw [(DaggerKaroubi.monoidalDagger d).adjoint_whiskerRight, (DaggerKaroubi.monoidalDagger d).adjoint_adjoint,
      ← comp_whiskerRight, CutSetting.unitIn_adj_comp, id_whiskerRight]
  · rw [(DaggerKaroubi.monoidalDagger d).adjoint_whiskerRight, (DaggerKaroubi.monoidalDagger d).adjoint_adjoint,
      ← comp_whiskerRight, unitIn_adj]
    exact whiskerRight_eq_id_of_lact hY

/-- **The range of `o` behind an object supported on the right by `o` is absorbed**: `Y ⊗ e_o K → Y ⊗ 1` is
unitary. -/
theorem unitOut_whiskerLeft_unitary {o : 𝟙_ C ⟶ 𝟙_ C} (ho : UnitProj d o) {Y : TargetRanges d}
    (hY : ract (unitK d o) Y = 𝟙 Y) :
    IsUnitary (DaggerKaroubi.monoidalDagger d) (Y ◁ (DaggerKaroubi.monoidalDagger d).adjoint (unitIn ho)) := by
  refine ⟨?_, ?_⟩
  · rw [(DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft, (DaggerKaroubi.monoidalDagger d).adjoint_adjoint,
      ← MonoidalCategory.whiskerLeft_comp, CutSetting.unitIn_adj_comp, MonoidalCategory.whiskerLeft_id]
  · rw [(DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft, (DaggerKaroubi.monoidalDagger d).adjoint_adjoint,
      ← MonoidalCategory.whiskerLeft_comp, unitIn_adj]
    exact whiskerLeft_eq_id_of_ract hY

/-! ### A letter between two supports -/

/-- The inclusion of the cut `a X b` of an object into the object. -/
def cutIncl {a b : 𝟙_ C ⟶ 𝟙_ C} (ha : UnitProj d a) (hb : UnitProj d b) (X : C) : cutRng ha hb X ⟶ incl d X :=
  inclLe (cutP_idem ha hb X) (cutP_sa ha hb X) (Category.id_comp (𝟙 X)) (d.adjoint_id X) (Category.comp_id _)

/-- The inclusion `cutIncl` between unit projections is an isometry. -/
theorem cutIncl_iso {a b : 𝟙_ C ⟶ 𝟙_ C} (ha : UnitProj d a) (hb : UnitProj d b) (X : C) :
    IsIsometry (DaggerKaroubi.monoidalDagger d) (cutIncl ha hb X) :=
  inclLe_iso _ _ _ _ _

/-- The projection of the cut on the object is the product of the two actions. -/
theorem cutIncl_proj {a b : 𝟙_ C ⟶ 𝟙_ C} (ha : UnitProj d a) (hb : UnitProj d b) (X : C) :
    (DaggerKaroubi.monoidalDagger d).adjoint (cutIncl ha hb X) ≫ cutIncl ha hb X =
      lact (unitK d a) (incl d X) ≫ ract (unitK d b) (incl d X) := by
  apply und_injective
  rw [und_comp, und_adjoint, und_comp, und_lact_unitK, und_ract_unitK]
  change d.adjoint (cutP a b X) ≫ cutP a b X = (𝟙 X ≫ lact a X ≫ 𝟙 X) ≫ 𝟙 X ≫ ract b X ≫ 𝟙 X
  rw [cutP_sa ha hb, cutP_idem ha hb]
  simp only [Category.id_comp, Category.comp_id]
  rfl

/-- **The cut projection of a letter is absorbed by the supports of its neighbours** (Section 44: the bridges
specify left and right supports): between an object fixed by the right action of `a` and one fixed by the left action
of `b`, the projection of a letter `X` onto its cut `a X b` is unitary. -/
theorem cutAbsorb_unitary {a b : 𝟙_ C ⟶ 𝟙_ C} (ha : UnitProj d a) (hb : UnitProj d b) {A B : TargetRanges d}
    (hA : ract (unitK d a) A = 𝟙 A) (hB : lact (unitK d b) B = 𝟙 B) (X : C) :
    IsUnitary (DaggerKaroubi.monoidalDagger d)
      (A ◁ ((DaggerKaroubi.monoidalDagger d).adjoint (cutIncl ha hb X) ▷ B)) := by
  refine ⟨?_, ?_⟩
  · rw [(DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft, (DaggerKaroubi.monoidalDagger d).adjoint_whiskerRight,
      (DaggerKaroubi.monoidalDagger d).adjoint_adjoint, ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight,
      cutIncl_proj, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, ← lact_tensor, whiskerLeft_lact, hA,
      id_whiskerRight, Category.id_comp, ← whiskerLeft_lact, hB, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.whiskerLeft_id]
  · rw [(DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft, (DaggerKaroubi.monoidalDagger d).adjoint_whiskerRight,
      (DaggerKaroubi.monoidalDagger d).adjoint_adjoint, ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight,
      cutIncl_iso, id_whiskerRight, MonoidalCategory.whiskerLeft_id]

/-! ### The bridges of a component as cut paths -/

section Bridges

variable {hL hR : ℕ} (L : LetterData d hL hR) (Us : UnitSplit d)

/-- **The cut path of a bridge of the component of `a₀`** (Section 44): empty at `a₀`, the chosen cut path to `a₀`
from another unit of the component. -/
def bToks (a₀ : Fin Us.m) : Option (Others L Us a₀) → List (Tok Us.m L.Γ)
  | none => []
  | some a => bpath L Us a₀ a

/-- The bridge tokens of every position fit from its unit to the chosen unit. -/
theorem bToks_fits (a₀ : Fin Us.m) : ∀ r : Option (Others L Us a₀),
    (L.joinSetting Us).FitsFrom (bunit L Us a₀ r) a₀ (bToks L Us a₀ r)
  | none => rfl
  | some a => (bpath_spec L Us a₀ a).1

/-- The bridge tokens are nonzero. -/
theorem bToks_nz (a₀ : Fin Us.m) :
    ∀ (r : Option (Others L Us a₀)), ∀ t ∈ bToks L Us a₀ r, (L.joinSetting Us).NZ t
  | none, _, ht => absurd ht List.not_mem_nil
  | some a, t, ht => (bpath_spec L Us a₀ a).2.1 t ht

/-- There are fewer bridge tokens than units. -/
theorem bToks_length (a₀ : Fin Us.m) : ∀ r : Option (Others L Us a₀), (bToks L Us a₀ r).length < Us.m
  | none => a₀.pos
  | some a => (bpath_spec L Us a₀ a).2.2.1

/-- **The dual bridge read as its dual cut path** in front of an object supported on the left by the unit of the
bridge: the range of `o_{a₀}` of an empty bridge is absorbed, a path bridge is its dual path. -/
def bLeft (a₀ : Fin Us.m) : ∀ (r : Option (Others L Us a₀)) (Y : TargetRanges d),
    bDb' L Us a₀ r ⊗ Y ⟶ (L.joinSetting Us).path (dualW Tok.dual (bToks L Us a₀ r)) ⊗ Y
  | none, Y => (DaggerKaroubi.monoidalDagger d).adjoint (unitIn ((L.joinSetting Us).o_proj a₀)) ▷ Y
  | some _, _ => 𝟙 _

/-- The left bridge map at an object fixed by the unit is unitary. -/
theorem bLeft_unitary (a₀ : Fin Us.m) : ∀ (r : Option (Others L Us a₀)) (Y : TargetRanges d),
    lact (unitK d (Us.o (bunit L Us a₀ r))) Y = 𝟙 Y →
      IsUnitary (DaggerKaroubi.monoidalDagger d) (bLeft L Us a₀ r Y)
  | none, _, hY => unitOut_whiskerRight_unitary _ hY
  | some _, _, _ => isUnitary_id_ranges _

/-- **The bridge read as its cut path** behind an object supported on the right by the unit of the bridge. -/
def bRight (a₀ : Fin Us.m) : ∀ (r : Option (Others L Us a₀)) (Y : TargetRanges d),
    Y ⊗ bDb L Us a₀ r ⟶ Y ⊗ (L.joinSetting Us).path (bToks L Us a₀ r)
  | none, Y => Y ◁ (DaggerKaroubi.monoidalDagger d).adjoint (unitIn ((L.joinSetting Us).o_proj a₀))
  | some _, _ => 𝟙 _

/-- The right bridge map at an object fixed by the unit is unitary. -/
theorem bRight_unitary (a₀ : Fin Us.m) : ∀ (r : Option (Others L Us a₀)) (Y : TargetRanges d),
    ract (unitK d (Us.o (bunit L Us a₀ r))) Y = 𝟙 Y →
      IsUnitary (DaggerKaroubi.monoidalDagger d) (bRight L Us a₀ r Y)
  | none, _, hY => unitOut_whiskerLeft_unitary _ hY
  | some _, _, _ => isUnitary_id_ranges _

/-- A path bridge is its cut path behind every object. -/
theorem bRight_unitary_of_ne (a₀ : Fin Us.m) : ∀ (r : Option (Others L Us a₀)), r ≠ none → ∀ Y : TargetRanges d,
    IsUnitary (DaggerKaroubi.monoidalDagger d) (bRight L Us a₀ r Y)
  | none, h, _ => absurd rfl h
  | some _, _, _ => isUnitary_id_ranges _

end Bridges

/-! ### The bridges of all simple units -/

section All

variable {hL hR : ℕ} (L : LetterData d hL hR) (Us : UnitSplit d) (τ : d.toComplexDagger.RowState (𝟙_ C))
  (org : Fin Us.m → Fin Us.m) (horg : ∀ a, (fullGraph L Us).Reachable a (org a)) (hfix : ∀ a, org (org a) = org a)

/-- **The cut path of the bridge of a simple unit** to its chosen unit (Section 44): empty at a chosen unit, the cut
path `bpath` of `compBridges` otherwise. -/
def brToks (i : Fin Us.m) : List (Tok Us.m L.Γ) := bToks L Us (org i) (relIdx L Us org horg i)

/-- The bridge tokens of a unit are the bridge tokens from its chosen unit at its position. -/
theorem brToks_eq (i : Fin Us.m) : brToks L Us org horg i = bToks L Us (org i) (relIdx L Us org horg i) := rfl

/-- **A cut letter read between the bridges at its two ends** (Section 44, `L(X) = D'_i X D_j`): the dual bridge of
`i`, the cut letter `o_i U_u o_k`, the bridge of `k`. -/
def cutToks (i : Fin Us.m) (u : Bool) (k : Fin Us.m) : List (Tok Us.m L.Γ) :=
  dualW Tok.dual (brToks L Us org horg i) ++ .ltr i u k :: brToks L Us org horg k

/-- **The unit path at a simple unit read between its bridges** (Section 44): `D'_i D_i`. -/
def unitToks (i : Fin Us.m) : List (Tok Us.m L.Γ) :=
  dualW Tok.dual (brToks L Us org horg i) ++ brToks L Us org horg i

/-- The bridge tokens of unit `i` fit the join setting from `i` to its origin. -/
theorem brToks_fits (i : Fin Us.m) : (L.joinSetting Us).FitsFrom i (org i) (brToks L Us org horg i) := by
  rw [brToks_eq]
  have h := bToks_fits L Us (org i) (relIdx L Us org horg i)
  rwa [bunit_relIdx] at h

/-- The bridge tokens of every unit are nonzero. -/
theorem brToks_nz (i : Fin Us.m) : ∀ t ∈ brToks L Us org horg i, (L.joinSetting Us).NZ t := by
  rw [brToks_eq]
  exact bToks_nz L Us (org i) (relIdx L Us org horg i)

/-- There are fewer bridge tokens of a unit than units. -/
theorem brToks_length (i : Fin Us.m) : (brToks L Us org horg i).length < Us.m := by
  rw [brToks_eq]
  exact bToks_length L Us (org i) (relIdx L Us org horg i)

/-- The dual bridge tokens of a unit fit from its chosen unit to it. -/
theorem brToks_dual_fits (i : Fin Us.m) :
    (L.joinSetting Us).FitsFrom (org i) i (dualW Tok.dual (brToks L Us org horg i)) :=
  CutSetting.fits_dualW (S := L.joinSetting Us) _ (brToks_fits L Us org horg i)

/-- The dual bridge tokens of every unit are nonzero. -/
theorem brToks_dual_nz (i : Fin Us.m) : ∀ t ∈ dualW Tok.dual (brToks L Us org horg i), (L.joinSetting Us).NZ t := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ht)
  exact (L.joinSetting Us).nz_dual (L.joinDuals Us) (brToks_nz L Us org horg i s hs)

/-- A chosen unit has no relative position. -/
theorem relIdx_eq_none {i : Fin Us.m} (h : org i = i) : relIdx L Us org horg i = none := by
  unfold relIdx
  split_ifs with h'
  · rfl
  · exact absurd h.symm h'

/-- A unit that is not chosen has a relative position. -/
theorem relIdx_ne_none {i : Fin Us.m} (h : org i ≠ i) : relIdx L Us org horg i ≠ none := by
  unfold relIdx
  split_ifs with h'
  · exact absurd h'.symm h
  · exact Option.some_ne_none _

/-- A chosen unit has no bridge tokens. -/
theorem brToks_eq_nil {i : Fin Us.m} (h : org i = i) : brToks L Us org horg i = [] := by
  rw [brToks_eq, relIdx_eq_none L Us org horg h]
  rfl

/-! ### Facts of the paths -/

/-- **The two ends of a nonzero cut letter have one chosen unit** (Section 44: the components join the simple units by
the nonzero corners), for a chosen unit constant on the components. -/
theorem cutToks_org (hcomp : ∀ a b, (fullGraph L Us).Reachable a b → org a = org b) {i : Fin Us.m} {u : Bool}
    {k : Fin Us.m} (h : (L.joinSetting Us).NZ (.ltr i u k)) : org k = org i := by
  by_cases hik : i = k
  · rw [hik]
  · exact (hcomp i k (SimpleGraph.Adj.reachable ⟨hik, .ltr i u k, rfl, rfl, h⟩)).symm

/-- **The path of a nonzero cut letter fits from the chosen unit to itself** (Section 44, over the chosen origins). -/
theorem cutToks_fits (hcomp : ∀ a b, (fullGraph L Us).Reachable a b → org a = org b) {i : Fin Us.m} {u : Bool}
    {k : Fin Us.m} (h : (L.joinSetting Us).NZ (.ltr i u k)) :
    (L.joinSetting Us).FitsFrom (org i) (org i) (cutToks L Us org horg i u k) := by
  have hk : org k = org i := cutToks_org L Us org hcomp h
  refine ((L.joinSetting Us).fits_append _ _).2 ⟨i, brToks_dual_fits L Us org horg i, rfl, L.join_ok Us _, ?_⟩
  rw [← hk]
  exact brToks_fits L Us org horg k

/-- **The path of a nonzero cut letter consists of nonzero occurrences** (Section 44: the bridges are cut paths through
nonzero corners, and the duals of nonzero occurrences are nonzero; such paths are nonzero by Theorem 44.3). -/
theorem cutToks_nz {i : Fin Us.m} {u : Bool} {k : Fin Us.m} (h : (L.joinSetting Us).NZ (.ltr i u k)) :
    ∀ t ∈ cutToks L Us org horg i u k, (L.joinSetting Us).NZ t := by
  intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · exact brToks_dual_nz L Us org horg i t ht
  · rcases List.mem_cons.1 ht with rfl | ht
    · exact h
    · exact brToks_nz L Us org horg k t ht

/-- **The path of a cut letter has length at most `2m − 1`** (Section 44: bridges of length at most `m − 1` on both
sides of one letter). -/
theorem cutToks_length (i : Fin Us.m) (u : Bool) (k : Fin Us.m) :
    (cutToks L Us org horg i u k).length ≤ 2 * Us.m - 1 := by
  have hi := brToks_length L Us org horg i
  have hk := brToks_length L Us org horg k
  simp only [cutToks, List.length_append, List.length_cons, length_dualW]
  omega

/-- **The unit path read between the bridges fits from the chosen unit to itself.** -/
theorem unitToks_fits (i : Fin Us.m) : (L.joinSetting Us).FitsFrom (org i) (org i) (unitToks L Us org horg i) :=
  ((L.joinSetting Us).fits_append _ _).2 ⟨i, brToks_dual_fits L Us org horg i, brToks_fits L Us org horg i⟩

/-- Every unit token of unit `i` is nonzero in the join setting. -/
theorem unitToks_nz (i : Fin Us.m) : ∀ t ∈ unitToks L Us org horg i, (L.joinSetting Us).NZ t := by
  intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · exact brToks_dual_nz L Us org horg i t ht
  · exact brToks_nz L Us org horg i t ht

/-- The unit token list of unit `i` has length at most `2m - 1`. -/
theorem unitToks_length (i : Fin Us.m) : (unitToks L Us org horg i).length ≤ 2 * Us.m - 1 := by
  have hi := brToks_length L Us org horg i
  simp only [unitToks, List.length_append, length_dualW]
  omega

/-- A unit that is its own origin has no unit tokens. -/
theorem unitToks_eq_nil {i : Fin Us.m} (h : org i = i) : unitToks L Us org horg i = [] := by
  rw [unitToks, brToks_eq_nil L Us org horg h]
  rfl

/-! ### The re-presentation of a cut letter -/

/-- The dual bridge of a simple unit has right support at the unit. -/
theorem allDb'_ract (i : Fin Us.m) :
    ract (unitK d (Us.o i)) ((allBridges L Us τ org horg hfix).Db' i) = 𝟙 _ := by
  have h := bDb'_ract L Us (org i) (relIdx L Us org horg i)
  rw [bunit_relIdx] at h
  exact h

/-- The bridge of a simple unit has left support at the unit. -/
theorem allDb_lact (i : Fin Us.m) :
    lact (unitK d (Us.o i)) ((allBridges L Us τ org horg hfix).Db i) = 𝟙 _ := by
  have h := bDb_lact L Us (org i) (relIdx L Us org horg i)
  rw [bunit_relIdx] at h
  exact h

/-- The map of the re-presentation of a cut letter: the unitor of the letter, the cut projection absorbed by the
supports of the bridges, the bridges as cut paths, the reassociation along the word. -/
def cutRepMap (i : Fin Us.m) (u : Bool) (k : Fin Us.m) :
    (allBridges L Us τ org horg hfix).Db' i ⊗ ((incl d (L.U u) ⊗ 𝟙_ _) ⊗ (allBridges L Us τ org horg hfix).Db k) ⟶
      (L.joinSetting Us).path (cutToks L Us org horg i u k) :=
  (allBridges L Us τ org horg hfix).Db' i ◁ ((ρ_ (incl d (L.U u))).hom ▷ (allBridges L Us τ org horg hfix).Db k) ≫
    (allBridges L Us τ org horg hfix).Db' i ◁ ((DaggerKaroubi.monoidalDagger d).adjoint
      (cutIncl ((L.joinSetting Us).o_proj i) ((L.joinSetting Us).o_proj k) (L.U u)) ▷
        (allBridges L Us τ org horg hfix).Db k) ≫
    bLeft L Us (org i) (relIdx L Us org horg i)
      ((L.joinSetting Us).obj (.ltr i u k) ⊗ (allBridges L Us τ org horg hfix).Db k) ≫
    (L.joinSetting Us).path (dualW Tok.dual (brToks L Us org horg i)) ◁
      bRight L Us (org k) (relIdx L Us org horg k) ((L.joinSetting Us).obj (.ltr i u k)) ≫
    (DaggerKaroubi.monoidalDagger d).adjoint (listObjAppend (L.joinSetting Us).obj
      (dualW Tok.dual (brToks L Us org horg i)) (.ltr i u k :: brToks L Us org horg k))

/-- The representation map of every cut letter is unitary. -/
theorem cutRepMap_unitary (i : Fin Us.m) (u : Bool) (k : Fin Us.m) :
    IsUnitary (DaggerKaroubi.monoidalDagger d) (cutRepMap L Us τ org horg hfix i u k) := by
  unfold cutRepMap
  have hl : lact (unitK d (Us.o i)) ((L.joinSetting Us).obj (.ltr i u k)) = 𝟙 _ :=
    (L.joinSetting Us).obj_lact (.ltr i u k)
  have hr : ract (unitK d (Us.o k)) ((L.joinSetting Us).obj (.ltr i u k)) = 𝟙 _ :=
    (L.joinSetting Us).obj_ract (.ltr i u k)
  refine LetterPassages.isUnitary_comp (LetterPassages.isUnitary_whiskerLeft _
    (LetterPassages.isUnitary_whiskerRight (LetterPassages.isUnitary_rightUnitor_hom _) _)) ?_
  refine LetterPassages.isUnitary_comp (cutAbsorb_unitary _ _ (allDb'_ract L Us τ org horg hfix i)
    (allDb_lact L Us τ org horg hfix k) _) ?_
  refine LetterPassages.isUnitary_comp (bLeft_unitary L Us (org i) (relIdx L Us org horg i) _ ?_) ?_
  · rw [bunit_relIdx, lact_tensor, hl, id_whiskerRight]
  refine LetterPassages.isUnitary_comp (LetterPassages.isUnitary_whiskerLeft _
    (bRight_unitary L Us (org k) (relIdx L Us org horg k) _ ?_)) ?_
  · rw [bunit_relIdx]
    exact hr
  exact isUnitary_adjoint_ranges (listObjAppend_unitary _ _ _)

/-- **A cut letter read between the bridges is its cut path** (Section 44, `L(X) = D'_i X D_j` for a cut letter `X`;
Section 44, the bridges specify the supports): `D'_i (U ⊗ 1) D_k ≅ path (cutToks i u k)`, for every cut letter. -/
def cutRepIso (i : Fin Us.m) (u : Bool) (k : Fin Us.m) :
    (allBridges L Us τ org horg hfix).Db' i ⊗ ((incl d (L.U u) ⊗ 𝟙_ _) ⊗ (allBridges L Us τ org horg hfix).Db k) ≅
      (L.joinSetting Us).path (cutToks L Us org horg i u k) :=
  rangeIsoOfUnitary _ (cutRepMap_unitary L Us τ org horg hfix i u k)

/-- **The re-presentation of a cut letter is unitary.** -/
theorem cutRepIso_unitary (i : Fin Us.m) (u : Bool) (k : Fin Us.m) :
    (DaggerKaroubi.monoidalDagger d).adjoint (cutRepIso L Us τ org horg hfix i u k).hom =
      (cutRepIso L Us τ org horg hfix i u k).inv := rfl

/-- **A zero cut letter read between the bridges is a zero object.** -/
theorem cutRep_zero {i : Fin Us.m} {u : Bool} {k : Fin Us.m} (h : ¬ (L.joinSetting Us).NZ (.ltr i u k)) :
    𝟙 ((allBridges L Us τ org horg hfix).Db' i ⊗ ((incl d (L.U u) ⊗ 𝟙_ _) ⊗
      (allBridges L Us τ org horg hfix).Db k)) = 0 := by
  have h0 : 𝟙 ((L.joinSetting Us).path (cutToks L Us org horg i u k)) = 0 :=
    (L.joinSetting Us).path_zero_of_mem _ (List.mem_append_right _ List.mem_cons_self) h
  calc 𝟙 _ = (cutRepIso L Us τ org horg hfix i u k).hom ≫ 𝟙 _ ≫ (cutRepIso L Us τ org horg hfix i u k).inv := by
        rw [Category.id_comp, Iso.hom_inv_id]
    _ = 0 := by rw [h0, Limits.zero_comp, Limits.comp_zero]

/-! ### The unit paths -/

/-- At a chosen unit the bridge is the range of its simple unit. -/
theorem allDb_eq_unit {i : Fin Us.m} (h : org i = i) :
    (allBridges L Us τ org horg hfix).Db i = unitObj ((L.joinSetting Us).o_proj i) := by
  show bDb L Us (org i) (relIdx L Us org horg i) = _
  rw [relIdx_eq_none L Us org horg h]
  show unitObj ((L.joinSetting Us).o_proj (org i)) = _
  rw [h]

/-- At a chosen unit the dual bridge is the range of its simple unit. -/
theorem allDb'_eq_unit {i : Fin Us.m} (h : org i = i) :
    (allBridges L Us τ org horg hfix).Db' i = unitObj ((L.joinSetting Us).o_proj i) := by
  show bDb' L Us (org i) (relIdx L Us org horg i) = _
  rw [relIdx_eq_none L Us org horg h]
  show unitObj ((L.joinSetting Us).o_proj (org i)) = _
  rw [h]

/-- The range of a simple unit around the empty word is the range. -/
def unitTriple (a : Fin Us.m) :
    unitObj ((L.joinSetting Us).o_proj a) ⊗ (𝟙_ _ ⊗ unitObj ((L.joinSetting Us).o_proj a)) ⟶
      unitObj ((L.joinSetting Us).o_proj a) :=
  unitObj ((L.joinSetting Us).o_proj a) ◁ (λ_ _).hom ≫
    (DaggerKaroubi.monoidalDagger d).adjoint (unitIn ((L.joinSetting Us).o_proj a)) ▷ _ ≫ (λ_ _).hom

/-- The triple map at every unit is unitary. -/
theorem unitTriple_unitary (a : Fin Us.m) : IsUnitary (DaggerKaroubi.monoidalDagger d) (unitTriple L Us a) :=
  LetterPassages.isUnitary_comp (LetterPassages.isUnitary_whiskerLeft _ (LetterPassages.isUnitary_leftUnitor_hom _))
    (LetterPassages.isUnitary_comp (unitOut_whiskerRight_unitary _ ((L.joinSetting Us).unitObj_lact a))
      (LetterPassages.isUnitary_leftUnitor_hom _))

/-- At a chosen unit the bridge objects are the unit objects of its projection. -/
theorem unitRep_obj_eq {i : Fin Us.m} (h : org i = i) :
    (allBridges L Us τ org horg hfix).Db' i ⊗ (𝟙_ _ ⊗ (allBridges L Us τ org horg hfix).Db i) =
      unitObj ((L.joinSetting Us).o_proj i) ⊗ (𝟙_ _ ⊗ unitObj ((L.joinSetting Us).o_proj i)) := by
  rw [allDb'_eq_unit L Us τ org horg hfix h, allDb_eq_unit L Us τ org horg hfix h]

/-- **The unit path at a chosen unit is the range of its simple unit** (Section 44: an empty path at `i` is
`e_i K`, and a unit path has length zero and specifies its unit). -/
def unitRepIso (i : Fin Us.m) (h : org i = i) :
    (allBridges L Us τ org horg hfix).Db' i ⊗ (𝟙_ _ ⊗ (allBridges L Us τ org horg hfix).Db i) ≅
      unitObj ((L.joinSetting Us).o_proj i) :=
  rangeIsoOfUnitary (eqToHom (unitRep_obj_eq L Us τ org horg hfix h) ≫ unitTriple L Us i)
    (LetterPassages.isUnitary_comp (isUnitary_eqToHom_ranges _) (unitTriple_unitary L Us i))

/-- The representing isomorphism of a unit that is its own origin is unitary. -/
theorem unitRepIso_unitary (i : Fin Us.m) (h : org i = i) :
    (DaggerKaroubi.monoidalDagger d).adjoint (unitRepIso L Us τ org horg hfix i h).hom =
      (unitRepIso L Us τ org horg hfix i h).inv := rfl

/-- The map of the re-presentation of the unit path at a unit: the dual bridge and the bridge as cut paths, the
reassociation along the word. -/
def unitPathMap (i : Fin Us.m) :
    (allBridges L Us τ org horg hfix).Db' i ⊗ (𝟙_ _ ⊗ (allBridges L Us τ org horg hfix).Db i) ⟶
      (L.joinSetting Us).path (unitToks L Us org horg i) :=
  bLeft L Us (org i) (relIdx L Us org horg i) (𝟙_ _ ⊗ (allBridges L Us τ org horg hfix).Db i) ≫
    (L.joinSetting Us).path (dualW Tok.dual (brToks L Us org horg i)) ◁ (λ_ _).hom ≫
    bRight L Us (org i) (relIdx L Us org horg i) ((L.joinSetting Us).path (dualW Tok.dual (brToks L Us org horg i))) ≫
    (DaggerKaroubi.monoidalDagger d).adjoint (listObjAppend (L.joinSetting Us).obj
      (dualW Tok.dual (brToks L Us org horg i)) (brToks L Us org horg i))

/-- The path map of a unit that is not chosen is unitary. -/
theorem unitPathMap_unitary {i : Fin Us.m} (h : org i ≠ i) :
    IsUnitary (DaggerKaroubi.monoidalDagger d) (unitPathMap L Us τ org horg hfix i) := by
  unfold unitPathMap
  refine LetterPassages.isUnitary_comp (bLeft_unitary L Us (org i) (relIdx L Us org horg i) _ ?_) ?_
  · rw [bunit_relIdx]
    exact lact_unit_tensor_of (allDb_lact L Us τ org horg hfix i)
  refine LetterPassages.isUnitary_comp (LetterPassages.isUnitary_whiskerLeft _
    (LetterPassages.isUnitary_leftUnitor_hom _)) ?_
  refine LetterPassages.isUnitary_comp
    (bRight_unitary_of_ne L Us (org i) (relIdx L Us org horg i) (relIdx_ne_none L Us org horg h) _) ?_
  exact isUnitary_adjoint_ranges (listObjAppend_unitary _ _ _)

/-- **The unit path at a unit other than its chosen unit is its cut path** `D'_i D_i` (Section 44, `L(X) = D'_i X D_j`
for a unit path `X`). -/
def unitPathIso (i : Fin Us.m) (h : org i ≠ i) :
    (allBridges L Us τ org horg hfix).Db' i ⊗ (𝟙_ _ ⊗ (allBridges L Us τ org horg hfix).Db i) ≅
      (L.joinSetting Us).path (unitToks L Us org horg i) :=
  rangeIsoOfUnitary _ (unitPathMap_unitary L Us τ org horg hfix h)

/-- The path isomorphism of a unit that is not its own origin is unitary. -/
theorem unitPathIso_unitary (i : Fin Us.m) (h : org i ≠ i) :
    (DaggerKaroubi.monoidalDagger d).adjoint (unitPathIso L Us τ org horg hfix i h).hom =
      (unitPathIso L Us τ org horg hfix i h).inv := rfl

end All

end SymPlGH.Decision.Compile.Bal.OddCol
