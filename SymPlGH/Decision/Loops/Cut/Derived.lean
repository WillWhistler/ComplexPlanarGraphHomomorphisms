module

public import SymPlGH.Decision.Loops.Cut.Loop

/-!
# Corners and links from the witnesses and bridges (Section 44)

Section 44: each edge has at least one nonzero corner with the prescribed vertices, and
any two units in a class are connected by a nonzero chain path of length at most `k - 1`. With nonzero simple
units both follow from the facts of `CutFacts`: the witness of the free pair `[x, x⁻¹]` (Section 44: for a free
cancellation any corner realizing the edge and its dual with the appropriate cup serves) contains its unit, so its
corner realizing `x` is nonzero (`CutFacts.corner`); a bridge carries the cup of its unit, so it is nonzero and
fits between the two units (`CutFacts.link`). Hence the loop-letter facts reduce to the two cups of fitting paths
(`LoopLetterFacts.ofCutFacts`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {g : LoopGraph}

namespace CutSetting

variable (S : CutSetting g d)

/-- Every token of a fitting word is admissible. -/
theorem fits_ok : ∀ {a b : Fin S.m} (X : List (Tok S.m S.Γ)), S.FitsFrom a b X → ∀ t ∈ X, S.ok t
  | _, _, [], _, t, ht => absurd ht (List.not_mem_nil)
  | _, _, s :: X, ⟨_, hok, hX⟩, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hok
    · exact fits_ok X hX t ht

/-- A cut path containing a zero occurrence is a zero object. -/
theorem path_zero_of_mem : ∀ (X : List (Tok S.m S.Γ)) {t : Tok S.m S.Γ}, t ∈ X → ¬ S.NZ t → 𝟙 (S.path X) = 0
  | [], t, ht, _ => absurd ht (List.not_mem_nil)
  | s :: X, t, ht, hz => by
    show 𝟙 (S.obj s ⊗ S.path X) = 0
    rcases List.mem_cons.1 ht with rfl | ht
    · exact tensor_id_zero_left (not_not.1 hz)
    · exact tensor_id_zero_right (path_zero_of_mem X ht hz)

/-- The range of a simple unit is fixed by its actions. -/
theorem unitObj_lact (a : Fin S.m) : lact (unitK d (S.o a)) (unitObj (S.o_proj a)) = 𝟙 _ := by
  apply lact_unitK_eq_id
  change S.o a ≫ lact (S.o a) (𝟙_ C) = S.o a
  rw [lact_unit, (S.o_proj a).idem]

/-- A map out of the range of `o_a` into an object fixed by the left action of `o_b` vanishes for `a ≠ b`. -/
theorem map_unitObj_zero {a b : Fin S.m} (hab : a ≠ b) {T : TargetRanges d} (hT : lact (unitK d (S.o b)) T = 𝟙 T)
    (f : unitObj (S.o_proj a) ⟶ T) : f = 0 := by
  have h1 : f = f ≫ lact (unitK d (S.o a)) T := by
    rw [← lact_natural, S.unitObj_lact, Category.id_comp]
  have h2 : f = f ≫ lact (unitK d (S.o b)) T := by rw [hT, Category.comp_id]
  rw [h1, h2, Category.assoc, lact_comp, unitK_comp, S.o_orth b a (Ne.symm hab), unitK_zero]
  simp [lact]

/-- An isometry out of the range of a nonzero simple unit is nonzero. -/
theorem iso_ne_zero {a : Fin S.m} (ha : S.o a ≠ 0) {T : TargetRanges d} {f : unitObj (S.o_proj a) ⟶ T}
    (hf : IsIsometry (DaggerKaroubi.monoidalDagger d) f) : 𝟙 T ≠ 0 := by
  intro h0
  have hf0 : f = 0 := by rw [← Category.comp_id f, h0, Limits.comp_zero]
  unfold IsIsometry at hf
  rw [hf0, Limits.zero_comp] at hf
  exact ha (congrArg und hf).symm

/-- An isometry out of the range of a nonzero simple unit `o_a` into an object fixed by the left action of
`o_c` forces `a = c`. -/
theorem eq_of_iso {a c : Fin S.m} (ha : S.o a ≠ 0) {T : TargetRanges d}
    (hT : lact (unitK d (S.o c)) T = 𝟙 T) {f : unitObj (S.o_proj a) ⟶ T}
    (hf : IsIsometry (DaggerKaroubi.monoidalDagger d) f) : a = c := by
  by_contra hne
  have hf0 := S.map_unitObj_zero hne hT f
  unfold IsIsometry at hf
  rw [hf0, Limits.zero_comp] at hf
  exact ha (congrArg und hf).symm

/-- The empty cut path followed by the range of `o_b` is fixed by the left action of `o_b`. -/
theorem lact_unit_tensor (b : Fin S.m) (Y : TargetRanges d) :
    lact (unitK d (S.o b)) (𝟙_ (TargetRanges d) ⊗ (unitObj (S.o_proj b) ⊗ Y)) = 𝟙 _ := by
  have e : lact (unitK d (S.o b)) (𝟙_ (TargetRanges d) ⊗ (unitObj (S.o_proj b) ⊗ Y)) =
      𝟙_ (TargetRanges d) ◁ lact (unitK d (S.o b)) (unitObj (S.o_proj b) ⊗ Y) := by
    rw [whiskerLeft_lact, ract_unit, lact_tensor, lact_unit]
  rw [e, lact_tensor, S.unitObj_lact, id_whiskerRight, MonoidalCategory.whiskerLeft_id]

end CutSetting

namespace CutFacts

variable {S : CutSetting g d} {k ℓ : ℕ}

/-- **A nonzero corner for every edge** (Section 44: the witness of a free cancellation is a corner
realizing the edge and its dual with the appropriate cup). -/
theorem corner (F : CutFacts S k ℓ) (o_ne : ∀ i, S.o i ≠ 0) (x : g.Letter) :
    ∃ t : Tok S.m S.Γ, S.lab t = some x ∧ S.ok t ∧ S.NZ t := by
  obtain ⟨b, Z, hZf, -, hZe, i, hi⟩ := F.wit [x, g.inv1 x] (Or.inr ⟨x, rfl⟩) (List.cons_ne_nil _ _)
  have hx : x ∈ edgeStr S.lab Z := by rw [hZe]; exact List.mem_cons_self
  obtain ⟨t, ht, hlt⟩ := List.mem_filterMap.1 hx
  refine ⟨t, hlt, S.fits_ok Z hZf t ht, fun hz => ?_⟩
  exact S.iso_ne_zero (o_ne b) hi (S.path_zero_of_mem Z ht fun h => h hz)

/-- **A nonzero fitting chain path between two units of a class** (Section 44). -/
theorem link (F : CutFacts S k ℓ) (o_ne : ∀ i, S.o i ≠ 0) (a b : Fin S.m) (h : S.cls a = S.cls b) :
    ∃ B : List (Tok S.m S.Γ), (∀ t ∈ B, S.lab t = none) ∧ B.length ≤ k - 1 ∧ S.FitsFrom a b B ∧
      ∀ t ∈ B, S.NZ t := by
  obtain ⟨B, hBc, hBl, cup, hcup⟩ := F.bridge a b h
  have hT := S.iso_ne_zero (o_ne a) hcup
  -- the path is nonzero
  have hB : 𝟙 (S.path B) ≠ 0 := fun h0 => hT (tensor_id_zero_left h0)
  have hnz : ∀ t ∈ B, S.NZ t := fun t ht hz => hB (S.path_zero_of_mem B ht fun h => h hz)
  refine ⟨B, hBc, hBl, ?_, hnz⟩
  have hfit : ∃ a' b', S.FitsFrom a' b' B := by
    by_contra hne
    exact hB (S.path_zero F.vanW F.vanC B hne)
  obtain ⟨a', b', hf⟩ := hfit
  cases B with
  | nil =>
    -- the target is fixed by the left action of `o_b`
    exact S.eq_of_iso (o_ne a) (S.lact_unit_tensor b _) hcup
  | cons t B' =>
    have hlt : t.lu = a' := hf.1
    -- the target is fixed by the left action of the left unit of the path
    have hTa : lact (unitK d (S.o t.lu))
        (S.path (t :: B') ⊗ (unitObj (S.o_proj b) ⊗ S.path (dualW Tok.dual (t :: B')))) = 𝟙 _ := by
      rw [lact_tensor, S.path_cons_lact, id_whiskerRight]
    have haa : a = a' := by rw [← hlt]; exact S.eq_of_iso (o_ne a) hTa hcup
    -- the right unit of the path is `b`, or the target is zero
    have hbb : b' = b := by
      by_contra hne
      apply hT
      refine tensor_id_zero (a := S.o b') (b := S.o b) (S.path_ract (t :: B') hf (List.cons_ne_nil _ _)) ?_
        (S.o_orth b' b hne)
      rw [lact_tensor, S.unitObj_lact, id_whiskerRight]
    rw [haa, ← hbb]
    exact hf

end CutFacts

/-- **The loop-letter facts from the facts of Theorem 44.3** with nonzero simple units: only the two cups of
fitting paths remain (Section 44: any genuine cups in `C` serve, and their two Grams are positive scalars on
`o`). -/
theorem LoopLetterFacts.ofCutFacts {S : CutSetting g d} {k ℓ : ℕ} (F : CutFacts S k ℓ) (o_ne : ∀ i, S.o i ≠ 0)
    (cups : ∀ (a : Fin S.m) (X : List (Tok S.m S.Γ)), S.FitsFrom a a X → X ≠ [] → (∀ t ∈ X, S.NZ t) →
      Nonempty (S.PathCups a X)) : LoopLetterFacts S k where
  corner := F.corner o_ne
  link := F.link o_ne
  cups := cups

end SymPlGH.Decision.Loops.Cut
