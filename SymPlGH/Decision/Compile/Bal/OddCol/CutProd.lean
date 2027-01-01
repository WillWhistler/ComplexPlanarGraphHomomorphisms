module

public import SymPlGH.Decision.Compile.Bal.OddCol.CutRep
public import SymPlGH.Decision.Compile.Bal.Graded.CutIdx

/-!
# The products of the cut letters along a word as cut paths

Section 44 (for a nonempty path, `P(X)` is the product of the `L`'s on its individual letters, and on an empty
path `P = L`; on the path `X` with outer cuts `i,j` the label of `P(X)` is `τ_i^{-1}[X]τ_j`, since all
interior bridge pairs cancel freely, also when an empty path is inserted), at the letters `W`, `Wᵛ` of the odd
column with the bridges of all simple units (`cutBr`).

The product `P(X)` of the objects `L` of the cut letters along a word with listed end and inner indices
(`GradRd.PwI`) embeds isometrically in the cut path of the concatenated paths of its cut letters (`toksAlong`, the
path `D'_{i₀} X₁ D_{i₁} D'_{i₁} X₂ ⋯`): each cut letter by its re-presentation (`cutRepIso`), a unit path at a chosen
unit by the range of its simple unit included in the unit (`unitRepIso`), a unit path at another unit by its cut path
(`unitPathIso`), a zero object by zero; the products are reassociated along the word (`prodIsom`). When every cut
letter is nonzero the path fits from the chosen unit of the left end to itself through nonzero occurrences, with at
most `2m − 1` occurrences per cut letter (`toksAlong_fits`); otherwise the product is a zero object
(`cutProd_zero`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Compile.Bal.Graded

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### Isometries of ranges -/

/-- A transport along an equality of ranges is an isometry. -/
theorem isIsometry_eqToHom_ranges {X Y : TargetRanges d} (h : X = Y) :
    IsIsometry (DaggerKaroubi.monoidalDagger d) (eqToHom h) :=
  (isUnitary_eqToHom_ranges h).1

/-- The tensor product of two isometries of ranges is an isometry. -/
theorem isIsometry_tensorHom_ranges {X X' Y Y' : TargetRanges d} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : IsIsometry (DaggerKaroubi.monoidalDagger d) f) (hg : IsIsometry (DaggerKaroubi.monoidalDagger d) g) :
    IsIsometry (DaggerKaroubi.monoidalDagger d) (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact IsIsometry.comp (IsIsometry.whiskerRight hf _) (IsIsometry.whiskerLeft _ hg)

/-- An isomorphism of ranges whose adjoint is its inverse is an isometry. -/
theorem isIsometry_hom_ranges {X Y : TargetRanges d} (e : X ≅ Y)
    (he : (DaggerKaroubi.monoidalDagger d).adjoint e.hom = e.inv) :
    IsIsometry (DaggerKaroubi.monoidalDagger d) e.hom := by
  unfold IsIsometry
  rw [he, e.hom_inv_id]

/-- The adjoint of the inclusion of the unit into the range of `o` is an isometry. -/
theorem isIsometry_unitOut {o : 𝟙_ C ⟶ 𝟙_ C} (ho : UnitProj d o) :
    IsIsometry (DaggerKaroubi.monoidalDagger d) ((DaggerKaroubi.monoidalDagger d).adjoint (unitIn ho)) := by
  unfold IsIsometry
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_adjoint]
  exact CutSetting.unitIn_adj_comp ho

/-! ### The cut letters of the odd column -/

section Prod

variable {hL hR : ℕ} (L : LetterData d hL hR) (Us : UnitSplit d) (τ : d.toComplexDagger.RowState (𝟙_ C))
  (org : Fin Us.m → Fin Us.m) (horg : ∀ a, (fullGraph L Us).Reachable a (org a)) (hfix : ∀ a, org (org a) = org a)

/-- **The letters of the cut letters of the odd column**: the identity range of `U (!b)` at the letter `b`. -/
def cutDo : Bool → TargetRanges d := fun b => incl d (L.U (!b))

/-- **The bridges of all simple units as bridges of the letters of the odd column** (Section 44). -/
def cutBr : Bridges (DaggerKaroubi.monoidalDagger d) (Empty.elim : Empty → TargetRanges d) (cutDo L) :=
  ofUnitBridges (Empty.elim : Empty → TargetRanges d) (cutDo L) (allBridges L Us τ org horg hfix)

/-- **The cut path of a cut letter of the corner** (Section 44, `L(X) = D'_i X D_j` for a cut letter `X` or a unit
path). -/
def toksOf : Cut.CL (cutBr L Us τ org horg hfix) → List (Tok Us.m L.Γ)
  | .inl (.inl b, i, k) => cutToks L Us org horg i (!b) k
  | .inl (.inr e, _, _) => e.elim
  | .inr (i, _) => unitToks L Us org horg i

/-- **The cut path of the product of the cut letters along a word** with listed end and inner indices: the
concatenated cut paths of its cut letters. -/
def toksAlong (w : List (Bool ⊕ Empty)) (i k : Fin Us.m) (p : List (Fin Us.m)) : List (Tok Us.m L.Γ) :=
  (GradRd.cutLsI (cutBr L Us τ org horg hfix) w i k p).flatMap (toksOf L Us τ org horg hfix)

/-- **A nonzero cut letter of the corner**: a nonzero cut letter of `W` or `Wᵛ`, or a unit path with equal ends. -/
def NZc : Cut.CL (cutBr L Us τ org horg hfix) → Prop
  | .inl (.inl b, i, k) => (L.joinSetting Us).NZ (.ltr i (!b) k)
  | .inl (.inr e, _, _) => e.elim
  | .inr (i, k) => i = k

/-- The two end indices of a cut letter of the corner. -/
def clEnds : Cut.CL (cutBr L Us τ org horg hfix) → Fin Us.m × Fin Us.m
  | .inl (_, i, k) => (i, k)
  | .inr (i, k) => (i, k)

/-! ### One cut letter -/

/-- **A cut letter of the corner embeds isometrically in its cut path**: a cut letter by its re-presentation, a unit
path at a chosen unit by the range of its simple unit included in the unit, at another unit by its cut path, a unit
path with distinct ends (a zero object) by zero. -/
theorem letter_isom : ∀ c : Cut.CL (cutBr L Us τ org horg hfix),
    ∃ j : Cut.Lc (cutBr L Us τ org horg hfix) c ⟶ (L.joinSetting Us).path (toksOf L Us τ org horg hfix c),
      IsIsometry (DaggerKaroubi.monoidalDagger d) j
  | .inl (.inl b, i, k) => ⟨(cutRepIso L Us τ org horg hfix i (!b) k).hom,
      isIsometry_hom_ranges _ (cutRepIso_unitary L Us τ org horg hfix i (!b) k)⟩
  | .inl (.inr e, _, _) => e.elim
  | .inr (i, k) => by
    by_cases hik : i = k
    · subst hik
      by_cases ho : org i = i
      · have e : (L.joinSetting Us).path [] = (L.joinSetting Us).path (unitToks L Us org horg i) := by
          rw [unitToks_eq_nil L Us org horg ho]
        exact ⟨(unitRepIso L Us τ org horg hfix i ho).hom ≫
            (DaggerKaroubi.monoidalDagger d).adjoint (unitIn ((L.joinSetting Us).o_proj i)) ≫ eqToHom e,
          IsIsometry.comp (isIsometry_hom_ranges _ (unitRepIso_unitary L Us τ org horg hfix i ho))
            (IsIsometry.comp (isIsometry_unitOut _) (isIsometry_eqToHom_ranges e))⟩
      · exact ⟨(unitPathIso L Us τ org horg hfix i ho).hom,
          isIsometry_hom_ranges _ (unitPathIso_unitary L Us τ org horg hfix i ho)⟩
    · exact ⟨0, isIso_of_id_zero (Cut.Lo_nil_zero (cutBr L Us τ org horg hfix) hik) 0⟩

/-- Every cut letter embeds isometrically into the path of its tokens. -/
theorem letterIsom_nil (c : Cut.CL (cutBr L Us τ org horg hfix)) :
    ∃ j : Cut.Lc (cutBr L Us τ org horg hfix) c ⟶ (L.joinSetting Us).path (toksOf L Us τ org horg hfix c ++ []),
      IsIsometry (DaggerKaroubi.monoidalDagger d) j := by
  obtain ⟨j, hj⟩ := letter_isom L Us τ org horg hfix c
  have e : (L.joinSetting Us).path (toksOf L Us τ org horg hfix c) =
      (L.joinSetting Us).path (toksOf L Us τ org horg hfix c ++ []) := by rw [List.append_nil]
  exact ⟨j ≫ eqToHom e, IsIsometry.comp hj (isIsometry_eqToHom_ranges e)⟩

/-- **A zero cut letter of the corner is a zero object.** -/
theorem Lc_zero : ∀ c : Cut.CL (cutBr L Us τ org horg hfix), ¬ NZc L Us τ org horg hfix c →
    𝟙 (Cut.Lc (cutBr L Us τ org horg hfix) c) = 0
  | .inl (.inl _, _, _), h => cutRep_zero L Us τ org horg hfix h
  | .inl (.inr e, _, _), _ => e.elim
  | .inr _, h => Cut.Lo_nil_zero (cutBr L Us τ org horg hfix) h

/-- **The cut path of a nonzero cut letter fits from the chosen unit of its left end to itself** through nonzero
occurrences, and the chosen units of its two ends agree. -/
theorem toksOf_fits (hcomp : ∀ a b, (fullGraph L Us).Reachable a b → org a = org b) :
    ∀ c : Cut.CL (cutBr L Us τ org horg hfix), NZc L Us τ org horg hfix c →
      (L.joinSetting Us).FitsFrom (org (clEnds L Us τ org horg hfix c).1) (org (clEnds L Us τ org horg hfix c).1)
        (toksOf L Us τ org horg hfix c) ∧
      (∀ t ∈ toksOf L Us τ org horg hfix c, (L.joinSetting Us).NZ t) ∧
      org (clEnds L Us τ org horg hfix c).2 = org (clEnds L Us τ org horg hfix c).1
  | .inl (.inl _, _, _), h => ⟨cutToks_fits L Us org horg hcomp h, cutToks_nz L Us org horg h,
      cutToks_org L Us org hcomp h⟩
  | .inl (.inr e, _, _), _ => e.elim
  | .inr (i, _), h => by
    obtain rfl : i = _ := h
    exact ⟨unitToks_fits L Us org horg i, unitToks_nz L Us org horg i, rfl⟩

/-- The token list of every cut letter has length at most `2m - 1`, with `m` the number of units. -/
theorem toksOf_length : ∀ c : Cut.CL (cutBr L Us τ org horg hfix),
    (toksOf L Us τ org horg hfix c).length ≤ 2 * Us.m - 1
  | .inl (.inl b, i, k) => cutToks_length L Us org horg i (!b) k
  | .inl (.inr e, _, _) => e.elim
  | .inr (i, _) => unitToks_length L Us org horg i

/-! ### The products -/

/-- The tokens along a word of length at least two are the tokens of its first cut letter followed
    by the tokens along the rest. -/
theorem toksAlong_cons (x x' : Bool ⊕ Empty) (w : List (Bool ⊕ Empty)) (i k l : Fin Us.m) (p : List (Fin Us.m)) :
    toksAlong L Us τ org horg hfix (x :: x' :: w) i k (l :: p) =
      toksOf L Us τ org horg hfix (.inl (x, i, l)) ++ toksAlong L Us τ org horg hfix (x' :: w) l k p := by
  simp only [toksAlong, GradRd.cutLsI, List.flatMap_cons]

/-- **The product of the cut letters along a word embeds isometrically in the concatenated cut path** (Section 44,
`P(X)`; Section 44, the bridge pairs at the inner joins). -/
theorem prodIsom : ∀ (w : List (Bool ⊕ Empty)) (i k : Fin Us.m) (p : List (Fin Us.m)),
    ∃ j : real (Cut.Lc (cutBr L Us τ org horg hfix)) (GradRd.PwI (cutBr L Us τ org horg hfix) w i k p) ⟶
      (L.joinSetting Us).path (toksAlong L Us τ org horg hfix w i k p),
      IsIsometry (DaggerKaroubi.monoidalDagger d) j
  | [], i, k, _ => letterIsom_nil L Us τ org horg hfix (.inr (i, k))
  | [x], i, k, _ => letterIsom_nil L Us τ org horg hfix (.inl (x, i, k))
  | x :: _ :: _, i, k, [] => letterIsom_nil L Us τ org horg hfix (.inl (x, i, k))
  | x :: x' :: w, i, k, l :: p => by
    obtain ⟨j₁, h₁⟩ := letter_isom L Us τ org horg hfix (.inl (x, i, l))
    obtain ⟨j₂, h₂⟩ := prodIsom (x' :: w) l k p
    rw [toksAlong_cons]
    exact ⟨(j₁ ⊗ₘ j₂) ≫ (DaggerKaroubi.monoidalDagger d).adjoint (listObjAppend (L.joinSetting Us).obj _ _),
      IsIsometry.comp (isIsometry_tensorHom_ranges h₁ h₂) (listObjAppend_adj_iso _ _ _)⟩

/-- When the cut letters along a word are nonzero, their tokens fit, are nonzero and have bounded
    length. -/
theorem toksAlong_fits_aux (hcomp : ∀ a b, (fullGraph L Us).Reachable a b → org a = org b) :
    ∀ (w : List (Bool ⊕ Empty)) (i k : Fin Us.m) (p : List (Fin Us.m)),
      (∀ t ∈ GradRd.cutLsI (cutBr L Us τ org horg hfix) w i k p, NZc L Us τ org horg hfix t) →
      (L.joinSetting Us).FitsFrom (org i) (org i) (toksAlong L Us τ org horg hfix w i k p) ∧
      (∀ t ∈ toksAlong L Us τ org horg hfix w i k p, (L.joinSetting Us).NZ t) ∧
      (toksAlong L Us τ org horg hfix w i k p).length ≤
        (GradRd.cutLsI (cutBr L Us τ org horg hfix) w i k p).length * (2 * Us.m - 1)
  | w, i, k, p, h => by
    -- the cut letters of a product with a single cut letter
    have single : ∀ c : Cut.CL (cutBr L Us τ org horg hfix), (clEnds L Us τ org horg hfix c).1 = i →
        GradRd.cutLsI (cutBr L Us τ org horg hfix) w i k p = [c] →
        (L.joinSetting Us).FitsFrom (org i) (org i) (toksAlong L Us τ org horg hfix w i k p) ∧
        (∀ t ∈ toksAlong L Us τ org horg hfix w i k p, (L.joinSetting Us).NZ t) ∧
        (toksAlong L Us τ org horg hfix w i k p).length ≤
          (GradRd.cutLsI (cutBr L Us τ org horg hfix) w i k p).length * (2 * Us.m - 1) := by
      intro c hc hl
      have hn : NZc L Us τ org horg hfix c := h c (by rw [hl]; exact List.mem_singleton_self c)
      obtain ⟨hf, hz, -⟩ := toksOf_fits L Us τ org horg hfix hcomp c hn
      have ht : toksAlong L Us τ org horg hfix w i k p = toksOf L Us τ org horg hfix c := by
        rw [toksAlong, hl, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [ht, hl, ← hc]
      exact ⟨hf, hz, by simpa using toksOf_length L Us τ org horg hfix c⟩
    match w, p with
    | [], _ => exact single (.inr (i, k)) rfl rfl
    | [x], _ => exact single (.inl (x, i, k)) rfl rfl
    | x :: _ :: _, [] => exact single (.inl (x, i, k)) rfl rfl
    | x :: x' :: w, l :: p =>
      have hc : NZc L Us τ org horg hfix (.inl (x, i, l)) := h _ List.mem_cons_self
      obtain ⟨hf, hz, hlr⟩ := toksOf_fits L Us τ org horg hfix hcomp (.inl (x, i, l)) hc
      obtain ⟨hf', hz', hlen'⟩ := toksAlong_fits_aux hcomp (x' :: w) l k p
        (fun t ht => h t (List.mem_cons_of_mem _ ht))
      have hlr' : org l = org i := hlr
      rw [hlr'] at hf'
      rw [toksAlong_cons]
      refine ⟨((L.joinSetting Us).fits_append _ _).2 ⟨org i, hf, hf'⟩, ?_, ?_⟩
      · intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · exact hz t ht
        · exact hz' t ht
      · have hl1 := toksOf_length L Us τ org horg hfix (.inl (x, i, l))
        have e : (2 * Us.m - 1) + (GradRd.cutLsI (cutBr L Us τ org horg hfix) (x' :: w) l k p).length *
            (2 * Us.m - 1) = (GradRd.cutLsI (cutBr L Us τ org horg hfix) (x :: x' :: w) i k (l :: p)).length *
              (2 * Us.m - 1) := by
          show _ = ((GradRd.cutLsI (cutBr L Us τ org horg hfix) (x' :: w) l k p).length + 1) * (2 * Us.m - 1)
          generalize 2 * Us.m - 1 = M
          ring
        rw [List.length_append]
        exact (Nat.add_le_add hl1 hlen').trans e.le

/-- **The cut path of a product of nonzero cut letters fits from the chosen unit of its left end to itself**
through nonzero occurrences, with at most `2m − 1` occurrences per cut letter (Section 44). -/
theorem toksAlong_fits (hcomp : ∀ a b, (fullGraph L Us).Reachable a b → org a = org b)
    {w : List (Bool ⊕ Empty)} {i k : Fin Us.m} {p : List (Fin Us.m)}
    (h : ∀ t ∈ GradRd.cutLsI (cutBr L Us τ org horg hfix) w i k p, NZc L Us τ org horg hfix t) :
    (L.joinSetting Us).FitsFrom (org i) (org i) (toksAlong L Us τ org horg hfix w i k p) ∧
      (∀ t ∈ toksAlong L Us τ org horg hfix w i k p, (L.joinSetting Us).NZ t) ∧
      (toksAlong L Us τ org horg hfix w i k p).length ≤
        (GradRd.cutLsI (cutBr L Us τ org horg hfix) w i k p).length * (2 * Us.m - 1) :=
  toksAlong_fits_aux L Us τ org horg hfix hcomp w i k p h

end Prod

end SymPlGH.Decision.Compile.Bal.OddCol
