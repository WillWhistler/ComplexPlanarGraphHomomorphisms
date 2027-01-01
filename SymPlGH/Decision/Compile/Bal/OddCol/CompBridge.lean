module

public import SymPlGH.Decision.Loops.Cut.Actual
public import SymPlGH.Decision.Compile.Bal.OddCol.BridgeReal

/-!
# The bridges of the component of a simple unit

Section 44 (there are at most `k` simple units. Join them by the nonzero corners of `W, W^∨`. The
connected parts are the components of `C` ... Choose one unit `o` in each part. The bridges use cut
paths `D_i` from `o` to `i` of length at most `k−1`, their duals `D'_i` and the normalized cups. Such paths are
nonzero by Theorem 44.3, and the Gram at a simple unit of a nonzero cup is a positive scalar. An empty bridge is
allowed), Section 44, at the letter data of Section 44 and a splitting of the unit into simple units.

* `fullGraph`: two simple units are adjacent when a nonzero cut letter or cut chain joins them;
* `exists_fullPath`: units of one component of this graph are joined by a fitting path of nonzero occurrences
  through fewer than `m` occurrences, nonempty between distinct units;
* `compBridge`: such a path has an isometry from the range of its left unit into the path followed by its dual
  path, the normalized cup (Theorem 44.3 and Step 3);
* `compProj`: the sum of the simple units of the component of a unit `a₀`;
* `compBridges`: **the bridges of the component of `a₀`**, bridges of the part `compProj` of the unit: the empty
  bridge at `a₀` (the range of `o_{a₀}` on both sides) and a nonempty cut path to every other unit of the component.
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

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section Comp

variable {hL hR : ℕ} (L : LetterData d hL hR) (Us : UnitSplit d)

/-! ### The graph of nonzero cut letters and cut chains -/

/-- **The graph of nonzero cut letters and cut chains** (Section 44): two simple units are adjacent when a nonzero
occurrence of `W`, `Wᵛ` or a chain joins them. -/
def fullGraph : SimpleGraph (Fin Us.m) where
  Adj a b := a ≠ b ∧ ∃ t : Tok Us.m L.Γ, t.lu = a ∧ t.ru = b ∧ (L.joinSetting Us).NZ t
  symm := ⟨fun a b ⟨hne, t, hl, hr, ht⟩ => ⟨hne.symm, t.dual,
    by rcases t with ⟨i, w, j⟩ | ⟨i, s, j⟩ <;> exact hr,
    by rcases t with ⟨i, w, j⟩ | ⟨i, s, j⟩ <;> exact hl,
    (L.joinSetting Us).nz_dual (L.joinDuals Us) ht⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The path of occurrences of a walk of the graph. -/
def fullToks : ∀ {a b : Fin Us.m}, (fullGraph L Us).Walk a b → List (Tok Us.m L.Γ)
  | _, _, .nil => []
  | _, _, .cons h p => Classical.choose h.2 :: fullToks p

/-- The tokens of a walk in the full graph fit from its start to its end, are nonzero and have the
    length of the walk. -/
theorem fullToks_spec : ∀ {a b : Fin Us.m} (p : (fullGraph L Us).Walk a b),
    (L.joinSetting Us).FitsFrom a b (fullToks L Us p) ∧ (∀ t ∈ fullToks L Us p, (L.joinSetting Us).NZ t) ∧
      (fullToks L Us p).length = p.length
  | _, _, .nil => ⟨rfl, by simp [fullToks], rfl⟩
  | _, _, .cons h p => by
    obtain ⟨h1, h2, h3⟩ := fullToks_spec p
    obtain ⟨hl, hr, hn⟩ := Classical.choose_spec h.2
    refine ⟨⟨hl, L.join_ok Us _, by rw [hr]; exact h1⟩, ?_, by simp [fullToks, h3]⟩
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hn
    · exact h2 t ht

/-- **Units of one component are joined by a fitting path of nonzero occurrences** through fewer than `m`
occurrences (Section 44: cut paths `D_i` from `o` to `i` of length at most `k−1`), nonempty between distinct units. -/
theorem exists_fullPath {a b : Fin Us.m} (h : (fullGraph L Us).Reachable a b) :
    ∃ B : List (Tok Us.m L.Γ), (L.joinSetting Us).FitsFrom a b B ∧ (∀ t ∈ B, (L.joinSetting Us).NZ t) ∧
      B.length < Us.m ∧ (a ≠ b → B ≠ []) := by
  obtain ⟨p, hp⟩ := h.exists_isPath
  obtain ⟨h1, h2, h3⟩ := fullToks_spec L Us p
  refine ⟨_, h1, h2, by rw [h3]; simpa using hp.length_lt, fun hab h0 => hab ?_⟩
  have : p.length = 0 := by rw [← h3, h0]; rfl
  exact SimpleGraph.Walk.eq_of_length_eq_zero this

/-- **The normalized cup of a nonempty fitting path of nonzero occurrences** (Theorem 44.3): an isometry
from the range of its left unit into the path followed by its dual path. -/
theorem compBridge (τ : d.toComplexDagger.RowState (𝟙_ C)) {a b : Fin Us.m} {B : List (Tok Us.m L.Γ)}
    (hfit : (L.joinSetting Us).FitsFrom a b B) (hn : ∀ t ∈ B, (L.joinSetting Us).NZ t) (hB : B ≠ []) :
    ∃ c : unitObj ((L.joinSetting Us).o_proj a) ⟶
        (L.joinSetting Us).path B ⊗ (L.joinSetting Us).path (dualW Tok.dual B),
      IsIsometry (DaggerKaroubi.monoidalDagger d) c := by
  set S := L.joinSetting Us
  obtain ⟨t, B', rfl⟩ := List.exists_cons_of_ne_nil hB
  let D : LetterDuals S := L.joinDuals Us
  have hne := S.path_ne_zero D Us.o_min Us.o_ne τ _ hfit hn
  let _ := CutSetting.pathPairing D (t :: B')
  have hη := (CutSetting.pairing_ne_zero (A := S.path (t :: B')) (B := S.path (dualW Tok.dual (t :: B'))) hne).1
  have hl : t.lu = a := hfit.1
  have hs : unitK d (S.o a) ≫ η_ (S.path (t :: B')) (S.path (dualW Tok.dual (t :: B'))) =
      η_ (S.path (t :: B')) (S.path (dualW Tok.dual (t :: B'))) := by
    rw [← hl]
    exact CutSetting.support_left (S.path_cons_lact t B') _
  exact S.exists_iso_of_ne_zero Us.o_min Us.o_ne τ hs hη

/-! ### The bridges of a component -/

/-- The unit projection map `unitK` is additive. -/
theorem unitK_add (f g : 𝟙_ C ⟶ 𝟙_ C) : unitK d (f + g) = unitK d f + unitK d g := und_injective rfl

/-- The unit projection map `unitK` commutes with finite sums. -/
theorem unitK_fsum {ι : Type*} [Fintype ι] (o : ι → (𝟙_ C ⟶ 𝟙_ C)) :
    ∑ i, unitK d (o i) = unitK d (∑ i, o i) := by
  apply und_injective
  change DaggerKaroubi.underlying _ (∑ i, unitK d (o i)) = ∑ i, o i
  rw [underlying_sum]
  rfl

variable (a₀ : Fin Us.m)

/-- The other units of the component of `a₀`. -/
abbrev Others : Type := {a : Fin Us.m // a ≠ a₀ ∧ (fullGraph L Us).Reachable a a₀}

noncomputable instance : Fintype (Others L Us a₀) := Fintype.ofFinite _

open Classical in
/-- **The part of the unit at the component of `a₀`**: the sum of its simple units. -/
def compProj : 𝟙_ C ⟶ 𝟙_ C :=
  ∑ a ∈ Finset.univ.filter (fun a => (fullGraph L Us).Reachable a a₀), Us.o a

variable (τ : d.toComplexDagger.RowState (𝟙_ C))

/-- The path of a bridge to another unit of the component. -/
def bpath (a : Others L Us a₀) : List (Tok Us.m L.Γ) := Classical.choose (exists_fullPath L Us a.2.2)

/-- The bridge path from `a₀` to `a` fits the join setting, has nonzero tokens and is not longer
    than the number of units. -/
theorem bpath_spec (a : Others L Us a₀) :
    (L.joinSetting Us).FitsFrom a.1 a₀ (bpath L Us a₀ a) ∧ (∀ t ∈ bpath L Us a₀ a, (L.joinSetting Us).NZ t) ∧
      (bpath L Us a₀ a).length < Us.m ∧ bpath L Us a₀ a ≠ [] := by
  obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec (exists_fullPath L Us a.2.2)
  exact ⟨h1, h2, h3, h4 a.2.1⟩

/-- The normalized cup of the bridge to another unit of the component. -/
def bcup (a : Others L Us a₀) : unitObj ((L.joinSetting Us).o_proj a.1) ⟶
    (L.joinSetting Us).path (bpath L Us a₀ a) ⊗ (L.joinSetting Us).path (dualW Tok.dual (bpath L Us a₀ a)) :=
  Classical.choose (compBridge L Us τ (bpath_spec L Us a₀ a).1 (bpath_spec L Us a₀ a).2.1
    (bpath_spec L Us a₀ a).2.2.2)

/-- The bridge cup of every other unit is an isometry. -/
theorem bcup_iso (a : Others L Us a₀) : IsIsometry (DaggerKaroubi.monoidalDagger d) (bcup L Us a₀ τ a) :=
  Classical.choose_spec (compBridge L Us τ (bpath_spec L Us a₀ a).1 (bpath_spec L Us a₀ a).2.1
    (bpath_spec L Us a₀ a).2.2.2)

/-- The bridges of the component: the empty bridge at `a₀`, then the paths to the other units. -/
def bDb : Option (Others L Us a₀) → TargetRanges d
  | none => unitObj ((L.joinSetting Us).o_proj a₀)
  | some a => (L.joinSetting Us).path (bpath L Us a₀ a)

/-- The dual bridges of the component. -/
def bDb' : Option (Others L Us a₀) → TargetRanges d
  | none => unitObj ((L.joinSetting Us).o_proj a₀)
  | some a => (L.joinSetting Us).path (dualW Tok.dual (bpath L Us a₀ a))

/-- The unit of an index of the component. -/
def bunit : Option (Others L Us a₀) → Fin Us.m
  | none => a₀
  | some a => a.1

/-- The isometry of the empty bridge: the range of `o_{a₀}` doubled. -/
def bdouble : unitObj ((L.joinSetting Us).o_proj a₀) ⟶
    unitObj ((L.joinSetting Us).o_proj a₀) ⊗ unitObj ((L.joinSetting Us).o_proj a₀) :=
  (λ_ _).inv ≫ unitIn ((L.joinSetting Us).o_proj a₀) ▷ _

/-- The doubled bridge is an isometry. -/
theorem bdouble_iso : IsIsometry (DaggerKaroubi.monoidalDagger d) (bdouble L Us a₀) := by
  unfold IsIsometry bdouble
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_whiskerRight,
    MonoidalDagger.adjoint_leftUnitor_inv, Category.assoc, ← Category.assoc (unitIn _ ▷ _),
    ← comp_whiskerRight, unitIn_adj]
  exact (L.joinSetting Us).unitObj_lact a₀

/-- The isometry of a bridge of the component, out of the range of its unit. -/
def bcupI : ∀ i : Option (Others L Us a₀), unitObj ((L.joinSetting Us).o_proj (bunit L Us a₀ i)) ⟶
    bDb L Us a₀ i ⊗ bDb' L Us a₀ i
  | none => bdouble L Us a₀
  | some a => bcup L Us a₀ τ a

/-- Every bridge cup, including the one at the chosen unit, is an isometry. -/
theorem bcupI_iso : ∀ i : Option (Others L Us a₀), IsIsometry (DaggerKaroubi.monoidalDagger d) (bcupI L Us a₀ τ i)
  | none => bdouble_iso L Us a₀
  | some a => bcup_iso L Us a₀ τ a

/-- **The map of a bridge of the component**: from the unit, through the range of its unit. -/
def ba (i : Option (Others L Us a₀)) : 𝟙_ (TargetRanges d) ⟶ bDb L Us a₀ i ⊗ bDb' L Us a₀ i :=
  unitIn ((L.joinSetting Us).o_proj (bunit L Us a₀ i)) ≫ bcupI L Us a₀ τ i

/-- The bridge map at `i` followed by its adjoint is the unit projection of the bridge unit at `i`. -/
theorem ba_proj (i : Option (Others L Us a₀)) :
    ba L Us a₀ τ i ≫ (DaggerKaroubi.monoidalDagger d).adjoint (ba L Us a₀ τ i) = unitK d (Us.o (bunit L Us a₀ i)) := by
  unfold ba
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, Category.assoc, ← Category.assoc (bcupI L Us a₀ τ i),
    bcupI_iso L Us a₀ τ i, Category.id_comp]
  exact unitIn_adj _

/-- The left action of the bridge unit on the source object of the bridge at `i` is the identity. -/
theorem bDb_lact : ∀ i : Option (Others L Us a₀),
    lact (unitK d (Us.o (bunit L Us a₀ i))) (bDb L Us a₀ i) = 𝟙 _
  | none => (L.joinSetting Us).unitObj_lact a₀
  | some a => by
    obtain ⟨t, B', h⟩ := List.exists_cons_of_ne_nil (bpath_spec L Us a₀ a).2.2.2
    have hl : t.lu = a.1 := by
      have hf := (bpath_spec L Us a₀ a).1
      rw [h] at hf
      exact hf.1
    show lact (unitK d (Us.o a.1)) ((L.joinSetting Us).path (bpath L Us a₀ a)) = 𝟙 _
    rw [h, ← hl]
    exact (L.joinSetting Us).path_cons_lact t B'

/-- The right action of the bridge unit on the target object of the bridge at `i` is the identity. -/
theorem bDb'_ract : ∀ i : Option (Others L Us a₀),
    ract (unitK d (Us.o (bunit L Us a₀ i))) (bDb' L Us a₀ i) = 𝟙 _
  | none => by
    apply ract_unitK_eq_id
    change Us.o a₀ ≫ ract (Us.o a₀) (𝟙_ C) = Us.o a₀
    rw [ract_unit, (Us.simple a₀).proj.idem]
  | some a => by
    have hf := CutSetting.fits_dualW (S := L.joinSetting Us) _ (bpath_spec L Us a₀ a).1
    have hne : dualW Tok.dual (bpath L Us a₀ a) ≠ [] := by
      simpa [dualW] using (bpath_spec L Us a₀ a).2.2.2
    exact (L.joinSetting Us).path_ract _ hf hne

end Comp

end SymPlGH.Decision.Compile.Bal.OddCol
