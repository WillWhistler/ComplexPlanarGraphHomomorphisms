module

public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite

/-!
# The passages of a lifted word read in a realizing object (Lemmas 15.17 and 15.16)

Lemma 15.17 (the passages of the codes are those of the lifts carried along the anchored
range), Lemma 15.16 (the passages of the lifts are natural for the maps whose realizations they
carry).

An object `L` is realized in `U` by an isometry `K` (`K ≫ Kh = 𝟙`), and a projection `E` on `U` is the anchored range of
a range `k` of `L` (`k ≫ kh = 𝟙`, `kh ≫ k = e`, `(Kh ≫ kh) ≫ (k ≫ K) = E`). For passages `P` of `L` through `T`, the
passages read in `U`, `(Kh ▷ T) ≫ P ≫ (T ◁ K)`:

* carry `E` when `P` carries `e` (`realize_carried`), and are natural for every map of `T` for which `P` is natural
  (`realize_natural`);
* the range `Q = Kh ≫ K` of the realization is idempotent and lies over `E` (`realize_Q_idem`, `realize_E_Q`,
  `realize_Q_E`), and `E` is idempotent (`realize_E_idem`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

section Realize

variable {U L R : C} {E : U ⟶ U} {K : L ⟶ U} {Kh : U ⟶ L} {k : R ⟶ L} {kh : L ⟶ R} {e : L ⟶ L}

/-- If `kh ≫ k = e` and `E` is the composite, then `E = Kh ≫ e ≫ K`. -/
theorem realize_E_eq (hke : kh ≫ k = e) (hE : (Kh ≫ kh) ≫ (k ≫ K) = E) : Kh ≫ e ≫ K = E := by
  rw [← hE, ← hke]; simp only [Category.assoc]

/-- If `k ≫ kh = 1` then `e = kh ≫ k` is idempotent. -/
theorem realize_e_idem (hk : k ≫ kh = 𝟙 R) (hke : kh ≫ k = e) : e ≫ e = e := by
  rw [← hke, Category.assoc, ← Category.assoc k, hk, Category.id_comp]

/-- `E ≫ Kh = Kh ≫ e`. -/
theorem realize_E_Kh (hK : K ≫ Kh = 𝟙 L) (hke : kh ≫ k = e) (hE : (Kh ≫ kh) ≫ (k ≫ K) = E) :
    E ≫ Kh = Kh ≫ e := by
  rw [← realize_E_eq hke hE, Category.assoc, Category.assoc, hK, Category.comp_id]

/-- `K ≫ E = e ≫ K`. -/
theorem realize_K_E (hK : K ≫ Kh = 𝟙 L) (hke : kh ≫ k = e) (hE : (Kh ≫ kh) ≫ (k ≫ K) = E) :
    K ≫ E = e ≫ K := by
  rw [← realize_E_eq hke hE, ← Category.assoc, hK, Category.id_comp]

/-- The projection is idempotent. -/
theorem realize_E_idem (hK : K ≫ Kh = 𝟙 L) (hk : k ≫ kh = 𝟙 R) (hke : kh ≫ k = e)
    (hE : (Kh ≫ kh) ≫ (k ≫ K) = E) : E ≫ E = E := by
  calc E ≫ E = (Kh ≫ e ≫ K) ≫ E := by rw [realize_E_eq hke hE]
    _ = E := by
      rw [Category.assoc, Category.assoc, realize_K_E hK hke hE, ← Category.assoc e, realize_e_idem hk hke,
        realize_E_eq hke hE]

/-- The range of the realization is idempotent. -/
theorem realize_Q_idem (hK : K ≫ Kh = 𝟙 L) : (Kh ≫ K) ≫ (Kh ≫ K) = Kh ≫ K := by
  rw [Category.assoc, ← Category.assoc K, hK, Category.id_comp]

/-- The projection lies under the range of the realization. -/
theorem realize_E_Q (hK : K ≫ Kh = 𝟙 L) (hke : kh ≫ k = e) (hE : (Kh ≫ kh) ≫ (k ≫ K) = E) :
    E ≫ (Kh ≫ K) = E := by
  rw [← Category.assoc, realize_E_Kh hK hke hE, Category.assoc, realize_E_eq hke hE]

/-- The range of the realization fixes the projection. -/
theorem realize_Q_E (hK : K ≫ Kh = 𝟙 L) (hke : kh ≫ k = e) (hE : (Kh ≫ kh) ≫ (k ≫ K) = E) :
    (Kh ≫ K) ≫ E = E := by
  rw [Category.assoc, realize_K_E hK hke hE, realize_E_eq hke hE]

/-- **The passages read in the realizing object carry the projection** when the passages carry `e`. -/
theorem realize_carried (hK : K ≫ Kh = 𝟙 L) (hke : kh ≫ k = e) (hE : (Kh ≫ kh) ≫ (k ≫ K) = E) {T : C}
    {P : L ⊗ T ⟶ T ⊗ L} (hP : (e ▷ T) ≫ P = P ≫ (T ◁ e)) :
    (E ▷ T) ≫ ((Kh ▷ T) ≫ P ≫ (T ◁ K)) = ((Kh ▷ T) ≫ P ≫ (T ◁ K)) ≫ (T ◁ E) := by
  rw [← Category.assoc, ← comp_whiskerRight, realize_E_Kh hK hke hE, comp_whiskerRight, Category.assoc,
    reassoc_of% hP]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, realize_K_E hK hke hE]

end Realize

/-- **The passages read in a realizing object are natural for every map of the passive object for which the passages
are natural.** -/
theorem realize_natural {U L T : C} {K : L ⟶ U} {Kh : U ⟶ L} {P : L ⊗ T ⟶ T ⊗ L} {ψ : T ⟶ T}
    (hP : (L ◁ ψ) ≫ P = P ≫ (ψ ▷ L)) :
    (U ◁ ψ) ≫ ((Kh ▷ T) ≫ P ≫ (T ◁ K)) = ((Kh ▷ T) ≫ P ≫ (T ◁ K)) ≫ (ψ ▷ U) := by
  rw [whisker_exchange_assoc, reassoc_of% hP]
  simp only [Category.assoc]
  rw [whisker_exchange]

end SymPlGH.Evaluation.Odd.Detectors
