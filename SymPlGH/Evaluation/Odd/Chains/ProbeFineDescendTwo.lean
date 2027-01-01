module

public import SymPlGH.Evaluation.Odd.Chains.PairChainPasses
public import SymPlGH.Evaluation.Odd.Chains.CornerSplitIso
public import SymPlGH.Evaluation.Odd.Chains.PositionCorner
public import SymPlGH.Evaluation.Odd.Chains.RangeLetters

/-!
# The corner of a descended map of two letters (Lemma 15.16)

See Lemma 15.16 (`eP = Pe = e calA`: the corner of the descended probe is the corner of the
algebra it descends from) and Lemma 15.16 (`P_B` acts on the probe in the
middle of the representative of Lemma 15.16).

At a descended probe `X` with seed gauge `u : D → P`, an isometry `k : D → Z` onto the corner `p Z` of a Frobenius
algebra `Z`, and central splits `S_D`, `S_P`, `S_Z` onto the action of a central `e` on `D`, `P`, `Z`:

* `unitLeft_tensorHom_comm`: the action of a central `e` on both letters of a square passes every map of squares;
* `probeFineIncl_eq`: the inclusion of `e Z` into the descended probe is `j_Z k^* e u e`;
* `fineIncl_descend₂`, `probeFineIncl_descend₂`: **through the inclusion of `e Z` on both letters, the descent of a
  map `g` of the two letters of `D` is the cut of a map `h` of `Z ⊗ Z` with `g^* (k ⊗ k) = (k ⊗ k) h^*`** (the
  two-letter form of `probeFineIncl_descend`).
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

/-- **The action of a central endomorphism of the unit on both letters of a square passes every map of squares.** -/
@[reassoc]
theorem unitLeft_tensorHom_comm {e : 𝟙_ C ⟶ 𝟙_ C} {Y W : C} (hY : UnitCommutes e Y) (hW : UnitCommutes e W)
    (f : Y ⊗ Y ⟶ W ⊗ W) :
    (unitLeft e Y ⊗ₘ unitLeft e Y) ≫ f = f ≫ (unitLeft e W ⊗ₘ unitLeft e W) := by
  have key : ∀ {V : C}, UnitCommutes e V →
      unitLeft e V ⊗ₘ unitLeft e V = unitLeft e (V ⊗ V) ≫ unitRight e (V ⊗ V) := by
    intro V hV
    rw [MonoidalCategory.tensorHom_def, unitLeft_whiskerRight, unitLeft_eq_unitRight hV,
      ← MoritaWire.unitRight_tensor]
  rw [key hY, key hW, Category.assoc, unitRight_natural, ← Category.assoc, unitLeft_natural, Category.assoc]

section ProbeFineDescendTwo

open EndAlgebra EndAlgebra.FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs} {he : A.EvNorm}
  {G : X.SeedData} {Z : FrobeniusAlgebra d} {k : X.DF.obj ⟶ Z.obj} {e : 𝟙_ C ⟶ 𝟙_ C}
  {SD : CentralSplit X.DF} {SP : CentralSplit (X.toFrobeniusP' he)} {SZ : CentralSplit Z}

/-- **The inclusion of the corner `e Z` into the descended probe** is `j_Z k^* e u e` (Lemma 15.16). -/
theorem probeFineIncl_eq (rD : d.adjoint SD.j ≫ SD.j = unitLeft e X.DF.obj)
    (rP : d.adjoint SP.j ≫ SP.j = unitLeft e X.P) :
    probeFineIncl he G SD SP SZ (k := k) =
      SZ.j ≫ d.adjoint k ≫ unitLeft e X.DF.obj ≫ G.gauge ≫ unitLeft e X.P := by
  have h1 : d.adjoint (probeFineIso he G SD SP SZ (k := k)) =
      SZ.j ≫ d.adjoint k ≫ d.adjoint SD.j ≫ SD.j ≫ G.gauge ≫ d.adjoint SP.j := by
    unfold probeFineIso splitIso
    simp only [d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
    rfl
  unfold probeFineIncl
  rw [h1]
  simp only [Category.assoc]
  rw [reassoc_of% rD]
  exact congrArg (fun t => SZ.j ≫ d.adjoint k ≫ unitLeft e X.DF.obj ≫ G.gauge ≫ t) rP

variable (rD : d.adjoint SD.j ≫ SD.j = unitLeft e X.DF.obj) (rP : d.adjoint SP.j ≫ SP.j = unitLeft e X.P)
  (rZ : d.adjoint SZ.j ≫ SZ.j = unitLeft e Z.obj) (hDe : UnitCommutes e X.DF.obj) (hPe : UnitCommutes e X.P)
  (hZe : UnitCommutes e Z.obj)

include rZ hDe hPe hZe in
/-- **The corner of a descended map of two letters, through `j_Z k^* e u e`**: the descent of a map `g` of `D ⊗ D`
commuting with the cabled host passage is the cut of a map `h` of `Z ⊗ Z` with `g^* (k ⊗ k) = (k ⊗ k) h^*`. -/
theorem fineIncl_descend₂ (hev : A.EvNorm) {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj}
    (hg : X.HostComm₂ g) {h : Z.obj ⊗ Z.obj ⟶ Z.obj ⊗ Z.obj}
    (hgh : d.adjoint g ≫ (k ⊗ₘ k) = (k ⊗ₘ k) ≫ d.adjoint h) :
    ((SZ.j ≫ d.adjoint k ≫ unitLeft e X.DF.obj ≫ G.gauge ≫ unitLeft e X.P) ⊗ₘ
        (SZ.j ≫ d.adjoint k ≫ unitLeft e X.DF.obj ≫ G.gauge ≫ unitLeft e X.P)) ≫ X.descend₂ (X.letters₂ g) =
      ((SZ.j ⊗ₘ SZ.j) ≫ h ≫ (d.adjoint SZ.j ⊗ₘ d.adjoint SZ.j)) ≫
        ((SZ.j ≫ d.adjoint k ≫ unitLeft e X.DF.obj ≫ G.gauge ≫ unitLeft e X.P) ⊗ₘ
          (SZ.j ≫ d.adjoint k ≫ unitLeft e X.DF.obj ≫ G.gauge ≫ unitLeft e X.P)) := by
  have hgh' : (d.adjoint k ⊗ₘ d.adjoint k) ≫ g = h ≫ (d.adjoint k ⊗ₘ d.adjoint k) := by
    have e1 := congrArg d.adjoint hgh
    simp only [d.adjoint_comp, d.adjoint_adjoint, ReadWords.adjoint_tensorHom'] at e1
    exact e1
  have hG : (G.gauge ⊗ₘ G.gauge) ≫ X.descend₂ (X.letters₂ g) = g ≫ (G.gauge ⊗ₘ G.gauge) := by
    have e2 := G.gauge₂_descend₂ hev hg
    have hu : G.gauge₂ = G.gauge ⊗ₘ G.gauge := by
      rw [SeedData.gauge₂, MonoidalCategory.tensorHom_def']
    rw [hu] at e2
    exact e2.symm
  have hjZ : (SZ.j ⊗ₘ SZ.j) ≫ (unitLeft e Z.obj ⊗ₘ unitLeft e Z.obj) = SZ.j ⊗ₘ SZ.j := by
    rw [tensorHom_comp_tensorHom, ← rZ, ← Category.assoc, SZ.iso, Category.id_comp]
  have hZcut : (SZ.j ⊗ₘ SZ.j) ≫ h =
      ((SZ.j ⊗ₘ SZ.j) ≫ h ≫ (d.adjoint SZ.j ⊗ₘ d.adjoint SZ.j)) ≫ (SZ.j ⊗ₘ SZ.j) := by
    calc (SZ.j ⊗ₘ SZ.j) ≫ h = (SZ.j ⊗ₘ SZ.j) ≫ (unitLeft e Z.obj ⊗ₘ unitLeft e Z.obj) ≫ h := by
          rw [reassoc_of% hjZ]
      _ = (SZ.j ⊗ₘ SZ.j) ≫ h ≫ (unitLeft e Z.obj ⊗ₘ unitLeft e Z.obj) := by
          rw [unitLeft_tensorHom_comm hZe hZe h]
      _ = ((SZ.j ⊗ₘ SZ.j) ≫ h ≫ (d.adjoint SZ.j ⊗ₘ d.adjoint SZ.j)) ≫ (SZ.j ⊗ₘ SZ.j) := by
          rw [← rZ, ← tensorHom_comp_tensorHom]
          simp only [Category.assoc]
  simp only [← tensorHom_comp_tensorHom, Category.assoc]
  rw [unitLeft_tensorHom_comm hPe hPe, reassoc_of% hG, unitLeft_tensorHom_comm_assoc hDe hDe,
    reassoc_of% hgh', reassoc_of% hZcut]

include rD rP rZ hDe hPe hZe in
/-- **The corner of a descended map of two letters** (Lemma 15.16): through the inclusion of `e Z` on both
letters, the descent of a map `g` of `D ⊗ D` commuting with the cabled host passage is the cut of a map `h` of
`Z ⊗ Z` with `g^* (k ⊗ k) = (k ⊗ k) h^*`. -/
theorem probeFineIncl_descend₂ {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : X.HostComm₂ g)
    {h : Z.obj ⊗ Z.obj ⟶ Z.obj ⊗ Z.obj} (hgh : d.adjoint g ≫ (k ⊗ₘ k) = (k ⊗ₘ k) ≫ d.adjoint h) :
    (probeFineIncl he G SD SP SZ (k := k) ⊗ₘ probeFineIncl he G SD SP SZ (k := k)) ≫
        X.descend₂ (X.letters₂ g) =
      ((SZ.j ⊗ₘ SZ.j) ≫ h ≫ (d.adjoint SZ.j ⊗ₘ d.adjoint SZ.j)) ≫
        (probeFineIncl he G SD SP SZ (k := k) ⊗ₘ probeFineIncl he G SD SP SZ (k := k)) := by
  rw [probeFineIncl_eq rD rP]
  exact fineIncl_descend₂ rZ hDe hPe hZe he hg hgh

end ProbeFineDescendTwo

end SymPlGH.Evaluation.Odd.Chains
