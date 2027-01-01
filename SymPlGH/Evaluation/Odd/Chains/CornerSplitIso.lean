module

public import SymPlGH.Evaluation.Odd.Chains.ProbeDescentLaws
public import SymPlGH.Evaluation.Odd.Chains.SeedGauge
public import SymPlGH.Evaluation.Odd.Chains.BimImageRange
public import SymPlGH.Evaluation.Odd.Chains.ShoreAssembly
public import SymPlGH.Evaluation.Odd.Chains.DescentChainNatural
public import SymPlGH.Decision.Spaces.Pair.UnitAction

/-!
# Central corners identified through an isometry onto a corner (Section 15)

Lemma 15.16 and its proof (`χ(d ⊗ p v) = p v ⊗ u(d)` defines a `pK`-bimodule isomorphism `u : D → pP` of
special dagger Frobenius algebras, the seed gauge, in which `pP = Pp = P_p`; with `e := l p`,
`eP = Pe = e calA` with its opened Frobenius structure).

Let `u : D → P` be an isometry of special dagger Frobenius algebras onto the corner `pP` (`u^* u` the left action of
`p`), multiplicative and carrying the unit of `D` to the unit of `P` cut by `p`. For a position `e` below `p`
(`p e = e`) and central splits of `D` and `P` with range projections the actions of `e`:

* `splitIso`: `j_D u j_P^*`, a unitary from the corner `e D` onto the corner `e P` (`splitIso_iso`, `splitIso_coiso`),
  carrying the compressed product and unit of `e D` to those of `e P` (`splitIso_mul`, `splitIso_unit`) and the cut of
  a map of `D` to the cut of a map of `P` that `u` intertwines with it (`splitIso_cut`).

Both identifications of Lemma 15.16 are of this form: the seed gauge `u : D → P` of a descended probe
(`FrobeniusProbe.SeedData.gauge`, with `FrobeniusProbe.gauge_descend`: it intertwines a map of `D` with its descent),
and the isometry `k : D → calA` of the corner `D = p calA`. Together (`probeFineIso`): the corner `e P` of the
descended probe is the corner `e calA` of the algebra it descends from, through a unitary (`probeFineIso_iso`,
`probeFineIso_coiso`) carrying the compressed product and unit (`probeFineIso_mul`, `probeFineIso_unit`) and the cut
of the descent of a map to the cut of the map (`probeFineIso_cut`). Read into the probe (`probeFineIncl`), `e calA`
is an isometry onto `e P` (`probeFineIncl_iso`, `probeFineIncl_range`) carrying the compressed product and unit to
the product and the unit cut by `e` (`probeFineIncl_mul`, `probeFineIncl_unit`; `CentralSplit.mul_j`,
`CentralSplit.unit_j`: the inclusion of a central corner). At the host data of a shore the isometry `k` is the
corner isometry of `calA` (`ShoreHost.corner_k_mul`, `ShoreHost.corner_k_unit`).

* `lact_whiskerRight_mul`, `lact_whiskerLeft_mul`, `comp_lact_central`: the left action of an endomorphism of the
  unit passes through any map out of a tensor square, on the first factor always and on the second when the two
  actions agree; so a map central for a product stays central after the action of a central position.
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

section SplitIso

variable {D P : FrobeniusAlgebra d} {p e : 𝟙_ C ⟶ 𝟙_ C} {u : D.obj ⟶ P.obj} (SD : CentralSplit D)
  (SP : CentralSplit P)

/-- **The identification of two central corners through an isometry**: `j_D u j_P^*`. -/
def splitIso (u : D.obj ⟶ P.obj) : SD.E ⟶ SP.E := SD.j ≫ u ≫ d.adjoint SP.j

variable {SD SP}

/-- The inclusion of a central corner is fixed by the action of the corner. -/
theorem CentralSplit.j_unitLeft (rD : d.adjoint SD.j ≫ SD.j = unitLeft e D.obj) :
    SD.j ≫ unitLeft e D.obj = SD.j := by
  rw [← rD, ← Category.assoc, SD.iso, Category.id_comp]

/-- The split isomorphism intertwines the two split isometries. -/
theorem splitIso_j (rD : d.adjoint SD.j ≫ SD.j = unitLeft e D.obj) (rP : d.adjoint SP.j ≫ SP.j = unitLeft e P.obj) :
    splitIso SD SP u ≫ SP.j = SD.j ≫ u := by
  unfold splitIso
  calc (SD.j ≫ u ≫ d.adjoint SP.j) ≫ SP.j = SD.j ≫ u ≫ (d.adjoint SP.j ≫ SP.j) := by simp only [Category.assoc]
    _ = SD.j ≫ (u ≫ unitLeft e P.obj) := by rw [rP]
    _ = (SD.j ≫ unitLeft e D.obj) ≫ u := by rw [← unitLeft_natural e u, Category.assoc]
    _ = SD.j ≫ u := by rw [CentralSplit.j_unitLeft rD]

/-- **The identification is an isometry.** -/
theorem splitIso_iso (hu : u ≫ d.adjoint u = 𝟙 D.obj) (rD : d.adjoint SD.j ≫ SD.j = unitLeft e D.obj)
    (rP : d.adjoint SP.j ≫ SP.j = unitLeft e P.obj) :
    splitIso SD SP u ≫ d.adjoint (splitIso SD SP u) = 𝟙 SD.E := by
  have h : d.adjoint (splitIso SD SP u) = SP.j ≫ d.adjoint u ≫ d.adjoint SD.j := by
    unfold splitIso
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
  rw [h, ← Category.assoc, splitIso_j rD rP, Category.assoc, ← Category.assoc u, hu, Category.id_comp, SD.iso]

/-- **The identification is a coisometry**, `e` lying below `p`. -/
theorem splitIso_coiso (hur : d.adjoint u ≫ u = unitLeft p P.obj) (hpe : p ≫ e = e)
    (rD : d.adjoint SD.j ≫ SD.j = unitLeft e D.obj) (rP : d.adjoint SP.j ≫ SP.j = unitLeft e P.obj) :
    d.adjoint (splitIso SD SP u) ≫ splitIso SD SP u = 𝟙 SP.E := by
  have h : d.adjoint (splitIso SD SP u) = SP.j ≫ d.adjoint u ≫ d.adjoint SD.j := by
    unfold splitIso
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
  calc d.adjoint (splitIso SD SP u) ≫ splitIso SD SP u
      = SP.j ≫ d.adjoint u ≫ (d.adjoint SD.j ≫ SD.j) ≫ u ≫ d.adjoint SP.j := by
        rw [h]; unfold splitIso; simp only [Category.assoc]
    _ = SP.j ≫ d.adjoint u ≫ (unitLeft e D.obj ≫ u) ≫ d.adjoint SP.j := by
        rw [rD]; simp only [Category.assoc]
    _ = SP.j ≫ (d.adjoint u ≫ u) ≫ unitLeft e P.obj ≫ d.adjoint SP.j := by
        rw [unitLeft_natural e u]; simp only [Category.assoc]
    _ = SP.j ≫ (unitLeft p P.obj ≫ unitLeft e P.obj) ≫ d.adjoint SP.j := by
        rw [hur]; simp only [Category.assoc]
    _ = SP.j ≫ (d.adjoint SP.j ≫ SP.j) ≫ d.adjoint SP.j := by rw [unitLeft_comp, hpe, ← rP]
    _ = 𝟙 SP.E := by
        simp only [← Category.assoc]
        rw [SP.iso, Category.id_comp, SP.iso]

/-- **The identification carries the unit of `e D` to the unit of `e P`.** -/
theorem splitIso_unit (hunit : D.unit ≫ u = P.unit ≫ unitLeft p P.obj) (hpe : p ≫ e = e)
    (rD : d.adjoint SD.j ≫ SD.j = unitLeft e D.obj) (rP : d.adjoint SP.j ≫ SP.j = unitLeft e P.obj) :
    SD.unit ≫ splitIso SD SP u = SP.unit := by
  unfold CentralSplit.unit splitIso
  calc (D.unit ≫ d.adjoint SD.j) ≫ SD.j ≫ u ≫ d.adjoint SP.j
      = D.unit ≫ (d.adjoint SD.j ≫ SD.j) ≫ u ≫ d.adjoint SP.j := by simp only [Category.assoc]
    _ = D.unit ≫ (unitLeft e D.obj ≫ u) ≫ d.adjoint SP.j := by rw [rD]; simp only [Category.assoc]
    _ = (D.unit ≫ u) ≫ unitLeft e P.obj ≫ d.adjoint SP.j := by
        rw [unitLeft_natural e u]; simp only [Category.assoc]
    _ = P.unit ≫ (unitLeft p P.obj ≫ unitLeft e P.obj) ≫ d.adjoint SP.j := by
        rw [hunit]; simp only [Category.assoc]
    _ = P.unit ≫ (d.adjoint SP.j ≫ SP.j) ≫ d.adjoint SP.j := by rw [unitLeft_comp, hpe, ← rP]
    _ = P.unit ≫ d.adjoint SP.j := by rw [SP.π_adj]

/-- **The identification carries the compressed product of `e D` to that of `e P`.** -/
theorem splitIso_mul (hmul : D.mul ≫ u = (u ⊗ₘ u) ≫ P.mul) (rD : d.adjoint SD.j ≫ SD.j = unitLeft e D.obj)
    (rP : d.adjoint SP.j ≫ SP.j = unitLeft e P.obj) :
    SD.mul ≫ splitIso SD SP u = (splitIso SD SP u ⊗ₘ splitIso SD SP u) ≫ SP.mul := by
  have hj := splitIso_j (u := u) rD rP
  have hD : SD.mul ≫ SD.j = (SD.j ⊗ₘ SD.j) ≫ D.mul := by
    have c : (unitLeft e D.obj ▷ D.obj) ≫ D.mul = D.mul ≫ unitLeft e D.obj := by
      have c0 := SD.central_left
      rw [rD] at c0
      exact c0
    unfold CentralSplit.mul
    calc ((SD.j ▷ SD.E) ≫ (D.obj ◁ SD.j) ≫ D.mul ≫ d.adjoint SD.j) ≫ SD.j
        = (SD.j ▷ SD.E) ≫ (D.obj ◁ SD.j) ≫ D.mul ≫ unitLeft e D.obj := by
          rw [← rD]; simp only [Category.assoc]
      _ = (SD.j ▷ SD.E) ≫ (D.obj ◁ SD.j) ≫ (unitLeft e D.obj ▷ D.obj) ≫ D.mul := by rw [c]
      _ = (SD.j ▷ SD.E) ≫ (unitLeft e D.obj ▷ SD.E) ≫ (D.obj ◁ SD.j) ≫ D.mul := by
          rw [MonoidalCategory.whisker_exchange_assoc]
      _ = (SD.j ⊗ₘ SD.j) ≫ D.mul := by
          rw [← MonoidalCategory.comp_whiskerRight_assoc, CentralSplit.j_unitLeft rD, MonoidalCategory.tensorHom_def,
            Category.assoc]
  have hP : SP.mul = (SP.j ⊗ₘ SP.j) ≫ P.mul ≫ d.adjoint SP.j := by
    unfold CentralSplit.mul
    rw [MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
  calc SD.mul ≫ splitIso SD SP u = (SD.mul ≫ SD.j) ≫ u ≫ d.adjoint SP.j := by
        unfold splitIso; simp only [Category.assoc]
    _ = (SD.j ⊗ₘ SD.j) ≫ (u ⊗ₘ u) ≫ P.mul ≫ d.adjoint SP.j := by
        rw [hD, Category.assoc, reassoc_of% hmul]
    _ = ((splitIso SD SP u ≫ SP.j) ⊗ₘ (splitIso SD SP u ≫ SP.j)) ≫ P.mul ≫ d.adjoint SP.j := by
        rw [hj, ← tensorHom_comp_tensorHom_assoc]
    _ = (splitIso SD SP u ⊗ₘ splitIso SD SP u) ≫ SP.mul := by
        rw [hP, ← tensorHom_comp_tensorHom_assoc]

/-- **The identification carries the cut of a map of `D` to the cut of a map of `P` intertwined with it by `u`.** -/
theorem splitIso_cut {g : D.obj ⟶ D.obj} {h : P.obj ⟶ P.obj} (hgh : g ≫ u = u ≫ h)
    (rD : d.adjoint SD.j ≫ SD.j = unitLeft e D.obj) (rP : d.adjoint SP.j ≫ SP.j = unitLeft e P.obj) :
    SD.cut g ≫ splitIso SD SP u = splitIso SD SP u ≫ SP.cut h := by
  unfold CentralSplit.cut splitIso
  calc (SD.j ≫ g ≫ d.adjoint SD.j) ≫ SD.j ≫ u ≫ d.adjoint SP.j
      = SD.j ≫ g ≫ (d.adjoint SD.j ≫ SD.j) ≫ u ≫ d.adjoint SP.j := by simp only [Category.assoc]
    _ = SD.j ≫ g ≫ (unitLeft e D.obj ≫ u) ≫ d.adjoint SP.j := by rw [rD]; simp only [Category.assoc]
    _ = SD.j ≫ (g ≫ u) ≫ unitLeft e P.obj ≫ d.adjoint SP.j := by
        rw [unitLeft_natural e u]; simp only [Category.assoc]
    _ = SD.j ≫ u ≫ (h ≫ unitLeft e P.obj) ≫ d.adjoint SP.j := by rw [hgh]; simp only [Category.assoc]
    _ = SD.j ≫ u ≫ (unitLeft e P.obj ≫ h) ≫ d.adjoint SP.j := by rw [unitLeft_natural e h]
    _ = (SD.j ≫ u ≫ d.adjoint SP.j) ≫ SP.j ≫ h ≫ d.adjoint SP.j := by
        rw [← rP]; simp only [Category.assoc]

end SplitIso

namespace CentralSplit

variable {Z : FrobeniusAlgebra d} (S : CentralSplit Z)

/-- **The inclusion of a central corner carries the compressed product to the product.** -/
theorem mul_j : S.mul ≫ S.j = (S.j ⊗ₘ S.j) ≫ Z.mul := by
  unfold CentralSplit.mul
  calc ((S.j ▷ S.E) ≫ (Z.obj ◁ S.j) ≫ Z.mul ≫ d.adjoint S.j) ≫ S.j
      = (S.j ▷ S.E) ≫ (Z.obj ◁ S.j) ≫ Z.mul ≫ (d.adjoint S.j ≫ S.j) := by simp only [Category.assoc]
    _ = (S.j ▷ S.E) ≫ (Z.obj ◁ S.j) ≫ ((d.adjoint S.j ≫ S.j) ▷ Z.obj) ≫ Z.mul := by rw [← S.central_left]
    _ = (S.j ▷ S.E) ≫ ((d.adjoint S.j ≫ S.j) ▷ S.E) ≫ (Z.obj ◁ S.j) ≫ Z.mul := by
        rw [MonoidalCategory.whisker_exchange_assoc]
    _ = (S.j ⊗ₘ S.j) ≫ Z.mul := by
        rw [← MonoidalCategory.comp_whiskerRight_assoc, ← Category.assoc S.j, S.iso, Category.id_comp,
          MonoidalCategory.tensorHom_def, Category.assoc]

/-- **The inclusion of a central corner carries the compressed unit to the unit cut by the corner.** -/
theorem unit_j : S.unit ≫ S.j = Z.unit ≫ d.adjoint S.j ≫ S.j := by
  unfold CentralSplit.unit
  rw [Category.assoc]

end CentralSplit

section UnitCentral

open SymPlGH.Decision.Spaces.Pair

end UnitCentral

namespace EndAlgebra.FrobeniusProbe.SeedData

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs} (G : X.SeedData)

/-- The seed gauge is multiplicative, in the tensor form. -/
theorem gauge_mul' (he : A.EvNorm) : X.DF.mul ≫ G.gauge = (G.gauge ⊗ₘ G.gauge) ≫ X.mulP := by
  rw [G.gauge_mul he, ← MonoidalCategory.tensorHom_def']

end EndAlgebra.FrobeniusProbe.SeedData

section ProbeFine

open EndAlgebra EndAlgebra.FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs} (he : A.EvNorm)
  (G : X.SeedData) {Z : FrobeniusAlgebra d} {k : X.DF.obj ⟶ Z.obj} {e : 𝟙_ C ⟶ 𝟙_ C}
  (SD : CentralSplit X.DF) (SP : CentralSplit (X.toFrobeniusP' he)) (SZ : CentralSplit Z)

/-- **The cut of the descended probe is the cut of the algebra it descends from** (Lemma 15.16: `pP = Pp = P_p`,
`eP = Pe = e calA`): for an isometry `k` of `D` onto the corner `p Z` and a position `e` below `p`, the corner `e P`
is carried onto the corner `e Z` by the inverse of the seed gauge followed by `k`, both read on the corners. -/
def probeFineIso : SP.E ⟶ SZ.E := d.adjoint (splitIso SD SP G.gauge) ≫ splitIso SD SZ k

/-- **The corner `e Z` as the corner of the descended probe** (Lemma 15.16): the inverse identification followed
by the inclusion of `e P`. -/
def probeFineIncl : SZ.E ⟶ (X.toFrobeniusP' he).obj := d.adjoint (probeFineIso he G SD SP SZ (k := k)) ≫ SP.j

variable {he G SD SP SZ}
variable (hk : k ≫ d.adjoint k = 𝟙 X.DF.obj) (hkr : d.adjoint k ≫ k = unitLeft G.p Z.obj) (hpe : G.p ≫ e = e)
  (rD : d.adjoint SD.j ≫ SD.j = unitLeft e X.DF.obj) (rP : d.adjoint SP.j ≫ SP.j = unitLeft e X.P)
  (rZ : d.adjoint SZ.j ≫ SZ.j = unitLeft e Z.obj)
include hk hkr hpe rD rP rZ

/-- The identification of the fine probe with the corner is an isometry. -/
theorem probeFineIso_iso : probeFineIso he G SD SP SZ (k := k) ≫ d.adjoint (probeFineIso he G SD SP SZ (k := k)) =
    𝟙 SP.E := by
  unfold probeFineIso
  rw [d.adjoint_comp, d.adjoint_adjoint, Category.assoc, ← Category.assoc (splitIso SD SZ k),
    splitIso_iso hk rD rZ, Category.id_comp, splitIso_coiso (G.gauge_range) hpe rD rP]

/-- The identification of the fine probe with the corner is a coisometry. -/
theorem probeFineIso_coiso :
    d.adjoint (probeFineIso he G SD SP SZ (k := k)) ≫ probeFineIso he G SD SP SZ (k := k) = 𝟙 SZ.E := by
  unfold probeFineIso
  rw [d.adjoint_comp, d.adjoint_adjoint, Category.assoc, ← Category.assoc (splitIso SD SP G.gauge),
    splitIso_iso G.gauge_isometry rD rP, Category.id_comp, splitIso_coiso hkr hpe rD rZ]

/-- The identification of the fine probe with the corner carries the unit, when `k` does. -/
theorem probeFineIso_unit (hkunit : X.DF.unit ≫ k = Z.unit ≫ unitLeft G.p Z.obj) :
    SP.unit ≫ probeFineIso he G SD SP SZ (k := k) = SZ.unit := by
  have hg := splitIso_unit (SD := SD) (SP := SP) (G.gauge_unit he) hpe rD rP
  have hgi : SP.unit ≫ d.adjoint (splitIso SD SP G.gauge) = SD.unit := by
    rw [← hg, Category.assoc, splitIso_iso G.gauge_isometry rD rP, Category.comp_id]
  unfold probeFineIso
  rw [← Category.assoc, hgi]
  exact splitIso_unit hkunit hpe rD rZ

/-- The identification of the fine probe with the corner carries the multiplication, when `k` does. -/
theorem probeFineIso_mul (hkmul : X.DF.mul ≫ k = (k ⊗ₘ k) ≫ Z.mul) :
    SP.mul ≫ probeFineIso he G SD SP SZ (k := k) =
      (probeFineIso he G SD SP SZ (k := k) ⊗ₘ probeFineIso he G SD SP SZ (k := k)) ≫ SZ.mul := by
  have hg := splitIso_mul (SD := SD) (SP := SP) (G.gauge_mul' he) rD rP
  have hco := splitIso_coiso (SD := SD) (SP := SP) (G.gauge_range) hpe rD rP
  have hgi : SP.mul ≫ d.adjoint (splitIso SD SP G.gauge) =
      (d.adjoint (splitIso SD SP G.gauge) ⊗ₘ d.adjoint (splitIso SD SP G.gauge)) ≫ SD.mul := by
    calc SP.mul ≫ d.adjoint (splitIso SD SP G.gauge)
        = ((d.adjoint (splitIso SD SP G.gauge) ⊗ₘ d.adjoint (splitIso SD SP G.gauge)) ≫
            (splitIso SD SP G.gauge ⊗ₘ splitIso SD SP G.gauge)) ≫ SP.mul ≫ d.adjoint (splitIso SD SP G.gauge) := by
          rw [tensorHom_comp_tensorHom, hco, MonoidalCategory.id_tensorHom_id, Category.id_comp]
      _ = (d.adjoint (splitIso SD SP G.gauge) ⊗ₘ d.adjoint (splitIso SD SP G.gauge)) ≫ SD.mul ≫
            splitIso SD SP G.gauge ≫ d.adjoint (splitIso SD SP G.gauge) := by
          rw [Category.assoc, reassoc_of% hg.symm]
      _ = (d.adjoint (splitIso SD SP G.gauge) ⊗ₘ d.adjoint (splitIso SD SP G.gauge)) ≫ SD.mul := by
          rw [splitIso_iso G.gauge_isometry rD rP, Category.comp_id]
  unfold probeFineIso
  rw [← Category.assoc, hgi, Category.assoc, splitIso_mul hkmul rD rZ, ← Category.assoc,
    tensorHom_comp_tensorHom]

/-- The identification of the fine probe with the corner intertwines the cut of a descended
    host-commuting map with a corresponding map on the corner. -/
theorem probeFineIso_cut {g : X.DF.obj ⟶ X.DF.obj} (hg : X.HostComm g) {h : Z.obj ⟶ Z.obj} (hgh : g ≫ k = k ≫ h) :
    SP.cut (X.descend g) ≫ probeFineIso he G SD SP SZ (k := k) = probeFineIso he G SD SP SZ (k := k) ≫ SZ.cut h := by
  have h1 := splitIso_cut (SD := SD) (SP := SP) (EndAlgebra.FrobeniusProbe.gauge_descend G he hg) rD rP
  have hco := splitIso_coiso (SD := SD) (SP := SP) (G.gauge_range) hpe rD rP
  have hiso := splitIso_iso (SD := SD) (SP := SP) G.gauge_isometry rD rP
  have h1' : SP.cut (X.descend g) ≫ d.adjoint (splitIso SD SP G.gauge) =
      d.adjoint (splitIso SD SP G.gauge) ≫ SD.cut g := by
    calc SP.cut (X.descend g) ≫ d.adjoint (splitIso SD SP G.gauge)
        = (d.adjoint (splitIso SD SP G.gauge) ≫ splitIso SD SP G.gauge) ≫ SP.cut (X.descend g) ≫
            d.adjoint (splitIso SD SP G.gauge) := by rw [hco, Category.id_comp]
      _ = d.adjoint (splitIso SD SP G.gauge) ≫ (SD.cut g ≫ splitIso SD SP G.gauge) ≫
            d.adjoint (splitIso SD SP G.gauge) := by rw [h1]; simp only [Category.assoc]
      _ = d.adjoint (splitIso SD SP G.gauge) ≫ SD.cut g := by
          rw [Category.assoc, hiso, Category.comp_id]
  unfold probeFineIso
  rw [← Category.assoc, h1', Category.assoc, splitIso_cut hgh rD rZ, Category.assoc]

/-- **The inclusion of `e Z` into the descended probe is an isometry.** -/
theorem probeFineIncl_iso :
    probeFineIncl he G SD SP SZ (k := k) ≫ d.adjoint (probeFineIncl he G SD SP SZ (k := k)) = 𝟙 SZ.E := by
  unfold probeFineIncl
  rw [d.adjoint_comp, d.adjoint_adjoint, Category.assoc, ← Category.assoc SP.j, SP.iso, Category.id_comp,
    probeFineIso_coiso hk hkr hpe rD rP rZ]

/-- **The range of the inclusion of `e Z` is the corner `e P`.** -/
theorem probeFineIncl_range :
    d.adjoint (probeFineIncl he G SD SP SZ (k := k)) ≫ probeFineIncl he G SD SP SZ (k := k) =
      unitLeft e (X.toFrobeniusP' he).obj := by
  unfold probeFineIncl
  rw [d.adjoint_comp, d.adjoint_adjoint, Category.assoc, ← Category.assoc (probeFineIso he G SD SP SZ (k := k)),
    probeFineIso_iso hk hkr hpe rD rP rZ, Category.id_comp]
  exact rP

/-- **The inclusion of `e Z` carries the compressed product of `e Z` to the product of the descended probe.** -/
theorem probeFineIncl_mul (hkmul : X.DF.mul ≫ k = (k ⊗ₘ k) ≫ Z.mul) :
    SZ.mul ≫ probeFineIncl he G SD SP SZ (k := k) =
      (probeFineIncl he G SD SP SZ (k := k) ⊗ₘ probeFineIncl he G SD SP SZ (k := k)) ≫ (X.toFrobeniusP' he).mul := by
  have hm := probeFineIso_mul hk hkr hpe rD rP rZ hkmul
  have hco := probeFineIso_coiso hk hkr hpe rD rP rZ
  have hiso := probeFineIso_iso hk hkr hpe rD rP rZ
  have hgi : SZ.mul ≫ d.adjoint (probeFineIso he G SD SP SZ (k := k)) =
      (d.adjoint (probeFineIso he G SD SP SZ (k := k)) ⊗ₘ d.adjoint (probeFineIso he G SD SP SZ (k := k))) ≫
        SP.mul := by
    calc SZ.mul ≫ d.adjoint (probeFineIso he G SD SP SZ (k := k))
        = ((d.adjoint (probeFineIso he G SD SP SZ (k := k)) ⊗ₘ d.adjoint (probeFineIso he G SD SP SZ (k := k))) ≫
            (probeFineIso he G SD SP SZ (k := k) ⊗ₘ probeFineIso he G SD SP SZ (k := k))) ≫ SZ.mul ≫
            d.adjoint (probeFineIso he G SD SP SZ (k := k)) := by
          rw [tensorHom_comp_tensorHom, hco, MonoidalCategory.id_tensorHom_id, Category.id_comp]
      _ = (d.adjoint (probeFineIso he G SD SP SZ (k := k)) ⊗ₘ d.adjoint (probeFineIso he G SD SP SZ (k := k))) ≫
            SP.mul ≫ probeFineIso he G SD SP SZ (k := k) ≫ d.adjoint (probeFineIso he G SD SP SZ (k := k)) := by
          rw [Category.assoc, reassoc_of% hm.symm]
      _ = (d.adjoint (probeFineIso he G SD SP SZ (k := k)) ⊗ₘ d.adjoint (probeFineIso he G SD SP SZ (k := k))) ≫
            SP.mul := by rw [hiso, Category.comp_id]
  unfold probeFineIncl
  rw [← Category.assoc, hgi, Category.assoc, CentralSplit.mul_j, ← Category.assoc, tensorHom_comp_tensorHom]

/-- **The inclusion of `e Z` carries the compressed unit of `e Z` to the unit of the descended probe cut by `e`.** -/
theorem probeFineIncl_unit (hkunit : X.DF.unit ≫ k = Z.unit ≫ unitLeft G.p Z.obj) :
    SZ.unit ≫ probeFineIncl he G SD SP SZ (k := k) =
      (X.toFrobeniusP' he).unit ≫ unitLeft e (X.toFrobeniusP' he).obj := by
  have hu := probeFineIso_unit hk hkr hpe rD rP rZ hkunit
  have hiso := probeFineIso_iso hk hkr hpe rD rP rZ
  have hgi : SZ.unit ≫ d.adjoint (probeFineIso he G SD SP SZ (k := k)) = SP.unit := by
    rw [← hu, Category.assoc, hiso, Category.comp_id]
  unfold probeFineIncl
  rw [← Category.assoc, hgi, CentralSplit.unit_j]
  exact congrArg ((X.toFrobeniusP' he).unit ≫ ·) rP

end ProbeFine

namespace ShoreHost

variable {A : EndAlgebra d} (H : ShoreHost A)

/-- **The isometry of the corner `D = p calA` is multiplicative**, in the tensor form. -/
theorem corner_k_mul : H.corner.DF.mul ≫ H.k = (H.k ⊗ₘ H.k) ≫ H.cA.mul := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc]
  exact H.corner.kmul.symm

/-- **The isometry of the corner `D = p calA` carries the unit of `D` to the unit of `calA` cut by `p`.** -/
theorem corner_k_unit : H.corner.DF.unit ≫ H.k = H.cA.unit ≫ unitLeft H.p H.cA.obj := by
  rw [← H.krange]
  exact H.corner.kunit

end ShoreHost

end SymPlGH.Evaluation.Odd.Chains
