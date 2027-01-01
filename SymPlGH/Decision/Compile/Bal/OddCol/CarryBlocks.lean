module

public import SymPlGH.Decision.Compile.Bal.OddCol.GradMems
public import SymPlGH.Decision.Spaces.Graded.TransportPres
public import SymPlGH.Decision.Compile.Bal.Graded.SumLen

/-!
# Carried blocks of carried presented objects (Section 44)

Section 44 with Theorem 44.4,
completeness direction. Graded data carried along a word functor consist of carried presented objects and carried
maps. Every block of a carried map between two presented objects whose summands are carried summands (`PCorr`), with
any scalars, is the carried map of a map between the same two words of the source (`CarriedW`, `PCorr.block_carried`,
`PCorr.memMap_carried`, `PCorr.blockMap_carried`). A carried map between words of at most `d₀` leaves in all has an
expression of size at most `E₀` in the carried generators when every map of the source between such words has one in
the generators (`genN_of_carriedW`).

The membership maps of the blocks of a map between two presented objects (`memMapsG`) and of the range projection of a
presented object (`blockMapsG`) are defined over any word category on the letters of the balanced data; they are
carried for carried summands (`PCorr.memMapsG_carried`, `PCorr.blockMapsG_carried`) and are maps between words of
bounded leaves for summands of bounded leaves (`memMapsG_leaves`, `blockMapsG_leaves`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Tensor.Symmetry (adjoint_eqToHom)

universe u v u' v'

/-! ### Carried maps between words -/

section Carried

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
  {Nm : Type} {V : Nm → C} {W : Nm → C'}
  {κ Λ : Type} {R : κ → C} {D : Λ → C} {R' : κ → C'} {D' : Λ → C'}
  (Ψ : WordFunctor d d' V W) (ix : Λ ⊕ κ → Nm) (hV : ∀ x, V (ix x) = gl R D x)
  (hW : ∀ x, W (ix x) = gl R' D' x)

/-- **A carried map between words**: the map of the alphabet functor of a map between the same words of the source. -/
def CarriedW {X Y : Word (Λ ⊕ κ)} (f : real (gl R' D') X ⟶ real (gl R' D') Y) : Prop :=
  ∃ f₀ : real (gl R D) X ⟶ real (gl R D) Y, f = mapA Ψ ix hV hW f₀

variable {Ψ ix hV hW}

/-- The image `mapA` of every map between realized words is carried. -/
theorem carriedW_mapA {X Y : Word (Λ ⊕ κ)} (f₀ : real (gl R D) X ⟶ real (gl R D) Y) :
    CarriedW Ψ ix hV hW (mapA Ψ ix hV hW f₀) :=
  ⟨f₀, rfl⟩

/-- A scalar multiple of a carried map is carried. -/
theorem CarriedW.smul {X Y : Word (Λ ⊕ κ)} {f : real (gl R' D') X ⟶ real (gl R' D') Y} (c : ℂ)
    (h : CarriedW Ψ ix hV hW f) : CarriedW Ψ ix hV hW (c • f) := by
  obtain ⟨f₀, rfl⟩ := h
  exact ⟨c • f₀, (mapA_smul c f₀).symm⟩

/-- **Carried maps stay carried along identifications of the words.** -/
theorem CarriedW.cast {X X' Y Y' : Word (Λ ⊕ κ)} (hX : X' = X) (hY : Y' = Y)
    {f : real (gl R' D') X ⟶ real (gl R' D') Y} (h : CarriedW Ψ ix hV hW f) :
    CarriedW Ψ ix hV hW
      (eqToHom (congrArg (real (gl R' D')) hX) ≫ f ≫ eqToHom (congrArg (real (gl R' D')) hY).symm) := by
  subst hX hY
  simpa using h

/-- **A carried map between short words has a bounded expression in the carried generators** when every map of the
source between such words has one in the generators (Theorem 44.4). -/
theorem genN_of_carriedW {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)} {E₀ d₀ : ℕ}
    (hall : GenAll d R D G E₀ d₀) {X Y : Word (Λ ⊕ κ)} (hXY : wleaves X + wleaves Y ≤ d₀)
    {f : real (gl R' D') X ⟶ real (gl R' D') Y} (h : CarriedW Ψ ix hV hW f) :
    GenN d' R' D' (mapGens Ψ ix hV hW G) E₀ f := by
  obtain ⟨f₀, rfl⟩ := h
  exact genN_mapA Ψ ix hV hW (hall X Y hXY f₀)

end Carried

/-! ### Presented objects with carried summands -/

section Corr

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
  {Nm : Type} {V : Nm → C} {W : Nm → C'}
  {κ Λ : Type} {R : κ → C} {D : Λ → C} {R' : κ → C'} {D' : Λ → C'}
  {Ψ : WordFunctor d d' V W} {ix : Λ ⊕ κ → Nm} {hV : ∀ x, V (ix x) = gl R D x}
  {hW : ∀ x, W (ix x) = gl R' D' x} {T' : WordCat (gl R' D') d'} {T : WordCat (gl R D) d}

variable {A' B' : PObj T'} {A B : PObj T} {a : NPair V W A.X A'.X} {b : NPair V W B.X B'.X}

/-- Under a correspondence of presented objects, each inclusion of the new object is the carried
    inclusion of the matching summand followed by a transport. -/
theorem _root_.SymPlGH.Decision.Spaces.Graded.PCorr.j_eq (cA : PCorr Ψ ix hV hW A' A a) (i : A'.ι) :
    A'.j i = tm Ψ a (NPair.word V W ix hV hW (A.P (cA.e i))) (A.j (cA.e i)) ≫
      eqToHom (congrArg (real (gl R' D')) (cA.hP i)).symm := by
  rw [← cA.hj i]
  simp

/-- **Every block of a carried map between presented objects with carried summands is carried.** -/
theorem _root_.SymPlGH.Decision.Spaces.Graded.PCorr.block_carried
    (cA : PCorr Ψ ix hV hW A' A a) (cB : PCorr Ψ ix hV hW B' B b) (f : A.X ⟶ B.X)
    (i : A'.ι) (k : B'.ι) : CarriedW Ψ ix hV hW (d'.adjoint (A'.j i) ≫ tm Ψ a b f ≫ B'.j k) := by
  have e : d'.adjoint (A'.j i) ≫ tm Ψ a b f ≫ B'.j k =
      eqToHom (congrArg (real (gl R' D')) (cA.hP i)) ≫
        tm Ψ (NPair.word V W ix hV hW (A.P (cA.e i))) (NPair.word V W ix hV hW (B.P (cB.e k)))
          (d.adjoint (A.j (cA.e i)) ≫ f ≫ B.j (cB.e k)) ≫
        eqToHom (congrArg (real (gl R' D')) (cB.hP k)).symm := by
    rw [cA.j_eq i, cB.j_eq k, tm_comp _ a, tm_comp _ b, tm_adjoint, d'.adjoint_comp, adjoint_eqToHom]
    simp only [Category.assoc]
  rw [e, tm_word]
  exact (carriedW_mapA _).cast (cA.hP i) (cB.hP k)

/-- **Every block of a carried map with scalars is carried.** -/
theorem _root_.SymPlGH.Decision.Spaces.Graded.PCorr.memMap_carried
    (cA : PCorr Ψ ix hV hW A' A a) (cB : PCorr Ψ ix hV hW B' B b) (sA : A'.ι → ℝ)
    (sB : B'.ι → ℝ) (f : A.X ⟶ B.X) (qa : A'.ι) (qb : B'.ι) :
    CarriedW Ψ ix hV hW (GradAll.memMap sA sB (tm Ψ a b f) qa qb) := by
  unfold GradAll.memMap
  simp only [map_smulₛₗ, Complex.conj_ofReal, Linear.smul_comp, Linear.comp_smul]
  exact ((cA.block_carried cB f qa qb).smul _).smul _

/-- **Every block of the range projection of a presented object with carried summands, with scalars, is carried.** -/
theorem _root_.SymPlGH.Decision.Spaces.Graded.PCorr.blockMap_carried
    (cA : PCorr Ψ ix hV hW A' A a) (s : A'.ι → ℝ) (qa qb : A'.ι) :
    CarriedW Ψ ix hV hW (GradAll.blockMap s qa qb) := by
  have h := cA.block_carried cA (𝟙 A.X) qa qb
  rw [tm_id, Category.id_comp] at h
  unfold GradAll.blockMap
  simp only [map_smulₛₗ, Complex.conj_ofReal, Linear.smul_comp, Linear.comp_smul]
  exact (h.smul _).smul _

/-- **A presented object over a larger family of generators has the summands of the object.** -/
def _root_.SymPlGH.Decision.Spaces.Graded.PCorr.mono
    {G₁ G₂ : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R' D') X ⟶ real (gl R' D') Y)}
    (hG : ∀ X Y, G₁ X Y ⊆ G₂ X Y) {A' : PObj (genWordCat d' G₁)} {A : PObj T} {a : NPair V W A.X A'.X}
    (c : PCorr Ψ ix hV hW A' A a) : PCorr Ψ ix hV hW (A'.mono hG) A a :=
  ⟨c.e, c.hP, c.hj⟩

end Corr

/-! ### Membership maps over any word category -/

section Lists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}

variable (G R D z O) in
/-- **The blocks of a map between two presented objects** of any word category on the letters of the balanced data,
as membership maps, over all pairs of summands. -/
def memMapsG {T' : WordCat (gl (extR G R D z O) (extD G R D z O)) (BalObj.monoidalDagger (extA G R D z O))}
    {A B : PObj T'} (cA : A.ι → ℝ) (cB : B.ι → ℝ) (φ : A.X ⟶ B.X) : List (MemMap G R D z O) :=
  (Finset.univ : Finset (A.ι × B.ι)).toList.map fun p => ⟨A.P p.1, B.P p.2, GradAll.memMap cA cB φ p.1 p.2⟩

variable (G R D z O) in
/-- **The blocks of the range projection of a presented object** of any word category on the letters of the
balanced data, as membership maps. -/
def blockMapsG {T' : WordCat (gl (extR G R D z O) (extD G R D z O)) (BalObj.monoidalDagger (extA G R D z O))}
    {P : PObj T'} (c : P.ι → ℝ) : List (MemMap G R D z O) :=
  (Finset.univ : Finset (P.ι × P.ι)).toList.map fun p => ⟨P.P p.1, P.P p.2, GradAll.blockMap c p.1 p.2⟩

section Leaves

variable {T' : WordCat (gl (extR G R D z O) (extD G R D z O)) (BalObj.monoidalDagger (extA G R D z O))}

/-- **The membership maps of a map between presented objects** with summands of at most `m` and `n` leaves are maps
between words of at most `m + n` leaves in all. -/
theorem memMapsG_leaves {A B : PObj T'} {m n : ℕ} (hA : LeavesLe m A) (hB : LeavesLe n B)
    (cA : A.ι → ℝ) (cB : B.ι → ℝ) (φ : A.X ⟶ B.X) :
    ∀ μ ∈ memMapsG G R D z O cA cB φ, wleaves μ.1 + wleaves μ.2.1 ≤ m + n := by
  intro μ hμ
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hμ
  exact Nat.add_le_add (hA p.1) (hB p.2)

/-- **The blocks of the range projection of a presented object** with summands of at most `n` leaves are maps
between words of at most `n + n` leaves in all. -/
theorem blockMapsG_leaves {P : PObj T'} {n : ℕ} (hP : LeavesLe n P) (c : P.ι → ℝ) :
    ∀ μ ∈ blockMapsG G R D z O c, wleaves μ.1 + wleaves μ.2.1 ≤ n + n := by
  intro μ hμ
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hμ
  exact Nat.add_le_add (hP p.1) (hP p.2)

end Leaves

/-- **A property of the blocks of a presented object given by cases** holds when it holds in both cases. -/
theorem blockMapsG_dite {T' : WordCat (gl (extR G R D z O) (extD G R D z O)) (BalObj.monoidalDagger (extA G R D z O))}
    {p : Prop} [Decidable p] {A : p → PObj T'} {B : ¬p → PObj T'} {Q : MemMap G R D z O → Prop}
    (hA : ∀ h s, ∀ μ ∈ blockMapsG G R D z O (P := A h) s, Q μ)
    (hB : ∀ h s, ∀ μ ∈ blockMapsG G R D z O (P := B h) s, Q μ) :
    ∀ s, ∀ μ ∈ blockMapsG G R D z O (P := if h : p then A h else B h) s, Q μ := by
  by_cases hp : p
  · rw [dite_eq_left hp]; exact hA hp
  · rw [dite_eq_right hp]; exact hB hp

variable {C₀ : Type u'} [Category.{v'} C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀]
  [MonoidalPreadditive C₀] [MonoidalLinear ℂ C₀] {d₀ : MonoidalDagger C₀}
  {Nm : Type} {V : Nm → C₀} {W : Nm → BalObj (extA G R D z O)} {R₀ : κ → C₀} {D₀ : Bool → C₀}
  {Ψ : WordFunctor d₀ (BalObj.monoidalDagger (extA G R D z O)) V W} {ix : Bool ⊕ κ → Nm}
  {hV : ∀ x, V (ix x) = gl R₀ D₀ x} {hW : ∀ x, W (ix x) = gl (extR G R D z O) (extD G R D z O) x}
  {T₀ : WordCat (gl R₀ D₀) d₀}
  {T' : WordCat (gl (extR G R D z O) (extD G R D z O)) (BalObj.monoidalDagger (extA G R D z O))}

variable {A' B' : PObj T'} {A B : PObj T₀} {a : NPair V W A.X A'.X} {b : NPair V W B.X B'.X}

/-- **The membership maps of a carried map between presented objects with carried summands are carried.** -/
theorem _root_.SymPlGH.Decision.Spaces.Graded.PCorr.memMapsG_carried
    (cA : PCorr Ψ ix hV hW A' A a) (cB : PCorr Ψ ix hV hW B' B b) (sA : A'.ι → ℝ)
    (sB : B'.ι → ℝ) {φ : A'.X ⟶ B'.X} {f : A.X ⟶ B.X} (hφ : φ = tm Ψ a b f) :
    ∀ μ ∈ memMapsG G R D z O sA sB φ, CarriedW Ψ ix hV hW μ.2.2 := by
  intro μ hμ
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hμ
  subst hφ
  exact cA.memMap_carried cB sA sB f p.1 p.2

/-- **The membership maps of the range projection of a presented object with carried summands are carried.** -/
theorem _root_.SymPlGH.Decision.Spaces.Graded.PCorr.blockMapsG_carried
    (cA : PCorr Ψ ix hV hW A' A a) (s : A'.ι → ℝ) :
    ∀ μ ∈ blockMapsG G R D z O s, CarriedW Ψ ix hV hW μ.2.2 := by
  intro μ hμ
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hμ
  exact cA.blockMap_carried s p.1 p.2

end Lists

end SymPlGH.Decision.Compile.Bal.OddCol
