module

public import SymPlGH.Tensor.Symmetry.PowerTransducer
public import SymPlGH.Literature.CompactOpeningGradeProjectors

/-!
# Grade-one blocks of two strands generate the grade-one words

Lemmas 17.15 and 17.16, with the coisometries `√s μ_ab` onto `V_(a+b)` of Lemma 17.15, and
Theorem 13.32. Let `V` carry natural grade
projectors `P_a` and a pair `j : V → V ⊗ V`, `r : V ⊗ V → V` with
`j ≫ (P_a ⊗ P_b) ≫ r = P_(ab)` (for the strand, `j` is COPY and `r` is `s · COPY†`), and let
`c : 𝟙 → V ⊗ V` have a left inverse (the native cup). Let `W` be the grade-one summand of
`V ⊗ V`. Then every grade-one object with a nonzero arrow into a power of `V` has a nonzero arrow
into a power of `W` (`exists_ne_zero_gradeOnePower`).

The arrow is read strand by strand. After the strands of grades `a_1, …, a_k` the carried summand
is `V_q` with `q = a_1 ⋯ a_k`. The next strand `V_b` is split by `j` into `V_(q⁻¹) ⊗ V_(qb)`, and
the block `V_q ⊗ V_(q⁻¹)` is emitted into `W`. The first strand emits the cup. At the end `q = 1`
by grade separation, and `V_1` enters `W` by `j`. All arrows are morphisms of the category
between adjacent factors.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Limits
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  [IsIdempotentComplete C] {Γ : Type} [CommGroup Γ] [Fintype Γ] (D : GradeProjectors C Γ)

namespace GradeOne

/-- A nonzero arrow between homogeneous objects forces equal grades. -/
theorem eq_of_ne_zero {Y Z : C} {g h : Γ} (hY : D.Homogeneous Y g) (hZ : D.Homogeneous Z h)
    {f : Y ⟶ Z} (hf : f ≠ 0) : g = h := by
  by_contra ne
  apply hf
  have natural := (D.projection g).naturality f
  change f ≫ (D.projection g).app Z = (D.projection g).app Y ≫ f at natural
  change (D.projection g).app Y = 𝟙 Y at hY
  rw [hY, D.other_zero hZ ne, comp_zero] at natural
  simpa using natural.symm

/-- Tensor powers of a grade-one object have grade one. -/
theorem homogeneous_tensorPow {W : C} (hW : D.Homogeneous W 1) :
    ∀ m, D.Homogeneous (SymPlGH.tensorPow C W m) 1
  | 0 => D.unit
  | m + 1 => by
    change D.Homogeneous (SymPlGH.tensorPow C W m ⊗ W) 1
    simpa only [mul_one] using D.tensor_homogeneous (homogeneous_tensorPow hW m) hW

variable {D} {V : C} (S : D.Split V)

/-- The inclusion of grade `g` is fixed by the projection onto grade `g`. -/
theorem into_proj (g : Γ) : S.into g ≫ (D.projection g).app V = S.into g := by
  rw [← S.read, ← Category.assoc, S.diagonal, Category.id_comp]

variable (j : V ⟶ V ⊗ V) (r : V ⊗ V ⟶ V)
  (copy : ∀ a b, j ≫ ((D.projection a).app V ⊗ₘ (D.projection b).app V) ≫ r =
    (D.projection (a * b)).app V)

/-- The splitting of the summand `V_b` into `V_a ⊗ V_c` for `a c = b`. -/
def splitPiece (a c b : Γ) : S.obj b ⟶ S.obj a ⊗ S.obj c := S.into b ≫ j ≫ (S.out a ⊗ₘ S.out c)

include copy in
/-- A split piece is a split arrow. -/
theorem splitPiece_split (a c b : Γ) (h : a * c = b) : SplitArrow (splitPiece S j a c b) := by
  refine ⟨(S.into a ⊗ₘ S.into c) ≫ r ≫ S.out b, ?_⟩
  subst h
  have e : (S.out a ⊗ₘ S.out c) ≫ (S.into a ⊗ₘ S.into c) =
      (D.projection a).app V ⊗ₘ (D.projection c).app V := by
    rw [tensorHom_comp_tensorHom, S.read, S.read]
  calc
    _ = S.into (a * c) ≫ (j ≫ ((S.out a ⊗ₘ S.out c) ≫ (S.into a ⊗ₘ S.into c)) ≫ r) ≫
        S.out (a * c) := by simp only [splitPiece, Category.assoc]
    _ = 𝟙 _ := by
      rw [e, copy, ← S.read]
      simp only [Category.assoc]
      rw [← Category.assoc (S.into _) (S.out _), S.diagonal, Category.id_comp]

variable (SW : D.Split (V ⊗ V))

/-- The block `V_q ⊗ V_(q⁻¹)` inside the grade-one summand of `V ⊗ V`. -/
def block (q : Γ) : S.obj q ⊗ S.obj q⁻¹ ⟶ SW.obj 1 := (S.into q ⊗ₘ S.into q⁻¹) ≫ SW.out 1

/-- Every block arrow splits. -/
theorem block_split (q : Γ) : SplitArrow (block S SW q) := by
  refine ⟨SW.into 1 ≫ (S.out q ⊗ₘ S.out q⁻¹), ?_⟩
  have support := D.tensor V V q q⁻¹
  rw [mul_inv_cancel] at support
  have e : S.into q ⊗ₘ S.into q⁻¹ =
      (S.into q ⊗ₘ S.into q⁻¹) ≫ ((D.projection q).app V ⊗ₘ (D.projection q⁻¹).app V) := by
    rw [tensorHom_comp_tensorHom, into_proj, into_proj]
  calc
    _ = (S.into q ⊗ₘ S.into q⁻¹) ≫ (SW.out 1 ≫ SW.into 1) ≫ (S.out q ⊗ₘ S.out q⁻¹) := by
      simp only [block, Category.assoc]
    _ = 𝟙 _ := by
      rw [SW.read, e, Category.assoc, ← Category.assoc _ ((D.projection 1).app (V ⊗ V)), support,
        ← Category.assoc, ← e, tensorHom_comp_tensorHom, S.diagonal, S.diagonal, id_tensorHom_id]

/-- The carried summands: none before the first strand, then `V_q`. -/
def carry : Option Γ → C
  | none => 𝟙_ C
  | some q => S.obj q

/-- The next state. -/
def nextState : Option Γ → Γ → Option Γ
  | none, b => some b
  | some q, b => some (q * b)

variable (c : 𝟙_ C ⟶ V ⊗ V)

/-- The cup into the grade-one summand. -/
def cupW : 𝟙_ C ⟶ SW.obj 1 := c ≫ SW.out 1

/-- A cup with a left inverse is a split arrow. -/
theorem cupW_split (rc : V ⊗ V ⟶ 𝟙_ C) (hc : c ≫ rc = 𝟙 _) : SplitArrow (cupW SW c) := by
  refine ⟨SW.into 1 ≫ rc, ?_⟩
  have natural := (D.projection 1).naturality c
  change c ≫ (D.projection 1).app (V ⊗ V) = (D.projection 1).app (𝟙_ C) ≫ c at natural
  rw [D.unit, Category.id_comp] at natural
  simp only [cupW, Category.assoc]
  rw [← Category.assoc (SW.out 1), SW.read, ← Category.assoc c, natural, hc]

/-- One step of the transducer. -/
def step : ∀ (s : Option Γ) (b : Γ), carry S s ⊗ S.obj b ⟶ SW.obj 1 ⊗ carry S (nextState s b)
  | none, b => cupW SW c ▷ S.obj b
  | some q, b => (S.obj q ◁ splitPiece S j q⁻¹ (q * b) b) ≫ (α_ _ _ _).inv ≫
      (block S SW q ▷ S.obj (q * b))

include copy in
/-- If the cup has a retraction, every step arrow splits. -/
theorem step_split (rc : V ⊗ V ⟶ 𝟙_ C) (hc : c ≫ rc = 𝟙 _) :
    ∀ s b, SplitArrow (step S j SW c s b)
  | none, b => (cupW_split SW c rc hc).whiskerRight _
  | some q, b => ((splitPiece_split S j r copy q⁻¹ (q * b) b (by group)).whiskerLeft _).comp
      ((SplitArrow.ofIsoInv (α_ _ _ _)).comp ((block_split S SW q).whiskerRight _))

/-- **The transducer of grades.** -/
def transducer (rc : V ⊗ V ⟶ 𝟙_ C) (hc : c ≫ rc = 𝟙 _) : PowerTransducer V (SW.obj 1) where
  ι := Γ
  piece := S.obj
  proj := S.out
  incl := S.into
  total := S.total
  σ := Option Γ
  carry := carry S
  start := none
  init := 𝟙 _
  init_split := SplitArrow.id _
  next := nextState
  step := step S j SW c
  step_split := step_split S j r copy SW c rc hc

end GradeOne

open GradeOne in
/-- **Grade-one words enter the powers of the grade-one block of two strands**
(for Lemma 17.16): for natural grade projectors on `V`, a pair `j, r` with
`j ≫ (P_a ⊗ P_b) ≫ r = P_(ab)` and an arrow `𝟙 → V ⊗ V` with a left inverse, there is a grade-one
object `W` with an arrow `𝟙 → W` with a left inverse, such that every grade-one object with a
nonzero arrow into a power of `V` has a nonzero arrow into a power of `W`. -/
theorem exists_ne_zero_gradeOnePower {V : C} (j : V ⟶ V ⊗ V) (r : V ⊗ V ⟶ V)
    (copy : ∀ a b, j ≫ ((D.projection a).app V ⊗ₘ (D.projection b).app V) ≫ r =
      (D.projection (a * b)).app V)
    (c : 𝟙_ C ⟶ V ⊗ V) (rc : V ⊗ V ⟶ 𝟙_ C) (hc : c ≫ rc = 𝟙 _) :
    ∃ W : C, D.Homogeneous W 1 ∧ (∃ u : 𝟙_ C ⟶ W, SplitArrow u) ∧
      ∀ {Y : C}, D.Homogeneous Y 1 → ∀ (n : ℕ) (f : Y ⟶ SymPlGH.tensorPow C V n), f ≠ 0 →
        ∃ (m : ℕ) (g : Y ⟶ SymPlGH.tensorPow C W m), g ≠ 0 := by
  let S := (D.exists_split V).some
  let SW := (D.exists_split (V ⊗ V)).some
  have hW : D.Homogeneous (SW.obj 1) 1 := SW.homogeneous 1
  refine ⟨SW.obj 1, hW, ⟨cupW SW c, cupW_split SW c rc hc⟩, ?_⟩
  intro Y hY n f hf
  obtain ⟨m, s, g, hg⟩ := (transducer S j r copy SW c rc hc).exists_ne_zero n f hf
  match s, g, hg with
  | none, g, hg => exact ⟨m, g ≫ (ρ_ _).hom, SplitArrow.comp_ne_zero hg (SplitArrow.ofIso _)⟩
  | some q, g, hg =>
    have hq : 1 = 1 * q := eq_of_ne_zero D hY
      (D.tensor_homogeneous (homogeneous_tensorPow D hW m) (S.homogeneous q)) hg
    have hq' : q = 1 := by simpa using hq.symm
    subst hq'
    have hv : SplitArrow (splitPiece S j 1 1⁻¹ 1 ≫ block S SW 1) :=
      (splitPiece_split S j r copy 1 1⁻¹ 1 (by group)).comp (block_split S SW 1)
    exact ⟨m + 1, g ≫ (SymPlGH.tensorPow C (SW.obj 1) m ◁ (splitPiece S j 1 1⁻¹ 1 ≫ block S SW 1)),
      SplitArrow.comp_ne_zero hg (hv.whiskerLeft _)⟩

end SymPlGH.Tensor.Symmetry
