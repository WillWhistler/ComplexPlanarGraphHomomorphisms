module

public import SymPlGH.Evaluation.Ordinary.Record.FaceEntries
public import SymPlGH.Paper.Section13LabelTablesInstancesFibreMean
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LoopGauge
public import SymPlGH.Paper.Section17RowTests

/-!
# The scheme of Section 17 behind face entries (Lemma 17.24)

Face entries `E` *have the scheme of the section* (`FamilyScheme E`) when their family is the family of fibre
readings of one code fibre `C` at one label `x₀`, over an alphabet with finitely many rays of diagrams at every
boundary, and the loop average holds at `x₀`: every map of code legs, enclosed in one closed loop and divided by its
factor, is again a map of code legs whose reading at `x₀` is the mean over the labels of the readings of the first.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17

open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
  SymPlGH.OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary.TypedRecord
  SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section LoopAll

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}

variable (C : CodeFibre Φ Dp) in
/-- **The loop average at every label** (Lemma 17.24): every ray-realized map of code legs has a ray-realized map
whose value at every label is, at every point, the mean over the labels of the values of the first map. -/
def LoopAverageAll : Prop :=
  ∀ (m : ℕ) (N : Mat F.dim (kWord (ι := ι) m) .empty) (hN : RReal N),
    ∃ (N' : Mat F.dim (kWord (ι := ι) m) .empty) (hN' : RReal N'), ∀ (x : J₀) (w : PIdx Dp (kWord (ι := ι) m)),
      rval C x N' hN'.mem w = (Fintype.card J₀ : ℂ)⁻¹ * ∑ x' : J₀, rval C x' N hN.mem w

/-- **The loop average at every label from labels** (Lemma 17.24): if the readings of every map of code legs depend
on a label only through `y`, and at every label the weighted sum of every function of `y` is `q` times its average,
the loop of the map divided by `q` has the mean as its value at every label. -/
theorem loopAverageAll_of_labels (C : CodeFibre Φ Dp) {A Ab : Word (Option ι)} {ω : Mat F.dim .empty (.tensor Ab A)}
    (hω : RReal ω) (Mk : ∀ m, Mat F.dim (.tensor (kWord (ι := ι) m) A) (.tensor A (kWord (ι := ι) m)))
    (hMk : ∀ m, RReal (Mk m)) (hpass : ∀ m, PassageK C m (Mk m) (hMk m).mem) {Y : Type} (y : J₀ → Y) (q : ℂ)
    (hq : q ≠ 0)
    (hdep : ∀ (m : ℕ) (N : Mat F.dim (kWord (ι := ι) m) .empty) (hN : RReal N) (w : PIdx Dp (kWord (ι := ι) m)),
      ∃ f : Y → ℂ, ∀ b, rval C b N hN.mem w = f (y b))
    (hwt : ∀ (x₀ : J₀) (f : Y → ℂ), ∑ b, loopWeight Φ ω hω.mem x₀ b * f (y b) =
      q * ((Fintype.card J₀ : ℂ)⁻¹ * ∑ x, f (y x))) :
    LoopAverageAll C := by
  intro m N hN
  have hbar := ((rreal_loopMat hω (hMk m) (rreal_codeState hN)).comp
    (rreal_unitL (kWord (ι := ι) m))).adj
  refine ⟨(star q)⁻¹ • (ofEquiv (Equiv.uniqueProd (Index F.dim (kWord (ι := ι) m)) Unit) *
    loopMat ω (Mk m) (codeState N))ᴴ, hbar.smul _, fun x w => ?_⟩
  obtain ⟨f, hf⟩ := hdep m N hN w
  rw [rval_smul C x hbar.mem, rval_loopMat C hω (hMk m) (hpass m) hN x w]
  simp only [hf]
  rw [hwt x f, star_inv₀, star_star, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

/-- **The loop average at every label passes to a gauge.** -/
theorem loopAverageAll_gauge {R : RegularFibre F J₀} (Pp : PlainPalette R line neutral evenSort reader)
    (gg : FibreGauge R) (C₀ : CodeFibre Pp.fibre Dp) (hL : LoopAverageAll C₀) :
    LoopAverageAll (CodeFibre.gauge Pp gg C₀) :=
  fun m N hN => by
    obtain ⟨N', hN', h⟩ := hL m N hN
    exact ⟨N', hN', fun x w => by simp only [rval_gauge]; exact h x w⟩

end LoopAll

/-- **The face entries have the scheme of the section** (Lemma 17.24): their family is the family of fibre readings
of a code fibre `C` at a label `x₀`, over an alphabet with finitely many rays of diagrams at every boundary, and the
loop average holds at `x₀` and at every label; and the tables of the tests of the support witness at every row
lie in the scaled family (`RowTests`). -/
def FamilyScheme {q : ℕ} {P : Presentation q} (E : FaceEntries P) : Prop :=
  ∃ (ι : Type) (F : Alphabet (Option ι)) (J₀ : Type) (_ : Fintype J₀) (_ : DecidableEq J₀)
    (line neutral evenSort : Option ι → Prop) (reader : ∀ W : Word (Option ι), Set (Mat F.dim W W))
    (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (Dp : ℕ) (C : CodeFibre Φ Dp)
    (O : CodeOps F) (hO : OpsLiteral C O) (e : Fin E.eval.d ≃ Fin Dp) (x₀ : J₀),
    (∀ X Y : Word (Option ι), (projectiveRay ℂ '' Set.range (F.read' : Diagram F.Gen X Y → _)).Finite) ∧
    E.eval.family = readingFamily C (E.eval.L.toMatrixValuePresentation E.eval.d) E.eval.L.complexEmbedding e x₀ O hO ∧
    LoopAverage C x₀ ∧ LoopAverageAll C ∧ SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.RowTests E

end SymPlGH.Paper.Section17
