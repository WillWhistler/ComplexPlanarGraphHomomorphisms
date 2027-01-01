module

public import SymPlGH.Paper.IndexInsertablePalette
public import SymPlGH.Paper.Section31InsertableLists
public import SymPlGH.Hardness.Ordinary.ClassAdjoinableOps

/-!
# Matrices insertable together (Sections 18 and 31)

Section 31 says that matrices and vectors on indices are insertable if the list of their pullbacks
is, and goes on (sec/31-tests.tex, the item "It can be insertable"):

> Insertability is a property of a list: `if $Y$ is insertable, then $Y'$ is insertable' means
> that every insertable list that contains $Y$ remains insertable when $Y'$ is added, so that all
> the matrices called insertable in one argument are so together.

A class palette `Pal₀` of `P` that carries the edge is an insertable list given with its
reduction (`ClassPalette`, `insertablePalette`). A class matrix `R` is *insertable together with
`Pal₀`* (`ClassTogether L Pal₀ R`) when every palette that extends `Pal₀` extends further to one
that carries the pullback of `R`: every insertable list that contains the list of `Pal₀`, and
whatever was added to it in the argument, remains insertable when `R` is added. A real matrix on
indices is insertable together with `Pal₀` (`InsertableTogether L Pal₀ M`) when it is the exact
reading of such a class matrix. All the matrices called insertable in one argument are then
insertable together: any finite family of them is carried by one palette extending `Pal₀`
(`ClassTogether.exists_family`).

* `exists_palette_of_indexListInsertable`: the members of an insertable list on indices
  (`IndexListInsertable`) are insertable together with one palette carrying the edge.
* `InsertableTogether.of_exactAdjoinable`: every exact adjoinable matrix is insertable together
  with every palette carrying the edge.
* closure: algebraic multiples, products in series and in parallel, transposes and the diamond
  of a symmetric matrix (`smul`, `natSmul`, `mul`, `had`, `transpose`, `diam`), and the network
  steps on class matrices (`ClassTogether.network`, `physicalNetwork`, `compatible`).
* `InsertableTogether.levelAccess`: access to the problem of `P` (`LevelAccess`).
* `InsertableTogether.nonnegativeClass`: the planar nonnegative theorem.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Together

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open PlanarHom PlanarHom.TwoTerminal SymPlGH.TwoSorted
open SymPlGH.Hardness.Ordinary SymPlGH.Paper.IndexInsertable SymPlGH.Hardness.Ordinary.ProductPullback
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases SymPlGH.Reduction.Exact
open scoped BigOperators Classical ComplexConjugate

variable {q : ℕ} {P : Presentation q}

/-- **A class matrix insertable together with a palette**: every palette extending `Pal₀`
extends to one carrying the pullback of `R`. -/
def ClassTogether (L : OrdLift P) (Pal₀ : ClassPalette P)
    (R : Matrix (Fin L.order) (Fin L.order) Qbar) : Prop :=
  ∀ Pal : ClassPalette P, Pal₀.Extends Pal →
    ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧ Pal'.Carries (classPullback L R)

/-- **A real matrix on indices insertable together with a palette**: the exact reading of a
class matrix insertable together with `Pal₀`. -/
def InsertableTogether (L : OrdLift P) (Pal₀ : ClassPalette P)
    (M : Matrix (Fin L.order) (Fin L.order) ℝ) : Prop :=
  ∃ R : Matrix (Fin L.order) (Fin L.order) Qbar, ClassTogether L Pal₀ R ∧
    ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = M a b

variable {L : OrdLift P} {Pal₀ : ClassPalette P}

namespace ClassTogether

/-- A carried class matrix is insertable together with the palette. -/
theorem of_carries {R : Matrix (Fin L.order) (Fin L.order) Qbar}
    (h : Pal₀.Carries (classPullback L R)) : ClassTogether L Pal₀ R :=
  fun Pal ext => ⟨Pal, ClassPalette.Extends.refl Pal, ext _ h⟩

/-- Insertable together with a palette, insertable together with every extension. -/
theorem mono {Pal₁ : ClassPalette P} (e : Pal₀.Extends Pal₁)
    {R : Matrix (Fin L.order) (Fin L.order) Qbar} (h : ClassTogether L Pal₀ R) :
    ClassTogether L Pal₁ R :=
  fun Pal ext => h Pal (e.trans ext)

/-- **Insertable together**: a finite family of class matrices insertable together with `Pal₀`
is carried by one extension of any extension of `Pal₀`. -/
theorem exists_family {n : ℕ} {Rs : Fin n → Matrix (Fin L.order) (Fin L.order) Qbar}
    (h : ∀ i, ClassTogether L Pal₀ (Rs i)) (Pal : ClassPalette P) (ext : Pal₀.Extends Pal) :
    ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧ ∀ i, Pal'.Carries (classPullback L (Rs i)) := by
  induction n with
  | zero => exact ⟨Pal, ClassPalette.Extends.refl Pal, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨Pal₁, ext₁, h₁⟩ := ih (Rs := fun i => Rs i.castSucc) (fun i => h i.castSucc)
    obtain ⟨Pal₂, ext₂, h₂⟩ := h (Fin.last n) Pal₁ (ext.trans ext₁)
    refine ⟨Pal₂, ext₁.trans ext₂, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact h₂
    · exact ext₂ _ (h₁ j)

/-- Every adjoinable class matrix is insertable together with a palette carrying the edge. -/
theorem of_adjoinable (hedge : Pal₀.Carries (edgeQbar P))
    {R : Matrix (Fin L.order) (Fin L.order) Qbar} (h : ClassAdjoinable L R) :
    ClassTogether L Pal₀ R :=
  fun Pal ext => ClassAdjoinable.exists_palette L h Pal (ext _ hedge)

/-- **A plane network on indices** over class matrices insertable together. -/
theorem network {n : ℕ} (Rs : Fin n → Matrix (Fin L.order) (Fin L.order) Qbar)
    (h : ∀ i, ClassTogether L Pal₀ (Rs i)) {N : Matrix (Fin L.order) (Fin L.order) Qbar}
    (hN : PlanarBinaryGraphValue (Set.range Rs) N) : ClassTogether L Pal₀ N := by
  intro Pal ext
  obtain ⟨Pal₁, ext₁, h₁⟩ := exists_family h Pal ext
  obtain ⟨Pal₂, ext₂, h₂⟩ := Pal₁.exists_network Rs h₁ hN
  exact ⟨Pal₂, ext₁.trans ext₂, h₂⟩

/-- **A plane network on colours** over the edge and the pullbacks of class matrices insertable
together. -/
theorem physicalNetwork (hedge : Pal₀.Carries (edgeQbar P)) {n : ℕ}
    (Rs : Fin n → Matrix (Fin L.order) (Fin L.order) Qbar)
    (h : ∀ i, ClassTogether L Pal₀ (Rs i)) {R : Matrix (Fin L.order) (Fin L.order) Qbar}
    (hN : PlanarBinaryGraphValue
      (insert (edgeQbar P) (Set.range fun i => classPullback L (Rs i))) (classPullback L R)) :
    ClassTogether L Pal₀ R := by
  intro Pal ext
  obtain ⟨Pal₁, ext₁, h₁⟩ := exists_family h Pal ext
  obtain ⟨Pal₂, ext₂, h₂⟩ := Pal₁.exists_physicalNetwork (ext₁ _ (ext _ hedge)) Rs h₁ hN
  exact ⟨Pal₂, ext₁.trans ext₂, h₂⟩

/-- **A compatible table** (Section 18): a class table that vanishes where `A` vanishes and has
product maps from `A`. -/
theorem compatible {A B : Matrix (Fin L.order) (Fin L.order) Qbar} (hA : ClassTogether L Pal₀ A)
    (hzero : ∀ a b, A a b = 0 → B a b = 0)
    (hcompat : PlanarHom.ProductCompatibility.Compatible
      (fun p : Fin L.order × Fin L.order => A p.1 p.2)
      (fun p : Fin L.order × Fin L.order => B p.1 p.2)) : ClassTogether L Pal₀ B := by
  intro Pal ext
  obtain ⟨Pal₁, ext₁, h₁⟩ := hA Pal ext
  obtain ⟨Pal₂, ext₂, h₂⟩ := Pal₁.exists_compatible h₁ hzero hcompat
  exact ⟨Pal₂, ext₁.trans ext₂, h₂⟩

/-- An algebraic multiple. -/
theorem smul {A : Matrix (Fin L.order) (Fin L.order) Qbar} (hA : ClassTogether L Pal₀ A)
    (c : Qbar) : ClassTogether L Pal₀ (c • A) := by
  intro Pal ext
  obtain ⟨Pal₁, ext₁, h₁⟩ := hA Pal ext
  obtain ⟨Pal₂, ext₂, h₂⟩ := Pal₁.exists_smul h₁ c
  exact ⟨Pal₂, ext₁.trans ext₂, by rw [classPullback_smul]; exact h₂⟩

/-- Products in series. -/
theorem series {A B : Matrix (Fin L.order) (Fin L.order) Qbar} (hA : ClassTogether L Pal₀ A)
    (hB : ClassTogether L Pal₀ B) : ClassTogether L Pal₀ (A * B) :=
  network ![A, B] (fun i => by fin_cases i; exacts [hA, hB])
    ((PlanarBinaryGraphValue.of_label (Set.range ![A, B]) A ⟨0, rfl⟩).mul
      (PlanarBinaryGraphValue.of_label (Set.range ![A, B]) B ⟨1, rfl⟩))

/-- Products in parallel. -/
theorem parallel {A B : Matrix (Fin L.order) (Fin L.order) Qbar} (hA : ClassTogether L Pal₀ A)
    (hB : ClassTogether L Pal₀ B) :
    ClassTogether L Pal₀ (Matrix.of fun a b => A a b * B a b) :=
  network ![A, B] (fun i => by fin_cases i; exacts [hA, hB])
    ((PlanarBinaryGraphValue.of_label (Set.range ![A, B]) A ⟨0, rfl⟩).hadamard
      (PlanarBinaryGraphValue.of_label (Set.range ![A, B]) B ⟨1, rfl⟩))

/-- Transposes. -/
theorem transpose {A : Matrix (Fin L.order) (Fin L.order) Qbar} (hA : ClassTogether L Pal₀ A) :
    ClassTogether L Pal₀ A.transpose :=
  network ![A] (fun i => by fin_cases i; exact hA)
    (PlanarBinaryGraphValue.of_label (Set.range ![A]) A ⟨0, rfl⟩).transpose

end ClassTogether

/-- **The members of an insertable list on indices are insertable together** with one palette
that carries the edge: the palette of the list (`insertablePalette`). -/
theorem exists_palette_of_indexListInsertable {k : ℕ}
    {Xs : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ} (h : IndexListInsertable L Xs) :
    ∃ Pal₀ : ClassPalette P, Pal₀.Carries (edgeQbar P) ∧
      ∀ (i : Fin k) (M : Matrix (Fin L.order) (Fin L.order) ℝ),
        (∀ a b, Xs i a b = (M a b : ℂ)) → InsertableTogether L Pal₀ M := by
  obtain ⟨Pal, hedge, carried⟩ := exists_carried_of_indexListInsertable L h
  refine ⟨Pal, hedge, fun i M hM => ?_⟩
  obtain ⟨R, hR, read⟩ := carried i
  exact ⟨R, ClassTogether.of_carries hR, fun a b => by rw [read, hM]⟩

namespace InsertableTogether

/-- Insertable together with a palette, insertable together with every extension. -/
theorem mono {Pal₁ : ClassPalette P} (e : Pal₀.Extends Pal₁)
    {M : Matrix (Fin L.order) (Fin L.order) ℝ} (h : InsertableTogether L Pal₀ M) :
    InsertableTogether L Pal₁ M := by
  obtain ⟨R, hR, read⟩ := h
  exact ⟨R, hR.mono e, read⟩

/-- A matrix insertable for the palette itself (`PaletteInsertable`). -/
theorem of_paletteInsertable {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (h : PaletteInsertable L Pal₀ M) : InsertableTogether L Pal₀ M := by
  obtain ⟨R, hR, read⟩ := h
  exact ⟨R, ClassTogether.of_carries hR, read⟩

/-- **A finite family of matrices insertable together** is insertable for one palette extending
`Pal₀`. -/
theorem exists_paletteInsertable {n : ℕ} {Ms : Fin n → Matrix (Fin L.order) (Fin L.order) ℝ}
    (h : ∀ i, InsertableTogether L Pal₀ (Ms i)) :
    ∃ Pal : ClassPalette P, Pal₀.Extends Pal ∧ ∀ i, PaletteInsertable L Pal (Ms i) := by
  choose R hR read using h
  obtain ⟨Pal, ext, carried⟩ :=
    ClassTogether.exists_family hR Pal₀ (ClassPalette.Extends.refl Pal₀)
  exact ⟨Pal, ext, fun i => ⟨R i, carried i, read i⟩⟩

/-- Every exact adjoinable matrix is insertable together with a palette carrying the edge. -/
theorem of_exactAdjoinable (hedge : Pal₀.Carries (edgeQbar P))
    {M : Matrix (Fin L.order) (Fin L.order) ℝ} (h : ExactAdjoinable L M) :
    InsertableTogether L Pal₀ M := by
  obtain ⟨R, hR, read⟩ := h
  exact ⟨R, ClassTogether.of_adjoinable hedge hR, read⟩

/-- An algebraic multiple. -/
theorem smul {M : Matrix (Fin L.order) (Fin L.order) ℝ} (h : InsertableTogether L Pal₀ M)
    (γ : Qbar) (c : ℝ) (hγ : SymPlGH.Bridge.qbarComplexEmbedding γ = c) :
    InsertableTogether L Pal₀ (fun a b => c * M a b) := by
  obtain ⟨R, hR, read⟩ := h
  exact ⟨γ • R, hR.smul γ, fun a b => by
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, hγ, read]; push_cast; ring⟩

/-- A natural multiple. -/
theorem natSmul {M : Matrix (Fin L.order) (Fin L.order) ℝ} (h : InsertableTogether L Pal₀ M)
    (c : ℕ) : InsertableTogether L Pal₀ ((c : ℝ) • M) := by
  obtain ⟨R, hR, read⟩ := h.smul (c : Qbar) (c : ℝ) (by simp)
  exact ⟨R, hR, fun a b => by rw [read]; simp [Matrix.smul_apply]⟩

/-- Products in parallel. -/
theorem had {M N : Matrix (Fin L.order) (Fin L.order) ℝ} (hM : InsertableTogether L Pal₀ M)
    (hN : InsertableTogether L Pal₀ N) : InsertableTogether L Pal₀ (fun a b => M a b * N a b) := by
  obtain ⟨R, hR, readR⟩ := hM
  obtain ⟨S, hS, readS⟩ := hN
  exact ⟨Matrix.of fun a b => R a b * S a b, hR.parallel hS, fun a b => by
    rw [Matrix.of_apply, map_mul, readR, readS]; push_cast; ring⟩

/-- Products in series. -/
theorem mul {M N : Matrix (Fin L.order) (Fin L.order) ℝ} (hM : InsertableTogether L Pal₀ M)
    (hN : InsertableTogether L Pal₀ N) : InsertableTogether L Pal₀ (M * N) := by
  obtain ⟨R, hR, readR⟩ := hM
  obtain ⟨S, hS, readS⟩ := hN
  refine ⟨R * S, hR.series hS, fun a b => ?_⟩
  simp only [Matrix.mul_apply, map_sum, map_mul, readR, readS]
  push_cast
  rfl

/-- Transposes. -/
theorem transpose {M : Matrix (Fin L.order) (Fin L.order) ℝ} (h : InsertableTogether L Pal₀ M) :
    InsertableTogether L Pal₀ M.transpose := by
  obtain ⟨R, hR, read⟩ := h
  exact ⟨R.transpose, hR.transpose, fun a b => read b a⟩

/-- **The diamond** of a symmetric matrix (a network on indices, Section 31.1). -/
theorem diam (hedge : Pal₀.Carries (edgeQbar P)) {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (h : InsertableTogether L Pal₀ M) (hsym : ∀ a b, M a b = M b a) :
    InsertableTogether L Pal₀ (realDiam L.core M) := by
  obtain ⟨R, hR, read⟩ := h
  have h₁ : ClassTogether L Pal₀ (classDiamond L R) := by
    refine ClassTogether.physicalNetwork hedge ![R] (fun i => by fin_cases i; exact hR) ?_
    rw [classPullback_classDiamond]
    refine ⟨Bool ⊕ Empty, OppositeDiamondEdges L.period PUnit, inferInstance, inferInstance,
      expandedOppositeDiamond L.period TwoTerminal.singleEdge,
      expandedOppositeDiamond_planarEdgeGadget L.period _
        TwoTerminal.StripDrawing.singleEdge_planarEdgeGadget,
      Sum.elim (fun _ => edgeQbar P) (fun _ => classPullback L R), ?_, 1, ?_⟩
    · rintro (e | e)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨0, rfl⟩
    · ext i j
      rw [Units.val_one, one_smul, coloredSignature_expandedOppositeDiamond, coloredSignature_const,
        signature_singleEdge]
      rfl
  let x₀ := classRep P L ⟨0, L.order_pos⟩
  let A := armQbar L x₀ x₀ x₀ x₀
  have hA : SymPlGH.Bridge.qbarComplexEmbedding A = L.scale ^ (2 * L.period) := by
    rw [armQbar_image]
    have hu := star_mul_self_of_torsion L.period_pos
      (OrdinaryLift.core_torsion' (M := edge P) L (L.rowClass x₀) (L.rowClass x₀))
    simp only [diamW, map_mul, Complex.conj_conj]
    rw [Complex.star_def] at hu
    linear_combination L.scale ^ (2 * L.period) *
      (conj (L.core (L.rowClass x₀) (L.rowClass x₀)) * L.core (L.rowClass x₀) (L.rowClass x₀) + 1)
        * hu
  have hscale : L.scale ^ (2 * L.period) ≠ 0 := pow_ne_zero _ L.scale_ne_zero
  have ht : (L.rowSize : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr L.rowSize_pos.ne'
  refine ⟨(A * (L.rowSize : Qbar) ^ 2)⁻¹ • classDiamond L R, h₁.smul _, fun i j => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, classDiamond_image, map_inv₀, map_mul, hA,
    map_pow, map_natCast]
  simp only [read]
  rw [diamond_sum_real M hsym]
  field_simp

/-- **Access to the problem of `P`** of the matrices insertable together with a palette that
carries the edge: with `H`, `H̄` and the identity, any finite family of them is carried by one
binary palette on indices with access to the problem of `P`. -/
theorem levelAccess (hedge : Pal₀.Carries (edgeQbar P)) :
    LevelAccess P L.core (InsertableTogether L Pal₀) := by
  intro n Ts hTs
  obtain ⟨Pal, ext, ins⟩ := exists_paletteInsertable hTs
  exact levelAccess_insertable L Pal (ext _ hedge) n Ts ins

/-- **The planar nonnegative theorem** for a real symmetric nonnegative matrix insertable together
with a palette, when the problem of `P` is not `#P`-hard: the structure of Liu and Meng. -/
theorem nonnegativeClass (nh : ¬ IsTuringHard P) {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (h : InsertableTogether L Pal₀ X) (hsym : ∀ a b, X a b = X b a) (hnn : ∀ a b, 0 ≤ X a b) :
    PlanarHom.Structures.NonnegativeClass X := by
  obtain ⟨R, hR, readR⟩ := h
  obtain ⟨Pal, -, carries⟩ := hR Pal₀ (ClassPalette.Extends.refl Pal₀)
  have hRsym (a b : Fin L.order) : R a b = R b a := by
    apply SymPlGH.Bridge.qbarComplexEmbedding.injective
    rw [readR, readR, hsym]
  obtain ⟨Q, readQ, nhQ⟩ := Pal.exists_notHard_classPresentation carries hRsym nh
  have readC (a b : Fin L.order) :
      Q.field.complexEmbedding (Q.interaction.table a b) = (X a b : ℂ) := by
    change SymPlGH.Bridge.qbarComplexEmbedding (Q.field.intoQbar _) = _
    rw [readQ, readR]
  have classifies := realNonnegative_publicClass_of_notHard Q
    (fun a b => ⟨X a b, readC a b⟩)
    (fun a b => by rw [readC, Complex.ofReal_re]; exact hnn a b) nhQ
  simp only [readC, Complex.ofReal_re] at classifies
  exact classifies

end InsertableTogether

end SymPlGH.Paper.Together
