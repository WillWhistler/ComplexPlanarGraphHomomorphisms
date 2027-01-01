module

public import SymPlGH.Hardness.Ordinary.MomentAtomAccess
public import SymPlGH.Hardness.Ordinary.MomentCableLabels
public import SymPlGH.Hardness.Ordinary.MomentBlockFrame
public import SymPlGH.Hardness.Sorted.CyclesExtractFactor
public import SymPlGH.Hardness.Ordinary.Chart.AssembleClosed
public import SymPlGH.Hardness.Ordinary.ResidualOCodeTest
public import SymPlGH.Paper.Section32CrossingTestPrintedExact

/-!
# The supported form of the moments from the atoms of the cables

See Section 37.

On a live cable `b = (i, p, k)` the restriction to the class `(i, p, k)` of the
cabled CSP of Lemma 37.3 is the plane Holant problem of the block palette
without its isotropic binary (`blockPaletteCore`: the cabled unary `|d_b|²`,
the active block `T_i`, the four-root tensor of Lemma 37.5 as one atom of arity
four, with conjugate mirrors, `eq3`, the zero binary and the identity on the
right). `CableAtomStatement` asks that this problem reduce to the host
(`AtomAccess`). From it:

* `atomAccess_blockPalette`: the isotropic binary `W(1/2)^{⊗e}` is a
  zero-free point of the all-ones component of the tied-free frame of the core
  palette (the strict Ising point `T_i`, `uniformHalf_mem_frameZero`), paid by
  the point payment, so the whole block palette has atom access;
* `blockAccess_of_atoms`: the positive tests of the frame (with the graph
  writer) and the Boolean step of Lemma 27.12 at every frame group (base access
  by the point and tied payments; the matchgate extraction);
* `momentFormTheorem_of_cableAtoms`: `MomentFormTheorem` from the crossed test
  on the outer code (`OCodeTestStatement`), the graph writer, the two payments
  and the atom access of the cables.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Hardness.Ordinary.Channel PlanarHom PlanarHom.FiniteLanguageAliases
open PlanarHom.Complexity.MixedCode SymPlGH.HolantNetwork SymPlGH.MixedTriangles
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.Core SymPlGH
open scoped ComplexConjugate Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}
  {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)

/-- The atoms of the block palette are those of the core palette and the
isotropic binary. -/
theorem blockPalette_mem_cases {n : ℕ} {b : Cable C} {m : ℕ}
    {f : SymPlGH.Hardness.Sorted.Cycles.Tensor C.e} (hf : f ∈ blockPalette C n b (1 / 2) m) :
    f ∈ blockPaletteCore C n b m ∨ (m = 2 ∧ f = isoTensor C (1 / 2)) := by
  unfold blockPalette at hf
  unfold blockPaletteCore
  split_ifs at hf ⊢ with h1 h2 h4
  · exact Or.inl hf
  · rcases hf with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨h2, rfl⟩
  · exact Or.inl hf
  · exact hf.elim

/-- The isotropic tensor at `1/2` reads as the uniform half Ising kernel. -/
theorem isoTensor_half_read (F : ExactFieldPresentation) (x y : PlanarHom.Boolean.Cube C.e) :
    isoTensor C (1 / 2) [x, y] = F.complexEmbedding (uniformHalfIsingKernel F.K C.e x y) := by
  rw [uniformHalfIsingKernel_embed, isoTensor_pair]

/-- **Atom access of the block palette** (Lemmas 37.3 and 21.5): the isotropic binary
`W(1/2)^{⊗e}` is paid as a zero-free point of the tied-free frame of the core
palette. -/
theorem atomAccess_blockPalette (point : HolantPointPayment) {n : ℕ} {b : Cable C}
    {h : ℕ} (host : SymPlGH.GHStatement.Presentation h) (F : ExactFieldPresentation)
    {d : ℕ} (cube : Fin d ≃ PlanarHom.Boolean.Cube C.e)
    (access : AtomAccess host F (blockPaletteCore C n b) cube)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (hcore : ∀ {k : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor C.e}, f ∈ blockPaletteCore C n b k →
      ∀ l : List (PlanarHom.Boolean.Cube C.e), l.length = k → f l ∈ coeffField F) :
    AtomAccess host F (blockPalette C n b (1 / 2)) cube := by
  let _ : CharZero F.K := F.charZero
  have hT : isingTensor C b.1 ∈ blockPaletteCore C n b 2 := by simp [blockPaletteCore]
  choose T hTv using fun x y => hcore hT [x, y] rfl
  have hTmem : (Matrix.of fun x y => T x y) ∈ frameZero F (blockPaletteCore C n b) :=
    mem_frameZero_of_genPal (GenPal.atom hT) fun x y => (hTv x y).symm
  have half := uniformHalf_mem_frameZero F _ (Matrix.of fun x y => T x y) hTmem (C.ρ b.1)
    (fun c => ⟨C.ρ_pos _ c, C.ρ_lt_one _ c⟩) fun x y => by
      simp only [Matrix.of_apply]
      rw [hTv x y]
      simp [isingTensor, ising_toZ]
  refine atomAccess_extend_point point host F (blockPaletteCore C n b) (blockPalette C n b (1 / 2)) cube
    access hS hcore (uniformHalfIsingKernel F.K C.e) half (fun x y => ?_) (fun x y => ?_)
    (fun hf => ?_)
  · simp only [uniformHalfIsingKernel]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by split_ifs <;> norm_num
  · rw [uniformHalfIsingKernel_embed, uniformHalfIsingKernel_embed, Complex.conj_ofReal,
      PlanarHom.Boolean.tensor_symm]
  · rcases blockPalette_mem_cases C hf with hc | ⟨rfl, rfl⟩
    · exact Or.inl hc
    · exact Or.inr ⟨rfl, fun x y => isoTensor_half_read C F x y⟩

/-- **The access of the block palette** (`BlockAccess`, Lemmas 37.3 and 37.5) from
the atom access of the core palette, the graph writer, the two payments and
the matchgate extraction of Lemma 27.12. -/
theorem blockAccess_of_atoms (extract : MatchgateExtraction) (point : HolantPointPayment)
    (tied : HolantTiedPayment)
    (writer : ∀ (F : ExactFieldPresentation) {e d : ℕ} (cube : Fin d ≃ PlanarHom.Boolean.Cube e),
      PumpOne.GraphHolantWriter F cube)
    (nh : ¬ IsTuringHard P) {n : ℕ}
    (atoms : ∀ b : Cable C, Live C n b → ∃ (F : ExactFieldPresentation)
      (_ : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
      (_ : ∀ {k : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor C.e}, f ∈ blockPaletteCore C n b k →
        ∀ l : List (PlanarHom.Boolean.Cube C.e), l.length = k → f l ∈ coeffField F)
      (d : ℕ) (cube : Fin d ≃ PlanarHom.Boolean.Cube C.e), AtomAccess P F (blockPaletteCore C n b) cube) :
    BlockAccess C n (1 / 2) := by
  intro b hb
  obtain ⟨F, hS, hcore, d, cube, acc⟩ := atoms b hb
  have hpal : ∀ {k : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor C.e}, f ∈ blockPalette C n b (1 / 2) k →
      ∀ l : List (PlanarHom.Boolean.Cube C.e), l.length = k → f l ∈ coeffField F := by
    intro k f hf l hl
    rcases blockPalette_mem_cases C hf with hc | ⟨rfl, rfl⟩
    · exact hcore hc l hl
    · match l, hl with
      | [x, y], _ => rw [isoTensor_half_read C F x y]; exact ⟨_, rfl⟩
  have accP := atomAccess_blockPalette C point P F cube acc hS hcore
  have hw : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨F, hS, hpal, chart_frameZero_of_atoms P nh F _ cube (writer F cube) accP hS hpal
    (half_blockPalette C n b hw F hpal), ?_⟩
  intro m grp frame hframe Q hQ hnorm hone F₁ g
  exact extract P nh grp (PlaneClass.ofFrame F (blockPalette C n b (1 / 2)) hS hpal frame hframe)
    (blockPalette C n b (1 / 2)) (fun _ _ => Iff.rfl) F rfl cube
    (baseAccess_of_atoms point tied P C.one_le_e F _ cube accP hS hpal grp frame hframe)
    (cut_binaries _) 4 Q hQ hnorm hone F₁ g

/-- **The atom access of the cables** (Lemmas 37.3 and 37.5): at every separated
chart of a selected pump, on every live cable of every moment that is not
identically zero, the plane Holant problem of the core block palette (the
cabled unary, the active block and the four-root tensor, with their conjugate
mirrors, `eq3`, the zero binary and the identity binary), read over an exact
field closed under conjugation on the cube colours, reduces to the host. -/
def CableAtomStatement : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
    ¬ IsTuringHard P → ∀ X, IsExtremalPump P L X → ∀ C : SeparatedChart P L X,
      ∀ n, (∃ c, classMoment L n c ≠ 0) → ∀ b : Cable C, Live C n b →
        ∃ (F : ExactFieldPresentation) (_ : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
          (_ : ∀ {k : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor C.e}, f ∈ blockPaletteCore C n b k →
            ∀ l : List (PlanarHom.Boolean.Cube C.e), l.length = k → f l ∈ coeffField F)
          (d : ℕ) (cube : Fin d ≃ PlanarHom.Boolean.Cube C.e), AtomAccess P F (blockPaletteCore C n b) cube

/-- **S3** (Theorem 37.6) from the graph writer, the payments of frame tables at
the Holant level and the atom access of the cables; the crossed test on the outer
code is the crossing test (Lemma 32.5), and the matchgate extraction
(`Cycles.Extract.matchgateExtraction`) and the nonnegative class theorem
(`Chart.actual_nonnegative_class_theorem`) are proved. -/
theorem momentFormTheorem_of_cableAtoms'_printed
    (writer : ∀ (F : ExactFieldPresentation) {e d : ℕ} (cube : Fin d ≃ PlanarHom.Boolean.Cube e),
      PumpOne.GraphHolantWriter F cube)
    (point : HolantPointPayment) (tied : HolantTiedPayment) (atoms : CableAtomStatement) :
    MomentFormTheorem := by
  refine momentFormTheorem_of fun P L hdiag hord nh X hX C n hn => ?_
  obtain ⟨hA, hE⟩ := lines_of C nh hX hdiag
    (fun ι => residualNoPump_of_exact Chart.actual_nonnegative_class_theorem hdiag nh hX C ι
      (exactOCrossedTest_printed nh hX C))
    (fun ι => residualTorsion nh hX C ι) n
  have hw : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  exact ⟨blockClasses_of_access C hw (blockAccess_of_atoms C Extract.matchgateExtraction point tied
    writer nh (atoms P L hdiag hord nh X hX C n hn)), hA, hE⟩

/-- **S3** (Theorem 37.6) from the crossed test on the outer code, the
graph writer, the payments of frame tables at the Holant level and the atom
access of the cables. -/
theorem momentFormTheorem_of_cableAtoms' (_stmt : OCodeTestStatement)
    (writer : ∀ (F : ExactFieldPresentation) {e d : ℕ} (cube : Fin d ≃ PlanarHom.Boolean.Cube e),
      PumpOne.GraphHolantWriter F cube)
    (point : HolantPointPayment) (tied : HolantTiedPayment) (atoms : CableAtomStatement) :
    MomentFormTheorem :=
  momentFormTheorem_of_cableAtoms'_printed writer point tied atoms

/-- **S3** (Theorem 37.6) from the graph writer and its open form, the Holant
product interpolation (Lemma 21.2) and the atom access of the cables; the
crossed test on the outer code is the crossing test (Lemma 32.5). -/
theorem momentFormTheorem_of_cableAtoms_printed
    (writer : ∀ (F : ExactFieldPresentation) {e d : ℕ} (cube : Fin d ≃ PlanarHom.Boolean.Cube e),
      PumpOne.GraphHolantWriter F cube)
    (openWriter : OpenGraphWriter) (interp : HolantProductInterpolation) (atoms : CableAtomStatement) :
    MomentFormTheorem :=
  momentFormTheorem_of_cableAtoms'_printed writer (holantPointPayment_of interp openWriter)
    (holantTiedPayment_of interp) atoms

/-- **S3** (Theorem 37.6) from the crossed test on the outer code, the
graph writer and its open form, the Holant product interpolation (Lemma 21.2)
and the atom access of the cables. -/
theorem momentFormTheorem_of_cableAtoms (stmt : OCodeTestStatement)
    (writer : ∀ (F : ExactFieldPresentation) {e d : ℕ} (cube : Fin d ≃ PlanarHom.Boolean.Cube e),
      PumpOne.GraphHolantWriter F cube)
    (openWriter : OpenGraphWriter) (interp : HolantProductInterpolation) (atoms : CableAtomStatement) :
    MomentFormTheorem :=
  momentFormTheorem_of_cableAtoms' stmt writer (holantPointPayment_of interp openWriter)
    (holantTiedPayment_of interp) atoms

end SymPlGH.Hardness.Ordinary.Moments
