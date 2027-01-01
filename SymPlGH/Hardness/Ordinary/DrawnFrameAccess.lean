module

public import SymPlGH.Hardness.Ordinary.BalancedLibrary
public import SymPlGH.Hardness.Sorted.CyclesDrawn
public import SymPlGH.Problem.PromiseQueries
public import SymPlGH.Hardness.Ordinary.PaletteSub
public import SymPlGH.Hardness.Ordinary.AccessNeutral

/-!
# Access of the tied-free binaries of a drawn palette

Lemma 21.5 asks for access of the plane graphs over every finite family of
tied-free binaries of a class palette. When the atoms of the palette, their
mirrors, `eq3` and the identity cup are balanced drawings over binary labels
on the cube with undirected access, every tied-free binary is a multiple of
the table of a plane template carrying charge zero
(`exists_template_of_frameActual_drawn`), so finitely many of them are paid
as neutral labels (`access_frameActual_of_drawn`), and alone, with zero
charges, they have the directed access of the frame theorem
(`paletteAccess_frameActual_of_drawn`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open PlanarHom PlanarHom.Boolean SymPlGH
open SymPlGH.Hardness.Sorted.Cycles
open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open scoped Classical

variable {e b : ℕ} {F : ExactFieldPresentation} (M : Fin b → Matrix (Cube e) (Cube e) F.K)
  (charge : Fin b → ℤ) (pal : ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor e))

/-- The hypothesis that a palette is drawn over the labels. -/
structure PaletteDrawn : Prop where
  cup : cupTensor ∈ (balancedLibrary M charge).values 2
  atom : ∀ {n : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e}, f ∈ pal n →
    Drawn F.complexEmbedding (balancedLibrary M charge) n f
  mirror : ∀ {n : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e}, f ∈ pal n →
    Drawn F.complexEmbedding (balancedLibrary M charge) n (mirrorT f)
  equality : Drawn F.complexEmbedding (balancedLibrary M charge) 3 eq3

variable {M charge pal}

/-- For a drawn palette, every frame-actual binary is a scalar multiple of the interaction of a
    planar two-terminal template carrying zero charge. -/
theorem exists_template_of_frameActual_drawn (drawn : PaletteDrawn M charge pal)
    {A : Matrix (Cube e) (Cube e) F.K} (hA : A ∈ SymPlGH.Hardness.Sorted.PumpOne.frameActual F pal) :
    ∃ (T : PlanarHom.FixedGadgetNetwork.Template) (ht : T.code.Valid b 0) (hb : T.boundary = 2) (c : F.K),
      PlanarHom.TwoTerminal.PlanarEdgeGadget (T.edgeGadget hb ht) ∧ CarriesU T hb ht charge 0 ∧
        A = c • PlanarHom.EdgeSubstitution.templateInteraction T M Fin.elim0 := by
  obtain ⟨f, hf, hc⟩ := hA
  obtain ⟨c₀, Tv, hT, read⟩ := genPal_drawn (coeffField F) (fun z hz => hz) pal drawn.cup
    drawn.atom drawn.mirror drawn.equality hf
  obtain ⟨T, ht, hb, plane, carries, value⟩ := exists_template_of_balancedTwo M charge hT
  refine ⟨T, ht, hb, c₀, plane, carries, ?_⟩
  rw [value]
  ext x y
  apply F.complexEmbedding.injective
  have entry := (hc [x, y]).1 rfl
  simp only [binCoord, List.length_cons, List.length_nil, ↓reduceIte, List.getD_cons_zero,
    List.getD_cons_succ] at entry
  rw [← entry]
  have := read ![x, y]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, map_mul]
  simpa [List.ofFn_succ] using this

variable {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)

/-- **Finitely many tied-free binaries appended** as neutral labels. -/
theorem access_frameActual_of_drawn (drawn : PaletteDrawn M charge pal)
    (access : BinaryPaletteAccessU host F M charge) {a : ℕ}
    (Ms : Fin a → Matrix (Cube e) (Cube e) F.K)
    (hMs : ∀ l, Ms l ∈ SymPlGH.Hardness.Sorted.PumpOne.frameActual F pal) :
    BinaryPaletteAccessU host F (appendFamily M Ms) (appendFamily charge (fun _ : Fin a => 0)) := by
  choose T ht hb c plane carries read using fun l => exists_template_of_frameActual_drawn drawn (hMs l)
  obtain ⟨pay⟩ := exists_promisePaidNeutralTemplateFamily undirectedPromise F.planarHomBasis M charge
    T ht hb c plane carries
  have hMs' : (fun i => c i • PlanarHom.EdgeSubstitution.templateInteraction (T i) M Fin.elim0) = Ms :=
    (funext read).symm
  rw [hMs'] at pay
  obtain ⟨query⟩ := access
  exact ⟨query.comp pay⟩

/-- **The access of the positive tests Lemma 21.5** for a drawn palette. -/
theorem paletteAccess_frameActual_of_drawn (drawn : PaletteDrawn M charge pal)
    (access : BinaryPaletteAccessU host F M charge) (a : ℕ)
    (Ms : Fin a → Matrix (Cube e) (Cube e) F.K)
    (hMs : ∀ l, Ms l ∈ SymPlGH.Hardness.Sorted.PumpOne.frameActual F pal) :
    SymPlGH.Hardness.Sorted.PaletteAccess host F Ms (fun _ => 0) := by
  have h1 := access_frameActual_of_drawn host drawn access Ms hMs
  have h2 := binaryPaletteAccessU_sub host F _ _ (fun l : Fin a => Fin.natAdd b l) h1
  have tables : (appendFamily M Ms ∘ fun l : Fin a => Fin.natAdd b l) = Ms :=
    funext fun l => appendFamily_new M Ms l
  have charges : (appendFamily charge (fun _ : Fin a => (0 : ℤ)) ∘ fun l : Fin a => Fin.natAdd b l) =
      fun _ => 0 := funext fun l => appendFamily_new _ _ l
  rw [tables, charges] at h2
  exact paletteAccess_of_U_zero host F Ms _ (fun _ => rfl) h2

end SymPlGH.Hardness.Ordinary
