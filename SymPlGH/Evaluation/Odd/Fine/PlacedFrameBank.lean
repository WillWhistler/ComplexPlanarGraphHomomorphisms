module

public import SymPlGH.Evaluation.Odd.Fine.PaletteFrameBank
public import SymPlGH.Even.Direct.Even.EvenRouteBankLetters

/-!
# The bank of frame matrices from placements of the codes and the letters (Theorem 14.1 and Lemma 13.19)

Theorem 14.1 (letters on ports of the palette), Lemma 13.19.

A chart whose identity is a member vanishes off the typed colour tuples (`typed_of_wire`): the identity
is read from a table that vanishes there. Codes and letters placed on ports of the palette
(`PortPlacement`) give the data of a palette frame bank (`PaletteFrameData.ofPlacements`). Passages of
the codes through the letters at their ports are passages at their words (`slotPasses_ofPlacements`).
A nonzero natural multiple of a member is a member, and conversely (`bank_of_natCast_smul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
open scoped Kronecker

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr}

/-- **A chart whose identity is a member vanishes off the typed colour tuples.** -/
theorem typed_of_wire {a : ℕ} {I : Type} [Fintype I] [DecidableEq I] {u : Fin a → Bool}
    {p : Fin a → Pal.PortCurrent} {C : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ}
    (h : (1 : Matrix I I ℂ) ∈ Pal.currentCodeMapBank u u p p C C) :
    ∀ z, ¬ (∀ j, shoreSide (z j) = u j) → ∀ x, C z x = 0 := by
  intro z hz x
  obtain ⟨G, g, hg, ht⟩ := h
  have e := congrFun (congrFun ht z) z
  rw [Matrix.map_apply, table_eq_zero_of_untyped Pal G z z (fun hh => hz hh.1), map_zero,
    Matrix.mul_one, Matrix.smul_apply, Matrix.mul_apply] at e
  have hg' : Pr.field.complexEmbedding g ≠ 0 := (map_ne_zero _).mpr hg
  have hs : ∑ y, C z y * star (C z y) = 0 := by
    have := e.symm
    rw [smul_eq_mul, mul_eq_zero] at this
    rcases this with h0 | h0
    · exact absurd h0 hg'
    · simpa [Matrix.conjTranspose_apply] using h0
  have hr : ∑ y, Complex.normSq (C z y) = 0 := by
    have := congrArg Complex.re hs
    simpa [Complex.mul_conj, Complex.re_sum] using this
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg (C z y))).mp hr x
    (Finset.mem_univ x)
  exact Complex.normSq_eq_zero.mp this

/-- **A nonzero natural multiple of a matrix is a member only if the matrix is.** -/
theorem bank_of_natCast_smul {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin a → Bool}
    {v : Fin b → Bool} {p : Fin a → Pal.PortCurrent} {p' : Fin b → Pal.PortCurrent}
    {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ} {M : Matrix J I ℂ}
    {N : ℕ} (hN : N ≠ 0) (h : (N : ℂ) • M ∈ Pal.currentCodeMapBank u v p p' A B) :
    M ∈ Pal.currentCodeMapBank u v p p' A B := by
  obtain ⟨G, g, hg, ht⟩ := h
  refine ⟨G, g * N, mul_ne_zero hg ?_, ?_⟩
  · intro h0
    have := congrArg Pr.field.complexEmbedding h0
    rw [map_natCast, map_zero] at this
    exact hN (by exact_mod_cast this)
  · rw [ht, map_mul, map_natCast, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

/-- **Finitely many rays of members at isometric charts** from finitely many rays of the boundary
gadgets on the contour: a member is the compression of the read table of its operator by the charts, up
to a nonzero scalar. -/
theorem bank_rays_finite {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent}
    {p' : Fin b → R.PortCurrent} {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ}
    {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour u v)).Finite) :
    (projectiveRay ℂ '' R.currentCodeMapBank u v p p' A B).Finite := by
  let tensors := Set.range fun G : MarkedRectangularOperator R u v p p' => G.gadget.tensor
  have finiteTensors : (projectiveRay P.field.K '' tensors).Finite := by
    apply (finite.insert ⊥).subset
    rintro _ ⟨f, ⟨G, rfl⟩, rfl⟩
    change projectiveRay P.field.K G.gadget.tensor ∈ _
    by_cases live : G.gadget.tensor ≠ 0
    · exact Set.mem_insert_of_mem _ ⟨G.gadget, live, rfl⟩
    · rw [not_ne_iff.mp live, projectiveRay_zero]
      exact Set.mem_insert _ _
  let entries : ((Fin (a + b) → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K]
      ((Fin b → Fin l ⊕ Fin r) × (Fin a → Fin l ⊕ Fin r) → P.field.K) :=
    ⟨⟨fun f x => f (operatorContour x.2 x.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have finiteEntries := finite_projectiveRay_image P.field.K entries tensors finiteTensors
  have finiteMapped := finite_projectiveRays_coefficientMap P.field.complexEmbedding _ finiteEntries
  let compressed : ((Fin b → Fin l ⊕ Fin r) × (Fin a → Fin l ⊕ Fin r) → ℂ) →ₗ[ℂ] Matrix J I ℂ := {
    toFun f := Bᴴ * (Matrix.of fun y x => f (y, x)) * A
    map_add' f g := by
      change Bᴴ * ((Matrix.of fun y x => f (y, x)) + Matrix.of (fun y x => g (y, x))) * A = _
      rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' c f := by
      change Bᴴ * (c • Matrix.of (fun y x => f (y, x))) * A = _
      rw [Matrix.mul_smul, Matrix.smul_mul]
      rfl }
  apply (finite_projectiveRay_image ℂ compressed _ finiteMapped).subset
  rintro _ ⟨M, ⟨G, g, hg, ht⟩, rfl⟩
  refine ⟨compressed (P.field.complexEmbedding ∘ entries G.gadget.tensor),
    ⟨_, ⟨entries G.gadget.tensor, ⟨G.gadget.tensor, ⟨G, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  have table : (Matrix.of fun y x => P.field.complexEmbedding (entries G.gadget.tensor (y, x))) =
      G.table.map P.field.complexEmbedding := rfl
  change projectiveRay ℂ (Bᴴ * (Matrix.of fun y x => P.field.complexEmbedding
    (entries G.gadget.tensor (y, x))) * A) = _
  rw [table, ht, Matrix.mul_smul, Matrix.smul_mul,
    projectiveRay_smul_nonzero ℂ _ ((map_ne_zero _).mpr hg)]
  congr 1
  calc Bᴴ * (B * M * Aᴴ) * A = (Bᴴ * B) * M * (Aᴴ * A) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hA, hB, Matrix.one_mul, Matrix.mul_one]

namespace PaletteFrameData

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]

/-- **The palette data of placed codes and letters.** -/
def ofPlacements (codePl : ∀ s, PortPlacement Pal (F.X s)) (letterPl : ∀ a, PortPlacement Pal (Y a))
    (emptyWire : (1 : Matrix Unit Unit ℂ) ∈ Pal.currentCodeMapBank (shores (.empty : Word (Letter Pal)))
      (shores (.empty : Word (Letter Pal))) (currents (.empty : Word (Letter Pal)))
      (currents (.empty : Word (Letter Pal))) (emptyChart q) (emptyChart q)) :
    PaletteFrameData Pal F Y where
  codeWord s := (codePl s).word
  codeChart s := (codePl s).wordChart
  codeIso s := (codePl s).wordChart_iso
  codeWire s := (codePl s).wordChart_wire
  letterWord a := (letterPl a).word
  letterChart a := (letterPl a).wordChart
  letterIso a := (letterPl a).wordChart_iso
  letterWire a := (letterPl a).wordChart_wire
  emptyWire := emptyWire

/-- **Passages at the ports are passages at the words.** -/
theorem slotPasses_ofPlacements (codePl : ∀ s, PortPlacement Pal (F.X s))
    (letterPl : ∀ a, PortPlacement Pal (Y a))
    (emptyWire : (1 : Matrix Unit Unit ℂ) ∈ Pal.currentCodeMapBank (shores (.empty : Word (Letter Pal)))
      (shores (.empty : Word (Letter Pal))) (currents (.empty : Word (Letter Pal)))
      (currents (.empty : Word (Letter Pal))) (emptyChart q) (emptyChart q))
    {P : ∀ a, F.Carrier (Y a)}
    (h : ∀ a s, (P a).pass s ∈ Pal.ScaledMem (Fin.append (codePl s).shore (letterPl a).shore)
      (Fin.append (letterPl a).shore (codePl s).shore) (Fin.append (codePl s).current (letterPl a).current)
      (Fin.append (letterPl a).current (codePl s).current)
      (orderedProductChart (codePl s).chart (letterPl a).chart)
      (orderedProductChart (letterPl a).chart (codePl s).chart)) :
    (ofPlacements codePl letterPl emptyWire).SlotPasses P := by
  intro a s
  obtain ⟨c, hc, hm⟩ := h a s
  exact ⟨c, hc, PortPlacement.mem_tensorWord (codePl s) (letterPl a) hm⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]

/-- **Finitely many rays at the charts of the frame beside the words**, from finitely many rays of the
boundary gadgets of the palette on every word. -/
theorem raysFinite (D : PaletteFrameData Pal F Y) {n : ℕ} (sort : Fin (n + 2) → σ)
    (finite : ∀ {m : ℕ} (word : Fin m → Bool), (ResidueBoundaryGadget.rays Pal word).Finite) :
    D.RaysFinite sort := fun u v =>
  bank_rays_finite (D.full_iso sort u) (D.full_iso sort v) (finite _)

end PaletteFrameData

end SymPlGH.Evaluation.Odd.Fine
