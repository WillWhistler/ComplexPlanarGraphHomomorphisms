module

public import SymPlGH.Hardness.Ordinary.ClassAdjoinable
public import SymPlGH.Problem.ConstantDomainClassPalette
public import SymPlGH.Problem.RealNonnegativePublicDichotomy
public import SymPlGH.Problem.Public.PublicMixedFiniteQuery
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent

/-!
# The planar nonnegative theorem for adjoinable class matrices

Theorem 33.4 (first
step), Lemma 31.2 (first sentence) and
Lemmas 31.2 and 31.3: an adjoinable
class matrix of a nonhard ordinary sheet whose complex values are real,
nonnegative and symmetric satisfies the structural condition of Liu and
Meng, Theorem 1.1 (`PlanarHom.Structures.NonnegativeClass`).

The palette carrying the class matrix (`ClassAdjoinable.exists_palette`)
collapses its uniform physical fibres to a public problem on the class
alphabet (`constantDomainClassPaletteStructuredFiniteQuery`), which is
then not hard, and the nonnegative branch
(`realNonnegative_publicClass_of_notHard`) classifies it.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open scoped Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **The public class problem of a carried class matrix is not hard**
when the sheet is not hard. -/
theorem ClassPalette.exists_notHard_classPresentation (Pal : ClassPalette P)
    {R : Matrix (Fin L.order) (Fin L.order) Qbar} (h : Pal.Carries (classPullback L R))
    (hsym : ∀ a b, R a b = R b a) (nh : ¬ IsTuringHard P) :
    ∃ Q : Presentation L.order, (∀ a b, Q.field.intoQbar (Q.interaction.table a b) = R a b) ∧
      ¬ IsTuringHard Q := by
  obtain ⟨l, hl, Y, readY, valY⟩ := Pal.exists_classRead h
  let Q : Presentation L.order :=
    { field := Pal.F
      interaction :=
        { table := Y
          symmetric := fun a b => by
            apply Pal.F.intoQbar.injective
            rw [valY, valY, hsym] } }
  obtain ⟨access⟩ := Pal.access
  let collapse := constantDomainClassPaletteStructuredFiniteQuery Pal.F.planarHomBasis Pal.M Pal.U
    Pal.dom Pal.B Pal.T (fun _ : Fin 1 => l) Pal.tag (fun _ => hl) (fun x => L.rowClass x.val)
    L.rowSize L.rowSize_pos Pal.card_fibre (fun _ => Y) (fun _ x y => readY x.val y.val)
  have query : PublicFiniteQuery Q P :=
    access.comp (collapse.comp (publicToOneLabelMixedFiniteQuery Q))
  exact ⟨Q, valY, notTuringHard_of_publicFiniteQuery Q P query nh⟩

/-- **The planar nonnegative theorem for adjoinable class matrices**
(Lemma 31.2): a real nonnegative symmetric adjoinable class
matrix of a nonhard sheet has the Liu–Meng structure. -/
theorem nonnegativeClass_of_adjoinable (nh : ¬ IsTuringHard P)
    {R : Matrix (Fin L.order) (Fin L.order) Qbar} (hR : ClassAdjoinable L R)
    (X : Matrix (Fin L.order) (Fin L.order) ℝ)
    (hX : ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = (X a b : ℂ))
    (hsym : ∀ a b, X a b = X b a) (hnn : ∀ a b, 0 ≤ X a b) :
    PlanarHom.Structures.NonnegativeClass X := by
  obtain ⟨Pal, -, carries⟩ := ClassAdjoinable.exists_palette L hR (initialPalette P)
    (initialPalette_carries_edge P)
  have hRsym (a b : Fin L.order) : R a b = R b a := by
    apply SymPlGH.Bridge.qbarComplexEmbedding.injective
    rw [hX, hX, hsym]
  obtain ⟨Q, readQ, nhQ⟩ := Pal.exists_notHard_classPresentation carries hRsym nh
  have readC (a b : Fin L.order) :
      Q.field.complexEmbedding (Q.interaction.table a b) = (X a b : ℂ) := by
    change SymPlGH.Bridge.qbarComplexEmbedding (Q.field.intoQbar _) = _
    rw [readQ, hX]
  have classifies := realNonnegative_publicClass_of_notHard Q
    (fun a b => ⟨X a b, readC a b⟩)
    (fun a b => by rw [readC, Complex.ofReal_re]; exact hnn a b) nhQ
  simp only [readC, Complex.ofReal_re] at classifies
  exact classifies

/-- **The support form** (Lemma 31.2): under the Liu–Meng structure every
connected component of the support is complete with loops at every
vertex, or complete bipartite between two sides (a single vertex without
loop being the bipartite case with one empty side). -/
theorem supportForm_of_nonnegativeClass {C : Type} {X : Matrix C C ℝ}
    (h : PlanarHom.Structures.NonnegativeClass X) :
    ∃ (t : ℕ) (block : C → Fin t), (∀ a b, block a ≠ block b → X a b = 0) ∧
      ∀ r, (∀ a b, block a = r → block b = r → X a b ≠ 0) ∨
        ∃ side : C → Bool, ∀ a b, block a = r → block b = r → (X a b ≠ 0 ↔ side a ≠ side b) := by
  obtain ⟨t, block, -, across, blocks⟩ := h
  refine ⟨t, block, across, fun r => ?_⟩
  rcases blocks r with ⟨e, hM⟩ | ⟨k, d, hk, a, ρ, ha, hρ, e, hM⟩ |
      ⟨k, l, d, hk, hl, a, b, ρ, ha, hb, hρ, e, hM⟩
  · refine Or.inr ⟨fun _ => true, fun x y hx hy => ?_⟩
    have := hM ⟨x, hx⟩ ⟨y, hy⟩
    simp only at this
    simp [this]
  · refine Or.inl fun x y hx hy => ?_
    have := hM ⟨x, hx⟩ ⟨y, hy⟩
    simp only at this
    rw [this]
    exact (mul_pos (mul_pos (ha _) (ha _)) (PlanarHom.Boolean.tensor_pos hρ _ _)).ne'
  · let side : C → Bool := fun x => if hx : block x = r then (e ⟨x, hx⟩).1.isLeft else true
    have sideRead (x : C) (hx : block x = r) : side x = (e ⟨x, hx⟩).1.isLeft := by
      simp [side, hx]
    refine Or.inr ⟨side, fun x y hx hy => ?_⟩
    have := hM ⟨x, hx⟩ ⟨y, hy⟩
    simp only at this
    rw [this, sideRead x hx, sideRead y hy]
    have tpos := PlanarHom.Boolean.tensor_pos hρ (e ⟨x, hx⟩).2 (e ⟨y, hy⟩).2
    rcases (e ⟨x, hx⟩).1 with i | j <;> rcases (e ⟨y, hy⟩).1 with i' | j' <;>
      simp only [PlanarHom.Structures.bipartiteAmplitude, Sum.isLeft_inl, Sum.isLeft_inr,
        zero_mul, ne_eq, not_true_eq_false, Bool.true_eq_false, Bool.false_eq_true,
        not_false_eq_true, iff_true]
    · exact (mul_pos (mul_pos (ha _) (hb _)) tpos).ne'
    · exact (mul_pos (mul_pos (ha _) (hb _)) tpos).ne'

/-- **The support form for adjoinable class matrices** (Lemma 31.2). -/
theorem supportForm_of_adjoinable (nh : ¬ IsTuringHard P)
    {R : Matrix (Fin L.order) (Fin L.order) Qbar} (hR : ClassAdjoinable L R)
    (X : Matrix (Fin L.order) (Fin L.order) ℝ)
    (hX : ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = (X a b : ℂ))
    (hsym : ∀ a b, X a b = X b a) (hnn : ∀ a b, 0 ≤ X a b) :
    ∃ (t : ℕ) (block : Fin L.order → Fin t), (∀ a b, block a ≠ block b → X a b = 0) ∧
      ∀ r, (∀ a b, block a = r → block b = r → X a b ≠ 0) ∨
        ∃ side : Fin L.order → Bool,
          ∀ a b, block a = r → block b = r → (X a b ≠ 0 ↔ side a ≠ side b) :=
  supportForm_of_nonnegativeClass (nonnegativeClass_of_adjoinable nh hR X hX hsym hnn)

end SymPlGH.Hardness.Ordinary
