module

public import SymPlGH.Hardness.Ordinary.ClassStack
public import SymPlGH.Hardness.Ordinary.ClassDiamond
public import SymPlGH.Hardness.Ordinary.GradedLines

@[expose] public section

attribute [local simp] Function.swap

/-!
# Exact adjoinable class matrices and the charged edge in a palette

Lemmas 31.2 and 31.3 (the realization rule): the pieces of a
level of the chart on the class alphabet.

* `ExactAdjoinable L M`: the real class matrix `M` is the exact complex
  reading of an adjoinable class matrix; equivalently it is real
  adjoinable with algebraic entries (`exactAdjoinable_iff`).
* `classIdentity_adjoinable`: the class identity is adjoinable (the even
  monoid contains the identity, `evenMonoid`).
* `ClassPalette.exists_carries_edgePower`: every positive pointwise power
  of the physical edge, in particular the bundle `H̄` of `h - 1` parallel
  edges, is carried by a palette extending one that carries the edge.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **Exact adjoinable real class matrices**. -/
def ExactAdjoinable (L : OrdLift P) (M : Matrix (Fin L.order) (Fin L.order) ℝ) : Prop :=
  ∃ R, ClassAdjoinable L R ∧ ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = M a b

/-- An exactly adjoinable class matrix is real adjoinable. -/
theorem ExactAdjoinable.real_adjoinable {M : Matrix (Fin L.order) (Fin L.order) ℝ}
    (h : ExactAdjoinable L M) : RealAdjoinable L M := by
  obtain ⟨R, hR, read⟩ := h
  exact ⟨R, 1, one_pos, hR, fun a b => by rw [read, one_mul]⟩

/-- A class matrix is exactly adjoinable exactly when it is real adjoinable with algebraic entries. -/
theorem exactAdjoinable_iff {M : Matrix (Fin L.order) (Fin L.order) ℝ} :
    ExactAdjoinable L M ↔ RealAdjoinable L M ∧
      ∀ a b, ∃ γ : Qbar, SymPlGH.Bridge.qbarComplexEmbedding γ = M a b := by
  constructor
  · intro h
    refine ⟨h.real_adjoinable, fun a b => ?_⟩
    obtain ⟨R, -, read⟩ := h
    exact ⟨R a b, read a b⟩
  · rintro ⟨h, alg⟩
    exact h.exists_exact alg

namespace ExactAdjoinable

/-- An algebraic multiple of an exactly adjoinable class matrix is exactly adjoinable. -/
theorem smul {M : Matrix (Fin L.order) (Fin L.order) ℝ} (h : ExactAdjoinable L M) (γ : Qbar) (c : ℝ)
    (hγ : SymPlGH.Bridge.qbarComplexEmbedding γ = c) : ExactAdjoinable L (fun a b => c * M a b) := by
  obtain ⟨R, hR, read⟩ := h
  exact ⟨γ • R, hR.smul γ, fun a b => by
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, hγ, read]; push_cast; ring⟩

/-- The entrywise product of two exactly adjoinable class matrices is exactly adjoinable. -/
theorem had {M N : Matrix (Fin L.order) (Fin L.order) ℝ} (hM : ExactAdjoinable L M)
    (hN : ExactAdjoinable L N) : ExactAdjoinable L (fun a b => M a b * N a b) := by
  obtain ⟨R, hR, readR⟩ := hM
  obtain ⟨S, hS, readS⟩ := hN
  exact ⟨Matrix.of fun a b => R a b * S a b, hR.parallel hS, fun a b => by
    rw [Matrix.of_apply, map_mul, readR, readS]; push_cast; ring⟩

/-- The product of two exactly adjoinable class matrices is exactly adjoinable. -/
theorem mul {M N : Matrix (Fin L.order) (Fin L.order) ℝ} (hM : ExactAdjoinable L M)
    (hN : ExactAdjoinable L N) : ExactAdjoinable L (M * N) := by
  obtain ⟨R, hR, readR⟩ := hM
  obtain ⟨S, hS, readS⟩ := hN
  refine ⟨R * S, hR.series hS, fun a b => ?_⟩
  simp only [Matrix.mul_apply, map_sum, map_mul, readR, readS]
  push_cast
  rfl

/-- The transpose of an exactly adjoinable class matrix is exactly adjoinable. -/
theorem transpose {M : Matrix (Fin L.order) (Fin L.order) ℝ} (h : ExactAdjoinable L M) :
    ExactAdjoinable L M.transpose := by
  obtain ⟨R, hR, read⟩ := h
  exact ⟨R.transpose, hR.transpose, fun a b => read b a⟩

/-- The real diamond of a symmetric exactly adjoinable class matrix is exactly adjoinable. -/
theorem diam {M : Matrix (Fin L.order) (Fin L.order) ℝ} (h : ExactAdjoinable L M)
    (hsym : ∀ a b, M a b = M b a) : ExactAdjoinable L (realDiam L.core M) := by
  obtain ⟨R, hR, read⟩ := h
  obtain ⟨R', hR', read'⟩ := diam_scaled (s := 1) hR (fun a b => by rw [read, one_mul]) hsym
  exact ⟨R', hR', fun i j => by rw [read', one_mul]⟩

/-- The twin indicator of an exactly adjoinable class matrix with entries in `[0, 1]` is exactly
    adjoinable. -/
theorem twin {M : Matrix (Fin L.order) (Fin L.order) ℝ} (h : ExactAdjoinable L M)
    (h0 : ∀ a b, 0 ≤ M a b) (h1 : ∀ a b, M a b ≤ 1) :
    ExactAdjoinable L (fun a b => if M a b = 1 then 1 else 0) :=
  exactAdjoinable_iff.mpr ⟨h.real_adjoinable.twin h0 h1, fun a b => by
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩⟩

/-- The support indicator of an exactly adjoinable class matrix is exactly adjoinable. -/
theorem supp {M : Matrix (Fin L.order) (Fin L.order) ℝ} (h : ExactAdjoinable L M) :
    ExactAdjoinable L (fun a b => if M a b ≠ 0 then 1 else 0) :=
  exactAdjoinable_iff.mpr ⟨h.real_adjoinable.supp, fun a b => by
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩⟩

end ExactAdjoinable

/-- **The class identity is adjoinable**. -/
theorem classIdentity_adjoinable : ClassAdjoinable L (1 : Matrix (Fin L.order) (Fin L.order) Qbar) := by
  obtain ⟨T, hT, c, hc⟩ := (evenMonoid P L).one_mem
  have e : (1 : Matrix (Fin L.order) (Fin L.order) Qbar) =
      P.field.intoQbar c • (res P L T).map P.field.intoQbar := by
    ext a b
    have := congrArg (fun N : Matrix (Fin L.order) (Fin L.order) P.field.K => P.field.intoQbar (N a b)) hc
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul] at this
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, ← this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [e]
  exact .actual hT _

/-- The class identity read exactly. -/
theorem classIdentity_exact : ExactAdjoinable L (1 : Matrix (Fin L.order) (Fin L.order) ℝ) :=
  ⟨1, classIdentity_adjoinable, fun a b => by
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp⟩

/-- **Positive pointwise powers of the edge are carried**. -/
theorem ClassPalette.exists_carries_edgePower (Pal : ClassPalette P)
    (hedge : Pal.Carries (edgeQbar P)) (k : ℕ) :
    ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧
      Pal'.Carries (fun x y => edgeQbar P x y ^ (k + 1)) := by
  obtain ⟨l, hl, read⟩ := hedge
  have actual : PlanarBinaryGraphValue (Set.range (Pal.M ∘ fun _ : Fin 1 => l))
      (Matrix.of fun x y => Pal.M l x y ^ (k + 1)) :=
    (PlanarBinaryGraphValue.of_label (Set.range (Pal.M ∘ fun _ : Fin 1 => l)) (Pal.M l)
      ⟨0, rfl⟩).pointwise_pow (k + 1) k.succ_pos
  obtain ⟨access⟩ := Pal.access
  obtain ⟨N, retained, last, ⟨paid⟩⟩ := exists_paidActualFullDomainBinaryGadget Pal.F Pal.M Pal.U
    Pal.dom Pal.B Pal.T (fun _ : Fin 1 => l) Pal.tag Pal.full (fun _ => hl) _ actual access
  refine ⟨Pal.appendTwo N ⟨paid⟩, Pal.appendTwo_extends N retained _,
    Pal.appendTwo_carries N _ _ fun x y => ?_⟩
  rw [last, Matrix.of_apply, map_pow, read]

end SymPlGH.Hardness.Ordinary
