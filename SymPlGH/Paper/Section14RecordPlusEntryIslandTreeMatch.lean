module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandForest
public import SymPlGH.Paper.Section14RecordPlusEntryIslandProductRail
public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesAlg
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeMatch

/-!
# The tree relation of the island comparison (Lemma 14.37, Section 14.10)

A tree of a detached tree in `D⁺` (a map from the colour wire `A`) and an enlarged tree of its island core (a map from
the enlarged leg `Aᵛ Aᵛ A`) **match as trees** (`TreeMatch`) when, wherever the tree expands, the enlarged tree expands
to the same string; on the island sites the public half vanishes where a forced label is missing, and otherwise the
private half at the kept positions is the public half read through the identification inside the rail of its string
(`railHalf`). Halves of products vanish with one of their factors (`halfU_comp_eq_zero_left`, ...).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram castSource)
open scoped BigOperators Kronecker

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}

theorem forcedOK_single_iff (o : Fin d) (t : Fin d) : ForcedOK [some o] [t] ↔ t = o := by
  constructor
  · intro h; simpa using h 0 o rfl
  · rintro rfl i c hi
    cases i with
    | zero => simpa using hi
    | succ i => simp at hi

section Zero

variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}

theorem liftU_eq_zero_of_halfU {ρ : H} {u v : List (Fin n)} {e : Expr S u v} {ps : List ℕ} {y : List (Fin d)}
    (h : halfU A dim σ P mat Pi readers Θ code hr ρ e ps y = 0) : liftU A dim σ P mat Pi readers Θ code hr ρ e ps y = 0 := by
  rw [liftU_eq_halfU_mul, h, Matrix.zero_mul]

theorem halfU_eq_zero_of_liftU {ρ : H} {u v : List (Fin n)} {e : Expr S u v} {ps : List ℕ} {y : List (Fin d)}
    (h : liftU A dim σ P mat Pi readers Θ code hr ρ e ps y = 0) : halfU A dim σ P mat Pi readers Θ code hr ρ e ps y = 0 := by
  simp only [halfU] at *
  rw [h, Matrix.zero_mul]

theorem halfU_comp_eq_zero_left (complete : ∀ t, ∑ g, Pi t g = 1) {ρ : H} {u v w : List (Fin n)} (f : Expr S u v)
    (g : Expr S v w) {pf pg : List ℕ} {y : List (Fin d)} (bf : ∀ p ∈ pf, p < Expr.arity f)
    (h : halfU A dim σ P mat Pi readers Θ code hr ρ f pf (y.take pf.length) = 0) :
    halfU A dim σ P mat Pi readers Θ code hr ρ (Expr.comp f g) (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))) y = 0 := by
  rw [halfU_comp complete ρ f g y bf, h, Matrix.mul_zero]

theorem halfU_comp_eq_zero_right (complete : ∀ t, ∑ g, Pi t g = 1) {ρ : H} {u v w : List (Fin n)} (f : Expr S u v)
    (g : Expr S v w) {pf pg : List ℕ} {y : List (Fin d)} (bf : ∀ p ∈ pf, p < Expr.arity f)
    (h : liftU A dim σ P mat Pi readers Θ code hr ρ g pg (y.drop pf.length) = 0) :
    halfU A dim σ P mat Pi readers Θ code hr ρ (Expr.comp f g) (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))) y = 0 := by
  rw [halfU_comp complete ρ f g y bf, h, Matrix.zero_mul]

theorem liftU_tensor_eq_zero (complete : ∀ t, ∑ g, Pi t g = 1) {ρ : H} {u v u' v' : List (Fin n)} (f : Expr S u v)
    (g : Expr S u' v') {pf pg : List ℕ} {y : List (Fin d)} (bf : ∀ p ∈ pf, p < Expr.arity f)
    (h : liftU A dim σ P mat Pi readers Θ code hr (leftLift σ v' ρ) f pf (y.take pf.length) = 0 ∨
      liftU A dim σ P mat Pi readers Θ code hr ρ g pg (y.drop pf.length) = 0) :
    liftU A dim σ P mat Pi readers Θ code hr ρ (Expr.tensor f g) (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))) y =
      0 := by
  simp only [liftU] at h ⊢
  rw [atUnit_liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ f g y bf]
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.zero_apply, tensorConjAt, Matrix.of_apply]
  rcases h with h | h <;> simp [h]

end Zero

section Tree

variable (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (X Xe : CompressedExpansion S) (ws ws' : WordProgram) (fc : Fin S.coupons → Bool) (c₁ : Fin d) (aV a : Fin n)
  (R : ∀ v : List (Fin n), WordIdx dim v → WordIdx dim ([aV] ++ (v ++ [a])) → 𝕜) (cp : Expr S [aV] [a])

/-- **A tree and an enlarged tree match as trees**: wherever the tree `F` expands, from the colour wire, the enlarged
tree `e` expands from the enlarged leg to the same string; the island sites have the lengths of the variables, the
listed readouts of `F` are as many as the decoders of `e`; and at every tuple of the variables of `F` the half of `F`
vanishes where a forced label is missing, and otherwise the half of `e` at the kept positions is the half of `F` read
through the identification inside the rail `R` of its string. -/
def TreeMatch (F e : CExpr S) : Prop :=
  ∀ {u v : List (Fin n)} (E : OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws F = some (⟨u, v, E⟩, ps) →
    ∃ hu : u = [a], ∃ (E' : OExpr S [aV, aV, a] v) (ps' : List ℕ),
      CExpr.expandVars Xe ws' e = some (⟨[aV, aV, a], v, E'⟩, ps') ∧
      (islandSites fc c₁ F e).1.length = ps'.length ∧ (islandSites fc c₁ F e).2.length = ps.length ∧
      (∀ s ∈ (islandSites fc c₁ F e).1, ∀ i ∈ s, i < ps.length) ∧
      (readoutUnits fc 0 (wrapUnits F)).length = (decoderUnits e).length ∧
      ∀ y : List (Fin d), y.length = ps.length →
        (¬ ForcedOK (islandSites fc c₁ F e).2 y → ∀ ρ, halfU A dim σ P mat Pi readers Θ code hr ρ E ps y = 0) ∧
        (ForcedOK (islandSites fc c₁ F e).2 y → ∀ ρ,
          halfU A dim σ P mat Pi readers Θ code hr ρ E' (keptPos (islandSites fc c₁ F e).1 ps')
              (keptVals (islandSites fc c₁ F e).1 y) =
            railHalf σ P aV a (R v) (Expr.value dim mat cp) ρ
              (halfU A dim σ P mat Pi readers Θ code hr (leftLift σ [a] ρ) (castSource hu E) ps y))

end Tree


end SymPlGH.Paper.Section14Record
