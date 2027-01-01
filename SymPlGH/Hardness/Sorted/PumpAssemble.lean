module

public import SymPlGH.Hardness.Sorted.CyclesAssemble
public import SymPlGH.Hardness.Sorted.PumpExclusion

/-!
# Theorem 28.6 and Lemma 29.5 assembled at one block

Theorem 28.6 and Lemma 29.5. For an actual neutral two-row gadget `G` with
threaded tensor `T` (the threading identities: `Thread.CrossIdentity` or
`Thread.ParIdentity` with its compression `G_l` at the block `l`), if `T`
is a nonzero member of a plane class whose networks have absorbing cut
binaries and whose one-bit signatures are matchgates (Theorems 27.1 and 28.6),
then `T` is a product over the bit axes of four-leg matchgates
(`fourProduct_of_class`, Theorem 28.6) and `G_l` lies on the pump
lines (`onPumpLines_of_class`). If the weighted cube `κ R` is in the
polynomial closure of a set of such gadgets, this contradicts its frame
form (`false_of_class_blocks`, Corollary 29.8 and Lemma 29.9).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted

open Channel Cycles
open PlanarHom.Boolean (Cube)
open SymPlGH.Bridge

variable {e : ℕ} {G : Type} [Fintype G] {group : Fin e → G}

/-- The plane class hypotheses of Theorem 28.6 at arity four: absorbing cut
binaries and matchgate one-bit signatures at normalized members. -/
structure FourLegCycles (C : PlaneClass group) : Prop where
  cut : CutBinaries C
  matchgate : ∀ Q ∈ C.mem 4,
    (∀ as : List (Cube e), as.length = 4 → (∀ x ∈ as, IsConst group x) →
      (walshL as Q ≠ 0 ↔ listSum as = cube0)) →
    walshL (List.replicate 4 cube0) Q = 1 →
    ∀ F₁ : (oneNet 4).Factorization group (fun _ => walshFn 4 Q),
      ∀ g, CaiFuMatchgateIdentities (phi F₁ g)

/-- **(Lemma 29.5)**: a nonzero four-leg member of such a class is a
product of four-leg matchgates over the bit axes. -/
theorem fourProduct_of_class (C : PlaneClass group) (he : 0 < e) (hC : FourLegCycles C)
    {T : Cycles.Tensor e} (hT : T ∈ C.mem 4) (hnz : ∃ x : Fin 4 → Cube e, T (List.ofFn x) ≠ 0) :
    ∃ tt : Fin e → Bool → Bool → Bool → Bool → ℂ,
      (∀ x t y b : Cube e, T [x, t, y, b] = ∏ i, tt i (x i) (t i) (y i) (b i)) ∧
        ∀ i, IsFourMatchgate (walsh4 (tt i)) :=
  C.four_product_of_normalized he (C.normalizedProductForm_of_cut he hC.cut (by norm_num)
    hC.matchgate) hT hnz

/-- The block data of one gadget: its threaded tensor satisfies the identity of Theorem 29.2
in one of the two orders and is a nonzero member of a plane class with
the hypotheses of Theorem 28.6. -/
def ThreadedInClass (Gl : (Fin e → Bool) → (Fin e → Bool) → ℂ) : Prop :=
  ∃ (w : Fin e → ℝ) (c : ℂ) (T : Cycles.Tensor e) (m : ℕ) (grp : Fin e → Fin m) (C : PlaneClass grp),
    (∀ i, w i ≠ 0) ∧ c ≠ 0 ∧ T ∈ C.mem 4 ∧ (∃ x : Fin 4 → Cube e, T (List.ofFn x) ≠ 0) ∧
      FourLegCycles C ∧
      (Thread.CrossIdentity w (fun x t y b => T [x, t, y, b]) c Gl ∨
        Thread.ParIdentity w (fun x t t' y => T [x, t, t', y]) c Gl)

/-- **Corollary 29.8 at one gadget**: its compression lies on the pump lines. -/
theorem onPumpLines_of_class (he : 0 < e) {Gl : (Fin e → Bool) → (Fin e → Bool) → ℂ}
    (h : ThreadedInClass Gl) :
    OnPumpLines (fun p : (Fin e → Bool) × (Fin e → Bool) => Gl p.1 p.2) := by
  obtain ⟨w, c, T, m, grp, C, hw, hc, hT, hnz, hC, hI⟩ := h
  obtain ⟨tt, hprod, hmg⟩ := fourProduct_of_class C he hC hT hnz
  rcases hI with hI | hI
  · exact onPumpLines_of_cross hw hI hc tt hprod hmg
  · exact onPumpLines_of_par hw hI hc tt hprod hmg

variable {k a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

end SymPlGH.Hardness.Sorted
