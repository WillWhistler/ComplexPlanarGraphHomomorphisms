module

public import SymPlGH.Decision.Even.Open.EndRead

/-!
# The induction of the open reduction

Lemma 14.5 and Theorem 42.1 (a move exists as long as an edge remains, and at the end only one or two marked
trees remain, joined to old content); this is the induction of Theorem 42.1: the moves lower the number of darts;
a move turns a state into a finite sum of states (one for M2 and the black moves, one per term of the normal form of
the old content for the white moves), each with the number of black faces lowered by the same `δ`, the value scaled
by `q^{-δ}` (`OpenTransitions`). By strong induction on the number of darts, every state with the invariant is `q^{-b}`
times a finite sum of end terms, `b` its number of black faces (`OState.EndRep`, `endRep_of_transitions`); at the end
the state without darts is one end term (`OState.value_end`). The values are compared at mark colours below `q`, the
colours the seed reads.

* `OState.EndRep`, `OpenTransitions`, `endRep_sum`, `endRep_of_transitions`, `OState.endRep_of_empty`.
* `openReduction_of_seed`: the open reduction at a cyclic datum from seed states whose values read a nonzero multiple
  of the mixed replica of a table of which every neutral table is a nonzero multiple.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Replica SymPlGH.TwoSorted
open SymPlGH.Decision.Arithmetic
open scoped BigOperators

/-- **A state is `q^{-b}` times a finite sum of end terms** (for Theorem 42.1), `b` the number of
its black faces, at mark
colours below `q`. -/
def OState.EndRep (Kt : OpenKit) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) {D : Type} [Fintype D]
    [DecidableEq D] (st : OState D) : Prop :=
  ∃ terms : List (EndTerm (Kt.strand false) PM), ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q →
    st.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) ^ st.blacks.length * (terms.map fun T => T.value (Kt.strand false) m₁ m₂).sum

/-- **The moves as transitions of states** (for Theorem 42.1): every state with the invariant `Inv` and a dart
has a finite list of states with the invariant on fewer darts, each with the number of black faces lowered by one `δ`,
whose values sum to `q^δ` times its value at mark colours below `q`. -/
def OpenTransitions (Kt : OpenKit) (Inv : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → Prop) : Prop :=
  ∀ {D : Type} [Fintype D] [DecidableEq D] (st : OState D), Inv st → Nonempty D →
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (sts : List (OState E)) (δ : ℕ),
      Fintype.card E < Fintype.card D ∧ (∀ s ∈ sts, Inv s) ∧ (∀ s ∈ sts, s.blacks.length + δ = st.blacks.length) ∧
        ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q →
          st.value Kt m₁ m₂ = ((Kt.q : ℂ)⁻¹) ^ δ * (sts.map fun s => s.value Kt m₁ m₂).sum

/-- A finite sum of representations is a representation, when all the states have the same number of black faces. -/
theorem endRep_sum (Kt : OpenKit) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) {E : Type} [Fintype E]
    [DecidableEq E] (b : ℕ) :
    ∀ sts : List (OState E), (∀ s ∈ sts, s.EndRep Kt PM) → (∀ s ∈ sts, s.blacks.length = b) →
      ∃ terms : List (EndTerm (Kt.strand false) PM), ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q →
        (sts.map fun s => s.value Kt m₁ m₂).sum =
          ((Kt.q : ℂ)⁻¹) ^ b * (terms.map fun T => T.value (Kt.strand false) m₁ m₂).sum
  | [], _, _ => ⟨[], fun _ _ _ _ => by simp⟩
  | s :: rest, hr, hb => by
      obtain ⟨t₁, h₁⟩ := hr s List.mem_cons_self
      obtain ⟨t₂, h₂⟩ := endRep_sum Kt PM b rest (fun s' hs' => hr s' (List.mem_cons_of_mem _ hs'))
        (fun s' hs' => hb s' (List.mem_cons_of_mem _ hs'))
      refine ⟨t₁ ++ t₂, fun m₁ m₂ hm₁ hm₂ => ?_⟩
      rw [List.map_cons, List.sum_cons, h₁ m₁ m₂ hm₁ hm₂, h₂ m₁ m₂ hm₁ hm₂, hb s List.mem_cons_self,
        List.map_append, List.sum_append]
      ring

/-- **The open reduction by induction on the darts** (for Theorem 42.1): with the moves as
transitions and the states without
darts read as end terms, every state with the invariant is a representation by end terms. -/
theorem endRep_of_transitions (Kt : OpenKit) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
    (Inv : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → Prop) (htr : OpenTransitions Kt Inv)
    (hend : ∀ {D : Type} [Fintype D] [DecidableEq D] [IsEmpty D] (st : OState D), Inv st → st.EndRep Kt PM) :
    ∀ {D : Type} [Fintype D] [DecidableEq D] (st : OState D), Inv st → st.EndRep Kt PM := by
  suffices h : ∀ n : ℕ, ∀ (D : Type) [Fintype D] [DecidableEq D], Fintype.card D = n →
      ∀ st : OState D, Inv st → st.EndRep Kt PM by
    intro D _ _ st hst
    exact h _ D rfl st hst
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D _ _ hn st hst
    by_cases hD : Nonempty D
    · obtain ⟨E, _, _, sts, δ, hcard, hinv, hb, hval⟩ := htr st hst hD
      have hrep : ∀ s ∈ sts, s.EndRep Kt PM := fun s hs =>
        ih _ (hn ▸ hcard) E rfl s (hinv s hs)
      rcases sts with _ | ⟨s₀, rest⟩
      · refine ⟨[], fun m₁ m₂ hm₁ hm₂ => ?_⟩
        rw [hval m₁ m₂ hm₁ hm₂]
        simp
      · have hδ : st.blacks.length = s₀.blacks.length + δ := (hb s₀ List.mem_cons_self).symm
        obtain ⟨terms, hterms⟩ := endRep_sum Kt PM s₀.blacks.length (s₀ :: rest) hrep fun s hs => by
          have := hb s hs; omega
        refine ⟨terms, fun m₁ m₂ hm₁ hm₂ => ?_⟩
        rw [hval m₁ m₂ hm₁ hm₂, hterms m₁ m₂ hm₁ hm₂, ← mul_assoc, ← pow_add, hδ, Nat.add_comm]
    · have : IsEmpty D := not_nonempty_iff.mp hD
      exact hend st hst

/-- **A state without darts is one end term** (Theorem 42.1: at the end only one or two marked trees remain). -/
theorem OState.endRep_of_empty {D : Type} [Fintype D] [DecidableEq D] [IsEmpty D] (st : OState D) {Kt : OpenKit}
    {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
    (inv : StateInv Kt letters decs PM st) (hsh : st.EndShape) : st.EndRep Kt PM := by
  obtain ⟨T, hT⟩ := st.value_end Kt inv hsh
  refine ⟨[T], fun m₁ m₂ _ _ => ?_⟩
  rw [hT m₁ m₂, st.blacks_nil inv]
  simp

/-- **The open reduction from the seed** (for Theorem 42.1): if every neutral table is a nonzero multiple of a
table `g` with values in `ℚ(ζ_N)` and the seed is a finite list of states with the invariant, all with one number `b` of
black faces, whose values on the replica colours of the marks read a nonzero multiple of the mixed replica of `g`, then
the open reduction holds: the end terms of the seed states read `q^b` times that multiple. -/
theorem openReduction_of_seed (Kt : OpenKit) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (hq : (Kt.q : ℂ) ≠ 0)
    (Inv : ∀ {D : Type} [Fintype D] [DecidableEq D], OState D → Prop) (htr : OpenTransitions Kt Inv)
    (hend : ∀ {D : Type} [Fintype D] [DecidableEq D] [IsEmpty D] (st : OState D), Inv st → st.EndRep Kt PM)
    {q entryPeriod : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr}
    {Dp : FramedProductData Pr Rp} (Cy : FramedCyclicPresentation Dp entryPeriod) {d : ℕ} (lam : Fin d → ℕ)
    (σ : (Fin d → Fin q) ≃ Fin (Kt.strand false).q)
    (hseed : ∃ e : Cy.field.K →+* ℂ, ∀ f ∈ Cy.leftNeutralTables,
      ∃ (g : Fin q × Fin q → cycField Cy.tagPeriod) (κ : ℂ), κ ≠ 0 ∧ (∀ z, e (f z) = κ * (g z : ℂ)) ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (sts : List (OState D)) (b : ℕ),
          (∀ s ∈ sts, Inv s) ∧ (∀ s ∈ sts, s.blacks.length = b) ∧
          zipL d (Matrix.of fun x y => (sts.map fun s => s.value Kt (σ x).val (σ y).val).sum) =
            c • mixedReplica Cy.tagPeriod lam g) :
    OpenReduction (Kt.strand false) PM Cy lam σ := by
  obtain ⟨e, he⟩ := hseed
  refine ⟨e, fun f hf => ?_⟩
  obtain ⟨g, κ, hκ, hg, c, hc, D, _, _, sts, b, hinv, hb, hz⟩ := he f hf
  have hrep : ∀ s ∈ sts, s.EndRep Kt PM := fun s hs => endRep_of_transitions Kt PM Inv htr hend s (hinv s hs)
  obtain ⟨terms, hterms⟩ := endRep_sum Kt PM b sts hrep hb
  refine ⟨g, κ, hκ, hg, (Kt.q : ℂ) ^ b * c, mul_ne_zero (pow_ne_zero b hq) hc, terms, ?_⟩
  have hM : (Matrix.of fun x y => (terms.map fun t => t.value (Kt.strand false) (σ x).val (σ y).val).sum) =
      ((Kt.q : ℂ) ^ b) • Matrix.of fun x y => (sts.map fun s => s.value Kt (σ x).val (σ y).val).sum := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hterms _ _ (σ x).isLt (σ y).isLt, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq, one_pow, one_mul]
  rw [hM, map_smul, hz, smul_smul]

end SymPlGH.Decision.Even.Open
