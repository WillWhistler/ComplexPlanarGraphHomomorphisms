module

public import SymPlGH.Problem.Actual.ActualBinaryFamilyPayment
public import SymPlGH.Problem.TorusPointPayment

/-!
# Paying the saturated relations of actual cross gadgets

A finite roster of literal gadgets tests the saturated relations at
a given ordered pair of shores. The word compiler specializes those
gadgets together with the original primitive and realizes each
compatible cross table in one exact extension.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open SymPlGH.TypedPendant
open SymPlGH
open scoped Classical

variable {F : ExactFieldPresentation} {l r c d : ℕ}
variable (D : TwinPhaseCompletionData F l r c d)

local notation "Dom" => crossDomains l r

/-- A literal source gadget with unit entries at its legal endpoint
colours. -/
abbrev ActualCrossUnitBinary (s t : Fin 2) :=
  {A : ActualBipartiteBinary s t // ∀ (x : Dom s) (y : Dom t),
    D.actualBinaryValue A x.val y.val ≠ 0}

/-- The cross table of a unit gadget, as a table of units. -/
def actualCrossUnitTable {s t : Fin 2} (A : D.ActualCrossUnitBinary s t) :
    Dom s × Dom t → Qbarˣ :=
  fun i => Units.mk0 (F.intoQbar (D.actualBinaryValue A.val i.1.val i.2.val))
    ((map_ne_zero F.intoQbar).mpr (A.property i.1 i.2))

/-- The saturated relations concern every zero-free actual graph
at the chosen ordered pair of shores. -/
def RespectsActualCrossRelations {s t : Fin 2}
    (target : Dom s × Dom t → Qbarˣ) : Prop :=
  ∀ e : Dom s × Dom t → ℤ,
    (∀ A : D.ActualCrossUnitBinary s t, IsOfFinOrder (torusCharacter e (D.actualCrossUnitTable A))) →
      torusCharacter e target = 1

/-- There is a finite roster of actual cross tables such that a torus character has finite order on
    all actual cross tables exactly when it has finite order on the roster. -/
theorem exists_finiteActualCrossRoster (s t : Fin 2) :
    ∃ (a : ℕ) (roster : Fin a → D.ActualCrossUnitBinary s t),
      ∀ e : Dom s × Dom t → ℤ,
        (∀ i, IsOfFinOrder (torusCharacter e (D.actualCrossUnitTable (roster i)))) ↔
          (∀ A : D.ActualCrossUnitBinary s t, IsOfFinOrder (torusCharacter e (D.actualCrossUnitTable A))) := by
  let tables := Set.range (D.actualCrossUnitTable (s := s) (t := t))
  obtain ⟨U, tests⟩ := exists_finset_saturated_torus_tests tables
  let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  choose graph read using (fun A : U => A.val.property)
  refine ⟨Fintype.card U, fun i => graph (e.symm i), fun exponent => ⟨?_, ?_⟩⟩
  · intro finite A
    apply (tests exponent).mp ?_ _ (Set.mem_range_self A)
    intro B memU
    let b : U := ⟨B, memU⟩
    have live : IsOfFinOrder (torusCharacter exponent (D.actualCrossUnitTable (graph (e.symm (e b))))) :=
      finite (e b)
    rwa [e.symm_apply_apply, read b] at live
  · exact fun all i => all (graph (e.symm i))

/-- A point satisfying the saturated relations of the actual
cross values has a costed joint addition to the typed source. -/
theorem exists_actualCrossTorusPointQuery {s t : Fin 2}
    (target : Dom s × Dom t → Qbarˣ)
    (relations : D.RespectsActualCrossRelations target) :
    ∃ (a : ℕ) (roster : Fin a → D.ActualCrossUnitBinary s t)
      (E : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] E.K)
      (result : Matrix (Fin (l+r)) (Fin (l+r)) E.K),
      (∀ x, E.intoQbar (embed x) = F.intoQbar x) ∧
      (∀ (x : Dom s) (y : Dom t), E.intoQbar (result x.val y.val) = (target (x,y) : Qbar)) ∧
      Nonempty (DomainProductQuery E.planarHomBasis
        (appendOne (appendFamily (fun _ : Fin 1 => Matrix.of (fun x y => embed (D.nativeTable x y)))
          (fun i => Matrix.of (fun x y => embed (D.actualBinaryValue (roster i).val x y)))) result)
        (fun i : Fin 0 => i.elim0) (fun _ => 1) (crossDomains l r)
        (appendOne (appendFamily sidePolicies (fun (_ : Fin a) x y => x = s ∧ y = t))
          (fun x y => x = s ∧ y = t)) emptyPolicies
        SymPlGH.GHStatement.publicInputBits.toFinEncoding
        (numberFieldEncoding F.planarHomBasis).toFinEncoding
        (value D.originalPresentation.symmetricBlockPresentation)) := by
  obtain ⟨a, roster, tests⟩ := D.exists_finiteActualCrossRoster s t
  let tables := appendFamily (fun _ : Fin 1 => Matrix.of D.nativeTable)
    (fun i => D.actualBinaryValue (roster i).val)
  let allowed (x y : Fin 2) := x = s ∧ y = t
  let policies := appendFamily sidePolicies (fun (_ : Fin a) => allowed)
  let old (i : Fin a) : Fin (1+a) := i.natAdd 1
  have placement (i : Fin a) (x y : Fin 2) (h : allowed x y) : policies (old i) x y := by
    simpa only [policies, old, appendFamily_new] using h
  have tableRead (i : Fin a) (p : Dom s × Dom t) :
      (D.actualCrossUnitTable (roster i) p : Qbar) =
        F.intoQbar (tables (old i) p.1.val p.2.val) := by
    rw [show tables (old i) = D.actualBinaryValue (roster i).val from appendFamily_new _ _ _]
    rfl
  have precise (e : Dom s × Dom t → ℤ)
      (equal : ∀ j, torusCharacter e (D.actualCrossUnitTable (roster j)) = 1) :
      torusCharacter e target = 1 := by
    apply relations e
    apply (tests e).mp
    intro j
    rw [equal]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow _⟩
  obtain ⟨E, embed, result, fieldRead, values, ⟨paid⟩⟩ := exists_fixedFieldTorusPointQuery
    F tables (fun i : Fin 0 => i.elim0) (fun _ => 1) (crossDomains l r) policies emptyPolicies
    old allowed placement (fun p : Dom s × Dom t => p.1.val) (fun p => p.2.val)
    (fun j => D.actualCrossUnitTable (roster j)) target tableRead precise
    (D.actualBinaryFamilyPublicQuery (fun i => (roster i).val))
  have matrix :
      (fun i x y => embed (tables i x y)) =
        appendFamily (fun _ : Fin 1 => Matrix.of (fun x y => embed (D.nativeTable x y)))
          (fun i => Matrix.of (fun x y => embed (D.actualBinaryValue (roster i).val x y))) := by
    funext i x y
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [tables, appendFamily_old, Matrix.of_apply]
    · intro j
      simp only [tables, appendFamily_new, Matrix.of_apply]
  have empty : (fun (i : Fin 0) (x : Fin (l+r)) => embed ((i.elim0 : Fin (l+r) → F.K) x)) =
      (fun (i : Fin 0) => (i.elim0 : Fin (l+r) → E.K)) := by
    funext i
    exact Fin.elim0 i
  have weight : (fun _ : Fin (l+r) => embed (1 : F.K)) = fun _ => (1 : E.K) :=
    funext fun _ => map_one embed
  rw [matrix, empty, weight] at paid
  exact ⟨a, roster, E, embed, result, fieldRead, fun x y => values (x,y), ⟨paid⟩⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData
