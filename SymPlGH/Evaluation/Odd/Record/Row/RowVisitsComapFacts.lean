module

public import SymPlGH.Evaluation.Odd.Record.Row.RowVisitComap
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWalkComap

/-!
# Facts of the nodes of the walk read on another index of the tuples

Lemma 14.36 (the nodes of the walk of the text on the tuples of the variables of the text,
read on the tuples of the record through the codes).

Every node reached on the tuples of `Z'` from a root read through `φ : Z' → Z` is a node reached on `Z` read through
`φ` (`RowVisits.exists_comap`). So a fact of the reached nodes at the tuples of a domain on `Z` passes to the reached
nodes on `Z'` at the tuples of a domain sent into it by `φ`, whenever the fact at a node read through `φ` and a tuple
`z'` follows from the fact at the node and `φ z'` (`RowVisits.forall_comap`, `RowVisits.forall_comap_tuples`). The
output selected word of a node read through `φ` at `z'` is that of the node at `φ z'` (`RowVisit.outSel_comap`), so the
output letters of the reached nodes are those of their expansions on `Z'` when they are on `Z`
(`RowVisits.outLetters_comap`); at a walk of the cores, read through `φ` (`CoreWalk.comap`), in its fields
(`RowVisits.outLetters_coreWalkComap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr OExpr CompressedExpansion)

section Comap

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z Z' : Type} (φ : Z' → Z) {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool} {v₀ : RowVisit S H Z (fun z => (AL z).Sel) d}

/-- **A fact of the nodes reached on `Z`, read through `φ`, holds at the nodes reached on `Z'`** from the root read
through `φ`. -/
theorem RowVisits.forall_comap (P : RowVisit S H Z' (fun z' => (AL (φ z')).Sel) d → Prop)
    (h : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → P (v.comap φ)) :
    ∀ v', RowVisits code act inProgram outP ws (fun z' => AL (φ z')) (fun z' => HoutL (φ z')) carries island
      (v₀.comap φ) v' → P v' := by
  intro v' hv'
  obtain ⟨v, hv, rfl⟩ := RowVisits.exists_comap φ hv'
  exact h v hv

/-- **The output letters of the nodes reached on `Z'` are those of their expansions** when the output letters of the
nodes reached on `Z` are, at the tuples of a domain sent into the domain on `Z` by `φ`. -/
theorem RowVisits.outLetters_comap (X : CompressedExpansion S) (D : Z → Prop) (D' : Z' → Prop)
    (hD : ∀ z', D' z' → D (φ z'))
    (hlet : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → ∀ z, D z →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws v.node = some (E, ps) →
        TSel.letters (v.outSel readers code act inProgram outP ws AL HoutL z) = E.2.1) :
    ∀ v', RowVisits code act inProgram outP ws (fun z' => AL (φ z')) (fun z' => HoutL (φ z')) carries island
      (v₀.comap φ) v' → ∀ z', D' z' → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
        CExpr.expandVars X ws v'.node = some (E, ps) →
        TSel.letters (v'.outSel readers code act inProgram outP ws (fun z' => AL (φ z')) (fun z' => HoutL (φ z')) z') =
          E.2.1 := by
  intro v' hv'
  obtain ⟨v, hv, rfl⟩ := RowVisits.exists_comap φ hv'
  intro z' hz' E ps hE
  exact hlet v hv (φ z') (hD z' hz') hE

end Comap

section CoreWalk

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z Z' : Type}
  (Wk : CoreWalk R S H d mv Z) (φ : Z' → Z) {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}
  {v₀ : RowVisit S H Z (fun z => (Wk.AL z).Sel) d}

/-- **The output letters of the nodes of a walk of the cores read through `φ`** are those of their expansions when
they are at the walk (`RowVisits.outLetters_comap` in the fields of `CoreWalk.comap`). -/
theorem RowVisits.outLetters_coreWalkComap (X : CompressedExpansion S) (D : Z → Prop) (D' : Z' → Prop)
    (hD : ∀ z', D' z' → D (φ z'))
    (hlet : ∀ v, RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island v₀ v → ∀ z, D z →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws v.node = some (E, ps) →
        TSel.letters (v.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL z) = E.2.1) :
    ∀ v', RowVisits (Wk.comap φ).code (Wk.comap φ).act (Wk.comap φ).inProgram (Wk.comap φ).outP (Wk.comap φ).ws
      (Wk.comap φ).AL (Wk.comap φ).HoutL carries island (v₀.comap φ) v' → ∀ z', D' z' →
      ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X (Wk.comap φ).ws v'.node = some (E, ps) →
        TSel.letters (v'.outSel readers (Wk.comap φ).code (Wk.comap φ).act (Wk.comap φ).inProgram (Wk.comap φ).outP
          (Wk.comap φ).ws (Wk.comap φ).AL (Wk.comap φ).HoutL z') = E.2.1 :=
  RowVisits.outLetters_comap φ X D D' hD hlet

end CoreWalk

end SymPlGH.Evaluation.Odd.Record
