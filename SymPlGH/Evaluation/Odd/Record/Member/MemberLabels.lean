module

public import SymPlGH.Evaluation.Odd.Record.CombStatic
public import SymPlGH.Evaluation.Odd.Record.JoinLabels

/-!
# The comb of a word is the same for every list of labels, but for its vector tables

Lemma 15.24 (the vector tables of a node are computed from those of
its children by the vector schemes, the tables and the labels from the tables).

At a join the tables, the labels and the extra component of the node are computed from the tables, labels and extra
components of the children; only the vector tables read the vector tables of the children and the vector schemes
(`forgetV_joinValX`). The static data of the combs over words differ between two lists of labels only in their vectors,
vector schemes and the vector tables of the first letter, so the folds of the combs agree on tables, labels and
records (`forgetV_combTreeK`). Since a vector table is a list over the vectors (`vTab`), the vector tables at a list of
labels are the concatenated vector tables at the single labels (`flatten_vTab_singleton`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinProg
open CombExt (pfx clsPfx length_pfx)

namespace JoinProg

/-- **The parts of a value of the fold other than its vector tables**: its tables, its labels and its extra
component. -/
def forgetV {K E : Type} (x : NodeVal K × E) : Tab K × List (List (ℕ × ℕ)) × E := (x.1.1, x.1.2.2, x.2)

variable {dP : ℕ} {P : Presentation dP}

/-- **The tables, labels and extra component of a join do not depend on the vector tables of its children nor on its
vector schemes.** -/
theorem forgetV_joinValX (conj : P.K →+* P.K) (c : ℕ) (X : FoldExt P) (sch : List (List Term))
    (vsch vsch' : List (List (VTerm P.K))) (tests : List ℕ) (gram : ℕ) {x₁ x₂ x₁' x₂' : NodeVal P.K × X.E}
    (h₁ : forgetV x₁ = forgetV x₁') (h₂ : forgetV x₂ = forgetV x₂') :
    forgetV (joinValX conj c X sch vsch tests gram x₁ x₂) = forgetV (joinValX conj c X sch vsch' tests gram x₁' x₂') := by
  obtain ⟨⟨T₁, V₁, ℓ₁⟩, e₁⟩ := x₁
  obtain ⟨⟨T₂, V₂, ℓ₂⟩, e₂⟩ := x₂
  obtain ⟨⟨T₁', V₁', ℓ₁'⟩, e₁'⟩ := x₁'
  obtain ⟨⟨T₂', V₂', ℓ₂'⟩, e₂'⟩ := x₂'
  simp only [forgetV, Prod.mk.injEq] at h₁ h₂
  obtain ⟨rfl, rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl, rfl⟩ := h₂
  simp only [forgetV, joinValX, joinValXv, joinValXp, joinVal]

end JoinProg

namespace VerificationData

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws} {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → V.St laws [b])
  (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  {C : Type} [Fintype C] [DecidableEq C]

end VerificationData

namespace VerShared

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerShared R laws} {d : ℕ} {M : ℕ} {C : Type} [Fintype C] [DecidableEq C]

omit [Fintype C] [DecidableEq C] in
/-- **The vectors of the comb of the full word are the ambient vectors of the labels.** -/
theorem combVops_full (labs : List (List (ℕ × ℕ))) {N : ℕ} {A : List (Fin V.pieces)} (hA : A.length = N) :
    V.combVops labs N A = labs.map (ambVec laws (A.map V.base)) := by
  unfold combVops
  simp only [hA, ↓reduceIte]

end VerShared

/-- **The vector tables at a list of vectors are the concatenated vector tables at the single vectors.** -/
theorem flatten_vTab_singleton {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L)
    {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K) {α : Type}
    (g : α → Matrix m (R.Reg × Unit) L.K) (labs : List α) :
    (labs.map fun ℓ => vTab R f [g ℓ]).flatten = vTab R f (labs.map g) := by
  unfold vTab
  induction labs with
  | nil => rfl
  | cons ℓ labs ih =>
    rw [List.map_cons, List.flatten_cons, ih]
    rfl

end SymPlGH.Evaluation.Odd.Record
