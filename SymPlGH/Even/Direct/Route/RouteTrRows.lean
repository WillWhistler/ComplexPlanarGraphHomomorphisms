module

public import SymPlGH.Even.Direct.Route.RouteTransportVisitDirs

/-!
# The rows of the bent strips of the transports, chosen

Section 14, Lemmas 14.36 and 14.37, in the case of a string passing a node.

Where a transport visit has rows of its bent strip (`TransportStripRows`) at which the label of the directions is
defined exactly at the reached columns on the domain, `trRows` chooses such rows (the zero rows where there are none).
At the chosen rows the label of the directions is defined exactly at the reached columns (`trRows_dir`), the strip
entries represent the rows at the reached columns (`trRows_represents`), and the label is a congruence of its support
(`trRows_congruent`; the support is empty on an empty domain).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Core (LabelCongruence)

section Rows

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)} {L : ExactFieldPresentation} {f : ℂ → L.K}
  {conj : L.K →+* L.K} {s : Letter → Equiv.Perm R} {laws : (C.datum f conj).Laws} {q : ℕ}
  {CL : RecordCodeLegs (C.datum f conj) laws q} {C₀ : EvenDatumCore K' e names dimOf}
  {A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K}
  {act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms}
  {readers : Fin (2 * names.length) → ℕ}
  {hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a}
  {d : ℕ} {code : (C.datum f conj).Perms ↪ Fin d} {hr : ∀ a, readers a ≤ d}
  {K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A}
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {P : ProbeTables M hsize Λ val} {N : ℕ}
  {D : (Fin N → Fin q) → Prop} {op : Fin q → Fin q → Fin q → Fin q}
  {l : Equiv.Perm R} {okT : Fin M.blocks → Prop}
  {ent : Fin M.blocks → (Fin N → Fin q) → P.Entry} {x : Fin M.blocks → (Fin N → Fin q) → M.PRow}

variable (C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent) in
/-- **The rows of a bent strip at which the label of the directions is defined exactly at the reached columns**
(Lemmas 14.36 and 14.37): rows of the bent strip of the visit whose label of the directions is not the last index on the
domain exactly at the columns `okT`. -/
def TrRowsGood (x : Fin M.blocks → (Fin N → Fin q) → M.PRow) : Prop :=
  Nonempty (TransportStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent x) ∧
    ∀ col z, D z → (P.stripDir okT x col z ≠ Fin.last _ ↔ okT col)

open Classical in
variable (C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent) in
/-- **The chosen rows of the bent strip of a transport visit** (Lemma 14.36): good rows where there are any, the zero
rows otherwise. -/
def trRows : Fin M.blocks → (Fin N → Fin q) → M.PRow :=
  if h : ∃ x, TrRowsGood C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent x then h.choose
  else fun _ _ => 0

theorem trRows_spec
    (h : ∃ x, TrRowsGood C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent x) :
    TrRowsGood C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent
      (trRows C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent) := by
  classical
  unfold trRows
  rw [dif_pos h]
  exact h.choose_spec

/-- **At the chosen rows the label of the directions is defined exactly at the reached columns** on the domain. -/
theorem trRows_dir
    (hex : (∃ z, D z) → ∃ x, TrRowsGood C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent x)
    (col : Fin M.blocks) (z : Fin N → Fin q) (hz : D z) :
    P.stripDir okT (trRows C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent) col z ≠
        Fin.last _ ↔ okT col :=
  (trRows_spec (hex ⟨z, hz⟩)).2 col z hz

/-- **At the chosen rows the strip entries represent the rows** at the reached columns on the domain. -/
theorem trRows_represents
    (hex : (∃ z, D z) → ∃ x, TrRowsGood C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent x)
    (col : Fin M.blocks) (z : Fin N → Fin q) (hok : okT col) (hz : D z) :
    P.Represents (ent col z)
      (trRows C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent col z) :=
  (trRows_spec (hex ⟨z, hz⟩)).1.some.represents col z hok hz

/-- **At the chosen rows the label of the directions is a congruence of its support** (Lemmas 13.1 and 14.36): from
the congruence at the rows of a bent strip (`TransportStripRows.stripDir_congruent`); on an empty domain the support
is empty. -/
theorem trRows_congruent
    (hex : (∃ z, D z) → ∃ x, TrRowsGood C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent x)
    (hcg : ∀ x, TransportStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent x →
      ∀ col, PreservesRelation op (fun z => D z ∧ P.stripDir okT x col z ≠ Fin.last _) ∧
        LabelCongruence op (fun z => D z ∧ P.stripDir okT x col z ≠ Fin.last _) (P.stripDir okT x col))
    (col : Fin M.blocks) :
    PreservesRelation op (fun z => D z ∧ P.stripDir okT
        (trRows C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent) col z ≠ Fin.last _) ∧
      LabelCongruence op (fun z => D z ∧ P.stripDir okT
        (trRows C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent) col z ≠ Fin.last _)
        (P.stripDir okT (trRows C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent) col) := by
  by_cases hne : ∃ z, D z
  · exact hcg _ (trRows_spec (hex hne)).1.some col
  · exact ⟨fun z₁ _ _ h₁ _ _ => absurd ⟨z₁, h₁.1⟩ hne, fun a _ _ _ _ _ ha => absurd ⟨a, ha.1⟩ hne⟩

end Rows

end SymPlGH.Record.Direct
