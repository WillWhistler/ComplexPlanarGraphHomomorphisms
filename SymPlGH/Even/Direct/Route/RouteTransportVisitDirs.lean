module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripDirRows

/-!
# The directions of the bent strip of a transport visit from its rows

Section 14, Lemmas 14.36 and 14.37 in the case of a string passing a node,
read at the lifts of the route (Lemmas 14.24 and 14.37).

At the rows of the bent strip of a transport visit (`TransportStripRows`) the strip entries represent the rows at the
reached columns on the domain (`TransportStripRows.represents`), and where the rows do not vanish at the reached
columns the label of the directions is defined exactly at the reached columns
(`TransportStripRows.stripDir_ne_last_iff`, the nonzero rows lying in the bank by
`TransportStripRows.rep_of_ne_zero`). With the label of the directions of the fold read at a represented row
(`routeDirSeg_lab_stripDir`) and its congruence (`TransportStripRows.stripDir_congruent`) these are the facts of the
directions of the bent strips at the transport tokens.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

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

/-- **The strip entries of a transport visit represent its rows at the reached columns on the domain** (Lemma 14.37):
they represent the probe rows of the node, which are the rows. -/
theorem TransportStripRows.represents
    (Rt : TransportStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent x)
    (col : Fin M.blocks) (z : Fin N → Fin q) (hok : okT col) (hz : D z) : P.Represents (ent col z) (x col z) := by
  have h := Rt.hrep col z hok hz
  rw [Rt.hx col z hok hz] at h
  exact h

/-- **The label of the directions of the bent strip of a transport visit is defined exactly at the reached columns**
(Lemma 14.36), when the rows do not vanish at the reached columns on the domain: the nonzero rows lie in the bank
(`TransportStripRows.rep_of_ne_zero`, `ProbeTables.stripDir_ne_last_iff`). -/
theorem TransportStripRows.stripDir_ne_last_iff
    (Rt : TransportStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent x)
    (hnz : ∀ col z, okT col → D z → x col z ≠ 0) (col : Fin M.blocks) (z : Fin N → Fin q) (hz : D z) :
    P.stripDir okT x col z ≠ Fin.last _ ↔ okT col :=
  P.stripDir_ne_last_iff okT x col z (fun hok => hnz col z hok hz)
    (fun hok hne => Rt.rep_of_ne_zero col z hok hz hne)

end Rows

end SymPlGH.Record.Direct
