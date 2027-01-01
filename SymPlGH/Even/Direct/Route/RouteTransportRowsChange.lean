module

public import SymPlGH.Even.Direct.Route.RouteTransportVisitDirs

/-! The concrete entry program is needed only at reached columns of actual tuples. -/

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

/-- Reuse the transport rows when the two entry programs agree on the domain at reached columns. -/
def TransportStripRows.changeEntries
    (rt : TransportStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent x)
    {ent' : Fin M.blocks → (Fin N → Fin q) → P.Entry}
    (h : ∀ col z, okT col → D z → ent' col z = ent col z) :
    TransportStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML P D op l okT ent' x :=
  { rt with
    hrep := fun col z hc hz => by
      rw [h col z hc hz]
      exact rt.hrep col z hc hz }

end Rows
end SymPlGH.Record.Direct
