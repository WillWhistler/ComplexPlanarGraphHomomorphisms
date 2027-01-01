module

public import SymPlGH.Even.Direct.Route.RouteRuleTRoute
public import SymPlGH.Even.Direct.Route.RouteTransportVisitDirs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTrDirP
/-!
# The direction of the rule of the transports from represented rows

Section 14, Lemmas 14.36 and 14.37 (the finite bank of directions), read at the lifts of the route
(Lemmas 14.24 and 14.37).

At a transport visit whose bent strip is forced, the direction of the rule of the transports (`routeTransportDirv`) is
the label of the directions of the rows of the bent strip at the columns reached at the lift of the visit
(`routeTransportDirv_table`). When strip entries represent those rows at the reached columns, every family of rows
represented by the same entries has the same label (`routeTransportDirv_eq_of_represents`, by
`ProbeTables.stripDir_eq_of_represents`), in a reduced bank.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Represented

attribute [local instance] Classical.propDecidable

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)

/-- **The direction of the rule of the transports is the label of any family of rows represented by the strip
entries of the bent strip** (Lemmas 14.36 and 14.37): at a transport visit whose bent strip is forced, when the
columns `okT` are those reached at the lift of the visit and the strip entries `ent` represent there both the rows `x`
and the rows of the bent strip of the visit at the tuples `φ z`, in a reduced bank. -/
theorem routeTransportDirv_eq_of_represents {laws : (TD.datum f conj).Laws} {Mo : MoritaLines (TD.datum f conj) laws}
    {hsize : ∀ b, 0 < Mo.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d : ℕ} (ML : MultLines Mo hsize)
    (Pt : ProbeTables Mo hsize Λ val) (hred : ReducedFamily L.K Pt.rep) (readers : Fin (C₀.datum f conj).letters → ℕ)
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
    (ws' : WordProgram) {Nz qz : ℕ}
    (AL : (Fin Nz → Fin qz) → LiftSelAlg (C₀.datum f conj).letters readers (TD.datum f conj).Perms (Equiv.Perm V)
      ((routeLifted TD f conj s).moveSel readers hreaders))
    (HoutL : (z : Fin Nz → Fin qz) → CExpr (C₀.datum f conj).signature → List (Fin d) → ℕ → Equiv.Perm V →
      (AL z).Sel → (AL z).Sel)
    (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin Nz → Fin qz) (fun z => (AL z).Sel) d)
    {l : ℕ} {p q : ℕ × Bool} (hn : v.node = .table l p q)
    (hF : Forced (TD.datum f conj) laws (routeStripNest TD H s hTC f conj hcs hct hm₀ mate
        (routeTW (C₀ := C₀) TD s f conj ws' p v.ρ).dropLast (lastCur (routeTW (C₀ := C₀) TD s f conj ws' p v.ρ))))
    {N q' : ℕ} (okT : Fin Mo.blocks → Prop) (hok : ∀ col, okT col ↔ (routeLifted TD f conj s).Reached Mo v.ρ col)
    (ent : Fin Mo.blocks → (Fin N → Fin q') → Pt.Entry) (x : Fin Mo.blocks → (Fin N → Fin q') → Mo.PRow)
    (φ : (Fin N → Fin q') → Fin Nz → Fin qz) (col : Fin Mo.blocks) (z : Fin N → Fin q')
    (hx : okT col → Pt.Represents (ent col z) (x col z))
    (hv : okT col → Pt.Represents (ent col z)
      (transportStripRow (lo := stateLoT TD s) (cl := stateCl TD s cur m₀) (tr := stateTrT κ s cur m₀)
          (tp := stateTpT TD H s hTC f conj cur m₀) (tin := stateTpT_input TD H s hTC f conj hcs hm₀)
          (tout := stateTpT_output TD H s hTC f conj hcs hct hm₀) (cupG := stateCupG TD s f conj mate) ML TD.lo
          (routeTW (C₀ := C₀) TD s f conj ws' p v.ρ).dropLast (lastCur (routeTW (C₀ := C₀) TD s f conj ws' p v.ρ))
          (routeStripLab TD H s hTC f conj hcs hct hm₀ mate _ _ hF)
          (fun z => (routeLifted TD f conj s).selWord readers hreaders ((AL z).den (v.σ z))
            (leftLift (routeLifted TD f conj s).σ ((portWordAt ws' p).map C₀.lo) v.ρ))
          (fun z => (routeLifted TD f conj s).selWord readers hreaders
            ((AL z).den (HoutL z v.node (v.y z) v.off v.ρ (v.σ z)))
            (leftLift (routeLifted TD f conj s).σ ((portWordAt ws' q).map C₀.lo) v.ρ)) col (φ z))) :
    Pt.stripDir okT x col z =
      routeTransportDirv TD H s hTC f conj hcs hct hm₀ mate ML Pt readers hreaders ws' AL HoutL v col (φ z) := by
  rw [routeTransportDirv_table TD H s hTC f conj hcs hct hm₀ mate ML Pt readers hreaders ws' AL HoutL v hn hF col
    (φ z)]
  by_cases hc : okT col
  · have hc' : (routeLifted TD f conj s).Reached Mo v.ρ col := (hok col).mp hc
    rw [Pt.stripDir_of_ok okT x hc z, Pt.stripDir_of_ok _ _ hc' (φ z), Pt.dirOf_of_represents hred (hx hc),
      Pt.dirOf_of_represents hred (hv hc)]
  · have hc' : ¬ (routeLifted TD f conj s).Reached Mo v.ρ col := fun h => hc ((hok col).mpr h)
    rw [Pt.stripDir_of_not_ok okT x hc z, Pt.stripDir_of_not_ok _ _ hc' (φ z)]

end Represented

end SymPlGH.Record.Direct
