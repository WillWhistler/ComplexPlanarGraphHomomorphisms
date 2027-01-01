module

public import SymPlGH.Even.Direct.TrackNodesExpr
public import SymPlGH.Even.Direct.Route.RouteFreshPrograms
public import SymPlGH.Even.Direct.RouteCore.RouteCoreTable

/-!
# The node tables of the route at windows

Lemma 14.34 (every strand has a start with a variable of the text),
Lemmas 14.24 and 14.37. The node tables of a catalogue read the coupon nodes of list `1` as the identity, so their
coupon nodes of list `1` read no window, their flags of the fresh outputs are those of a program, and they read no
input (`catalogueWindowPrograms`); the decoders do not change them (`NodeWindowPrograms.withDecoders`), and flags of
the inputs given by a program replace theirs (`NodeWindowPrograms.withInFlags`). So the node tables of the route, with
and without the island cores, are read at windows, the flags by the programs of the route
(`RouteCoupons.routeNodeWindowPrograms`, `RouteCoupons.routeCoreNodeWindowPrograms`, the flags of the inputs of the
island cores by `routeInFlagsProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB TB LNB flagsInB)
open SymPlGH.Record.Direct.TrackW (NodeWindowPrograms)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {n : ℕ} {S : CouponSignature n}

/-- **No flag of the inputs**: one `false` per piece of the source, input `(l, (pieces of the target, pieces of the
source))`. -/
def noInFlagsProgram : Program (ℕ × (List ℕ × List ℕ)) (List Bool) flagsInB (listBitEncoding BB) :=
  (mapFramedList (constant NB BB false)).comp ((projectSecond LNB LNB).comp (projectSecond NB _))

/-- Running the program `noInFlagsProgram` on `(l, (ss, ts))` returns `(List.range ts.length).map
fun j => ([] : List Bool).getD j false`. -/
theorem noInFlagsProgram_run (l : ℕ) (ss ts : List ℕ) :
    noInFlagsProgram.run (l, (ss, ts)) = (List.range ts.length).map fun j => ([] : List Bool).getD j false := by
  simp only [noInFlagsProgram, Program.comp_run, mapFramedList_run, projectSecond_run]
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

/-- **The node tables of a catalogue at windows** (Lemma 14.34): a coupon node of list `1` is the identity, and the
flags of the fresh outputs are those of a program. -/
def catalogueWindowPrograms {K : Type} (cat : Catalogue K) (idx : Fin cat.coupons → Fin S.coupons)
    (listOneLabels : List ℕ) (readLetter : Letter → Fin n) (freshFlags : ℕ → ℕ → ℕ → List Bool) (b : ℕ)
    (flagsP : Program (ℕ × (List ℕ × List ℕ)) (List Bool) flagsInB (listBitEncoding BB))
    (flags_run : ∀ l ss ts, flagsP.run (l, (ss, ts)) = freshFlags l ss.length ts.length) :
    NodeWindowPrograms (catalogueTables cat idx listOneLabels readLetter freshFlags) b where
  listOneW _ _ _ _ := .identity (0, false)
  listOneW_eq _ _ _ _ _ _ := rfl
  listOneWP := constant _ TB (CExpr.identity (S := S) (0, false)).tokens
  listOneWP_run _ _ _ _ := rfl
  flags := flagsP
  flags_run := flags_run
  inFlags := noInFlagsProgram
  inFlags_run := noInFlagsProgram_run

/-- **The decoders do not change the node tables at windows.** -/
def TrackW.NodeWindowPrograms.withDecoders {NT : NodeTables S} {b : ℕ} (Q : NodeWindowPrograms NT b)
    (labels : List ℕ) : NodeWindowPrograms (NT.withDecoders labels) b where
  listOneW := Q.listOneW
  listOneW_eq := Q.listOneW_eq
  listOneWP := Q.listOneWP
  listOneWP_run := Q.listOneWP_run
  flags := Q.flags
  flags_run := Q.flags_run
  inFlags := Q.inFlags
  inFlags_run := Q.inFlags_run

/-- **Flags of the inputs given by a program replace those of the node tables at windows** (Lemma 14.24). -/
def TrackW.NodeWindowPrograms.withInFlags {NT : NodeTables S} {b : ℕ} (Q : NodeWindowPrograms NT b)
    (fl : ℕ → ℕ → ℕ → List Bool) (flP : Program (ℕ × (List ℕ × List ℕ)) (List Bool) flagsInB (listBitEncoding BB))
    (flP_run : ∀ l ss ts, flP.run (l, (ss, ts)) =
      (List.range ts.length).map fun j => (fl l ts.length ss.length).getD j false) :
    NodeWindowPrograms { NT with inFlags := fl } b where
  listOneW := Q.listOneW
  listOneW_eq := Q.listOneW_eq
  listOneWP := Q.listOneWP
  listOneWP_run := Q.listOneWP_run
  flags := Q.flags
  flags_run := Q.flags_run
  inFlags := flP
  inFlags_run := flP_run

namespace RouteCoupons

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **The node tables of the route with the island cores at windows** (Lemmas 14.24 and 14.37): the flags of the
fresh outputs over the kinds of the island cores by `routeFlagsProgram`, the decoders of the two islands, and the flags
of the inputs by `routeInFlagsProgram`. -/
def routeCoreNodeWindowPrograms (transportLabel : ℕ) (lab : IslandShape → ℕ) (b : ℕ) :
    NodeWindowPrograms (H.routeCoreNodeTables f conj transportLabel lab) b :=
  ((catalogueWindowPrograms (routeCatalogue κ (T := T))
    (C.catIdx (f := f) (conj := conj) (routeCatalogue κ (T := T)) H.coupons) (routeCoreListOne T transportLabel lab)
    C.lo (routeFreshFlags transportLabel (routeCoreOf T lab) (routeChartL T)) b
    (routeFlagsProgram T transportLabel (routeCoreOf T lab))
    (routeFlagsProgram_run T transportLabel (routeCoreOf T lab))).withDecoders
      (T.decoders false ++ T.decoders true)).withInFlags (routeInFlags transportLabel)
    (routeInFlagsProgram transportLabel) (routeInFlagsProgram_run transportLabel)

end RouteCoupons

end SymPlGH.Record.Direct
