module

public import SymPlGH.Reduction.StructuredFiniteQuery
public import PlanarHom.NonadaptiveReductionCompiler
public import PlanarHom.SourceListRecode
public import PlanarHom.LocalListRecode
public import PlanarHom.LocalProductRecode
public import PlanarHom.PairProjectionMachines

/-!
# Structured finite queries as promised Turing reductions

The local structured programs and the PlanarHom promised oracle
compiler use different physical list and product encodings. The
TM2 recoders translate both directions. A structured
finite-query reduction then yields a promised nonadaptive reduction
when every typed query satisfies the target promise and oracle
answers agree with its exact target value.
-/

@[expose] public section

namespace SymPlGH.Reduction.Exact

open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity.PairProjectionMachines

noncomputable section

/-- The promised bit problem represented by a typed local source and
its exact value encoding. -/
def structuredEncodedProblem
    {A V : Type} (ea : SymPlGH.BitEncoding A)
    (ev : SymPlGH.BitEncoding V) (f : A → V) :
    PromiseProblem where
  valid bits := ∃ a : A, ea.encode a = bits
  value := encodedFunction (BitEncoding.ofLocal ea)
    (BitEncoding.ofLocal ev) f []

/-- Every encoded input is valid for the encoded problem. -/
@[simp] theorem structuredEncodedProblem_valid_encode
    {A V : Type} (ea : SymPlGH.BitEncoding A)
    (ev : SymPlGH.BitEncoding V) (f : A → V)
    (a : A) :
    (structuredEncodedProblem ea ev f).valid (ea.encode a) :=
  ⟨a, rfl⟩

/-- The encoded problem's value at an encoded input is the encoding of the function value. -/
@[simp] theorem structuredEncodedProblem_value_encode
    {A V : Type} (ea : SymPlGH.BitEncoding A)
    (ev : SymPlGH.BitEncoding V) (f : A → V)
    (a : A) :
    (structuredEncodedProblem ea ev f).value (ea.encode a) =
      ev.encode (f a) := by
  exact encodedFunction_encode (BitEncoding.ofLocal ea)
    (BitEncoding.ofLocal ev) f [] a

/-- A structured finite-query reduction is a promised nonadaptive
Turing reduction whenever its typed queries satisfy the oracle promise.
The two list codecs and the product codec are recoded by physical TM2
machines before invoking the promised batch compiler. -/
noncomputable def StructuredFiniteQuery.toPromiseReduction
    {A Q V W : Type}
    {ea : SymPlGH.BitEncoding A}
    {eq : SymPlGH.BitEncoding Q}
    {ev : SymPlGH.BitEncoding V}
    {ew : SymPlGH.BitEncoding W}
    {f : A → V} {g : Q → W}
    (reduction : StructuredFiniteQuery ea eq ev ew f g)
    (oracle : PromiseProblem)
    (hquery : ∀ q, oracle.valid (eq.encode q))
    (hanswer : ∀ q, oracle.value (eq.encode q) = ew.encode (g q))
    (bound : Polynomial ℕ)
    (hbound : ∀ bits, oracle.valid bits →
      (oracle.value bits).length ≤ bound.eval bits.length) :
    PromisePolyTimeTuringReduction
      (structuredEncodedProblem ea ev f) oracle := by
  let EA := BitEncoding.ofLocal ea
  let EQ := BitEncoding.ofLocal eq
  let EV := BitEncoding.ofLocal ev
  let EW := BitEncoding.ofLocal ew
  let localQueries : FP EA (BitEncoding.ofLocal
      (SymPlGH.listBitEncoding eq)) reduction.queries := by
    have h := FP.ofLocalProgram reduction.queryProgram
    exact h.congr (fun a => reduction.queryProgram_run a)
  let sourceQueries : FP EA EQ.list reduction.queries :=
    localQueries.comp (PlanarHom.SourceListRecode.fp_recode EQ)
  let prepareFP : FP EA (EA.prod EQ.list)
      (fun a => (a, reduction.queries a)) :=
    (fp_id EA).pair sourceQueries
  let localAnswers : FP EW.list
      (PlanarHom.LocalListRecode.localListEncoding EW) id :=
    PlanarHom.LocalListRecode.fp_recode EW
  let secondFP : FP (EA.prod EW.list)
      (PlanarHom.LocalListRecode.localListEncoding EW)
      (fun p : A × List W => p.2) :=
    (fp_snd EA EW.list).comp localAnswers
  let firstFP : FP (EA.prod EW.list) EA
      (fun p : A × List W => p.1) :=
    fp_fst EA EW.list
  let pairFP : FP (EA.prod EW.list)
      (EA.prod (PlanarHom.LocalListRecode.localListEncoding EW))
      (id : A × List W → A × List W) := by
    exact (firstFP.pair secondFP).congr (fun p => by cases p; rfl)
  let recodeFP : FP (EA.prod EW.list)
      (BitEncoding.ofLocal
        (SymPlGH.prodBitEncoding ea
          (SymPlGH.listBitEncoding ew)))
      (id : A × List W → A × List W) := by
    have h := pairFP.comp
      (PlanarHom.LocalProductRecode.fp_recode EA
        (PlanarHom.LocalListRecode.localListEncoding EW))
    exact h
  let recoveryLocal : FP
      (BitEncoding.ofLocal
        (SymPlGH.prodBitEncoding ea
          (SymPlGH.listBitEncoding ew)))
      EV (fun p : A × List W => reduction.recover p.1 p.2) := by
    have h := FP.ofLocalProgram reduction.recoveryProgram
    exact h.congr (fun p => reduction.recoveryProgram_run p)
  let recoverFP : FP (EA.prod EW.list) EV
      (fun p : A × List W => reduction.recover p.1 p.2) :=
    recodeFP.comp recoveryLocal
  let view (bits : List Bool)
      (h : (structuredEncodedProblem ea ev f).valid bits) : A :=
    Classical.choose h
  have hview : ∀ bits h, ea.encode (view bits h) = bits :=
    fun bits h => Classical.choose_spec h
  apply nonadaptiveReduction EA EA EQ EW EV
    (structuredEncodedProblem ea ev f) oracle
    (fun a => (a, reduction.queries a)) g
    (fun pair => reduction.recover pair.1 pair.2)
    (Classical.choice prepareFP) (Classical.choice recoverFP)
    view hview ?_ ?_ ?_ bound hbound
  · intro bits h q hq
    exact hquery q
  · intro q _
    exact hanswer q
  · intro bits h
    change ev.encode
        (reduction.recover (view bits h)
          ((reduction.queries (view bits h)).map g)) =
      (structuredEncodedProblem ea ev f).value bits
    rw [reduction.correct]
    rw [← structuredEncodedProblem_value_encode ea ev f
      (view bits h)]
    exact congrArg (structuredEncodedProblem ea ev f).value
      (hview bits h)

end
end SymPlGH.Reduction.Exact
