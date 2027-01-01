module

public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.FramedListProofErasedForall
public import SymPlGH.Complexity.Structured.ProductRouting
public import PlanarHom.LocalProgramBridge
public import PlanarHom.LocalListRecode
public import PlanarHom.SourceListRecode
public import PlanarHom.PairProjectionMachines

/-!
# Costed source-generated batches with certified query domains

A source `FP` batch prints its queries in the PlanarHom list code. The local
finite-query interface uses a different framed-list code. The two physical
recoders and proof-erased subtype encodings retain the source machines and
attach the checked input and query predicates to the semantic values.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Reduction.Exact

open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

/-- A source-generated batch whose queries obey a proved target predicate
becomes a costed finite-query reduction between the certified input types.
The source and local list and product codecs are converted by actual TM2
programs; the predicates add no bits. -/
def sourceCertifiedBatchFiniteQuery
    {A Q V W : Type}
    (ea : PlanarHom.Complexity.BitEncoding A)
    (eq : PlanarHom.Complexity.BitEncoding Q)
    (ev : PlanarHom.Complexity.BitEncoding V)
    (ew : PlanarHom.Complexity.BitEncoding W)
    (sourceGood : A → Prop) (targetGood : Q → Prop)
    (source : A → V) (target : Q → W)
    (queries : A → List Q) (recover : A → List W → V)
    (hqueries : FP ea eq.list queries)
    (hrecover : FP (ea.prod ew.list) ev
      (fun pair : A × List W => recover pair.1 pair.2))
    (hgood : ∀ a, sourceGood a → ∀ q ∈ queries a, targetGood q)
    (hcorrect : ∀ a, sourceGood a →
      recover a ((queries a).map target) = source a) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict ea.toFinEncoding sourceGood)
      (SymPlGH.BitEncoding.restrict eq.toFinEncoding targetGood)
      ev.toFinEncoding ew.toFinEncoding
      (fun a : {a : A // sourceGood a} => source a.val)
      (fun q : {q : Q // targetGood q} => target q.val) := by
  let I := SymPlGH.BitEncoding.restrict ea.toFinEncoding sourceGood
  let QE := SymPlGH.BitEncoding.restrict eq.toFinEncoding targetGood
  let WE := SymPlGH.listBitEncoding ew.toFinEncoding
  let R := SymPlGH.prodBitEncoding I WE
  let qtyped : {a : A // sourceGood a} →
      List {q : Q // targetGood q} :=
    fun a => listSubtypeOfForall targetGood (queries a.val)
      (hgood a.val a.property)
  let hqueryInput : FP (PlanarHom.Complexity.BitEncoding.ofLocal I)
      eq.list (fun a : {a : A // sourceGood a} => queries a.val) :=
    FP.transportInput Subtype.val (by intro _; rfl) hqueries
  let queryRaw := hqueryInput.toLocalProgram eq.list.toFinEncoding
    (by intro _; rfl)
  let queryLocal := (PlanarHom.LocalListRecode.localProgram eq).comp queryRaw
  have hcert : ∀ a : {a : A // sourceGood a},
      ∀ q ∈ queryLocal.run a, targetGood q := by
    intro a q hq
    exact hgood a.val a.property q hq
  let queryProgram :=
    (proofErasedForallListProgram targetGood eq.toFinEncoding).comp
      (queryLocal.certifyOutput hcert)
  have hfirst : FP (PlanarHom.Complexity.BitEncoding.ofLocal R)
      ea (fun pair : {a : A // sourceGood a} × List W => pair.1.val) := by
    have h := FP.ofLocalProgram (projectFirst I WE)
    exact h.transportOutput (by intro _; rfl)
  have hsecond : FP (PlanarHom.Complexity.BitEncoding.ofLocal R)
      ew.list (fun pair : {a : A // sourceGood a} × List W => pair.2) := by
    have h := FP.ofLocalProgram (projectSecond I WE)
    exact (h.comp (PlanarHom.SourceListRecode.fp_recode ew)).congr
      (by intro _; rfl)
  have hrecoverLocal : FP (PlanarHom.Complexity.BitEncoding.ofLocal R)
      ev (fun pair : {a : A // sourceGood a} × List W =>
        recover pair.1.val pair.2) := by
    exact ((hfirst.pair hsecond).comp hrecover).congr
      (by intro _; rfl)
  let recoveryProgram := hrecoverLocal.toLocalProgram ev.toFinEncoding
    (by intro _; rfl)
  refine {
    toFiniteQuery := {
      queries := qtyped
      recover := fun a answers => recover a.val answers
      correct := ?_
    }
    queryProgram := queryProgram
    recoveryProgram := recoveryProgram
    queryProgram_run := ?_
    recoveryProgram_run := ?_
  }
  · intro a
    have hmap : (qtyped a).map (fun q => target q.val) =
        (queries a.val).map target := by
      change (qtyped a).map (target ∘ Subtype.val) = _
      rw [← List.map_map]
      exact congrArg (List.map target)
        (listSubtypeOfForall_map_val targetGood
          (queries a.val) (hgood a.val a.property))
    change recover a.val ((qtyped a).map (fun q => target q.val)) =
      source a.val
    rw [hmap]
    exact hcorrect a.val a.property
  · intro a
    rfl
  · intro pair
    rfl

end SymPlGH.Reduction.Exact

namespace SymPlGH.Reduction.Exact

open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines

/-- Compile a source preprocess/query/recover pipeline without discarding
its computed metadata. Projection of the source preparation obtains the
query batch; recovery recomputes the metadata from the source input and
pairs it with the answer list using actual standard TM2 machines. -/
def sourceCertifiedPipelineFiniteQuery
    {A Q Meta V W : Type}
    (ea : PlanarHom.Complexity.BitEncoding A)
    (eq : PlanarHom.Complexity.BitEncoding Q)
    (em : PlanarHom.Complexity.BitEncoding Meta)
    (ev : PlanarHom.Complexity.BitEncoding V)
    (ew : PlanarHom.Complexity.BitEncoding W)
    (sourceGood : A → Prop) (targetGood : Q → Prop)
    (source : A → V) (target : Q → W)
    (prepare : A → Meta × List Q)
    (recover : Meta × List W → V)
    (hprepare : FP ea (em.prod eq.list) prepare)
    (hrecover : FP (em.prod ew.list) ev recover)
    (hgood : ∀ a, sourceGood a →
      ∀ q ∈ (prepare a).2, targetGood q)
    (hcorrect : ∀ a, sourceGood a →
      recover ((prepare a).1, (prepare a).2.map target) = source a) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict ea.toFinEncoding sourceGood)
      (SymPlGH.BitEncoding.restrict eq.toFinEncoding targetGood)
      ev.toFinEncoding ew.toFinEncoding
      (fun a : {a : A // sourceGood a} => source a.val)
      (fun q : {q : Q // targetGood q} => target q.val) := by
  have hqueries : FP ea eq.list (fun a => (prepare a).2) :=
    (hprepare.comp (fp_snd em eq.list)).congr (by intro _; rfl)
  have hmetadata : FP ea em (fun a => (prepare a).1) :=
    (hprepare.comp (fp_fst em eq.list)).congr (by intro _; rfl)
  have hfirst : FP (ea.prod ew.list) em
      (fun pair : A × List W => (prepare pair.1).1) :=
    ((fp_fst ea ew.list).comp hmetadata).congr (by intro _; rfl)
  have hsecond : FP (ea.prod ew.list) ew.list
      (fun pair : A × List W => pair.2) :=
    fp_snd ea ew.list
  have hrecoverInput : FP (ea.prod ew.list) ev
      (fun pair : A × List W =>
        recover ((prepare pair.1).1, pair.2)) :=
    ((hfirst.pair hsecond).comp hrecover).congr
      (by intro _; rfl)
  exact sourceCertifiedBatchFiniteQuery ea eq ev ew
    sourceGood targetGood source target
    (fun a => (prepare a).2)
    (fun a answers => recover ((prepare a).1, answers))
    hqueries hrecoverInput hgood hcorrect

end SymPlGH.Reduction.Exact
