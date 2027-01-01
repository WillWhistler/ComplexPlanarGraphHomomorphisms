module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreRowsStripMapSig
public import SymPlGH.Even.Direct.RouteCore.RouteCoreRowsTensorMapSig
public import SymPlGH.Even.Direct.RouteCore.RouteCoreNativeMapSigOf
public import SymPlGH.Evaluation.Odd.Record.Core.CoreEntryForm
public import SymPlGH.Evaluation.Odd.Record.Core.CoreEntryInputs
public import SymPlGH.Evaluation.Odd.Record.Core.CoreReachedRows
public import SymPlGH.Evaluation.Odd.Record.Core.CoreVisitTopLists
public import SymPlGH.Even.Direct.Core.CoreWordsK
public import SymPlGH.Even.Direct.ProbeHypsMapSig
public import SymPlGH.Even.Direct.Core.CoreVisitReads
public import SymPlGH.Even.Direct.Core.CoreFitsMapSig
public import SymPlGH.Even.Direct.RowLabelledMapSig

/-!
# The facts of the visits of an island core at the walk with mirrors, from the nodes of the text

See Lemmas 14.34, 14.32, 14.36 and 14.37, read in the labelled frame of Lemmas 13.25 and 13.27, along the embedding of a
datum into the datum with mirrors.

The native facts of an island core, the rows of the right arms of its tensor products and the rows of its word
subdivisions at the walk with mirrors read the same facts at every visit reached from the mapped second arm of the core
and read at its own entry (`WalkArmFacts`): the enlarged form and the outer words of its node, a labelled expansion of
its node (consistent at its lift, agreeing with its codes and the turns of the oracle, with commuting legs), the
letters of its input, the lines of its output, the bound of its input, the fitting of the oracle, its output selected
word, the commuting legs of the readers of its output, its top label and the congruences of its top label and twist,
and the entry kinds of the children of its word subdivisions.

Every such visit is the map of a visit of the walk of the text reached from the second arm of the core
(`CoreReachedE.preimage_mapSigWith`), whose row is a node of the walk of the text without islands
(`coreReached_rowVisits`). So all these facts follow from facts of the nodes of the walk of the text without islands
and of the core (`WalkArmFacts.ofRows`): the labellings and the expansions are carried by the map of the expansions
(`Expr.mapSig`, `Expr.labelsMap`), the tests by `pushSig`, the walk by `CoreVisit.mapSigWith`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct

section Preimage

variable {n : ℕ} {S S' : CouponSignature n} {f : Fin S.coupons → Fin S'.coupons}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)}
  (hf : Function.Injective f) (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool} (hc : ∀ k, carries' (f k) = carries k)
  {i o : CExpr S' → H} (hi : ∀ c, i (CExpr.mapSig f c) = Wk.inProgram c) (ho : ∀ c, o (CExpr.mapSig f c) = Wk.outP c)
  {localL stripL leafL : ℕ → Bool}

include hf hin hout hc hi ho in
/-- **A visit reached from the mapped second arm of a core and read at its own entry is the map of such a visit.** -/
theorem CoreReachedE.preimage_mapSigWith {v : CoreVisit.Of Wk} {cl U : CExpr S}
    {w : CoreVisit.Of (Wk.mapSigWith f i o)}
    (hw : CoreReachedE (Wk.mapSigWith f i o) localL stripL leafL carries' (CoreVisit.armCR (Wk.mapSigWith f i o)
      (CoreVisit.mapSigWith f Wk i o v) (CExpr.mapSig f cl) (CExpr.mapSig f U)) w) :
    ∃ w₀, w = CoreVisit.mapSigWith f Wk i o w₀ ∧ CoreReached Wk leafL carries (CoreVisit.armCR Wk v cl U) w₀ ∧
      CoreEntryKind localL stripL leafL w₀.row.node := by
  obtain ⟨hr, hk⟩ := hw
  rw [CoreVisit.mapSigWith_armCR Wk hf hin hi ho v cl U] at hr
  obtain ⟨w₀, rfl, h₀⟩ := CoreReached.of_mapSigWith hf hin hout hc leafL hi ho hr
  exact ⟨w₀, rfl, h₀, (coreEntryKind_mapSig (f := f) localL stripL leafL w₀.row.node).mp hk⟩

include hf hin hout hc hi ho in
/-- **A visit reached from the mapped second arm of a core is the map of a visit reached from the second arm.** -/
theorem CoreReached.preimage_mapSigWith {v : CoreVisit.Of Wk} {cl U : CExpr S}
    {w : CoreVisit.Of (Wk.mapSigWith f i o)}
    (hw : CoreReached (Wk.mapSigWith f i o) leafL carries' (CoreVisit.armCR (Wk.mapSigWith f i o)
      (CoreVisit.mapSigWith f Wk i o v) (CExpr.mapSig f cl) (CExpr.mapSig f U)) w) :
    ∃ w₀, w = CoreVisit.mapSigWith f Wk i o w₀ ∧ CoreReached Wk leafL carries (CoreVisit.armCR Wk v cl U) w₀ := by
  rw [CoreVisit.mapSigWith_armCR Wk hf hin hi ho v cl U] at hw
  exact CoreReached.of_mapSigWith hf hin hout hc leafL hi ho hw

end Preimage

section ArmCR

variable {n : ℕ} {S : CouponSignature n} {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {leafL : ℕ → Bool} {carries : Fin S.coupons → Bool}

/-- **A visit reached from the second arm of a composite read by the walk is reached from the composite.** -/
theorem CoreReached.of_armCR {v w : CoreVisit.Of Wk} {cl U : CExpr S} (hn : v.row.node = .comp cl U)
    (hni : (isLeafC leafL (.comp cl U) || occReadNode carries cl U) = false)
    (h : CoreReached Wk leafL carries (CoreVisit.armCR Wk v cl U) w) : CoreReached Wk leafL carries v w := by
  induction h with
  | root => exact WalkVisits.compR WalkVisits.root hn hni
  | compL _ hc hi ih => exact WalkVisits.compL ih hc hi
  | compR _ hc hi ih => exact WalkVisits.compR ih hc hi
  | tensorL _ hc ih => exact WalkVisits.tensorL ih hc
  | tensorR _ hc ih => exact WalkVisits.tensorR ih hc

end ArmCR

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.Expr (selReadsLabelsOn IsOnes)
open SymPlGH.Core (LabelCongruence)

section ArmFacts

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V] {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf}
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws}

/-- **The facts of the visits of an island core at the walk with mirrors**
(Lemmas 13.25, 13.27, 14.32, 14.36 and 14.37): at
every visit reached from the mapped second arm of a core and read at its own entry, the enlarged form and the outer
words of its node, a labelled expansion of its node, the letters of its input, the lines of its output, the bound of its
input, the fitting of the oracle, its output selected word, the commuting legs of the readers of its output, its top
label and the congruences of its top label and twist; and the entry kinds of the children of the reached word
subdivisions. These are the facts of the visits read by the native facts of the core,
the rows of the right arms of its tensor products and the rows of its word subdivisions. -/
structure WalkArmFacts {q : ℕ} (CL : RecordCodeLegs (TD.datum f conj) laws q)
    (act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms)
    {readers : Fin (2 * κ.names.length) → ℕ}
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
    {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
    (K : LoopCaps (TD.datum f conj) laws (routeLifted TD f conj s) (routeSignatureM C f conj) (routeMatM C f conj) B)
    {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' N : ℕ}
    {S₀ : CouponSignature (2 * κ.names.length)} (emb : Fin S₀.coupons → Fin (routeSignatureM C f conj).coupons)
    (Wk₀ : CoreWalk (TD.datum f conj) S₀ (Equiv.Perm V) d' ((routeLifted TD f conj s).moveSel readers hreaders)
      (Fin N → Fin q))
    (i o : CExpr (routeSignatureM C f conj) → Equiv.Perm V) (Ev : CoreEval (Wk₀.mapSigWith emb i o) M hsize Λ val)
    (ok : Equiv.Perm V → Fin M.blocks → Prop) (Dz : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
    (couponOutL : Equiv.Perm V → Fin (routeSignatureM C f conj).coupons → (TD.datum f conj).Perms → TSel readers →
      TSel readers)
    (hrT : ∀ a, (TD.datum f conj).readerCount a ≤ d') (hrL : ∀ a, readers a ≤ d')
    (wp : CExpr (routeSignatureM C f conj) → List ℕ) (AZ : (Fin N → Fin q) → SelAlg (TD.datum f conj))
    (isLeafP : CExpr (routeSignatureM C f conj) → Bool) (X : CompressedExpansion (routeSignatureM C f conj))
    (OZ : (z : Fin N → Fin q) → ℕ → (AZ z).Sel)
    (QZ : ∀ z : Fin N → Fin q, CExpr (routeSignatureM C f conj) → (AZ z).Sel → Prop) (KB : ℕ)
    (localL stripL leafL : ℕ → Bool) (carries : Fin (routeSignatureM C f conj).coupons → Bool)
    (v₀ : CoreVisit.Of Wk₀) (cl₀ U₀ : CExpr S₀) (hposR : ∀ a, 0 < readers a) where
  /-- The enlarged form of the reached nodes. -/
  hfor : ∀ w, CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith
    emb i o) (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w →
      ProbeForm Ev.isLocal Ev.isStripP isLeafP w.row.node
  /-- The outer words of the word subdivisions of the reached nodes. -/
  hpw : ∀ w, CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith
    emb i o) (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w →
      ProbeWords (Wk₀.mapSigWith emb i o).ws Ev.isLocal Ev.isStripP w.row.node
  /-- The expansion of a reached node. -/
  E : ∀ w, CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith emb i
    o) (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w →
      Σ u v, OExpr (routeSignatureM C f conj) u v
  /-- The coordinates of the variables of the expansion of a reached node. -/
  ps : ∀ w, CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith emb
    i o) (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w → List ℕ
  hE : ∀ w hw, CExpr.expandVars X (Wk₀.mapSigWith emb i o).ws w.row.node = some (E w hw, ps w hw)
  hinL : ∀ w (hw : CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR
    (Wk₀.mapSigWith emb i o) (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w) z,
      Dz z → TSel.letters (((Wk₀.mapSigWith emb i o).AL z).den (w.row.σ z)) = (E w hw).1
  hlines : ∀ w (hw : CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR
    (Wk₀.mapSigWith emb i o) (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w),
      ∀ a ∈ (E w hw).2.1, ∀ l : Equiv.Perm V, M.isLine ((routeLifted TD f conj s).lo l a)
  hK : ∀ w hw, (E w hw).1.length ≤ KB
  /-- The labelling of the expansion of a reached node. -/
  ℓ₀ : ∀ w hw, (Fin N → Fin q) →
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers (E w hw).2.2
  hcons : ∀ w hw z, Dz z → (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim
    (routeLifted TD f conj s).σ ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers
      w.row.ρ (E w hw).2.2 (ℓ₀ w hw z)
  hy : ∀ w hw z, Dz z → Agrees (Wk₀.mapSigWith emb i o).code hrL (E w hw).2.2 (ℓ₀ w hw z) (ps w hw) (w.row.y z)
  hfit : ∀ w, CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith
    emb i o) (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w → ∀ z, Dz z →
      OracleFits wp (AZ z) (OZ z) (QZ z) w.row.node w.row.off
  hturn : ∀ w hw z, Dz z → Agrees (Wk₀.mapSigWith emb i o).code hrL (E w hw).2.2 (ℓ₀ w hw z)
    (wordCoords (Wk₀.mapSigWith emb i o).ws X wp w.row.node) (oracleTurns hrT (AZ z) (OZ z) w.row.node w.row.off)
  hspec : ∀ w (hw : CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR
    (Wk₀.mapSigWith emb i o) (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w) z,
      Dz z →
      w.row.outSel readers (Wk₀.mapSigWith emb i o).code (Wk₀.mapSigWith emb i o).act (Wk₀.mapSigWith emb i o).inProgram
        (Wk₀.mapSigWith emb i o).outP (Wk₀.mapSigWith emb i o).ws (Wk₀.mapSigWith emb i o).AL
        (Wk₀.mapSigWith emb i o).HoutL z =
      (routeLifted TD f conj s).outSelL readers hreaders couponOutL w.row.ρ (E w hw).2.2 (ℓ₀ w hw z)
        (((Wk₀.mapSigWith emb i o).AL z).den (((Wk₀.mapSigWith emb i o).AL z).move 1
          (permLift ((Wk₀.mapSigWith emb i o).inProgram w.row.node) w.row.ρ) (w.row.σ z)))
  /-- The labels of the cup of the input word of a reached node. -/
  ν : ∀ w hw, SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers
    (Bend.cupW K.dual K.cupE (E w hw).1)
  hν : ∀ w hw, IsOnes _ (ν w hw)
  hcomm : ∀ w hw, (routeLifted TD f conj s).CommutingLegs CL code hr (routeMatM C f conj) B op w.row.ρ
    (E w hw).2.2 Dz (ℓ₀ w hw)
  hreads : ∀ w hw, (routeLifted TD f conj s).CommutingLegs CL code hr (routeMatM C f conj) B op w.row.ρ
    (readsOn (S := routeSignatureM C f conj) (E w hw).2.1) Dz
    (fun z => selReadsLabelsOn (E w hw).2.1 (TSel.orFirst hposR (E w hw).2.1 (((Wk₀.mapSigWith emb i o).AL z).den
      (w.sv z))) (TSel.letters_orFirst hposR _ _))
  htopN : ∀ w hw z, Dz z →
    CoreVisit.topOf (Wk₀.mapSigWith emb i o) w z = SymPlGH.Evaluation.Odd.Record.Expr.top (E w hw).2.2 (ℓ₀ w hw z)
  htopc : ∀ w, CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith
    emb i o) (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w → ∀ col,
      LabelCongruence op (CoreVisit.entryNZ (Wk₀.mapSigWith emb i o) Ev ok Dz w col)
        (CoreVisit.topOf (Wk₀.mapSigWith emb i o) w)
  htwc : ∀ w, CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith
    emb i o) (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w → ∀ col,
      LabelCongruence op (CoreVisit.entryNZ (Wk₀.mapSigWith emb i o) Ev ok Dz w col) w.tw
  /-- The child of a reached outer or inner tensor product is read at its own entry. -/
  hchild : ∀ w, CoreReached (Wk₀.mapSigWith emb i o) leafL carries (CoreVisit.armCR (Wk₀.mapSigWith emb i o)
    (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w →
      (coreKind localL stripL leafL w.row.node = .outer ∨ coreKind localL stripL leafL w.row.node = .inner) →
        CoreEntryKind localL stripL leafL (CoreVisit.stripChild (Wk₀.mapSigWith emb i o) w).row.node
  /-- The child of a reached word subdivision is read at its own entry. -/
  hchildS : ∀ w f₁ g₁, CoreReached (Wk₀.mapSigWith emb i o) leafL carries (CoreVisit.armCR (Wk₀.mapSigWith emb i o)
    (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w → w.row.node = .comp f₁ g₁ →
      coreKind localL stripL leafL (.comp f₁ g₁) = .strip →
        CoreEntryKind localL stripL leafL (stripChildOf (Wk₀.mapSigWith emb i o) w).row.node

/-- **The facts of the visits of an island core at the walk with mirrors from the nodes of the
text** (Lemmas 13.25, 13.27, 14.34, 14.32, 14.36 and 14.37): every visit reached from the mapped
second arm of the core and read at its own entry is
the map of a visit reached from the second arm in the walk of the text (`CoreReachedE.preimage_mapSigWith`), whose row
is a node of the walk of the text without islands (`coreReached_rowVisits`). There the node is
labelled (`hlab`), has the input letters of its expansion (`hletIn`), its
output selected word (`hrowS`) and the fitting of the oracle (`hfit₀`); the reached visits have the lines of their
outputs (`hlinesT`), congruent twists and top labels (`htw`) and combining codes of their outputs (`hslots`); and the
core is in the enlarged form with the outer words and the input bound of Lemma 14.37. The expansions and the labellings
are carried by the map (`Expr.mapSig`, `Expr.labelsMap`), the tests by `pushSig`, the visits by
`CoreVisit.mapSigWith`; the top labels are those of the labellings (`CoreVisit.topOf_eq_top`) and the readers of the
outputs have commuting legs (`coreVisit_reads_commutingLegs`). -/
def WalkArmFacts.ofRows {q : ℕ} {hq : (TD.datum f conj).slotWidth ≤ q}
    {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
    {readers : Fin (2 * κ.names.length) → ℕ}
    {hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
    {K : LoopCaps (TD.datum f conj) laws (routeLifted TD f conj s) (routeSignatureM C f conj) (routeMatM C f conj) B}
    {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d N : ℕ}
    {S₀ : CouponSignature (2 * κ.names.length)} {emb : Fin S₀.coupons → Fin (routeSignatureM C f conj).coupons}
    (hemb : Function.Injective emb) (hin₀ : ∀ k, (routeSignatureM C f conj).input (emb k) = S₀.input k)
    (hout₀ : ∀ k, (routeSignatureM C f conj).output (emb k) = S₀.output k)
    {Wk₀ : CoreWalk (TD.datum f conj) S₀ (Equiv.Perm V) d ((routeLifted TD f conj s).moveSel readers hreaders)
      (Fin N → Fin q)}
    {i o : CExpr (routeSignatureM C f conj) → Equiv.Perm V} (hi : ∀ c, i (CExpr.mapSig emb c) = Wk₀.inProgram c)
    (ho : ∀ c, o (CExpr.mapSig emb c) = Wk₀.outP c) (Ev₀ : CoreEval Wk₀ M hsize Λ val)
    {ok : Equiv.Perm V → Fin M.blocks → Prop} {Dz : (Fin N → Fin q) → Prop} {op : Fin q → Fin q → Fin q → Fin q}
    (hD : PreservesRelation op Dz)
    {couponOutL : Equiv.Perm V → Fin (routeSignatureM C f conj).coupons → (TD.datum f conj).Perms → TSel readers →
      TSel readers}
    {couponOutL₀ : Equiv.Perm V → Fin S₀.coupons → (TD.datum f conj).Perms → TSel readers → TSel readers}
    (hco : ∀ ρ k g tu, couponOutL ρ (emb k) g tu = couponOutL₀ ρ k g tu)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (routeSignatureM C f conj).input k →
      (couponOutL ρ k g tu).letters = (routeSignatureM C f conj).output k)
    (hact : (Wk₀.mapSigWith emb i o).act = act)
    {hrT : ∀ a, (TD.datum f conj).readerCount a ≤ d} {hrL : ∀ a, readers a ≤ d}
    {wp₀ : CExpr S₀ → List ℕ} {wp : CExpr (routeSignatureM C f conj) → List ℕ}
    (hwp : ∀ c, wp (CExpr.mapSig emb c) = wp₀ c) {AZ : (Fin N → Fin q) → SelAlg (TD.datum f conj)}
    {OZ : (z : Fin N → Fin q) → ℕ → (AZ z).Sel}
    {QZ : ∀ z : Fin N → Fin q, CExpr (routeSignatureM C f conj) → (AZ z).Sel → Prop} {KB : ℕ}
    {X₀ : CompressedExpansion S₀} {X : CompressedExpansion (routeSignatureM C f conj)}
    (hX : ∀ c, CExpr.expandVars X (Wk₀.mapSigWith emb i o).ws (CExpr.mapSig emb c) =
      (CExpr.expandVars X₀ Wk₀.ws c).map (mapRes emb hin₀ hout₀))
    {mat₀ : ∀ k, Matrix (WordIdx (routeLifted TD f conj s).dim (S₀.output k))
      (WordIdx (routeLifted TD f conj s).dim (S₀.input k)) L.K}
    (hmat : ∀ k, HEq (routeMatM C f conj (emb k)) (mat₀ k))
    (hinP : ∀ (c : CExpr (routeSignatureM C f conj)) {E : Σ u v, OExpr (routeSignatureM C f conj) u v}
      {ps : List ℕ}, CExpr.expandVars X (Wk₀.mapSigWith emb i o).ws c = some (E, ps) →
        (Wk₀.mapSigWith emb i o).inProgram c = wordPerm (routeLifted TD f conj s).σ E.1)
    (houtP : ∀ (c : CExpr (routeSignatureM C f conj)) {E : Σ u v, OExpr (routeSignatureM C f conj) u v}
      {ps : List ℕ}, CExpr.expandVars X (Wk₀.mapSigWith emb i o).ws c = some (E, ps) →
        (Wk₀.mapSigWith emb i o).outP c = wordPerm (routeLifted TD f conj s).σ E.2.1)
    (hleafTop : ∀ c : CExpr (routeSignatureM C f conj), IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (routeSignatureM C f conj) u v} {ps : List ℕ},
        CExpr.expandVars X (Wk₀.mapSigWith emb i o).ws c = some (E, ps) →
      ∀ (ρ : Equiv.Perm V) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers E.2.2),
        (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
          ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ E.2.2 ℓ →
        SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1)
    {closeL localL stripL leafL : ℕ → Bool} (hcl : ∀ l, closeL l = true → localL l = true)
    (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hEvL : Ev₀.isLocal = isLocalC closeL localL) (hEvS : Ev₀.isStripP = isStripC stripL)
    {carries : Fin (routeSignatureM C f conj).coupons → Bool} {carries₀ : Fin S₀.coupons → Bool}
    (hcar : ∀ k, carries (emb k) = carries₀ k) (hposR : ∀ a, 0 < readers a)
    {V₀ : RowVisit S₀ (Equiv.Perm V) (Fin N → Fin q) (fun z => (Wk₀.AL z).Sel) d} {v₀ : CoreVisit.Of Wk₀}
    {cl₀ U₀ : CExpr S₀}
    (h₀ : RowVisits Wk₀.code Wk₀.act Wk₀.inProgram Wk₀.outP Wk₀.ws Wk₀.AL Wk₀.HoutL carries₀ (fun _ => false) V₀ v₀.row)
    (hn₀ : v₀.row.node = .comp cl₀ U₀) (hocc : occReadNode carries₀ cl₀ U₀ = false)
    (hleaf₀ : isLeafC leafL (.comp cl₀ U₀) = false)
    (hmove1 : ∀ w, (w = v₀ ∨ w = CoreVisit.armCL Wk₀ v₀ cl₀ U₀ ∨
      CoreReached Wk₀ leafL carries₀ (CoreVisit.armCR Wk₀ v₀ cl₀ U₀) w) → ∀ z, Dz z →
      (Wk₀.AL z).move 1 (permLift (Wk₀.inProgram w.row.node) w.row.ρ) (w.row.σ z) = w.row.σ z)
    (hact1 : ∀ t, Wk₀.act t 1 = 1) (hv₀ : CoreVisit.OutAt Wk₀ Dz v₀)
    (hfirst : ∀ w f₁ g₁, CoreReached Wk₀ leafL carries₀ (CoreVisit.armCR Wk₀ v₀ cl₀ U₀) w → w.row.node = .comp f₁ g₁ →
      isLeafC leafL (.comp f₁ g₁) = false → ∃ l' s' t', f₁ = .table l' s' t' ∧ leafL l' = false)
    (hlen : ∀ w f₁ g₁, CoreReached Wk₀ leafL carries₀ (CoreVisit.armCR Wk₀ v₀ cl₀ U₀) w → w.row.node = .tensor f₁ g₁ →
      ∀ z, Dz z → ((CoreVisit.armTL Wk₀ w f₁ g₁).row.outSel readers Wk₀.code Wk₀.act Wk₀.inProgram Wk₀.outP Wk₀.ws Wk₀.AL
        Wk₀.HoutL z).length = outLenC Wk₀.ws f₁)
    (hform₀ : ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) U₀)
    (hcore₀ : IslandCoreCK closeL localL stripL leafL (.comp cl₀ U₀))
    (hpw₀ : ProbeWords Wk₀.ws (isLocalC closeL localL) (isStripC stripL) (.comp cl₀ U₀))
    (hloc : ∀ g : CExpr S₀, isLocalC closeL localL g = true → ∀ {E : Σ u v, OExpr S₀ u v} {ps : List ℕ},
      CExpr.expandVars X₀ Wk₀.ws g = some (E, ps) → E.2.1.length ≤ KB)
    (hsw : ∀ v, CoreReached Wk₀ leafL carries₀ (CoreVisit.armCR Wk₀ v₀ cl₀ U₀) v → ∀ (l : ℕ) (a b w₁ w₂ : ℕ × Bool)
      (C' : CExpr S₀), v.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor C' (.identity w₂))) →
        stripL l = true → StripWords Wk₀.ws v.row.node)
    (hb₀ : InBounded X₀ Wk₀.ws KB U₀)
    (hlab : ∀ r, RowVisits Wk₀.code Wk₀.act Wk₀.inProgram Wk₀.outP Wk₀.ws Wk₀.AL Wk₀.HoutL carries₀ (fun _ => false) V₀ r →
      r.Labelled (routeLifted TD f conj s) mat₀ B act (RecordCodeLegs.ofSlots (TD.datum f conj) hq laws) Wk₀.code hrT
        hrL op X₀ Wk₀.ws wp₀ (SelAlg.explicit (TD.datum f conj)) (fun z o => (AZ z).den (OZ z o)) Wk₀.AL Dz)
    (hletIn : ∀ r, RowVisits Wk₀.code Wk₀.act Wk₀.inProgram Wk₀.outP Wk₀.ws Wk₀.AL Wk₀.HoutL carries₀ (fun _ => false) V₀
      r → ∀ z, Dz z → ∀ {E : Σ u v, OExpr S₀ u v} {ps : List ℕ}, CExpr.expandVars X₀ Wk₀.ws r.node = some (E, ps) →
        TSel.letters ((Wk₀.AL z).den (r.σ z)) = E.1)
    (hrowS : ∀ r, RowVisits Wk₀.code Wk₀.act Wk₀.inProgram Wk₀.outP Wk₀.ws Wk₀.AL Wk₀.HoutL carries₀ (fun _ => false) V₀
      r → ∀ z, Dz z → ∀ {E : Σ u v, OExpr S₀ u v} {ps : List ℕ}, CExpr.expandVars X₀ Wk₀.ws r.node = some (E, ps) →
      ∀ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers E.2.2,
        (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
          ((routeLifted TD f conj s).passage laws) mat₀ B act readers r.ρ E.2.2 ℓ →
        Agrees Wk₀.code hrL E.2.2 ℓ ps (r.y z) →
        Agrees Wk₀.code hrL E.2.2 ℓ (wordCoords Wk₀.ws X₀ wp₀ r.node)
          (oracleTurns hrT (SelAlg.explicit (TD.datum f conj)) (fun o => (AZ z).den (OZ z o)) r.node r.off) →
        TSel.letters ((Wk₀.AL z).den ((Wk₀.AL z).move 1 (permLift (Wk₀.inProgram r.node) r.ρ) (r.σ z))) = E.1 →
        r.outSel readers Wk₀.code Wk₀.act Wk₀.inProgram Wk₀.outP Wk₀.ws Wk₀.AL Wk₀.HoutL z =
          (routeLifted TD f conj s).outSelL readers hreaders couponOutL₀ r.ρ E.2.2 ℓ
            ((Wk₀.AL z).den ((Wk₀.AL z).move 1 (permLift (Wk₀.inProgram r.node) r.ρ) (r.σ z))))
    (hfit₀ : ∀ r, RowVisits Wk₀.code Wk₀.act Wk₀.inProgram Wk₀.outP Wk₀.ws Wk₀.AL Wk₀.HoutL carries₀ (fun _ => false) V₀
      r → ∀ z, Dz z →
        OracleFits wp₀ (AZ z) (OZ z) (fun J σ => QZ z (CExpr.mapSig emb J) σ) r.node r.off)
    (hlinesT : ∀ w, CoreReached Wk₀ leafL carries₀ (CoreVisit.armCR Wk₀ v₀ cl₀ U₀) w →
      coreKind localL stripL leafL w.row.node ≠ .none → ∀ {E : Σ u v, OExpr S₀ u v} {ps : List ℕ},
        CExpr.expandVars X₀ Wk₀.ws w.row.node = some (E, ps) → ∀ a ∈ E.2.1, ∀ l : Equiv.Perm V,
          M.isLine ((routeLifted TD f conj s).lo l a))
    (htw : ∀ w, CoreReached Wk₀ leafL carries₀ (CoreVisit.armCR Wk₀ v₀ cl₀ U₀) w →
      LabelCongruence op Dz w.tw ∧ LabelCongruence op Dz (CoreVisit.topOf Wk₀ w))
    (hslots : ∀ w, CoreReached Wk₀ leafL carries₀ (CoreVisit.armCR Wk₀ v₀ cl₀ U₀) w →
      ∀ {E : Σ u v, OExpr S₀ u v} {ps : List ℕ}, CExpr.expandVars X₀ Wk₀.ws w.row.node = some (E, ps) →
      SlotsCombine hq op Dz (fun z => (routeLifted TD f conj s).selWord readers hreaders
        (TSel.orFirst hposR E.2.1 (w.row.outSel readers Wk₀.code Wk₀.act Wk₀.inProgram Wk₀.outP Wk₀.ws Wk₀.AL Wk₀.HoutL z))
        (leftLift (routeLifted TD f conj s).σ E.2.1 w.row.ρ))) :
    WalkArmFacts (RecordCodeLegs.ofSlots (TD.datum f conj) hq laws) act hreaders Wk₀.code hrL K emb Wk₀ i o
      (Ev₀.mapSigWith (f := emb) i o) ok Dz op couponOutL hrT hrL wp AZ (pushSig emb (isLeafC leafL)) X OZ QZ KB
      localL stripL leafL carries v₀ cl₀ U₀ hposR := by
  classical
  have P := fun w (hw : CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR
      (Wk₀.mapSigWith emb i o) (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀))
        w) => CoreReachedE.preimage_mapSigWith hemb hin₀ hout₀ hcar hi ho hw
  choose pre hpre hreach hkind using P
  have hrv : ∀ w hw, RowVisits Wk₀.code Wk₀.act Wk₀.inProgram Wk₀.outP Wk₀.ws Wk₀.AL Wk₀.HoutL carries₀ (fun _ => false)
      V₀ (pre w hw).row := fun w hw => coreReached_rowVisits h₀ hn₀ hocc (hreach w hw)
  have Lab : ∀ w hw, ∃ (E : Σ u v, OExpr S₀ u v) (ps : List ℕ),
      CExpr.expandVars X₀ Wk₀.ws (pre w hw).row.node = some (E, ps) ∧
      ∃ ℓ : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers E.2.2,
        (∀ z, Dz z → (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim
            (routeLifted TD f conj s).σ ((routeLifted TD f conj s).passage laws) mat₀ B act readers (pre w hw).row.ρ
            E.2.2 (ℓ z) ∧
          Agrees Wk₀.code hrL E.2.2 (ℓ z) ps ((pre w hw).row.y z) ∧
          Agrees Wk₀.code hrL E.2.2 (ℓ z) (wordCoords Wk₀.ws X₀ wp₀ (pre w hw).row.node)
            (oracleTurns hrT (SelAlg.explicit (TD.datum f conj)) (fun o => (AZ z).den (OZ z o))
              (pre w hw).row.node (pre w hw).row.off)) ∧
        (routeLifted TD f conj s).CommutingLegs (RecordCodeLegs.ofSlots (TD.datum f conj) hq laws) Wk₀.code hrL mat₀
          B op (pre w hw).row.ρ E.2.2 Dz ℓ := fun w hw => hlab _ (hrv w hw)
  choose E₀ ps₀ hE₀ ℓt hlt hct using Lab
  have hnode : ∀ w hw, w.row.node = CExpr.mapSig emb (pre w hw).row.node := fun w hw =>
    congrArg (fun v : CoreVisit.Of (Wk₀.mapSigWith emb i o) => v.row.node) (hpre w hw)
  have hoff : ∀ w hw, w.row.off = (pre w hw).row.off := fun w hw =>
    congrArg (fun v : CoreVisit.Of (Wk₀.mapSigWith emb i o) => v.row.off) (hpre w hw)
  have hρ : ∀ w hw, w.row.ρ = (pre w hw).row.ρ := fun w hw =>
    congrArg (fun v : CoreVisit.Of (Wk₀.mapSigWith emb i o) => v.row.ρ) (hpre w hw)
  have hyw : ∀ w hw, w.row.y = (pre w hw).row.y := fun w hw =>
    congrArg (fun v : CoreVisit.Of (Wk₀.mapSigWith emb i o) => v.row.y) (hpre w hw)
  have hσ : ∀ w hw, w.row.σ = (pre w hw).row.σ := fun w hw =>
    congrArg (fun v : CoreVisit.Of (Wk₀.mapSigWith emb i o) => v.row.σ) (hpre w hw)
  have h1 : ∀ w hw z, w.row.outSel readers (Wk₀.mapSigWith emb i o).code (Wk₀.mapSigWith emb i o).act
      (Wk₀.mapSigWith emb i o).inProgram (Wk₀.mapSigWith emb i o).outP (Wk₀.mapSigWith emb i o).ws
      (Wk₀.mapSigWith emb i o).AL (Wk₀.mapSigWith emb i o).HoutL z =
      (pre w hw).row.outSel readers Wk₀.code Wk₀.act Wk₀.inProgram Wk₀.outP Wk₀.ws Wk₀.AL Wk₀.HoutL z := fun w hw z =>
    (congrArg (fun v : CoreVisit.Of (Wk₀.mapSigWith emb i o) => v.row.outSel readers
      (Wk₀.mapSigWith emb i o).code (Wk₀.mapSigWith emb i o).act (Wk₀.mapSigWith emb i o).inProgram
      (Wk₀.mapSigWith emb i o).outP (Wk₀.mapSigWith emb i o).ws (Wk₀.mapSigWith emb i o).AL
      (Wk₀.mapSigWith emb i o).HoutL z) (hpre w hw)).trans (CoreVisit.outSel_mapSigWith hemb hin₀ hi ho (pre w hw) z)
  have hEm : ∀ w hw, CExpr.expandVars X (Wk₀.mapSigWith emb i o).ws w.row.node =
      some (⟨(E₀ w hw).1, (E₀ w hw).2.1, SymPlGH.Evaluation.Odd.Record.Expr.mapSig emb hin₀ hout₀ (E₀ w hw).2.2⟩,
        ps₀ w hw) := by
    intro w hw
    rw [hnode w hw, hX, hE₀ w hw]
    all_goals rfl
  have hconsm : ∀ w hw z, Dz z → (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim
      (routeLifted TD f conj s).σ ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers
      w.row.ρ (SymPlGH.Evaluation.Odd.Record.Expr.mapSig emb hin₀ hout₀ (E₀ w hw).2.2)
      (SymPlGH.Evaluation.Odd.Record.Expr.labelsMap (TD.datum f conj).Perms readers emb hin₀ hout₀ (E₀ w hw).2.2
        (ℓt w hw z)) := by
    intro w hw z hz
    rw [hρ w hw]
    exact ((routeLifted TD f conj s).cons_mapSig emb hin₀ hout₀ hmat B (pre w hw).row.ρ (E₀ w hw).2.2
      (ℓt w hw z)).mpr (hlt w hw z hz).1
  have hym : ∀ w hw z, Dz z → Agrees (Wk₀.mapSigWith emb i o).code hrL
      (SymPlGH.Evaluation.Odd.Record.Expr.mapSig emb hin₀ hout₀ (E₀ w hw).2.2)
      (SymPlGH.Evaluation.Odd.Record.Expr.labelsMap (TD.datum f conj).Perms readers emb hin₀ hout₀ (E₀ w hw).2.2
        (ℓt w hw z)) (ps₀ w hw) (w.row.y z) := by
    intro w hw z hz
    rw [hyw w hw]
    exact (agrees_mapSig Wk₀.code hrL emb hin₀ hout₀ (E₀ w hw).2.2 (ℓt w hw z) (ps₀ w hw) _).mpr (hlt w hw z hz).2.1
  have hcupOnes := fun w hw => SymPlGH.Evaluation.Odd.Record.Expr.exists_isOnes (G := (TD.datum f conj).Perms)
    (readers := readers) (Bend.cupW K.dual K.cupE (E₀ w hw).1)
    (SymPlGH.Evaluation.Odd.Record.Expr.forcedBy_cupW K.dual K.cupE K.forcedBy_cupE (E₀ w hw).1)
  refine
    { E := fun w hw => ⟨(E₀ w hw).1, (E₀ w hw).2.1,
        SymPlGH.Evaluation.Odd.Record.Expr.mapSig emb hin₀ hout₀ (E₀ w hw).2.2⟩
      ps := ps₀
      hE := hEm
      ℓ₀ := fun w hw z => SymPlGH.Evaluation.Odd.Record.Expr.labelsMap (TD.datum f conj).Perms readers emb hin₀ hout₀
        (E₀ w hw).2.2 (ℓt w hw z)
      hcons := hconsm
      hy := hym
      ν := fun w hw => Classical.choose (hcupOnes w hw)
      hν := fun w hw => Classical.choose_spec (hcupOnes w hw)
      hfor := ?hfor, hpw := ?hpw, hinL := ?hinL, hlines := ?hlines, hK := ?hK, hfit := ?hfit, hturn := ?hturn,
      hspec := ?hspec, hcomm := ?hcomm, hreads := ?hreads, htopN := ?htopN, htopc := ?htopc, htwc := ?htwc,
      hchild := ?hchild, hchildS := ?hchildS }
  case hfor =>
    intro w hw
    rw [hnode w hw]
    have h := probeForm_mapSig (f := emb) hemb (sizeOf (pre w hw).row.node + 1) _ (Nat.lt_succ_self _)
      (probeForm_coreReachedE (closeL := closeL) (u₀ := CoreVisit.armCR Wk₀ v₀ cl₀ U₀) hform₀
        ⟨hreach w hw, hkind w hw⟩)
    rw [← hEvL, ← hEvS] at h
    exact h
  case hpw =>
    intro w hw
    rw [hnode w hw]
    have h := probeWords_mapSig (f := emb) hemb Wk₀.ws (sizeOf (pre w hw).row.node + 1) _ (Nat.lt_succ_self _)
      (probeWords_coreReachedK (closeL := closeL) (localL := localL) (stripL := stripL) (leafL := leafL)
        (hdisj := hdisj) (Wk := Wk₀) (carries := carries₀) (u₀ := v₀) (hcore := by rw [hn₀]; exact hcore₀)
        (hp := by rw [hn₀]; exact hpw₀)
        (h := CoreReached.of_armCR hn₀ (by simp [hleaf₀, hocc]) (hreach w hw)))
    rw [← hEvL, ← hEvS] at h
    exact h
  case hinL =>
    intro w hw z hz
    rw [hσ w hw]
    exact hletIn _ (hrv w hw) z hz (hE₀ w hw)
  case hlines =>
    exact fun w hw => hlinesT _ (hreach w hw) (coreEntryKind_ne_none (hkind w hw)) (hE₀ w hw)
  case hK =>
    intro w hw
    exact (coreReachedE_inBounded (closeL := closeL) (u₀ := CoreVisit.armCR Wk₀ v₀ cl₀ U₀) hloc hsw hform₀ hb₀
      ⟨hreach w hw, hkind w hw⟩).2 _ _ (hE₀ w hw)
  case hfit =>
    intro w hw z hz
    rw [hnode w hw, hoff w hw]
    exact (oracleFits_mapSig_iff (f := emb) (A := AZ z) (O := OZ z) (wp := wp₀) (wp' := wp)
      (Q := fun J σ => QZ z (CExpr.mapSig emb J) σ) (Q' := QZ z) hwp
      (fun _ _ => Iff.rfl) _ _).mpr (hfit₀ _ (hrv w hw) z hz)
  case hturn =>
    intro w hw z hz
    rw [hnode w hw, hoff w hw, wordCoords_mapSig_of emb hin₀ hout₀ hX hwp, oracleTurns_mapSig,
      ← oracleTurns_explicit]
    exact (agrees_mapSig Wk₀.code hrL emb hin₀ hout₀ (E₀ w hw).2.2 (ℓt w hw z) _ _).mpr (hlt w hw z hz).2.2
  case hspec =>
    intro w hw z hz
    have hin1 : (Wk₀.mapSigWith emb i o).inProgram (CExpr.mapSig emb (pre w hw).row.node) = Wk₀.inProgram (pre w hw).row.node :=
      hi _
    have heu : TSel.letters ((Wk₀.AL z).den ((Wk₀.AL z).move 1 (permLift (Wk₀.inProgram (pre w hw).row.node)
        (pre w hw).row.ρ) ((pre w hw).row.σ z))) = (E₀ w hw).1 :=
      (congrArg TSel.letters ((Wk₀.AL z).den_move 1 _ _)).trans
        (((routeLifted TD f conj s).letters_moveSel readers hreaders 1 _ _).trans
          (hletIn _ (hrv w hw) z hz (hE₀ w hw)))
    rw [h1 w hw z]
    try dsimp only
    rw [hρ w hw, hnode w hw, hσ w hw, hin1,
      (routeLifted TD f conj s).outSelL_mapSig emb hin₀ hout₀ hreaders couponOutL₀ couponOutL hco]
    exact hrowS _ (hrv w hw) z hz (hE₀ w hw) (ℓt w hw z) (hlt w hw z hz).1 (hlt w hw z hz).2.1 (hlt w hw z hz).2.2 heu
  case hcomm =>
    intro w hw
    rw [hρ w hw]
    exact LiftedLetters.commutingLegs_mapSig (T := routeLifted TD f conj s)
      (CL := RecordCodeLegs.ofSlots (TD.datum f conj) hq laws) (code := Wk₀.code) (hr := hrL) (A := B) (op := op)
      mat₀ (routeMatM C f conj) emb hin₀ hout₀ hmat (pre w hw).row.ρ (E₀ w hw).2.2 Dz (ℓt w hw) (hct w hw)
  case hreads =>
    intro w hw
    have hsv := coreReached_outAt_mapSigWith hemb hin₀ hout₀ hcar hi ho hmove1 hact1 hv₀ hn₀ hfirst hlen hw.1
      (coreEntryKind_ne_none hw.2)
    refine coreVisit_reads_commutingLegs (routeLifted TD f conj s) hreaders hq op Dz hD Wk₀.code hrL
      (routeMatM C f conj) B hsv hposR _ ?_
    refine slotsCombine_congr (fun z => ?_) (hslots _ (hreach w hw) (hE₀ w hw))
    exact (congrArg₂ (fun a b => (routeLifted TD f conj s).selWord readers hreaders
      (TSel.orFirst hposR (E₀ w hw).2.1 a) (leftLift (routeLifted TD f conj s).σ (E₀ w hw).2.1 b)) (h1 w hw z)
        (hρ w hw)).symm
  case htopN =>
    intro w hw z hz
    exact CoreVisit.topOf_eq_top (T := routeLifted TD f conj s) (hreaders := hreaders) (mat := routeMatM C f conj)
      (couponOutL := couponOutL) (couponLetters := couponLetters) (hact := hact) (hrL := hrL) (hinP := hinP)
      (houtP := houtP) (hleafTop := hleafTop) w (hEm w hw) _ z (hconsm w hw z hz) (hym w hw z hz)
  case htopc =>
    intro w hw col
    obtain ⟨w₀, rfl, h₀w, -⟩ := CoreReachedE.preimage_mapSigWith hemb hin₀ hout₀ hcar hi ho hw
    rw [CoreVisit.mapSigWith_entryNZ_eq Ev₀ hemb hout₀ hi ho ok Dz w₀ col,
      show CoreVisit.topOf (Wk₀.mapSigWith emb i o) (CoreVisit.mapSigWith emb Wk₀ i o w₀) = CoreVisit.topOf Wk₀ w₀
        from funext (CoreVisit.mapSigWith_topOf hi ho w₀)]
    exact labelCongruence_of_imp (fun _ h => by exact h.2.1) (htw w₀ h₀w).2
  case htwc =>
    intro w hw col
    obtain ⟨w₀, rfl, h₀w, -⟩ := CoreReachedE.preimage_mapSigWith hemb hin₀ hout₀ hcar hi ho hw
    rw [CoreVisit.mapSigWith_entryNZ_eq Ev₀ hemb hout₀ hi ho ok Dz w₀ col]
    exact labelCongruence_of_imp (fun _ h => by exact h.2.1) (htw w₀ h₀w).1
  case hchild =>
    intro w hw hk
    obtain ⟨w₀, rfl, h₀w⟩ := CoreReached.preimage_mapSigWith hemb hin₀ hout₀ hcar hi ho hw
    rw [CoreVisit.mapSigWith_stripChild Wk₀ hin₀ hout₀ hi ho]
    have e : coreKind localL stripL leafL (CoreVisit.mapSigWith emb Wk₀ i o w₀).row.node =
        coreKind localL stripL leafL w₀.row.node := coreKind_mapSig (f := emb) localL stripL leafL w₀.row.node
    have hk' : coreKind localL stripL leafL w₀.row.node = .outer ∨
        coreKind localL stripL leafL w₀.row.node = .inner := by
      rw [← e]
      exact hk
    exact (coreEntryKind_mapSig (f := emb) localL stripL leafL _).mpr
      (coreReached_childKind (closeL := closeL) hcl (u₀ := CoreVisit.armCR Wk₀ v₀ cl₀ U₀) hform₀ h₀w hk')
  case hchildS =>
    intro w f₁ g₁ hw hn hk
    obtain ⟨w₀, rfl, h₀w⟩ := CoreReached.preimage_mapSigWith hemb hin₀ hout₀ hcar hi ho hw
    obtain ⟨a, b, hab, rfl, rfl⟩ := CExpr.mapSig_eq_comp emb
      (show CExpr.mapSig emb w₀.row.node = .comp f₁ g₁ from hn)
    have hk' : coreKind localL stripL leafL (.comp a b) = .strip :=
      (coreKind_mapSig (f := emb) localL stripL leafL (.comp a b)).symm.trans hk
    rw [stripChildOf_mapSigWith (hemb := hemb) (hin := hin₀) (hout := hout₀) (hi := hi) (ho := ho)]
    have e : stripChildOf Wk₀ w₀ = CoreVisit.stripChild Wk₀ (CoreVisit.armCR Wk₀ w₀ a b) := by
      simp only [stripChildOf, hab]
    rw [e]
    exact (coreEntryKind_mapSig (f := emb) localL stripL leafL _).mpr
      (coreReached_childKindS (closeL := closeL) hcl (u₀ := CoreVisit.armCR Wk₀ v₀ cl₀ U₀) hform₀ h₀w hab hk')

end ArmFacts

end SymPlGH.Record.Direct
