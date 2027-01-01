module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreNativeZMapSig

/-!
# The rows of the word subdivisions of the island cores of the route along a map of coupon signatures

See Lemmas 14.34, 14.32, 14.36 and 14.37, read in the
labelled frame of Lemmas 13.25 and 13.27.

At the walk of a core with its coupons mapped into the signature with mirrors, every reached word subdivision has rows
related to those of its child by `RouteStripRows`, the rows of the probe evaluator at the lifts at the subdivision and
at its child (`routeVisitRows_of_eval`, as in `RouteIslandC.routeCoreNative_islandZ_mapSig`); the node of the rows is
the expansion of the subdivision, whose labels agree with the turns of the oracle at its word coordinates
(`RouteIslandC.routeStripRows_reachedAt_mapSig`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.Expr (selReadsLabelsOn IsOnes)
open SymPlGH.Core (LabelCongruence)

section IslandRoute

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V] {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf}
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states) {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  {nodup : κ.names.Nodup} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
  {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀' : Fin (C.datum f conj).letters}
  (hgate : ∀ a Q, (⟨_, _, D.gate a Q⟩ : Σ u v, OExpr (C.datum f conj).signature u v) =
    ⟨_, _, stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀' a Q⟩)
  (hne : legW C f conj T false ≠ legW C f conj T true)
  (hA : ∀ sh, T.L.strand sh ∈ κ.names) (hrail : ∀ sh, s (T.L.strand sh, true) = 1)
  (data : ∀ sh z ρ t, TD.SwapGateData t (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ))
    (typedLetter s (T.L.strand sh, true) ρ) (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ))
    (C.couponTable (rotIdx sh z)))
  (hcode : ∀ sh z ρ, TD.LetterCode (TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ)))
    (TD.lo (typedLetter s (T.L.strand sh, true) ρ))
    (TD.lo (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ)))
    ((railSwapMatrix TD C s (rotIdx sh) (T.L.strand sh, true) z ρ).map L.complexEmbedding))
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (rotTable : ∀ sh, ∀ z : Letter, z.1 ∈ κ.names → ∀ o i, C.couponTable (rotIdx sh z) o i = rotRailEntry T sh z o i)
  (hdim : ∀ a : Letter, a.1 ∈ κ.names → (C.datum f conj).letterDim (loD C f conj a) = T.alphabet.dim a.1)

/-- **The rows of the reached word subdivisions of an island core of the route along a map of coupon signatures**
(Lemmas 14.32, 14.36 and 14.37): at every word subdivision reached from the second arm of the mapped core, a
strip label being no local label, the rows of the probe evaluator at the lifts at the subdivision and at its child are
related by `RouteStripRows` (`hshape`), the node of the rows is the expansion of the subdivision and its labels agree
with the turns of the oracle at the word coordinates of the subdivision (`hturn`). -/
theorem routeStripRows_reachedAt_mapSig
    {q : ℕ}
    (CL : RecordCodeLegs (TD.datum f conj) laws q)
    {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
    {readers : Fin (2 * κ.names.length) → ℕ}
    {hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
    {d : ℕ}
    (code : (TD.datum f conj).Perms ↪ Fin d)
    (hr : ∀ a, readers a ≤ d)
    (K : LoopCaps (TD.datum f conj) laws (routeLifted TD f conj s) (routeSignatureM C f conj) (routeMatM C f conj) B)
    {hsize : ∀ b, 0 < M.size b}
    (ML : MultLines M hsize)
    {Λ : Type}
    [CommGroup Λ]
    {val : Λ →* L.Kˣ}
    {d' N : ℕ}
    {S₀ : CouponSignature (2 * κ.names.length)}
    {emb : Fin S₀.coupons → Fin (routeSignatureM C f conj).coupons}
    (hemb : Function.Injective emb)
    (hin₀ : ∀ k, (routeSignatureM C f conj).input (emb k) = S₀.input k)
    (hout₀ : ∀ k, (routeSignatureM C f conj).output (emb k) = S₀.output k)
    {Wk₀ : CoreWalk (TD.datum f conj) S₀ (Equiv.Perm V) d' ((routeLifted TD f conj s).moveSel readers hreaders)
      (Fin N → Fin q)}
    {i o : CExpr (routeSignatureM C f conj) → Equiv.Perm V}
    (hi : ∀ c, i (CExpr.mapSig emb c) = Wk₀.inProgram c)
    (ho : ∀ c, o (CExpr.mapSig emb c) = Wk₀.outP c)
    (Ev : CoreEval (Wk₀.mapSigWith emb i o) M hsize Λ val)
    (ok : Equiv.Perm V → Fin M.blocks → Prop)
    (Dz : (Fin N → Fin q) → Prop)
    (op : Fin q → Fin q → Fin q → Fin q)
    (hTw : TwistLaws (TD.datum f conj) B act)
    (hT : TwistsLetters B (routeLifted TD f conj s) laws)
    (couponOutL : Equiv.Perm V → Fin (routeSignatureM C f conj).coupons → (TD.datum f conj).Perms → TSel readers →
      TSel readers)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (routeSignatureM C f conj).input k →
      (couponOutL ρ k g tu).letters = (routeSignatureM C f conj).output k)
    (hS : (routeLifted TD f conj s).ActsOnSorts readers hreaders act)
    (hact : (Wk₀.mapSigWith emb i o).act = act)
    {hrT : ∀ a, (TD.datum f conj).readerCount a ≤ d'}
    {hrL : ∀ a, readers a ≤ d'}
    {wp : CExpr (routeSignatureM C f conj) → List ℕ}
    {AZ : (Fin N → Fin q) → SelAlg (TD.datum f conj)}
    (isLeafP : CExpr (routeSignatureM C f conj) → Bool)
    (X : CompressedExpansion (routeSignatureM C f conj))
    (OZ : (z : Fin N → Fin q) → ℕ → (AZ z).Sel)
    (QZ : ∀ z : Fin N → Fin q, CExpr (routeSignatureM C f conj) → (AZ z).Sel → Prop)
    (KB : ℕ)
    (HP : ∀ z, Dz z → ProbeHypsL (Wk₀.mapSigWith emb i o).code hrT hrL (Wk₀.mapSigWith emb i o).outP (Wk₀.mapSigWith
      emb i o).ws wp (AZ z)
      (routeLifted TD f conj s).σ ((Wk₀.mapSigWith emb i o).AL z) Ev.P
      Ev.isLocal Ev.isStripP isLeafP (Ev.LH z) (Ev.SH z) (Ev.PH z) X (OZ z) (QZ z) KB
      (fun ρ {_u _v} e ℓ => (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim
        (routeLifted TD f conj s).σ ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ e ℓ)
      ((routeLifted TD f conj s).outSelL readers hreaders couponOutL) (fun w l => (routeLifted TD f conj s).word w l)
      (fun tw l => (routeLifted TD f conj s).selWord readers hreaders tw l)
      (fun ρ {u v} e ℓ h t tv ev c => ML.mrow ((routeLifted TD f conj s).typedVal laws (routeMatM C f conj) B readers
          hreaders (leftLift (routeLifted TD f conj s).σ u ρ * t) ρ e ℓ h t)
        ((routeLifted TD f conj s).selWord readers hreaders tv (leftLift (routeLifted TD f conj s).σ v ρ))
        ((routeLifted TD f conj s).letters_selWord readers hreaders tv _ ev) c)
      (fun ρ {u _v} e ℓ h t => ML.lmatM ((routeLifted TD f conj s).typedVal laws (routeMatM C f conj) B readers
        hreaders (leftLift (routeLifted TD f conj s).σ u ρ * t) ρ e ℓ h t)))
    (hinP : ∀ (c : CExpr (routeSignatureM C f conj)) {E : Σ u v, OExpr (routeSignatureM C f conj) u v}
      {ps : List ℕ}, CExpr.expandVars X (Wk₀.mapSigWith emb i o).ws c = some (E, ps) → (Wk₀.mapSigWith emb i o).inProgram c
        = wordPerm
        (routeLifted TD f conj s).σ E.1)
    (houtP : ∀ (c : CExpr (routeSignatureM C f conj)) {E : Σ u v, OExpr (routeSignatureM C f conj) u v}
      {ps : List ℕ}, CExpr.expandVars X (Wk₀.mapSigWith emb i o).ws c = some (E, ps) →
        (Wk₀.mapSigWith emb i o).outP c = wordPerm (routeLifted TD f conj s).σ E.2.1)
    (hleafTop : ∀ c : CExpr (routeSignatureM C f conj), IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (routeSignatureM C f conj) u v} {ps : List ℕ}, CExpr.expandVars X (Wk₀.mapSigWith emb i
        o).ws c =
        some (E, ps) →
      ∀ (ρ : Equiv.Perm V) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers E.2.2),
        (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
          ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ E.2.2 ℓ →
        SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1)
    {localL stripL leafL : ℕ → Bool}
    {carries : Fin (routeSignatureM C f conj).coupons → Bool}
    {carries₀ : Fin S₀.coupons → Bool}
    (hcar : ∀ k, carries (emb k) = carries₀ k)
    {v₀ : CoreVisit.Of Wk₀}
    {cl₀ U₀ : CExpr S₀}
    (hfor : ∀ w, CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith
      emb i o)
      (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w → ProbeForm Ev.isLocal
        Ev.isStripP
      isLeafP w.row.node)
    (hpw : ∀ w, CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith emb
      i o)
      (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w → ProbeWords
        (Wk₀.mapSigWith emb i o).ws
      Ev.isLocal Ev.isStripP w.row.node)
    (E : ∀ w, CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith emb i
      o)
      (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w → Σ u v, OExpr
        (routeSignatureM C f
      conj) u v)
    (ps : ∀ w, CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith emb
      i o)
      (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w → List ℕ)
    (hE : ∀ w hw, CExpr.expandVars X (Wk₀.mapSigWith emb i o).ws w.row.node = some (E w hw, ps w hw))
    (hmove1 : ∀ w, (w = v₀ ∨ w = CoreVisit.armCL Wk₀ v₀ cl₀ U₀ ∨
      CoreReached Wk₀ leafL carries₀ (CoreVisit.armCR Wk₀ v₀ cl₀ U₀) w) → ∀ z, Dz z →
      (Wk₀.AL z).move 1 (permLift (Wk₀.inProgram w.row.node) w.row.ρ) (w.row.σ z) = w.row.σ z)
    (hact1 : ∀ t, Wk₀.act t 1 = 1)
    (hv₀ : CoreVisit.OutAt Wk₀ Dz v₀)
    (hn₀ : v₀.row.node = .comp cl₀ U₀)
    (hfirst : ∀ w f₁ g₁, CoreReached Wk₀ leafL carries₀ (CoreVisit.armCR Wk₀ v₀ cl₀ U₀) w → w.row.node = .comp f₁ g₁ →
      isLeafC leafL (.comp f₁ g₁) = false → ∃ l' s' t', f₁ = .table l' s' t' ∧ leafL l' = false)
    (hlen : ∀ w f₁ g₁, CoreReached Wk₀ leafL carries₀ (CoreVisit.armCR Wk₀ v₀ cl₀ U₀) w → w.row.node = .tensor f₁ g₁ →
      ∀ z, Dz z → ((CoreVisit.armTL Wk₀ w f₁ g₁).row.outSel readers Wk₀.code Wk₀.act Wk₀.inProgram Wk₀.outP Wk₀.ws Wk₀.AL
        Wk₀.HoutL z).length = outLenC Wk₀.ws f₁)
    (hinL : ∀ w (hw : CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR
      (Wk₀.mapSigWith emb i o)
      (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w) z, Dz z →
      TSel.letters (((Wk₀.mapSigWith emb i o).AL z).den (w.row.σ z)) = (E w hw).1)
    (hlines : ∀ w (hw : CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR
      (Wk₀.mapSigWith emb i o)
      (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w), ∀ a ∈ (E w hw).2.1, ∀ l :
      Equiv.Perm V,
      M.isLine ((routeLifted TD f conj s).lo l a))
    (hK : ∀ w hw, (E w hw).1.length ≤ KB)
    (ℓ₀ : ∀ w hw, (Fin N → Fin q) →
      SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers (E w hw).2.2)
    (hcons : ∀ w hw z, Dz z → (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim
      (routeLifted TD f conj s).σ ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers
        w.row.ρ (E w hw).2.2 (ℓ₀ w hw z))
    (hy : ∀ w hw z, Dz z → Agrees (Wk₀.mapSigWith emb i o).code hrL (E w hw).2.2 (ℓ₀ w hw z) (ps w hw) (w.row.y z))
    (hfit : ∀ w, CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith
      emb i o)
      (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w → ∀ z, Dz z →
      OracleFits wp (AZ z) (OZ z) (QZ z) w.row.node w.row.off)
    (hturn : ∀ w hw z, Dz z → Agrees (Wk₀.mapSigWith emb i o).code hrL (E w hw).2.2 (ℓ₀ w hw z) (wordCoords
      (Wk₀.mapSigWith emb i o).ws
      X wp w.row.node)
      (oracleTurns hrT (AZ z) (OZ z) w.row.node w.row.off))
    (hspec : ∀ w (hw : CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR
      (Wk₀.mapSigWith emb i o)
      (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w) z, Dz z →
      w.row.outSel readers (Wk₀.mapSigWith emb i o).code (Wk₀.mapSigWith emb i o).act (Wk₀.mapSigWith emb i o).inProgram
        (Wk₀.mapSigWith emb i o).outP
          (Wk₀.mapSigWith emb i o).ws (Wk₀.mapSigWith emb i o).AL (Wk₀.mapSigWith emb i o).HoutL z =
        (routeLifted TD f conj s).outSelL readers hreaders couponOutL w.row.ρ (E w hw).2.2 (ℓ₀ w hw z)
          (((Wk₀.mapSigWith emb i o).AL z).den (((Wk₀.mapSigWith emb i o).AL z).move 1 (permLift ((Wk₀.mapSigWith emb
            i o).inProgram w.row.node)
            w.row.ρ) (w.row.σ z))))
    (hposR : ∀ a, 0 < readers a)
    (ν : ∀ w hw, SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers
      (Bend.cupW K.dual K.cupE (E w hw).1))
    (hν : ∀ w hw, IsOnes _ (ν w hw))
    (hcomm : ∀ w hw, (routeLifted TD f conj s).CommutingLegs CL code hr (routeMatM C f conj) B op w.row.ρ
      (E w hw).2.2 Dz (ℓ₀ w hw))
    (hreads : ∀ w hw, (routeLifted TD f conj s).CommutingLegs CL code hr (routeMatM C f conj) B op w.row.ρ
      (readsOn (S := routeSignatureM C f conj) (E w hw).2.1) Dz
      (fun z => selReadsLabelsOn (E w hw).2.1 (TSel.orFirst hposR (E w hw).2.1 (((Wk₀.mapSigWith emb i o).AL z).den
        (w.sv z)))
        (TSel.letters_orFirst hposR _ _)))
    (htopN : ∀ w hw z, Dz z →
      CoreVisit.topOf (Wk₀.mapSigWith emb i o) w z = SymPlGH.Evaluation.Odd.Record.Expr.top (E w hw).2.2 (ℓ₀ w hw z))
    (htopc : ∀ w, CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith
      emb i o)
      (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w → ∀ col,
      LabelCongruence op (CoreVisit.entryNZ (Wk₀.mapSigWith emb i o) Ev ok Dz w col) (CoreVisit.topOf (Wk₀.mapSigWith
        emb i o) w))
    (htwc : ∀ w, CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith
      emb i o)
      (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w → ∀ col,
      LabelCongruence op (CoreVisit.entryNZ (Wk₀.mapSigWith emb i o) Ev ok Dz w col) w.tw)
    (hchildS : ∀ w f₁ g₁, CoreReached (Wk₀.mapSigWith emb i o) leafL carries (CoreVisit.armCR (Wk₀.mapSigWith emb i o)
      (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w → w.row.node = .comp f₁ g₁ →
      coreKind localL stripL leafL (.comp f₁ g₁) = .strip →
        CoreEntryKind localL stripL leafL (stripChildOf (Wk₀.mapSigWith emb i o) w).row.node)
    (stripLen : CoreVisit.Of (Wk₀.mapSigWith emb i o) → ℕ)
    (hshape : ∀ w f₁ g₁ (hw : CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR
      (Wk₀.mapSigWith
      emb i o) (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w)
      (hc : CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith emb i o)
        (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) (stripChildOf
          (Wk₀.mapSigWith emb i o) w)),
        w.row.node = .comp f₁ g₁ →
      coreKind localL stripL leafL (.comp f₁ g₁) = .strip →
      RouteStripRows TD f conj s laws CL C B act readers hreaders code hr K ML (Wk₀.mapSigWith emb i o) Ev ok Dz op id
        D.far
        D.dualL D.nextPort (fun a Q => (C.datum f conj).toMirrors (D.gate a Q)) couponOutL D.StripGood stripLen w
        (routeVisitRows_of_eval TD f conj s laws CL C B act readers hreaders code hr K couponOutL ML Ev ok Dz op hTw hT
          hS couponLetters hact (Asel := SelAlg.tagged AZ) (wp := wp)
          isLeafP X (SelAlg.taggedOracle AZ OZ) (fun _ => SelAlg.TaggedCond AZ QZ) KB
          (fun z hz => (HP z hz).toTagged) hinP houtP hleafTop hposR w (hfor w hw) (hpw w hw) (hE w hw) (hK w hw)
          (ℓ₀ w hw) (hcons w hw) (hy w hw)
          (fun z hz => (oracleFits_tagged AZ OZ wp QZ z _ _).mpr (hfit w hw z hz))
          (fun z hz => by rw [oracleTurns_tagged AZ hrT OZ z]; exact hturn w hw z hz)
          ((fun w hw z hz => CoreVisit.ev_of_outAt (coreReached_outAt_mapSigWith hemb hin₀ hout₀ hcar hi ho hmove1
            hact1 hv₀ hn₀
            hfirst hlen hw.1 (coreEntryKind_ne_none hw.2)) (fun z' hz' => (congrArg (List.map Sigma.fst) (hspec w hw z'
            hz')).trans ((routeLifted TD f conj s).letters_outSelL (hreaders := hreaders) couponLetters _ _ _ _
            ((congrArg TSel.letters (((Wk₀.mapSigWith emb i o).AL z').den_move 1 _ _)).trans (((routeLifted TD f conj
            s).letters_moveSel readers hreaders 1 _ _).trans (hinL w hw z' hz'))))) z hz) w hw) ((fun w hw z hz =>
            CoreVisit.hl_of_ev ((fun w hw z hz => CoreVisit.ev_of_outAt (coreReached_outAt_mapSigWith hemb hin₀ hout₀
              hcar hi ho
            hmove1 hact1 hv₀ hn₀ hfirst hlen hw.1 (coreEntryKind_ne_none hw.2)) (fun z' hz' => (congrArg (List.map
            Sigma.fst) (hspec w hw z' hz')).trans ((routeLifted TD f conj s).letters_outSelL (hreaders := hreaders)
            couponLetters _ _ _ _ ((congrArg TSel.letters (((Wk₀.mapSigWith emb i o).AL z').den_move 1 _ _)).trans
            (((routeLifted TD f conj s).letters_moveSel readers hreaders 1 _ _).trans (hinL w hw z' hz'))))) z hz) w hw
            z hz) (hlines w hw)) w hw) ((fun w _ => coreInSel (routeLifted TD f conj s) readers hreaders (Wk₀.mapSigWith
            emb i o) w) w hw) ((fun w hw z hz => (letters_coreInSel (routeLifted TD f conj s) readers hreaders
              (Wk₀.mapSigWith
            emb i o) w z).trans (hinL w hw z hz)) w hw)
          ((fun w hw z hz => CoreVisit.hgh_of_outAt (coreReached_outAt_mapSigWith hemb hin₀ hout₀ hcar hi ho hmove1
            hact1 hv₀ hn₀
            hfirst hlen hw.1 (coreEntryKind_ne_none hw.2)) z hz (hinP _ (hE w hw)) (ℓ₀ w hw z) (hspec w hw z hz)) w hw)
            (ν w hw) (hν w hw) (hcomm w hw) (hreads w hw) (htopN w hw) (htopc w hw) (htwc w hw))
        (routeVisitRows_of_eval TD f conj s laws CL C B act readers hreaders code hr K couponOutL ML Ev ok Dz op hTw hT
          hS couponLetters hact (Asel := SelAlg.tagged AZ) (wp := wp)
          isLeafP X (SelAlg.taggedOracle AZ OZ) (fun _ => SelAlg.TaggedCond AZ QZ) KB
          (fun z hz => (HP z hz).toTagged) hinP houtP hleafTop hposR _ (hfor _ hc) (hpw _ hc) (hE _ hc) (hK _ hc)
          (ℓ₀ _ hc) (hcons _ hc) (hy _ hc)
          (fun z hz => (oracleFits_tagged AZ OZ wp QZ z _ _).mpr (hfit _ hc z hz))
          (fun z hz => by rw [oracleTurns_tagged AZ hrT OZ z]; exact hturn _ hc z hz)
          ((fun w hw z hz => CoreVisit.ev_of_outAt (coreReached_outAt_mapSigWith hemb hin₀ hout₀ hcar hi ho hmove1
            hact1 hv₀ hn₀
            hfirst hlen hw.1 (coreEntryKind_ne_none hw.2)) (fun z' hz' => (congrArg (List.map Sigma.fst) (hspec w hw z'
            hz')).trans ((routeLifted TD f conj s).letters_outSelL (hreaders := hreaders) couponLetters _ _ _ _
            ((congrArg TSel.letters (((Wk₀.mapSigWith emb i o).AL z').den_move 1 _ _)).trans (((routeLifted TD f conj
            s).letters_moveSel readers hreaders 1 _ _).trans (hinL w hw z' hz'))))) z hz) _ hc) ((fun w hw z hz =>
            CoreVisit.hl_of_ev ((fun w hw z hz => CoreVisit.ev_of_outAt (coreReached_outAt_mapSigWith hemb hin₀ hout₀
              hcar hi ho
            hmove1 hact1 hv₀ hn₀ hfirst hlen hw.1 (coreEntryKind_ne_none hw.2)) (fun z' hz' => (congrArg (List.map
            Sigma.fst) (hspec w hw z' hz')).trans ((routeLifted TD f conj s).letters_outSelL (hreaders := hreaders)
            couponLetters _ _ _ _ ((congrArg TSel.letters (((Wk₀.mapSigWith emb i o).AL z').den_move 1 _ _)).trans
            (((routeLifted TD f conj s).letters_moveSel readers hreaders 1 _ _).trans (hinL w hw z' hz'))))) z hz) w hw
            z hz) (hlines w hw)) _ hc) ((fun w _ => coreInSel (routeLifted TD f conj s) readers hreaders (Wk₀.mapSigWith
            emb i o) w) _ hc) ((fun w hw z hz => (letters_coreInSel (routeLifted TD f conj s) readers hreaders
              (Wk₀.mapSigWith
            emb i o) w z).trans (hinL w hw z hz)) _ hc)
          ((fun w hw z hz => CoreVisit.hgh_of_outAt (coreReached_outAt_mapSigWith hemb hin₀ hout₀ hcar hi ho hmove1
            hact1 hv₀ hn₀
            hfirst hlen hw.1 (coreEntryKind_ne_none hw.2)) z hz (hinP _ (hE w hw)) (ℓ₀ w hw z) (hspec w hw z hz)) _ hc)
            (ν _ hc) (hν _ hc) (hcomm _ hc) (hreads _ hc) (htopN _ hc) (htopc _ hc) (htwc _ hc)))
    (hloc : ∀ l, stripL l = true → localL l = false) (nC t β : ℕ) :
    ∀ w tv st' l a b w₁ Cc w₂, CoreReachedAt (Wk₀.mapSigWith emb i o) Ev leafL nC carries
      (coreAtMapSigWith emb i o (CoreVisit.armCR Wk₀ v₀ cl₀ U₀, t, β)) (w, tv, st') →
      w.row.node = (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) → stripL l = true →
      ∃ (Rw : RouteVisitRows TD f conj s laws CL C B act readers hreaders code hr K ML (Wk₀.mapSigWith emb i o) Ev ok Dz
        op id w) (Rc : RouteVisitRows TD f conj s laws CL C B act readers hreaders code hr K ML (Wk₀.mapSigWith emb i o)
        Ev ok Dz op id (stripChildOf (Wk₀.mapSigWith emb i o) w))
        (E' : Σ u v, OExpr (routeSignatureM C f conj) u v) (ps' : List ℕ),
        RouteStripRows TD f conj s laws CL C B act readers hreaders code hr K ML (Wk₀.mapSigWith emb i o) Ev ok Dz op id
          D.far D.dualL
          D.nextPort (fun a Q => (C.datum f conj).toMirrors (D.gate a Q)) couponOutL D.StripGood stripLen w Rw Rc ∧
        CExpr.expandVars X (Wk₀.mapSigWith emb i o).ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc
          (.identity w₂)))) = some (E', ps') ∧
        Rw.u = E'.1 ∧ Rw.v = E'.2.1 ∧ HEq Rw.eN E'.2.2 ∧
        ∀ z, Dz z → Agrees (Wk₀.mapSigWith emb i o).code hrL Rw.eN (Rw.ℓ₀ z) (wordCoords (Wk₀.mapSigWith emb i o).ws X
          wp (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))))
          (oracleTurns hrT (AZ z) (OZ z) (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))
            w.row.off) := by
  intro w tv st' l a b w₁ Cc w₂ hR hn hs
  have hk : coreKind localL stripL leafL (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) =
    .strip := by
    simp [coreKind, isStripC, hloc l hs, hs]
  have hw₀ : CoreReached (Wk₀.mapSigWith emb i o) leafL carries (CoreVisit.armCR (Wk₀.mapSigWith emb i o)
    (CoreVisit.mapSigWith emb Wk₀ i o v₀)
      (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w := by
    rw [CoreVisit.mapSigWith_armCR Wk₀ hemb hin₀ hi ho]
    exact coreReached_of_at _ _ _ _ _ hR
  have hw : CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith emb i o)
    (CoreVisit.mapSigWith emb Wk₀ i o v₀)
      (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w :=
    ⟨hw₀, by unfold CoreEntryKind; rw [hn, hk]; exact Or.inr (Or.inr (Or.inl rfl))⟩
  have hc : CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith emb i o)
    (CoreVisit.mapSigWith emb Wk₀ i o v₀)
      (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) (stripChildOf (Wk₀.mapSigWith emb i o) w) := by
    refine ⟨?_, hchildS w _ _ hw₀ hn hk⟩
    unfold stripChildOf
    rw [hn]
    exact CoreReached.stripChild (WalkVisits.compR hw₀ hn rfl)
  refine ⟨_, _, E w hw, ps w hw, hshape w _ _ hw hc hn hk, ?_, rfl, rfl, HEq.rfl, fun z hz => ?_⟩
  · rw [← hn]
    exact hE w hw
  · have h := hturn w hw z hz
    rw [hn] at h
    exact h

end RouteIslandC

end IslandRoute

end SymPlGH.Record.Direct
