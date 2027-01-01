module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreNativeZMapSig

/-!
# The rows of the right arms of the tensor products of an island core at the walk with mirrors

Lemmas 14.36 and 14.37, read in the labelled frame
of Section 14.

At the walk of a core with its coupons mapped into the signature with mirrors, at permutations agreeing with those of
the walk on the mapped expressions, the right arm of every reached tensor product of the kind of a tensor product is a
reached visit read at its own entry (`CoreNodeOK.tensor_arms`). From the facts of the reached visits at the lifts (the
data of `RouteIslandC.routeCoreNative_islandZ_mapSig`) it has its rows at its lift (`routeVisitRows_of_eval`), on the
output word of its expansion, whose permutation is the output permutation of the arm
(`routeCoreRows_tensorR_mapSig`, the premise `hrows` of `routeCore_hreach_mapSigWith`).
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

variable {L : ExactFieldPresentation} {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V] {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf}
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws}

/-- **The rows of the right arms of the reached tensor products of an island core at the walk with mirrors**
(Lemmas 14.36 and 14.37): at every tensor product `f₁ ⊗ g₁` of the kind of a tensor product reached from the mapped
root of a core whose enlarged root is in the enlarged form, the right arm has its rows at its lift
(`routeVisitRows_of_eval` from the facts of the reached visits read at their own entries), on an output word whose
permutation is the output permutation of `g₁`. -/
theorem routeCoreRows_tensorR_mapSig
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
    {S₀ : CouponSignature (2 * κ.names.length)} {emb : Fin S₀.coupons → Fin (routeSignatureM C f conj).coupons}
    (hemb : Function.Injective emb) (hin₀ : ∀ k, (routeSignatureM C f conj).input (emb k) = S₀.input k)
    (hout₀ : ∀ k, (routeSignatureM C f conj).output (emb k) = S₀.output k)
    {Wk₀ : CoreWalk (TD.datum f conj) S₀ (Equiv.Perm V) d' ((routeLifted TD f conj s).moveSel readers hreaders)
      (Fin N → Fin q)}
    {i o : CExpr (routeSignatureM C f conj) → Equiv.Perm V} (hi : ∀ c, i (CExpr.mapSig emb c) = Wk₀.inProgram c)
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
    {carries₀ : Fin S₀.coupons → Bool} (hcar : ∀ k, carries (emb k) = carries₀ k)
    {v₀ : CoreVisit.Of Wk₀} {cl₀ U₀ : CExpr S₀}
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
    (hv₀ : CoreVisit.OutAt Wk₀ Dz v₀) (hn₀ : v₀.row.node = .comp cl₀ U₀)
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
    (hU : EnlargedC localL stripL leafL (CExpr.mapSig emb U₀))
    (hdisj : ∀ l, stripL l = true → localL l = false) {nC tq β : ℕ} :
    ∀ w tv st f₁ g₁, CoreReachedAt (Wk₀.mapSigWith emb i o) Ev leafL nC carries
      (coreAtMapSigWith emb i o (CoreVisit.armCR Wk₀ v₀ cl₀ U₀, tq, β)) (w, tv, st) → w.row.node = .tensor f₁ g₁ →
      coreKind localL stripL leafL (.tensor f₁ g₁) = .tensor →
        ∃ Rw : RouteVisitRows TD f conj s laws CL C B act readers hreaders code hr K ML (Wk₀.mapSigWith emb i o) Ev
          ok Dz op id (CoreVisit.armTR (Wk₀.mapSigWith emb i o) w f₁ g₁),
          (Wk₀.mapSigWith emb i o).outP g₁ = wordPerm (routeLifted TD f conj s).σ Rw.v := by
  let rows := fun (w : CoreVisit.Of (Wk₀.mapSigWith emb i o)) (hw : CoreReachedE (Wk₀.mapSigWith emb i o) localL
      stripL leafL carries (CoreVisit.armCR (Wk₀.mapSigWith emb i o) (CoreVisit.mapSigWith emb Wk₀ i o v₀)
        (CExpr.mapSig emb cl₀) (CExpr.mapSig emb U₀)) w) =>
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
  intro w tv st f₁ g₁ hw hc hk
  have hw₁ : CoreReachedAt (Wk₀.mapSigWith emb i o) Ev leafL nC carries
      (CoreVisit.armCR (Wk₀.mapSigWith emb i o) (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀)
        (CExpr.mapSig emb U₀), tq, β) (w, tv, st) := by
    rw [CoreVisit.mapSigWith_armCR Wk₀ hemb hin₀ hi ho v₀ cl₀ U₀]
    exact hw
  have hok : CoreNodeOK localL stripL leafL w.row.node := coreNodeOK_of_reachedAt hU hw₁
  rw [hc] at hok
  have hR := coreReached_of_at (Wk₀.mapSigWith emb i o) Ev leafL nC carries hw₁
  have hwE : CoreReachedE (Wk₀.mapSigWith emb i o) localL stripL leafL carries
      (CoreVisit.armCR (Wk₀.mapSigWith emb i o) (CoreVisit.mapSigWith emb Wk₀ i o v₀) (CExpr.mapSig emb cl₀)
        (CExpr.mapSig emb U₀))
      (CoreVisit.armTR (Wk₀.mapSigWith emb i o) w f₁ g₁) :=
    ⟨WalkVisits.tensorR hR hc, (hok.tensor_arms hdisj hk).2⟩
  exact ⟨rows _ hwE, houtP _ (hE _ hwE)⟩

end SymPlGH.Record.Direct
