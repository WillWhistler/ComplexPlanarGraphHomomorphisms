module

public import SymPlGH.Even.Direct.TermRouteVisit
public import SymPlGH.Even.Direct.Route.RouteLegSegment
public import SymPlGH.Even.Direct.TermRouteReads

/-!
# The term tables at the nodes of a walk read at an equal selection algebra

Lemmas 14.36 and 14.37, at the typed datum, read in the labelled frame of
Lemmas 14.24 and 14.35.

The walk of a text of the route is given at its own selection algebras and output handles; where these are equal to the
typed terms of a representation whose moves keep four terms keyed jointly (`Par4SelAlg`), its nodes are read at the
representation (`RowVisitsAt.recastAL`), and the tables of the inputs and the outputs of its leaves in the fold are
those of the term tables (`termTab_visit_in_recast`, `termTab_visit_out_recast`), with the selected words of the walk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef Tok)
open SymPlGH.Evaluation.Summation (FoldDefs FoldRel)

section Visits

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) {Context : Type} {bits : BitEncoding Context} {q : ℕ}
  (arity : Context → ℕ) (st : Context → ℕ × ℕ → H × Fin R₀.letters) (tw : Context → ℕ → H)
  (P : Context → DecoProgram) (Γ : Context → Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (pv : (x : Context) → (Fin (arity x) → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  (D₀ : (x : Context) → (Fin (arity x) → Fin q) → DecoReading R₀) (κ : Context → ℕ → H)
  (𝔻 : (x : Context) → (Fin (arity x) → Fin q) → Prop)
  (visP : Program ((Context × List (Fin q)) × ℕ) (H × List (Tok RT × (H × H)) × List (Tok RT × (H × H)))
    (prodBitEncoding (prodBitEncoding bits (listBitEncoding (finBitEncoding q))) NB)
    (prodBitEncoding (liftBits H) (prodBitEncoding (aToksBits RT H) (aToksBits RT H))))
  (tabP : Program Context (List (H × H)) bits (liftTableBits H))
  (hlo : ∀ y l, loT (tl y l) = T.lo l (lo y))
  (hdual : ∀ y l, tl (dualLetter y) (T.σ (lo y) * l) = dualLetter (tl y l))
  (hmate : ∀ y, T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hpos : ∀ a, 0 < readers a) (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
  (hκ : ∀ x i u, TypesNode T lo (st x) (tw x) (P x) i u → TypesNode T lo (st x) (tw x) (P x) i (κ x i))
  (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (inProgram outP : Context → CExpr R₀.signature → H)
  {X : Context → CompressedExpansion R₀.signature} (ws : Context → WordProgram)
  (hinP : ∀ x (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars (X x) (ws x) c = some (E, ps) → inProgram x c = wordPerm T.σ E.1)
  (houtP : ∀ x (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars (X x) (ws x) c = some (E, ps) → outP x c = wordPerm T.σ E.2.1)
  (hleafU : ∀ x (c : CExpr R₀.signature), IsLeafC c → (∀ k, c ≠ .occ k) →
    ∀ {E : Σ u v, OExpr R₀.signature u v} {qs : List ℕ}, CExpr.expandVars (X x) (ws x) c = some (E, qs) →
      wordPerm T.σ E.1 = wordPerm T.σ E.2.1)
  (carries : Context → Fin R₀.signature.coupons → Bool) (island : Context → CExpr R₀.signature → Bool)
  (𝒜 : (x : Context) → Par4SelAlg lo tl loT hτ (st x) (tw x) (P x) (Γ x) hq hop (pv x) (D₀ x) untyped hcount (κ x)
    hun)

set_option quotPrecheck false in
/-- The representation of the selected words at the reading of a tuple. -/
local notation "ALX" x:max z:max => (𝒜 x).A z


omit [Fintype H] in
/-- The output of the handle at a node read at an equal selection algebra denotes the output of the equal handle. -/
alias den_recast_houtL := SymPlGH.Record.Direct.den_houtL_recastAL

variable {r : ℕ}

variable (lensP : Program Context (List ℕ) bits (listBitEncoding NB))
  (rangeTP : Program Context (List ℕ) bits (listBitEncoding NB))
  (wordP : Program (Context × ℕ) Bool (prodBitEncoding bits NB) BB)
  (z0P : Program Context (List (Fin q)) bits (listBitEncoding (finBitEncoding q)))
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
  (memLabProgram : Program (Context × (((ℕ × Bool) × H) × (RT.Perms × H))) (Fin r)
    (prodBitEncoding bits (memDataBits RT H)) (finBitEncoding r))
  (refVals : List (Fin r)) (dflt : Fin r)

variable (htab : ∀ x z, TabReads T untyped (typedDecoProgram T lo tl (P x))
    (tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (tabP.run x))
  (hlens : ∀ x a, (lensP.run x).getD a 0 = (typedDecoProgram T lo tl (P x)).len a)
  (hr : ∀ x, rangeTP.run x = List.range (rangeTP.run x).length)
  (z₀ : (x : Context) → Fin (arity x) → Fin q) (hz0 : ∀ x, z0P.run x = List.ofFn (z₀ x))
  (hD0 : ∀ x, 𝔻 x (z₀ x))

variable (pairVal : RT.Perms ⋊[actHom hτ.act hτ.mul] H → Fin r) (gs : List (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
  (W K FL RS : LabelSegment bits q r arity)
  (hmemP : ∀ x d, memLabProgram.run (x, d) = memLabOf lo tl loT hτ (st x) (tw x) (P x) (Γ x) gs pairVal d)

variable {laws : RT.Laws} {M : MoritaLines RT laws}
  (hlineE : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∀ nd : TermNodeData arity x,
    TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd →
      ∀ a ∈ nd.E.1 ++ nd.E.2.1, ∀ l, M.isLine (T.lo l a))
  (hsortE : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true → ∀ nd : TermNodeData arity x,
    TermNodeFacts lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ 𝔻 visP tabP x p nd →
      (∀ r ∈ (nd.σin (z₀ x)).refs, TabNodeSorts T lo (st x) (P x) (addrNode H r.1)) ∧
        ∀ r ∈ (nd.σout (z₀ x)).refs, TabNodeSorts T lo (st x) (P x) (addrNode H r.1))

variable (hgs : ∀ g, g ∈ gs) (hslot : Function.Injective slotVal) (hpair : Function.Injective pairVal)
  (hrc : ∀ a, 0 < RT.readerCount a)

variable (VC : WordClasses T M) (reached : H → Fin M.blocks → Prop) (ok : H → Fin M.blocks → Bool)
  (hok : ∀ l c, ok l c = true → reached l c) (hvis : ∀ l c, reached l c → (VC.classOf l c).isSome)
  (hrep : ∀ K', ok (VC.rep K').1 (VC.rep K').2 = true) {nH nG : ℕ} (eH : H ≃ Fin nH)
  (eG : RT.Perms ⋊[actHom hτ.act hτ.mul] H ≃ Fin nG) (L0 B : Context → ℕ) (pre : Context → FoldDefs r)
  (hB : ∀ x, (fibreDefs id (labelsRds W K
      (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)).length ≤ B x)
  (hL0 : ∀ x, L0 x + (typedDecoProgram T lo tl (P x)).length * tabWidth VC nH nG ≤ B x)
  (hpre : ∀ x j (hj : j < (termDefs VC eH eG (L0 x) (B x) ok (labelsRds W K
      (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) gs slotVal pairVal
      (termEntries (fun x => (rangeTP.run x).length) (fun x p => wordP.run (x, p))
        (fun x p => termPbAt T untyped visP tabP lensP x (z0P.run x) p)
            (fun x => (kTermProgram arity W K FL).run x) x)).length),
    ∃ h' : B x + j < (pre x).length, (pre x)[B x + j] =
      (termDefs VC eH eG (L0 x) (B x) ok (labelsRds W K
        (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
          lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) gs slotVal pairVal
        (termEntries (fun x => (rangeTP.run x).length) (fun x p => wordP.run (x, p))
          (fun x p => termPbAt T untyped visP tabP lensP x (z0P.run x) p) (fun x => (kTermProgram arity W K FL).run x) x))[j])
  (hrel0 : ∀ x, ∀ j < (fibreDefs id (labelsRds W K
      (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)).length,
    FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W K
      (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) (pre x) j =
      FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W K
        (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
          lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)
        (fibreDefs id (labelsRds W K
          (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
            lensP memLabProgram (gs.map pairVal) dflt).append RS)) x)) j)
  (hrelT : ∀ x, ∀ i < (typedDecoProgram T lo tl (P x)).length, ∀ b l m c Kc,
    FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W K
      (FL.append ((termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP
        lensP memLabProgram (gs.map pairVal) dflt).append RS)) x) (pre x)
      (tabIdx VC eH eG (L0 x) i b l m c Kc) = fun z =>
      typedTabOk T lo (st x) (tw x) (P x) (Γ x) reached i b l m c = true ∧
        wordTab VC (typedDecoProgram T lo tl (P x))
          (fun z => tdReading (D₀ x z) loT untyped hcount (fun h => (pv x z h).left) (P x) act (κ x)) (𝔻 x)
          (tabNodeLift T.σ (fun y => untyped (loT y)) (typedDecoProgram T lo tl (P x))) i b l m.left c Kc z)

set_option quotPrecheck false in
/-- The segment of the terms. -/
local notation "TS" => termSegment T readers hreaders untyped hun slotVal arity rangeTP wordP visP z0P tabP lensP
    memLabProgram
  (gs.map pairVal) dflt

set_option quotPrecheck false in
/-- The segments after the island cores. -/
local notation "FS" => FL.append ((TS).append RS)


include htab hlens hr hz0 hD0 hmemP hlineE hsortE hgs hslot hpair hrc hok hvis hrep hB hL0 hpre hrel0 hrelT hpos hsd hκ
  hinj hinP houtP hleafU hlo hdual hmate hunlo in
/-- **The table of the input of a leaf reached from the root of a walk at an equal selection algebra** (Lemma 14.36;
`termTab_visit_in` at the walk read at the representation, `RowVisitsAt.recastAL`). -/
theorem termTab_visit_in_recast [RT.PrincipalReaders] (HoutL : (x : Context) → (z : Fin
    (arity x) → Fin q) → CExpr R₀.signature →
      List (Fin d) → ℕ → H → (ALX x z).Sel → (ALX x z).Sel)
    (J : (x : Context) → (Fin 4 → Fin (arity x) → Fin q) → H → CExpr R₀.signature → (Fin 4 → List (Fin d)) → ℕ →
      Prop)
    (v₀ : (x : Context) → RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d)
    (hlet : ∀ x (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' →
        ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars (X x) (ws x) v.node = some (E, ps) →
          ∀ z, 𝔻 x z → ((ALX x z).den (v.σ z)).map Sigma.fst = E.1)
    (hP4 : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, 𝔻 x (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      TermWalkPar4 lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ code inProgram outP
        (X := X) ws 𝒜 x zs (HoutL x) (J x zs) (v₀ x))
    (hvisW : ∀ x (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' →
        IsLeafC v.node → ∀ z, 𝔻 x z → visP.run ((x, List.ofFn z), EvenProg.rootAt q' v.node) =
          (v.ρ, encTyped T untyped (tabP.run x) ((𝒜 x).tm z (v.σ z)),
            encTyped T untyped (tabP.run x) ((𝒜 x).tm z (HoutL x z v.node (v.y z) v.off v.ρ (v.σ z)))))
    (hvisTok : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true →
      ∃ (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
        RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' ∧
          IsLeafC v.node ∧ p = EvenProg.rootAt q' v.node)
    (AL' : (x : Context) → (Fin (arity x) → Fin q) →
      LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
    (hA : ∀ x, AL' x = fun z => (𝒜 x).A z)
    (HoutL' : (x : Context) → (z : Fin (arity x) → Fin q) → CExpr R₀.signature → List (Fin d) → ℕ → H →
      (AL' x z).Sel → (AL' x z).Sel) (hH : ∀ x, HEq (HoutL' x) (HoutL x))
    (v₀' : (x : Context) → RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (AL' x z).Sel) d)
    (hv₀ : ∀ x, (v₀' x).recastAL (hA x) = v₀ x)
    {x : Context} {v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (AL' x z).Sel) d} {q' : ℕ}
    (hv : RowVisitsAt code act (inProgram x) (outP x) (ws x) (AL' x) (HoutL' x) (carries x) (island x) (v₀' x) v q')
    (hleaf : IsLeafC v.node) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (X x) (ws x) v.node = some (E, ps))
    (hp : EvenProg.rootAt q' v.node < (rangeTP.run x).length) (hw : wordP.run (x, EvenProg.rootAt q' v.node) = true)
    (hdl : ∀ y, (∀ l, M.isLine (T.lo l (lo y))) → ∀ l, M.isLine (T.lo l (lo (dualLetter y))))
    (c : Fin M.blocks) (Kc : Fin VC.classes) (z : Fin (arity x) → Fin q) :
    FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W K (FS) x) (pre x)
        (termIdx VC (B x) ((termInProgram rangeTP wordP (termPbProgram T untyped visP z0P tabP lensP)).run
          (x, EvenProg.rootAt q' v.node)) c Kc) z ↔
      ok v.ρ c = true ∧ 𝔻 x z ∧
        (M.leftOf (T.selWord readers hreaders ((AL' x z).den (v.σ z)) (leftLift T.σ E.1 v.ρ)) c).bind
          (VC.classOf (leftLift T.σ E.1 v.ρ)) = some Kc := by
  have hv' := RowVisitsAt.recastAL (hA x) (hH x) rfl rfl rfl hv
  rw [hv₀ x] at hv'
  have h := termTab_visit_in (htab := htab) (hlens := hlens) (hr := hr) (hz0 := hz0) (hD0 := hD0) (hmemP := hmemP)
    (hlineE := hlineE) (hsortE := hsortE) (hgs := hgs) (hslot := hslot) (hpair := hpair) (hrc := hrc) (hok := hok)
    (hvis := hvis)
    (hrep := hrep) (hB := hB) (hL0 := hL0) (hpre := hpre) (hrel0 := hrel0) (hrelT := hrelT) (hpos := hpos)
    (hsd := hsd) (hκ := hκ) (hinj := hinj) (hinP := hinP) (houtP := houtP) (hleafU := hleafU) (hlo := hlo)
    (hdual := hdual) (hmate := hmate) (hunlo := hunlo) (HoutL := HoutL) (J := J) (v₀ := v₀) (hlet := hlet)
    (hP4 := hP4) (hvisW := hvisW) (hvisTok := hvisTok) (hv := hv') (hleaf := hleaf) (hE := hE) (hp := hp) (hw := hw)
    (hdl := hdl)
    (c := c) (Kc := Kc) (z := z)
  rw [RowVisit.den_recastAL (hA x) v z] at h
  exact h

include htab hlens hr hz0 hD0 hmemP hlineE hsortE hgs hslot hpair hrc hok hvis hrep hB hL0 hpre hrel0 hrelT hpos hsd hκ
  hinj hinP houtP hleafU hlo hdual hmate hunlo in
/-- **The table of the output of a leaf reached from the root of a walk at an equal selection algebra** (Lemma 14.36;
`termTab_visit_out` at the walk read at the representation, `RowVisitsAt.recastAL`). -/
theorem termTab_visit_out_recast [RT.PrincipalReaders] (HoutL : (x : Context) → (z : Fin
    (arity x) → Fin q) → CExpr R₀.signature →
      List (Fin d) → ℕ → H → (ALX x z).Sel → (ALX x z).Sel)
    (J : (x : Context) → (Fin 4 → Fin (arity x) → Fin q) → H → CExpr R₀.signature → (Fin 4 → List (Fin d)) → ℕ →
      Prop)
    (v₀ : (x : Context) → RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d)
    (hlet : ∀ x (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' →
        ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars (X x) (ws x) v.node = some (E, ps) →
          ∀ z, 𝔻 x z → ((ALX x z).den (v.σ z)).map Sigma.fst = E.1)
    (hP4 : ∀ x (zs : Fin 4 → Fin (arity x) → Fin q), (∀ w, 𝔻 x (zs w)) →
      (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
      TermWalkPar4 lo tl loT hτ untyped hcount hun arity st tw P Γ hq hop pv D₀ κ code inProgram outP
        (X := X) ws 𝒜 x zs (HoutL x) (J x zs) (v₀ x))
    (hvisW : ∀ x (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' →
        IsLeafC v.node → ∀ z, 𝔻 x z → visP.run ((x, List.ofFn z), EvenProg.rootAt q' v.node) =
          (v.ρ, encTyped T untyped (tabP.run x) ((𝒜 x).tm z (v.σ z)),
            encTyped T untyped (tabP.run x) ((𝒜 x).tm z (HoutL x z v.node (v.y z) v.off v.ρ (v.σ z)))))
    (hvisTok : ∀ x p, p < (rangeTP.run x).length → wordP.run (x, p) = true →
      ∃ (v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (ALX x z).Sel) d) (q' : ℕ),
        RowVisitsAt code act (inProgram x) (outP x) (ws x) (fun z => (𝒜 x).A z) (HoutL x) (carries x) (island x) (v₀ x) v q' ∧
          IsLeafC v.node ∧ p = EvenProg.rootAt q' v.node)
    (AL' : (x : Context) → (Fin (arity x) → Fin q) →
      LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
    (hA : ∀ x, AL' x = fun z => (𝒜 x).A z)
    (HoutL' : (x : Context) → (z : Fin (arity x) → Fin q) → CExpr R₀.signature → List (Fin d) → ℕ → H →
      (AL' x z).Sel → (AL' x z).Sel) (hH : ∀ x, HEq (HoutL' x) (HoutL x))
    (v₀' : (x : Context) → RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (AL' x z).Sel) d)
    (hv₀ : ∀ x, (v₀' x).recastAL (hA x) = v₀ x)
    {x : Context} {v : RowVisit R₀.signature H (Fin (arity x) → Fin q) (fun z => (AL' x z).Sel) d} {q' : ℕ}
    (hv : RowVisitsAt code act (inProgram x) (outP x) (ws x) (AL' x) (HoutL' x) (carries x) (island x) (v₀' x) v q')
    (hleaf : IsLeafC v.node) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (X x) (ws x) v.node = some (E, ps))
    (hp : EvenProg.rootAt q' v.node < (rangeTP.run x).length) (hw : wordP.run (x, EvenProg.rootAt q' v.node) = true)
    (hdl : ∀ y, (∀ l, M.isLine (T.lo l (lo y))) → ∀ l, M.isLine (T.lo l (lo (dualLetter y))))
    (c : Fin M.blocks) (Kc : Fin VC.classes) (z : Fin (arity x) → Fin q) :
    FoldRel (𝔻 x) (fun _ _ => False) (labelsLab W K (FS) x) (pre x)
        (termIdx VC (B x) ((termOutProgram rangeTP wordP (termPbProgram T untyped visP z0P tabP lensP)).run
          (x, EvenProg.rootAt q' v.node)) c Kc) z ↔
      ok v.ρ c = true ∧ 𝔻 x z ∧
        (M.leftOf (T.selWord readers hreaders ((AL' x z).den (HoutL' x z v.node (v.y z) v.off v.ρ (v.σ z)))
          (leftLift T.σ E.2.1 v.ρ)) c).bind
          (VC.classOf (leftLift T.σ E.2.1 v.ρ)) = some Kc := by
  have hv' := RowVisitsAt.recastAL (hA x) (hH x) rfl rfl rfl hv
  rw [hv₀ x] at hv'
  have h := termTab_visit_out (htab := htab) (hlens := hlens) (hr := hr) (hz0 := hz0) (hD0 := hD0) (hmemP := hmemP)
    (hlineE := hlineE) (hsortE := hsortE) (hgs := hgs) (hslot := hslot) (hpair := hpair) (hrc := hrc) (hok := hok)
    (hvis := hvis)
    (hrep := hrep) (hB := hB) (hL0 := hL0) (hpre := hpre) (hrel0 := hrel0) (hrelT := hrelT) (hpos := hpos)
    (hsd := hsd) (hκ := hκ) (hinj := hinj) (hinP := hinP) (houtP := houtP) (hleafU := hleafU) (hlo := hlo)
    (hdual := hdual) (hmate := hmate) (hunlo := hunlo) (HoutL := HoutL) (J := J) (v₀ := v₀) (hlet := hlet)
    (hP4 := hP4) (hvisW := hvisW) (hvisTok := hvisTok) (hv := hv') (hleaf := hleaf) (hE := hE) (hp := hp) (hw := hw)
    (hdl := hdl)
    (c := c) (Kc := Kc) (z := z)
  rw [den_recast_houtL (hA x) (hH x) v z] at h
  exact h

end Visits

end SymPlGH.Record.Direct
