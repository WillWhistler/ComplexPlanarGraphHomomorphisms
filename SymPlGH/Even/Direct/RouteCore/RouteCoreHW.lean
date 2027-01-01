module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreWt
public import SymPlGH.Even.Direct.RouteStrip.RouteStripSitesOff
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPrograms
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The word tables of an island core at the route, at the word subdivisions of the core

Lemma 14.36 (at a word subdivision: `R_(v,c)` is the union over the visible classes `H` of
`{l^(-1)(c) in H}` and `R_(t,b_H)`), Lemma 14.32, with Lemma 12.4, read at the datum of the typed
names of the route (Section 14).

The keys of the segment of the word tables of a core are its word subdivisions (`coreStripSites`), each with its offset,
its right lift, the word read at its word table (`jbAt` at its root token: the node of the second run of its strip
value, in the orientation of that run) and no letter read. The word subdivisions of the core have pairwise distinct
offsets (`coreStripSites_pairwise`), every reached word subdivision is listed at its offset, and the only entry at that
offset is its own. So the word tables of the core are those of the segment (`routeCoreSegWordTables_sites`) when the
diagonal `dg` holds at every reached word subdivision on the domain and the word table at the key of the word read at
the subdivision has the typing, block-map and lift premises of `routeCoreSegWordTables`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open SymPlGH.Record.Direct.CompileProg (NB BB nameLetterProgram)
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

/-- **An entry of a list with pairwise distinct first components is determined by its first component.** -/
theorem eq_of_pairwise_fst {α β : Type} {l : List (α × β)} (hl : l.Pairwise fun a b => a.1 ≠ b.1) {a b : α × β}
    (ha : a ∈ l) (hb : b ∈ l) (h : a.1 = b.1) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
      obtain ⟨hx, hl'⟩ := List.pairwise_cons.mp hl
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd h (hx _ hb')
      · exact absurd h.symm (hx _ ha')
      · exact ih hl' ha' hb'

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

open scoped Notation.𝔗 Notation.𝔏 Notation.𝔘 Notation.𝔛 Notation.𝔞 Notation.𝔊

variable (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))

variable (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))
  (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c)
  (hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)

open scoped Notation.𝔎 Notation.𝔱 Notation.𝔙

variable {Ctx : Type} {bits : BitEncoding Ctx} (arity : Ctx → ℕ) (stP : Program Ctx MacroState bits macroStateBits)
  (cutsP : Program Ctx (List (ℕ × ℕ)) bits (listBitEncoding (prodBitEncoding NB NB)))
  {b : ℕ} (NTP : CompileProg.NodeTablePrograms (routeTableSide X).NT b)
  (KDP : Program Ctx (List (Fin ((routeTDatum X).letters + 1))) bits (kindListBits (routeTDatum X).letters))
  (S : Ctx → SharedPositions 𝔘)

variable (st : Ctx → MacroState) (mk : Ctx → StartMarks)
  (letterCup : ∀ a : Letter, OExpr (𝔘).signature [] [(𝔛).letterOf a, (𝔛).letterOf (dualLetter a)])

open scoped Notation.𝔴 Notation.𝔠

variable (PP : Program Ctx DecoProgram bits decoProgramBits)

variable (MKP : Program Ctx (List ((ℕ × ℕ) × ℕ)) bits (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (WP : Program Ctx (List GroupWordNode) bits (listBitEncoding EvenProg.gwBits))

variable (hpos₀ : ∀ a, 0 < (𝔘).readerCount a) (hMK : ∀ x, MKP.run x = (mk x).1)
  (hWP : ∀ x, WP.run x = (S x).words)

variable {r : ℕ} (hrS : Fintype.card (Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) ≤ r)
  [Fintype 𝔊] (hrG : Fintype.card 𝔊 ≤ r) (dflt : Fin r)

open scoped Notation.𝔚 Notation.𝔭_routeCore Notation.𝔡

variable (e₀ : Ctx → OExpr (𝔘).signature [] []) (ps : Ctx → List ℕ)
  (hE : ∀ x, CExpr.expandVars 𝔛 (𝔴 x) (𝔠 x) = some (⟨[], [], e₀ x⟩, ps x))

variable (K F : LabelSegment bits (routeTDatum X).slotWidth r arity)
  (Dom : (x : Ctx) → (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Prop)

open scoped Notation.𝔇_routeCore


set_option hygiene false in
/-- The untyped datum of the route with mirrors. -/
local notation "𝔐" => ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)).withMirrors

/-- **The word tables of an island core at the route at its word subdivisions**
(Lemmas 12.4, 14.32 and 14.36): `routeCoreSegWordTables` at the sites `coreStripSites` of the core
rooted at `U` (no letter read at a
site), when the diagonal holds at every reached word subdivision on the domain (`hdiag`) and the word table at the key
of the word `jbAt` read at a reached word subdivision has its typing, block-map and lift premises (`hkey`). -/
theorem routeCoreSegWordTables_sites (hst : ∀ x, stP.run x = st x)
    (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b)
    (x : Ctx)
    (hpvΓ : ∀ z h, Dom x z → 𝔭 x z h ∈ routeWordGroup X M st e₀ ps hE x)
    (rest : FoldDefs r)
    {readersW : Fin (𝔐).letters → ℕ}
    {dW : ℕ}
    {mvW : (routeTDatum X).Perms → Equiv.Perm (ClassVariant D DL DR C) →
      List (Σ a : Fin (𝔐).letters, Fin (readersW a)) → List (Σ a : Fin (𝔐).letters, Fin (readersW a))}
    (Wk : CoreWalk (routeTDatum X) (𝔐).signature (Equiv.Perm (ClassVariant D DL DR C)) dW mvW
      (Fin (arity x) → Fin (routeTDatum X).slotWidth))
    {Λ : Type}
    [CommGroup Λ]
    {val : Λ →* (routeLetters X).K.Kˣ}
    {hsize : ∀ b, 0 < M.size b}
    (Ev : CoreEval Wk M hsize Λ val)
    (ok : Equiv.Perm (ClassVariant D DL DR C) → Fin M.blocks → Prop)
    (localL stripL leafL : ℕ → Bool)
    (carries : Fin (𝔐).signature.coupons → Bool)
    {Δ Θ : Type}
    {eΔ : BitEncoding Δ}
    {eΘ : BitEncoding Θ}
    (Kd : DescLabels bits (routeTDatum X).slotWidth r arity eΔ eΘ)
    (hKd : Kd.segment = K)
    {Kmax Omax : ℕ}
    (ξS : CoreShape Kmax Omax)
    (posS : ℕ → ℕ → Bool → ℕ)
    (oc : CoreVisit.Of Wk → Fin M.blocks → Fin (routeWordClasses X M hML hcol hrow).classes →
      (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Prop)
    (Lb : ℕ)
    (idIdx : CExpr (𝔐).signature → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) →
      Fin M.blocks → Fin (routeWordClasses X M hML hcol hrow).classes → ℕ)
    (p₀ : CoreVisit.Of Wk × ℕ × ℕ)
    (identLt : ∀ c off ρ s col K', coreKind localL stripL leafL c = .ident → idIdx c off ρ s col K' < Lb)
    (identO : ∀ w tv st', CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries p₀
      (w, tv, st') → coreKind localL stripL leafL w.row.node = .ident → ∀ col K' z,
        oc w col K' z ↔ Dom x z ∧ FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x)
          (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest) (idIdx w.row.node w.row.off w.row.ρ w.s col K') z)
    (colMap : CoreVisit.Of Wk → (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Fin M.blocks →
      Option (Fin M.blocks))
    (dg : CoreVisit.Of Wk → (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Prop)
    (sites : List (ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ))
    (ρ₀ : Equiv.Perm (ClassVariant D DL DR C))
    {lawsE : (routeTDatum X).Laws}
    {ME : MoritaLines (routeTDatum X) lawsE}
    {hsizeE : ∀ b, 0 < ME.size b}
    {ΛE : Type}
    [CommGroup ΛE]
    {valE : ΛE →* (routeLetters X).K.Kˣ}
    {Tb : EvenTables ME hsizeE ΛE valE}
    {LB : EvenProg.LedgerOps ΛE}
    {Gl : List ℕ}
    {dE : ℕ}
    {act_e : Equiv.Perm (ClassVariant D DL DR C) → (routeTDatum X).Perms → (routeTDatum X).Perms}
    {XE : CompressedExpansion (𝔐).signature}
    {letterP : Program (ℕ × Bool) ℕ CompileProg.PB NB}
    {letter_run : ∀ a, letterP.run a = (XE.letterOf a).val}
    {codeE : (routeTDatum X).Perms ↪ Fin dE}
    {d₀ : ℕ}
    {code₀ : (𝔐).Perms ↪ Fin d₀}
    {c : CExpr (𝔐).signature}
    {P₀ : DecoProgram}
    {yE : List (Fin dE)}
    {TE : LiftedLetters (routeTDatum X) (𝔐).letters (Equiv.Perm (ClassVariant D DL DR C))}
    {bE : EvenProg.TDBase Tb Gl}
    {e : EvenProg.WEnvL Tb Gl 𝔐 (Equiv.Perm (ClassVariant D DL DR C)) dE}
    (he : (EvenProg.envLP Tb LB Gl TE XE letterP letter_run codeE act_e code₀).run (((c, P₀), yE), bE) =
      e)
    {locLP stripLP leafLP : Program ℕ Bool NB BB}
    (hlocL : ∀ l, locLP.run l = localL l)
    (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l)
    (v₀ : CoreVisit.Of Wk)
    (cl U : CExpr (𝔐).signature)
    (pc tq wU β : ℕ)
    (hU : EvenProg.SubAt c 0 0 U tq wU)
    (hp₀ : p₀ = (CoreVisit.armCR Wk v₀ cl U, tq, β))
    (hoff₀ : (CoreVisit.armCR Wk v₀ cl U).row.off =
      (EvenProg.envOffProgram Tb LB Gl 𝔐 (Equiv.Perm (ClassVariant D DL DR C)) dE).run (e, tq))
    (jbAt : ℕ → ℕ × Bool)
    (hsites : sites = coreStripSites Wk.inProgram Wk.outP carries (isLeafC leafL)
      (fun t => (EvenProg.routeKindP Tb LB Gl 𝔐 (Equiv.Perm (ClassVariant D DL DR C)) dE code₀ locLP stripLP leafLP).run
        (e, t))
      (EvenProg.routeOffAt (LB := LB) e) jbAt (fun _ => 0)
      (pc, U, tq, (CoreVisit.armCR Wk v₀ cl U).row.ρ))
    (mW : ℕ)
    (bW : ℕ)
    (hpre : CoreWtPlaced (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest) mW (shapeCount readersW dW ξS)
      (M.blocks * (routeWordClasses X M hML hcol hrow).classes) (fun e => e.2.2.2) (coreWtBF 𝔚 Kd x posS false)
      (coreWtBF 𝔚 Kd x posS true)
      (fun e t => match coreWtSplit (nb := M.blocks) (nC := (routeWordClasses X M hML hcol hrow).classes) t with
        | some (col, K') => tabIdx (routeWordClasses X M hML hcol hrow)
            (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊)
            ((labelsFibreLenProgram 𝔚 K F).run x)
            (typedAddr e.2.2.1.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) e.2.2.1.1 e.2.2.1.2 e.2.1)) e.2.2.1.2 e.2.1 1
            col K'
        | none => 0) (coreWtKeys sites ρ₀) bW)
    (hLb : bW + (coreWtKeys sites ρ₀).length * coreWtWidth mW (M.blocks * (routeWordClasses X M hML hcol hrow).classes)
      ≤ Lb)
    (hb₀ : (fibreDefs id (labelsRds 𝔚 K F x)).length ≤ bW)
    (hcount : shapeCount readersW dW ξS ≤ r)
    (hmem : ∀ c₀ : Fin dW, (([c₀], 0, []) : CoreValue readersW dW) ∈ shapeValues readersW dW ξS)
    (v : ℕ → Fin r)
    (hv : ∀ j < shapeCount readersW dW ξS, (v j : ℕ) = j)
    (htabLt : ∀ e ∈ coreWtKeys sites ρ₀, ∀ (col : Fin M.blocks) (K' : Fin (routeWordClasses X M hML hcol hrow).classes),
      tabIdx (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
        (Fintype.equivFin 𝔊) ((labelsFibreLenProgram 𝔚 K F).run x)
        (typedAddr e.2.2.1.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) e.2.2.1.1 e.2.2.1.2 e.2.1)) e.2.2.1.2 e.2.1 1 col K'
          < bW)
    (hokR : ∀ ρ c, ok ρ c ↔ (𝔗).Reached M ρ c)
    (hdiag : ∀ w tv st' f g, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries p₀
      (w, tv, st') → w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .strip → ∀ z, Dom x z →
        dg w z)
    (hkey : ∀ w tv st' f g, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries p₀
      (w, tv, st') → w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .strip →
      ∀ jb, jb = jbAt (EvenProg.rootAt tv (.comp f g)) →
        jb.1 < (PP.run x).length ∧
        TypesNode 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (routeWordTwists X S st x) (PP.run x) jb.1
          (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 w.row.ρ) ∧
        TabNodeLines 𝔗 (𝔛).letterOf (PP.run x) (M := M) jb.1 ∧
        TabNodeSorts 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) jb.1 ∧
        (∀ z, Dom x z → ∀ col, M.leftOf (DecoSel.den
          (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
            (PP.run x))
          (typedRd (routeTD X (routeTyping X)).lo (routeSlotTwistR X) (PP.run x) (routeUntyped X (routeTyping X))
            (routeUntyped_readerCount X (routeTyping X) _ _) (routeWordKappa X S st mk PP x) (𝔡 x) (𝔭 x) z)
          (.ref (typedAddr jb.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 w.row.ρ)) 1 jb.2)) col =
            colMap w z col) ∧
        tabNodeLift (𝔗).σ (fun y => routeUntyped X (routeTyping X) ((routeTD X (routeTyping X)).lo y))
          (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
            (PP.run x)) (typedAddr jb.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 w.row.ρ)) jb.2 w.row.ρ =
          (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f g)).row.ρ)
    (hcov : ∀ w tv st' f g, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries p₀
      (w, tv, st') → w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .strip →
      ∀ col z b', Dom x z → ok w.row.ρ col → colMap w z col = some b' →
        ((routeWordClasses X M hML hcol hrow).classOf (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f g)).row.ρ
          b').isSome) :
    CoreSegWordTables Wk Ev ok (Dom x) localL stripL leafL (routeWordClasses X M hML hcol hrow).classes carries oc
      (FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x) (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest)) Lb
      idIdx (coreWtIdx (routeWordClasses X M hML hcol hrow) bW mW
        (M.blocks * (routeWordClasses X M hML hcol hrow).classes) (coreWtKeyOf sites) coreWtTOf)
      (fun K' => ((routeWordClasses X M hML hcol hrow).rep K').2) (routeWordClasses X M hML hcol hrow).classOf
      colMap dg p₀ := by
  subst hsites hp₀
  have htoks : e.1.1.1 = c.tokens := by rw [← he, EvenProg.envLP_run]
  have hmemS : ∀ w tv st' f g, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries
      (CoreVisit.armCR Wk v₀ cl U, tq, β) (w, tv, st') → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .strip →
        (w.row.off, w.row.ρ, jbAt (EvenProg.rootAt tv (.comp f g)), 0) ∈
          coreStripSites Wk.inProgram Wk.outP carries (isLeafC leafL)
            (fun t => (EvenProg.routeKindP Tb LB Gl 𝔐 (Equiv.Perm (ClassVariant D DL DR C)) dE code₀ locLP stripLP
              leafLP).run (e, t)) (EvenProg.routeOffAt (LB := LB) e) jbAt (fun _ => 0)
            (pc, U, tq, (CoreVisit.armCR Wk v₀ cl U).row.ρ) := by
    intro w tv st' f g hR hn hk
    obtain ⟨⟨vv, hsub⟩, hoffw⟩ := EvenProg.coreReached_off Wk Ev leafL _ carries he hR ⟨wU, hU⟩ hoff₀
    rw [hn] at hsub
    have hoffT : w.row.off = EvenProg.routeOffAt (LB := LB) e (EvenProg.rootAt tv (CExpr.comp f g)) := by
      rw [hoffw, EvenProg.routeOffAt_root he hsub, EvenProg.envOffP_run, htoks]
    have hsite := EvenProg.coreReached_site Wk Ev leafL _ carries hR rfl
    rw [hn] at hsite
    have hk2 : (EvenProg.routeKindP Tb LB Gl 𝔐 (Equiv.Perm (ClassVariant D DL DR C)) dE code₀ locLP stripLP
        leafLP).run (e, EvenProg.rootAt tv (CExpr.comp f g)) = 2 := by
      rw [EvenProg.routeKindP_kind he hlocL hstripL hleafL EvenProg.SubAt.refl _ tv vv hsub, hk]
      rfl
    rw [hoffT]
    exact visit_mem_coreStripSites Wk.inProgram Wk.outP carries (isLeafC leafL)
      (fun t => (EvenProg.routeKindP Tb LB Gl 𝔐 (Equiv.Perm (ClassVariant D DL DR C)) dE code₀ locLP stripLP
        leafLP).run (e, t)) (EvenProg.routeOffAt (LB := LB) e)
      jbAt (fun _ => 0) (pc, U, tq, (CoreVisit.armCR Wk v₀ cl U).row.ρ)
      (ts := (EvenProg.rootAt tv (CExpr.comp f g), w.row.ρ, w.s)) hsite hk2
  have hpw := EvenProg.coreStripSites_pairwise he hlocL hstripL hleafL Wk.inProgram Wk.outP carries
    jbAt (fun _ => 0) (pc := pc) hU (CoreVisit.armCR Wk v₀ cl U).row.ρ
  refine routeCoreSegWordTables (stripLen := fun _ => 0) (farIdx := fun _ _ => 0) (dualIdx := fun _ _ => 0)
    (hoff := hpw) (hm := ?_) (hpre := hpre) (hLb := hLb) (hb₀ := hb₀) (hcount := hcount) (hmem := hmem) (hv := hv)
    (htabLt := htabLt) (identLt := identLt) (identO := identO) (hst := hst) (hcutsP := hcutsP) (hb := hb)
    (hpvΓ := hpvΓ) (hKd := hKd) (hokR := hokR) (hcov := hcov)
    (SP := ⟨fun _ _ _ _ _ _ _ _ k hk => absurd hk (Nat.not_lt_zero k)⟩)
    (hsite := fun w tv st' f g hR hn hk => ⟨_, hmemS w tv st' f g hR hn hk⟩)
    (hdg := fun w tv st' f g hR hn hk z hz => ⟨fun _ k hk' => absurd hk' (Nat.not_lt_zero k),
      fun _ => hdiag w tv st' f g hR hn hk z hz⟩)
    (hword := fun w tv st' f g hR hn hk jb hjb => hkey w tv st' f g hR hn hk jb
      (congrArg (fun a => a.2.2.1) (eq_of_pairwise_fst hpw hjb (hmemS w tv st' f g hR hn hk) rfl)))
  intro ent hent
  obtain ⟨ts, -, -, rfl⟩ := mem_coreStripSites Wk.inProgram Wk.outP carries (isLeafC leafL) _ _ _ _ _ hent
  exact Nat.zero_le _

end Route

end SymPlGH.Record.Direct
