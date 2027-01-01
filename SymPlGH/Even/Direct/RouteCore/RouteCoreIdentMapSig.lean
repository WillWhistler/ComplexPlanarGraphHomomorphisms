module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreIdentLt
public import SymPlGH.Even.Direct.RouteCore.RouteCoreLeafHWMapSig
public import SymPlGH.Even.Direct.Core.CoreVisitPush
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The word tables of the outer identities of an island core read at the walk with its coupons mapped

Lemma 14.36 (the word tables of the outer identities), read along the embedding of the coupons of the
datum of the route into the datum with mirrors.

A function of the expressions read on the mapped expressions (`pushSig`) and read back is the function
(`pushSig_comp_mapSig`). The bounds of the indices at the identities pass to the function read on the mapped
expressions (`identLt_pushSig`), and the output classes at the identities reached from a mapped root pass from those of
the walk (`identO_mapSig`), since the reached visits are the maps of the reached visits. At the route, the indices
`routeCoreIdIdxIn` at the outer identities of a core are the word tables at the identities reached by the walk
(`routeCoreIdent_O_in`), and both facts hold at the walk with its coupons mapped into the datum with mirrors
(`routeCoreIdent_mapSig`).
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

section Generic

variable {n : ℕ} {S S' : CouponSignature n} {f : Fin S.coupons → Fin S'.coupons} (hf : Function.Injective f)

variable (localL stripL leafL : ℕ → Bool)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} (Ev : CoreEval Wk M hsize Λ val)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool} (hc : ∀ k, carries' (f k) = carries k)

end Generic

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

/-- **The output classes at the outer identities are the relations at `routeCoreIdIdxIn`** (Lemma 14.36): at the
identities reached by the walk of a core the node read is a node of the program, so the index is `routeCoreIdIdx`:
the union `uI` at a left outer identity and the word table at a right one (`routeCoreIdIdxIn_eq`,
`routeCoreIdent_O`). -/
theorem routeCoreIdent_O_in (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x)) (hb : 1 ≤
  b)
    (x : Ctx) (hpvΓ : ∀ z h, Dom x z → 𝔭 x z h ∈ routeWordGroup X M st e₀ ps hE x) (rest : FoldDefs r)
    {dW : ℕ}
    {mvW : (routeTDatum X).Perms → Equiv.Perm (ClassVariant D DL DR C) →
      List (Σ a : Fin (𝔘).letters, Fin ((routeReaders X) a)) → List (Σ a : Fin (𝔘).letters, Fin ((routeReaders X) a))}
    (Wk : CoreWalk (routeTDatum X) (𝔘).signature (Equiv.Perm (ClassVariant D DL DR C)) dW mvW
      (Fin (arity x) → Fin (routeTDatum X).slotWidth))
    {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ} {hsize : ∀ b, 0 < M.size b}
    (Ev : CoreEval Wk M hsize Λ val) (localL stripL leafL : ℕ → Bool) (carries : Fin (𝔘).signature.coupons → Bool)
    (p₀ : CoreVisit.Of Wk × ℕ × ℕ)
    (oc : CoreVisit.Of Wk → Fin M.blocks → Fin (routeWordClasses X M hML hcol hrow).classes →
      (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Prop)
    (cm : CoreVisit.Of Wk → (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Fin M.blocks → Option (Fin M.blocks))
    (ρI : CoreVisit.Of Wk → Equiv.Perm (ClassVariant D DL DR C))
    (jbOf : ℕ → ℕ × Bool) (uI : ℕ → Fin M.blocks → Fin (routeWordClasses X M hML hcol hrow).classes → ℕ)
    (hleft : ∀ w tv st' jb, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries p₀
      (w, tv, st') → w.row.node = .identity jb → (jbOf w.row.off).2 = true →
        (jbOf w.row.off).1 < (PP.run x).length ∧ ∀ col K' z,
          oc w col K' z ↔ Dom x z ∧ FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x)
            (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest) (uI w.row.off col K') z)
    (hident : ∀ w tv st' jb, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries p₀
      (w, tv, st') → w.row.node = .identity jb → (jbOf w.row.off).2 = false → ∀ jk, jk = jbOf w.row.off →
        jk.1 < (PP.run x).length ∧
        TypesNode 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (routeWordTwists X S st x) (PP.run x) jk.1
          (stripLift 𝔗 (𝔛).letterOf (PP.run x) jk.1 jk.2 w.row.ρ) ∧
        TabNodeLines 𝔗 (𝔛).letterOf (PP.run x) (M := M) jk.1 ∧
        TabNodeSorts 𝔗 (𝔛).letterOf (routeWordLabelStarts X st mk PP x) (PP.run x) jk.1 ∧
        (∀ z, Dom x z → ∀ col, M.leftOf (DecoSel.den
          (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
            (PP.run x))
          (typedRd (routeTD X (routeTyping X)).lo (routeSlotTwistR X) (PP.run x) (routeUntyped X (routeTyping X))
            (routeUntyped_readerCount X (routeTyping X) _ _) (routeWordKappa X S st mk PP x) (𝔡 x) (𝔭 x) z)
          (.ref (typedAddr jk.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) jk.1 jk.2 w.row.ρ)) 1 jk.2)) col = cm w z col) ∧
        tabNodeLift (𝔗).σ (fun y => routeUntyped X (routeTyping X) ((routeTD X (routeTyping X)).lo y))
          (typedDecoProgram 𝔗 (𝔛).letterOf (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X))
            (PP.run x)) (typedAddr jk.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) jk.1 jk.2 w.row.ρ)) jk.2 w.row.ρ = ρI w)
    (hoc : ∀ w tv st' jb, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries p₀
      (w, tv, st') → w.row.node = .identity jb → (jbOf w.row.off).2 = false → ∀ col K' z,
        oc w col K' z ↔ (𝔗).Reached M w.row.ρ col ∧ Dom x z ∧
          (cm w z col).bind ((routeWordClasses X M hML hcol hrow).classOf (ρI w)) = some K') :
    ∀ w tv st', CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries p₀ (w, tv, st') →
      coreKind localL stripL leafL w.row.node = .ident → ∀ col K' z,
        oc w col K' z ↔ Dom x z ∧ FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x)
          (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest)
          (routeCoreIdIdxIn X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG
            dflt K F x jbOf uI
            w.row.node w.row.off w.row.ρ w.s col K') z := by
  intro w tv st' hR hk col K' z
  obtain ⟨jb, hn⟩ := coreKind_eq_ident _ _ _ hk
  have hj : (jbOf w.row.off).1 < (PP.run x).length := by
    by_cases hL : (jbOf w.row.off).2 = true
    · exact (hleft w tv st' jb hR hn hL).1
    · exact (hident w tv st' jb hR hn (by simpa using hL) _ rfl).1
  have hO := routeCoreIdent_O X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS
    hrG dflt e₀ ps hE K F Dom hst hcutsP hb x hpvΓ rest Wk Ev localL stripL leafL carries p₀ oc cm ρI jbOf uI
      (fun w tv st' jb hR hn hL => (hleft w tv st' jb hR hn hL).2) hident hoc w tv st' hR hk col K' z
  rw [hn] at hO ⊢
  rw [routeCoreIdIdxIn_eq X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG
    dflt K F x jbOf uI jb w.row.off hj]
  exact hO

end Route

end SymPlGH.Record.Direct
