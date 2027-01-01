module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreWtTab
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtSites
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The word tables of an island core at the route

Lemmas 14.32 and 14.36, with Lemma 12.4,
read at the datum of the typed names of the route (Section 14).

The table of the segment of the word tables at a key and a table `t = col · nC + K` is the word table of the typed
program at the key of the subdivision (`stripNodeKey`), the column and the class (`routeCoreWtTab`). With the readings
of the letters, the diagonal and the word tables of the subdivisions, the word tables of an island core at the route
are those of the segment (`routeCoreSegWordTables`).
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

/-- **The column and the class of a table `t = col · nC + K`.** -/
def coreWtSplit {nb nC : ℕ} (t : ℕ) : Option (Fin nb × Fin nC) :=
  if h : t / nC < nb ∧ t % nC < nC then some (⟨t / nC, h.1⟩, ⟨t % nC, h.2⟩) else none

theorem coreWtSplit_tOf {nb nC : ℕ} (col : Fin nb) (K : Fin nC) :
    coreWtSplit (nb := nb) (nC := nC) (coreWtTOf col K) = some (col, K) := by
  have hpos : 0 < nC := Nat.lt_of_le_of_lt (Nat.zero_le _) K.isLt
  have hd : (col.val * nC + K.val) / nC = col.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt K.isLt, Nat.zero_add]
  have hm : (col.val * nC + K.val) % nC = K.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt K.isLt]
  have h : (col.val * nC + K.val) / nC < nb ∧ (col.val * nC + K.val) % nC < nC :=
    ⟨by rw [hd]; exact col.isLt, by rw [hm]; exact K.isLt⟩
  unfold coreWtSplit coreWtTOf
  rw [dite_eq_left h]
  congr 1
  exact Prod.ext (Fin.ext hd) (Fin.ext hm)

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


/-- **The word tables of an island core at the route** (Lemmas 12.4 and 14.36): the segment of the word tables at
the sites of the core, the table of a site `(off, ρ, jb, m)` at `t = col · nC + K` the word table of the typed
program at the key `stripNodeKey jb ρ`, the column and the class. At every reached word subdivision the site carries
its offset, lift, port and length, the port is a node of the program typed by the lift of its copy, the selected word of
the copy carries the columns as the column map does on the domain, and the left lift of the node is the lift of the
child. -/
theorem routeCoreSegWordTables (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x))
    (hb : 1 ≤ b) (x : Ctx) (hpvΓ : ∀ z h, Dom x z → 𝔭 x z h ∈ routeWordGroup X M st e₀ ps hE x) (rest : FoldDefs r)
    {Sg : CouponSignature (𝔘).letters} {readersW : Fin (𝔘).letters → ℕ} {dW : ℕ}
    {mvW : (routeTDatum X).Perms → Equiv.Perm (ClassVariant D DL DR C) →
      List (Σ a : Fin (𝔘).letters, Fin (readersW a)) → List (Σ a : Fin (𝔘).letters, Fin (readersW a))}
    (Wk : CoreWalk (routeTDatum X) Sg (Equiv.Perm (ClassVariant D DL DR C)) dW mvW
      (Fin (arity x) → Fin (routeTDatum X).slotWidth))
    {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.Kˣ} {hsize : ∀ b, 0 < M.size b}
    (Ev : CoreEval Wk M hsize Λ val) (ok : Equiv.Perm (ClassVariant D DL DR C) → Fin M.blocks → Prop)
    (localL stripL leafL : ℕ → Bool) (carries : Fin Sg.coupons → Bool) {Δ Θ : Type} {eΔ : BitEncoding Δ}
    {eΘ : BitEncoding Θ} (Kd : DescLabels bits (routeTDatum X).slotWidth r arity eΔ eΘ) (hKd : Kd.segment = K)
    {Kmax Omax : ℕ} (ξS : CoreShape Kmax Omax) (posS : ℕ → ℕ → Bool → ℕ)
    (oc : CoreVisit.Of Wk → Fin M.blocks → Fin (routeWordClasses X M hML hcol hrow).classes →
      (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Prop) (Lb : ℕ)
    (idIdx : CExpr Sg → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) → Fin M.blocks →
      Fin (routeWordClasses X M hML hcol hrow).classes → ℕ) (p₀ : CoreVisit.Of Wk × ℕ × ℕ)
    (identLt : ∀ c off ρ s col K', coreKind localL stripL leafL c = .ident → idIdx c off ρ s col K' < Lb)
    (identO : ∀ w tv st', CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries p₀
      (w, tv, st') → coreKind localL stripL leafL w.row.node = .ident → ∀ col K' z,
        oc w col K' z ↔ Dom x z ∧ FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x)
          (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest) (idIdx w.row.node w.row.off w.row.ρ w.s col K') z)
    (colMap : CoreVisit.Of Wk → (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Fin M.blocks →
      Option (Fin M.blocks))
    (dg : CoreVisit.Of Wk → (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Prop)
    (sites : List (ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ)) (ρ₀ : Equiv.Perm (ClassVariant D DL DR C))
    (hoff : sites.Pairwise fun e e' => e.1 ≠ e'.1) (mW : ℕ) (hm : ∀ e ∈ sites, e.2.2.2 ≤ mW) (bW : ℕ)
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
    (hb₀ : (fibreDefs id (labelsRds 𝔚 K F x)).length ≤ bW) (hcount : shapeCount readersW dW ξS ≤ r)
    (hmem : ∀ c₀ : Fin dW, (([c₀], 0, []) : CoreValue readersW dW) ∈ shapeValues readersW dW ξS)
    (v : ℕ → Fin r) (hv : ∀ j < shapeCount readersW dW ξS, (v j : ℕ) = j)
    (htabLt : ∀ e ∈ coreWtKeys sites ρ₀, ∀ (col : Fin M.blocks) (K' : Fin (routeWordClasses X M hML hcol hrow).classes),
      tabIdx (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
        (Fintype.equivFin 𝔊) ((labelsFibreLenProgram 𝔚 K F).run x)
        (typedAddr e.2.2.1.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) e.2.2.1.1 e.2.2.1.2 e.2.1)) e.2.2.1.2 e.2.1 1 col K'
          < bW)
    (stripLen : CoreVisit.Of Wk → ℕ) (farIdx dualIdx : CoreVisit.Of Wk → ℕ → ℕ)
    (SP : CoreStripPlaces Wk Ev (Dom x) localL stripL leafL (routeWordClasses X M hML hcol hrow).classes carries
      (Kd.readP.run x) Kd.valsProgram.run (Kd.labR x) ξS posS stripLen farIdx dualIdx p₀)
    (hsite : ∀ w tv st' f g, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries p₀
      (w, tv, st') → w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .strip →
        ∃ jb, (w.row.off, w.row.ρ, jb, stripLen w) ∈ sites)
    (hdg : ∀ w tv st' f g, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries p₀
      (w, tv, st') → w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .strip → ∀ z, Dom x z →
        (dg w z ↔ ∀ k < stripLen w, stripCode Wk w (farIdx w k) z = stripCode Wk w (dualIdx w k) z))
    (hokR : ∀ ρ c, ok ρ c ↔ (𝔗).Reached M ρ c)
    (hword : ∀ w tv st' f g, CoreReachedAt Wk Ev leafL (routeWordClasses X M hML hcol hrow).classes carries p₀
      (w, tv, st') → w.row.node = .comp f g → coreKind localL stripL leafL (.comp f g) = .strip →
      ∀ jb, (w.row.off, w.row.ρ, jb, stripLen w) ∈ sites → jb.1 < (PP.run x).length ∧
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
  rw [← hKd] at hpre identO htabLt hb₀ ⊢
  refine coreSegWordTables_of_sites (routeWordClasses X M hML hcol hrow) 𝔚 F Kd Dom x Wk Ev ok localL stripL leafL
    carries ξS _ posS (fun jb ρ t =>
      match coreWtSplit (nb := M.blocks) (nC := (routeWordClasses X M hML hcol hrow).classes) t with
      | some (col, K') => tabIdx (routeWordClasses X M hML hcol hrow)
          (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊)
          ((labelsFibreLenProgram 𝔚 Kd.segment F).run x)
          (typedAddr jb.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) jb.1 jb.2 ρ)) jb.2 ρ 1 col K'
      | none => 0) oc Lb idIdx p₀ identLt identO
    colMap dg sites ρ₀ hoff mW hm bW hpre hLb (List.prefix_append_of_prefix (List.prefix_append _ _)) hb₀ hcount hmem
    v hv ?_ stripLen farIdx dualIdx SP hsite hdg ?_ hcov
  · intro e he t _
    split
    · exact htabLt e he _ _
    · have h2 : 2 ≤ (fibreDefs id (labelsRds 𝔚 Kd.segment F x)).length := by
        rw [length_fibreDefs]; omega
      omega
  · intro w tv st' f g hw hc hk jb hjb col K' z
    obtain ⟨hj, hTN, hSL, hSS, hmap, hlift⟩ := hword w tv st' f g hw hc hk jb hjb
    simp only [coreWtSplit_tOf]
    rw [routeCoreWt_rel_tab X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP
      hrS hrG dflt e₀ ps hE Kd.segment F Dom hst hcutsP hb x hpvΓ rest jb w.row.ρ _ hj hTN hSL hSS (colMap w) hmap hlift
      col K' z, hokR]

end Route

end SymPlGH.Record.Direct
