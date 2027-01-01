module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreWtTab
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtSites
public import SymPlGH.Evaluation.Odd.Record.Core.CoreOutputClassesRoute
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The output classes at the outer identities of an island core at the route

Lemma 14.36 (the word tables of the typed program, keyed by the members of
the subgroup of the text), Lemma 14.32, read at the datum of the typed names of the route (Section 14).

At an outer identity of a word subdivision the output classes are read off the strip value of its word subdivision.
The outer identities read its two runs, keyed by the node `jbOf off` at their word offset (the node of the strip value,
in the orientation `true` at the left outer identity and `false` at the right one). At the left outer identity the
index `routeCoreIdIdx` is the union `uI off` of the fibres of the top label of the second arm on the tables at its
members (the decoration clause); at the right one it is the word table of the typed program at the typed address of
the copy of the node at the lift `stripLift`, the right lift and the member `1`, as at a word subdivision. When the lift
of the copy types the node, the reference to the copy carries every column as the selected output word of the
identity does, and the left lift of the node is the lift of the output classes, the relation of the fold at that index
is the output class of the identity (`routeCoreIdent_O`, from `routeCoreWt_rel_tab`). The output class of a visit at
an identity is the output class of its node (`coreOutCls_identity`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

section Identity

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws} {n : ℕ} {H : Type}
  [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {S : CouponSignature n} {d N q : ℕ} (VC : WordClasses T M)
  (Wk : CoreWalk R S H d (T.moveSel readers hreaders) (Fin N → Fin q)) (D : (Fin N → Fin q) → Prop)
  (localL stripL leafL : ℕ → Bool)

/-- A node of the identity kind is an identity. -/
theorem coreKind_eq_ident {c : CExpr S} (h : coreKind localL stripL leafL c = .ident) : ∃ jb, c = .identity jb := by
  unfold coreKind at h
  split at h <;> first | exact ⟨_, rfl⟩ | (split_ifs at h) | cases h

end Identity

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open SymPlGH.Record.Direct.CompileProg (NB BB nameLetterProgram)
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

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

/-- **The index of the output classes at an outer identity** (Lemma 14.36): at an identity at the word offset `off`
read in the orientation `true` (a left outer identity), the union `uI off` of the fibres of the top label of the
second arm on the tables at its members (the decoration clause); otherwise the word table of the typed program at
the key of the node `jbOf off` read by its word subdivision (the node of the strip value of the parent word
subdivision, read at the right outer identity in the orientation `false`), at the lift `stripLift` of the right
lift, the orientation of the key and the member `1`; `0` at every other node. -/
def routeCoreIdIdx (x : Ctx) (jbOf : ℕ → ℕ × Bool)
    (uI : ℕ → Fin M.blocks → Fin (routeWordClasses X M hML hcol hrow).classes → ℕ) : CExpr (𝔘).signature → ℕ →
    Equiv.Perm (ClassVariant D DL DR C) → Equiv.Perm (ClassVariant D DL DR C) → Fin M.blocks →
    Fin (routeWordClasses X M hML hcol hrow).classes → ℕ
  | .identity _, off, ρ, _, col, K' => if (jbOf off).2 then uI off col K' else
      tabIdx (routeWordClasses X M hML hcol hrow)
        (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊) ((labelsFibreLenProgram 𝔚 K F).run x)
        (typedAddr (jbOf off).1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) (jbOf off).1 (jbOf off).2 ρ)) (jbOf off).2 ρ 1
        col K'
  | _, _, _, _, _, _ => 0

/-- **The output classes at the outer identities are the relations at `routeCoreIdIdx`** (Lemma 14.36): at every
identity reached by the walk of a core whose key `jk = jbOf off` at its word offset `off` is read in the orientation
`true`, when its output classes are the relation of the union `uI off`; at every other reached identity, where `jk`
is a node of the program whose copy at the lift types it and whose letters are lines fitting the start sorts, whose
reference carries the columns as `cm` does on the domain and whose left lift is `ρI`, when the output classes `oc`
of the identity are the columns reached at the right lift carried by `cm` into the classes at `ρI`. -/
theorem routeCoreIdent_O (hst : ∀ x, stP.run x = st x) (hcutsP : ∀ x, cutsP.run x = routeCutsOf X (st x)) (hb : 1 ≤ b)
    (x : Ctx)
    (hpvΓ : ∀ z h, Dom x z → 𝔭 x z h ∈ routeWordGroup X M st e₀ ps hE x) (rest : FoldDefs r)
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
      (w, tv, st') → w.row.node = .identity jb → (jbOf w.row.off).2 = true → ∀ col K' z,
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
          (routeCoreIdIdx X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG
            dflt K F x jbOf uI w.row.node w.row.off w.row.ρ w.s col K') z := by
  intro w tv st' hR hk col K' z
  obtain ⟨jb, hn⟩ := coreKind_eq_ident _ _ _ hk
  by_cases hL : (jbOf w.row.off).2 = true
  · rw [hleft w tv st' jb hR hn hL col K' z, hn]
    dsimp only [routeCoreIdIdx]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hL)]
  have hF : (jbOf w.row.off).2 = false := by simpa using hL
  obtain ⟨hj, hTN, hSL, hSS, hmap, hlift⟩ := hident w tv st' jb hR hn hF _ rfl
  rw [hoc w tv st' jb hR hn hF col K' z, hn]
  dsimp only [routeCoreIdIdx]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hF]; decide))]
  rw [routeCoreWt_rel_tab X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS
    hrG dflt e₀ ps hE K F Dom hst hcutsP hb x hpvΓ rest (jbOf w.row.off) w.row.ρ (ρI w) hj hTN hSL hSS (cm w) hmap
    hlift col K' z]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₂, h₁, h₂, h₃⟩
  · rintro ⟨-, h₁, h₂, h₃⟩
    exact ⟨h₁, h₂, h₃⟩

end Route

end SymPlGH.Record.Direct
