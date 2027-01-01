module

public import SymPlGH.Paper.Section14FamilyExpansion
public import SymPlGH.Paper.Section14PlusWalkLayout
public import SymPlGH.Paper.Section14MovingNamesRun
public import SymPlGH.Paper.Section14PlusSupportFold

/-!
# The domain of the fold over the discs of the expansion `D⁺`, with its frame (Lemmas 12.9, 14.36 and 14.54)

The fold of Lemma 12.9 over the discs of `D⁺` that proves Lemma 14.36 runs on the domain `Inv` of the closed text of
the expansion (`plusWalkD`, `plusInv`: the occurrence blocks the slot blocks of the permitted lists of their coupons at
the classes of their nodes, moved by the twists of the occurrences, the readers the slots of their sorts), read on the
positions of the variables of the text at the lifts.

* `plusDiscArity`, `plusDiscDom`: the arity of the table `F` and the domain `Inv` at a family of closed texts;
* `plusDiscDom_preserved`: **(ML1)**, the domain is preserved by every Mal'tsev operation preserving the supports of the
  family of the labelled frame (`PlusFamilyOp`);
* `plusDiscDomP`, `plusDiscDomP_for`: the frame program of the domain of the text after a program of the tokens of the
  text and its word program prints a witness frame of the domain at every context;
* `plusDiscDom_closed`, `plusDiscDom_frameProgram`: at the closed records of the run of Lemma 14.23, the domain is
  preserved, and one program on the inputs prints a witness frame of it (`lemma_14_54_frameProgram`);
* `plusTextDom`, `plusFoldDom`, `plusFoldDom_preserved`, `plusFoldDomP`, `plusFoldDomP_for`, `plusFoldDom_supp`: the
  domain at every input, on the tuples of its table (`plusFoldArity`): `Inv` at the closed text of the input
  (`plusFoldText`), the empty tuple of arity `0` without one, with its frame program chosen on the outcome of the run,
  and the support of the table `plusFoldTable` inside it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Record (RecordFrameCode RecordFrameFor recordFrameCodeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The matrices of the coupons of the untyped datum. -/
local notation "𝐌𝐀" => routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)

variable {X R ex}

/-! ## The domain of the fold over the discs at a family of closed texts -/

section Texts

variable {Context : Type} (bits : BitEncoding Context) (words : List GroupWordNode)
  (ws : Context → WordProgram) (c : Context → CExpr (plusRD X R ex).signature)
  (e : Context → OExpr (plusRD X R ex).signature [] []) (ps : Context → List ℕ)
  (hE : ∀ x, CExpr.expandVars (plusX X R ex) (ws x) (c x) = some (⟨[], [], e x⟩, ps x))

/-- **The arity of the table `F` at a context**: the positions of the variables of its closed text at the lifts. -/
abbrev plusDiscArity (x : Context) : ℕ :=
  ∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) (e x) (CExpr.selectOf (plusX X R ex) (ws x) (hE x)) j

/-- **The domain of the fold over the discs at a context** (Lemma 14.54 (ML1)): the set `Inv` of its closed text. -/
abbrev plusDiscDom (x : Context) :
    (Fin (plusDiscArity (ws := ws) (c := c) (e := e) (ps := ps) hE x) → Fin (plusTDatum X R ex).slotWidth) → Prop :=
  plusWalkD (le_refl _) (ws x) (hE x) words

/-- **The domain is preserved** (Lemma 14.54 (ML1)) by every Mal'tsev operation preserving the supports of the
family of the labelled frame of the expansion. -/
theorem plusDiscDom_preserved {op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
    Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth} (hmal : IsMalTsev op)
    (hfam : PlusFamilyOp X R ex (le_refl _) op) (x : Context) :
    PreservesRelation op (plusDiscDom (words := words) (ws := ws) (c := c) (e := e) (ps := ps) hE x) :=
  plusInv_preserved (le_refl _) _ _ (hE x) hmal hfam words

variable (op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
    Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = ((plusX X R ex).letterOf x).val)
  (ctP : Program Context (List CToken × WordProgram) bits tokensWordsBits)

/-- **The frame program of the domain** (Lemmas 12.9 and 14.54 (ML1)): the frame program of the domain of the text
(`textFrameP` at the lifted letters of `D⁺`) after the program `ctP` of the tokens of the text and its word program. -/
def plusDiscDomP : Program Context (RecordFrameCode (plusTDatum X R ex).slotWidth) bits
    (recordFrameCodeBits (plusTDatum X R ex).slotWidth) :=
  (textFrameP (plusTD_laws X R ex) (𝐓𝐋𝐔) (plusML X R ex) (plusX X R ex) letterP letter_run (le_refl _) (𝐌𝐀)
    (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ⟨0, plusTD_slotWidth_pos X R ex⟩ op).comp ctP

/-- **The frame program prints a witness frame of the domain at every context** (Lemmas 12.9 and 14.54 (ML1);
`plusInv_frameFor`), when `ctP` reads the tokens of the text and its word program, for every Mal'tsev operation
preserving the supports of the family of the labelled frame. -/
theorem plusDiscDomP_for (hmal : IsMalTsev op) (hfam : PlusFamilyOp X R ex (le_refl _) op)
    (hct : ∀ x, ctP.run x = ((c x).tokens, ws x)) (x : Context) :
    RecordFrameFor (plusDiscDom (words := words) (ws := ws) (c := c) (e := e) (ps := ps) hE x)
      ((plusDiscDomP bits op letterP letter_run ctP).run x) := by
  rw [plusDiscDomP, Program.comp_run, hct x]
  exact plusInv_frameFor (le_refl _) (plusX X R ex) (ws x) (hE x) letterP letter_run
    ⟨0, plusTD_slotWidth_pos X R ex⟩ hmal hfam words

end Texts

/-! ## The domain of the fold over the discs at the run -/

section Run

open SymPlGH.Paper.Decorations

variable (X) {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **The domain `Inv` is preserved at every closed record of the run** (Lemma 14.54 (ML1)), for every Mal'tsev
operation preserving the supports of the family of the labelled frame of the expansion. -/
theorem plusDiscDom_closed {q' : ℕ} (hq : (plusTDatum X (routeTyping X) (concExtra X)).slotWidth ≤ q')
    {op : Fin q' → Fin q' → Fin q' → Fin q'} (hmal : IsMalTsev op)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) hq op) (words : List GroupWordNode) (r : Record)
    {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
      some (⟨[], [], E⟩, ps)) :
    PreservesRelation op (plusInv hq (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words) :=
  plusInv_preserved hq _ _ hE hmal hfam words

/-- **The frame of the domain `Inv` is computed in polynomial time from the input** (Lemma 14.54 (ML1) and Lemma
12.9, the frame of the domain of the fold over the discs): one program on the inputs prints, at every input whose run
ends at a closed record `r`, a witness frame of `Inv` at the text of the expansion of `r` (`lemma_14_54_frameProgram`,
`plusInv_frameFor`), for every Mal'tsev operation preserving the supports of the family of the labelled frame. -/
theorem plusDiscDom_frameProgram (S : Section14Concrete X Cp) {q' : ℕ}
    (hq : (plusTDatum X (routeTyping X) (concExtra X)).slotWidth ≤ q') (op : Fin q' → Fin q' → Fin q' → Fin q')
    (hmal : IsMalTsev op) (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) hq op) (words : List GroupWordNode) :
    ∃ prog : Program (Input D) (RecordFrameCode q') (InputBits D) (recordFrameCodeBits q'),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ (E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []) (ps : List ℕ)
          (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
            some (⟨[], [], E⟩, ps)),
          RecordFrameFor (plusInv hq (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words)
            (prog.run x) := by
  obtain ⟨prog, hp⟩ := lemma_14_54_frameProgram X S hq op
  refine ⟨prog, fun x r root h E ps hE => ?_⟩
  rw [hp x r root h]
  exact plusInv_frameFor hq _ _ hE _ _ _ hmal hfam words

end Run

/-! ## The domain at every input -/

section Inputs

open SymPlGH.Paper.Decorations

variable (X) {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

/-- **The domain of a closed text** (Lemma 14.54 (ML1)): the set `Inv` of the closed text, and every tuple (the empty
one) without a closed text. -/
def plusTextDom (words : List GroupWordNode) :
    (o : Option (Σ r : Record, PlusClosedText X Cp r)) → (Fin (plusTextArity X o) → Fin 𝐝) → Prop
  | some ⟨r, t⟩ => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words
  | none => fun _ => True

/-- **The domain of the fold over the discs at an input** (Lemmas 14.36 and 14.54 (ML1)): the set `Inv` of the closed
text of the input (`plusFoldText`), on the tuples of its table `plusFoldTable`. -/
abbrev plusFoldDom (words : List GroupWordNode) (x : Input D) : (Fin (plusFoldArity X S x) → Fin 𝐝) → Prop :=
  plusTextDom X words (plusFoldText X S x)

/-- **The domain of a closed text is preserved** (Lemma 14.54 (ML1)) by every Mal'tsev operation preserving the
supports of the family of the labelled frame. -/
theorem plusTextDom_preserved {op : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝} (hmal : IsMalTsev op)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op) (words : List GroupWordNode) :
    ∀ o : Option (Σ r : Record, PlusClosedText X Cp r), PreservesRelation op (plusTextDom X words o)
  | none => fun _ _ _ _ _ _ => trivial
  | some ⟨_, t⟩ => plusInv_preserved (le_refl _) _ _ t.hE hmal hfam words

/-- **The domain is preserved at every input** (Lemma 14.54 (ML1); the field `domClosed` of the facts of the fold)
by every Mal'tsev operation preserving the supports of the family of the labelled frame. -/
theorem plusFoldDom_preserved {op : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝} (hmal : IsMalTsev op)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op) (words : List GroupWordNode) (x : Input D) :
    PreservesRelation op (plusFoldDom X S words x) :=
  plusTextDom_preserved X hmal hfam words _

/-- **The support of the table of a closed text lies in its domain** (Section 14.10, 'Permitted lists';
`plusLiftedTable_support_inv`). -/
theorem plusTextDom_supp (words : List GroupWordNode) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) (z : Fin (plusTextArity X o) → Fin 𝐝),
      plusTextTable X o z ≠ 0 → plusTextDom X words o z
  | none, _, _ => trivial
  | some ⟨r, t⟩, z, hz => plusLiftedTable_support_inv (runWs X Cp r) t.hE words z hz

/-- **The support of the table of an input lies in the domain** (Section 14.10, 'Permitted lists'). -/
theorem plusFoldDom_supp (words : List GroupWordNode) (x : Input D) (z : Fin (plusFoldArity X S x) → Fin 𝐝)
    (hz : plusFoldTable X S x z ≠ 0) : plusFoldDom X S words x z :=
  plusTextDom_supp X words _ z hz

/-- The frame of every tuple of arity `0`: no marker and the empty row. -/
theorem recordFrameFor_true_zero {d n : ℕ} (hn : n = 0) :
    RecordFrameFor (fun _ : Fin n → Fin d => True) ([], [[]]) := by
  subst hn
  refine ⟨rfl, fun row hr => by simp at hr; simp [hr], ⟨fun _ _ => trivial, fun t _ => ⟨t, by simp⟩, ?_⟩⟩
  intro i
  exact i.elim0

/-- **The frame program of the domain at the inputs** (Lemmas 12.9 and 14.54 (ML1)): the witness program of `Inv`
(`lemma_14_54_frameProgram`) when the run ends at a closed record, the frame of the empty tuple otherwise, chosen on the
outcome of the run. -/
def plusFoldDomP (op : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝) :
    Program (Input D) (RecordFrameCode 𝐝) (InputBits D) (recordFrameCodeBits 𝐝) :=
  (selectByBool (recordFrameCodeBits 𝐝)).comp
    (((optionIsSome (prodBitEncoding recordData natBitEncoding)).comp S.pieces.runOutcomeProgram.choose).fanout
      ((lemma_14_54_frameProgram X S (le_refl _) op).choose.fanout
        (constant (InputBits D) (recordFrameCodeBits 𝐝) ([], [[]]))))

/-- **The frame program prints a witness frame of the domain at every input** (Lemmas 12.9 and 14.54 (ML1); the
field `domFor` of the facts of the fold), for every Mal'tsev operation preserving the supports of the family of the
labelled frame. -/
theorem plusFoldDomP_for {op : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝} (hmal : IsMalTsev op)
    (hfam : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op) (words : List GroupWordNode) (x : Input D) :
    RecordFrameFor (plusFoldDom X S words x) ((plusFoldDomP X S op).run x) := by
  have hout := S.pieces.runOutcomeProgram.choose_spec x
  have hprog := (lemma_14_54_frameProgram X S (le_refl _) op).choose_spec
  rcases hs : (S.pieces.run x).outcome with _ | ⟨r, root⟩
  · have hrun : (plusFoldDomP X S op).run x = ([], [[]]) := by
      rw [plusFoldDomP, Program.comp_run, Program.fanout_run, Program.fanout_run, Program.comp_run, optionIsSome_run,
        hout, hs, constant_run, selectByBool_run]
      rfl
    have ht : plusFoldText X S x = none := by
      unfold plusFoldText
      rw [hs]
    rw [hrun]
    have key : ∀ o : Option (Σ r : Record, PlusClosedText X Cp r), o = none →
        RecordFrameFor (plusTextDom X words o) ([], [[]]) := by
      rintro o rfl
      exact recordFrameFor_true_zero rfl
    exact key _ ht
  · have hrun : (plusFoldDomP X S op).run x = (lemma_14_54_frameProgram X S (le_refl _) op).choose.run x := by
      rw [plusFoldDomP, Program.comp_run, Program.fanout_run, Program.fanout_run, Program.comp_run, optionIsSome_run,
        hout, hs, constant_run, selectByBool_run]
      rfl
    obtain ⟨E, ps, hE, -⟩ := lemma_14_54_concrete X S hs
    rw [hrun]
    have key : ∀ o : Option (Σ r : Record, PlusClosedText X Cp r), o = some ⟨r, ⟨E, ps, hE⟩⟩ →
        RecordFrameFor (plusTextDom X words o)
        ((lemma_14_54_frameProgram X S (le_refl _) op).choose.run x) := by
      rintro o rfl
      rw [hprog x r root hs]
      exact plusInv_frameFor (le_refl _) _ _ hE _ _ _ hmal hfam words
    exact key _ (plusFoldText_eq X S hs hE)

end Inputs

end SymPlGH.Paper.Section14Record
