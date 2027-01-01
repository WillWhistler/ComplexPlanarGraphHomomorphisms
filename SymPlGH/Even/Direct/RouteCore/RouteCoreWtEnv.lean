module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreWt
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtTabP
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The tables of the segment of the word tables at the route as a program

Theorem 14.1 and Lemma 14.36, read at the datum of the typed names of the route.

At the route, the program of the index of the word table of a key (`coreWtTabProgram`, read with the table of the
permutations of the words of the nodes, the start of the word tables and the numbers of the keys of a node) computes,
at every table `t = col · nC + K`, the word table of the typed program at the key `stripNodeKey jb ρ`
(`routeCoreWtTabP_run`), so the segment run by the program is the segment of `routeCoreSegWordTables`
(`routeCoreWtDefs_eq`).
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


/-- **The program of the index of a word table computes the word table of the typed program at the key of the
subdivision** (Lemma 14.36): at a table `t` below the number of the tables, the index of the word table at the key
`stripNodeKey jb ρ`, the column and the class of `t`. -/
theorem routeCoreWtTabP_run {E : Type} {eE : BitEncoding E} (ctxP : Program E Ctx eE bits) (x : Ctx) (e : E)
    (hctx : ctxP.run e = x) (a : ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ) (t : ℕ)
    (ht : t < M.blocks * (routeWordClasses X M hML hcol hrow).classes) :
    (coreWtTabProgram ctxP (routeWordWPT X PP) (labelsFibreLenProgram 𝔚 K F)
        (tabWidth (routeWordClasses X M hML hcol hrow) (Fintype.card (Equiv.Perm (ClassVariant D DL DR C)))
          (Fintype.card 𝔊))
        (coreWtKeyTab (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
          (Fintype.equivFin 𝔊) 1)).run (t, (a, e)) =
      match coreWtSplit (nb := M.blocks) (nC := (routeWordClasses X M hML hcol hrow).classes) t with
      | some (col, K') => tabIdx (routeWordClasses X M hML hcol hrow)
          (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊)
          ((labelsFibreLenProgram 𝔚 K F).run x)
          (typedAddr a.2.2.1.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) a.2.2.1.1 a.2.2.1.2 a.2.1)) a.2.2.1.2 a.2.1 1
          col K'
      | none => 0 := by
  obtain ⟨col, K', rfl⟩ : ∃ (col : Fin M.blocks) (K' : Fin (routeWordClasses X M hML hcol hrow).classes),
      t = coreWtTOf col K' := by
    refine ⟨(finProdFinEquiv.symm ⟨t, ht⟩).1, (finProdFinEquiv.symm ⟨t, ht⟩).2, ?_⟩
    have e := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (⟨t, ht⟩ : Fin (M.blocks * _)))
    simp only [finProdFinEquiv_apply_val] at e
    unfold coreWtTOf
    rw [Nat.mul_comm]
    omega
  rw [coreWtSplit_tOf, coreWtTabProgram_run, coreWtKeyTab_tOf, hctx, routeWordWPT_getD]
  simp only
  unfold tabIdx typedAddr stripLift
  ring

/-- **The segment run by the program is the segment of the word tables of the route**: the tables agree below the
number of the tables. -/
theorem routeCoreWtDefs_eq {E : Type} {eE : BitEncoding E} (ctxP : Program E Ctx eE bits) (x : Ctx) (e : E)
    (hctx : ctxP.run e = x) (mW cnt : ℕ) (mOf : ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ → ℕ)
    (bF bG : ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ → ℕ → ℕ)
    (keys : List (ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ)) (s : ℕ) :
    coreWtDefs (r := r) mW cnt (M.blocks * (routeWordClasses X M hML hcol hrow).classes) mOf bF bG
        (fun a t => (coreWtTabProgram ctxP (routeWordWPT X PP) (labelsFibreLenProgram 𝔚 K F)
          (tabWidth (routeWordClasses X M hML hcol hrow) (Fintype.card (Equiv.Perm (ClassVariant D DL DR C)))
            (Fintype.card 𝔊))
          (coreWtKeyTab (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
            (Fintype.equivFin 𝔊) 1)).run (t, (a, e))) keys s =
      coreWtDefs (r := r) mW cnt (M.blocks * (routeWordClasses X M hML hcol hrow).classes) mOf bF bG
        (fun e' t => match coreWtSplit (nb := M.blocks) (nC := (routeWordClasses X M hML hcol hrow).classes) t with
          | some (col, K') => tabIdx (routeWordClasses X M hML hcol hrow)
              (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊)
              ((labelsFibreLenProgram 𝔚 K F).run x)
              (typedAddr e'.2.2.1.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) e'.2.2.1.1 e'.2.2.1.2 e'.2.1)) e'.2.2.1.2
              e'.2.1 1 col K'
          | none => 0) keys s :=
  coreWtDefs_congr_tab _ _ _ _ _ _ _ _ (fun a t ht => routeCoreWtTabP_run X M hML hcol hrow arity stP cutsP NTP KDP S
    st mk letterCup PP MKP WP hpos₀ hMK hWP hrS hrG dflt K F ctxP x e hctx a t ht) keys s

end Route

end SymPlGH.Record.Direct
