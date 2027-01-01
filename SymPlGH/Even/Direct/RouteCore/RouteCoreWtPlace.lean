module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreWtEnv
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtPlace
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The segment of the word tables of the island cores placed in the further definitions at the route

Theorem 14.1 and Lemma 14.36, with Lemma 12.4.

The further definitions after the fibres of the readings of the labels are the word tables of the route, then parts
`S`, then the segment of the word tables of the island cores run by its program at the keys of all the cores, then
parts `T`. The segment is placed at its start, and the part at the keys of one core after the keys of the earlier
cores, with the first fibres of the readings at the places of the letters and the word tables of the typed program
(`routeCoreWt_placed`, `routeCoreWt_placed_core`); it ends within the definitions (`routeCoreWt_end_le`), starts after
the fibres of the readings (`routeCoreWt_fibres_le`), and every table of a key at a node of the program is a word table
of the route (`routeCoreWt_tab_lt`, `routeCoreWt_tab_preserved`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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


without_info_trees
open scoped Notation.𝔗

without_info_trees
open scoped Notation.𝔏

without_info_trees
open scoped Notation.𝔘

without_info_trees
open scoped Notation.𝔛

without_info_trees
open scoped Notation.𝔞

without_info_trees
open scoped Notation.𝔊

without_info_trees
open scoped Notation.𝔎

without_info_trees
open scoped Notation.𝔱

without_info_trees
open scoped Notation.𝔙

without_info_trees
open scoped Notation.𝔴

without_info_trees
open scoped Notation.𝔠

without_info_trees
open scoped Notation.𝔚

without_info_trees
open scoped Notation.𝔭_routeCore

without_info_trees
open scoped Notation.𝔡

without_info_trees
open scoped Notation.𝔇_routeCore

without_info_trees
variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (M : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)))
  (hML : M.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X (routeTyping X))))
  (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c)
  (hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)
  {Ctx : Type} {bits : BitEncoding Ctx} (arity : Ctx → ℕ) (stP : Program Ctx MacroState bits macroStateBits)
  (cutsP : Program Ctx (List (ℕ × ℕ)) bits (listBitEncoding (prodBitEncoding NB NB)))
  {b : ℕ} (NTP : CompileProg.NodeTablePrograms (routeTableSide X).NT b)
  (KDP : Program Ctx (List (Fin ((routeTDatum X).letters + 1))) bits (kindListBits (routeTDatum X).letters))
  (S : Ctx → SharedPositions 𝔘)
  (st : Ctx → MacroState) (mk : Ctx → StartMarks)
  (letterCup : ∀ a : Letter, OExpr (𝔘).signature [] [(𝔛).letterOf a, (𝔛).letterOf (dualLetter a)])
  (PP : Program Ctx DecoProgram bits decoProgramBits)
  (MKP : Program Ctx (List ((ℕ × ℕ) × ℕ)) bits (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
  (WP : Program Ctx (List GroupWordNode) bits (listBitEncoding EvenProg.gwBits))
  (hpos₀ : ∀ a, 0 < (𝔘).readerCount a) (hMK : ∀ x, MKP.run x = (mk x).1)
  (hWP : ∀ x, WP.run x = (S x).words)
  {r : ℕ} (hrS : Fintype.card (Σ a : Fin (routeTDatum X).letters, Fin ((routeTDatum X).readerCount a)) ≤ r)
  [Fintype 𝔊] (hrG : Fintype.card 𝔊 ≤ r) (dflt : Fin r)
  (e₀ : Ctx → OExpr (𝔘).signature [] []) (ps : Ctx → List ℕ)
  (hE : ∀ x, CExpr.expandVars 𝔛 (𝔴 x) (𝔠 x) = some (⟨[], [], e₀ x⟩, ps x))
  (K F : LabelSegment bits (routeTDatum X).slotWidth r arity)
  (Dom : (x : Ctx) → (Fin (arity x) → Fin (routeTDatum X).slotWidth) → Prop)
  {E : Type} {eE : BitEncoding E} (ctxP : Program E Ctx eE bits) {Xc : Type} {eX : BitEncoding Xc}
  (coresP : Program E (List Xc) eE (listBitEncoding eX))
  (sitesP : Program (Xc × E) (List (ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ))
    (prodBitEncoding eX eE) (listBitEncoding (stripSiteBits (prodBitEncoding NB BB))))
  {δ : Type} {eδ : BitEncoding δ} (descsP : Program E (List δ) eE (listBitEncoding eδ))
  {Ξ : Type} [DecidableEq Ξ] (eΞ : BitEncoding Ξ) (ξS : Ξ)
  (readLP : Program Ctx (List (ℕ × ℕ × (Ξ × Option ℕ))) bits (listBitEncoding (stripDescBits eΞ)))
  (offAtP yoffP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (farP dualP : Program (E × (ℕ × ℕ)) ℕ (prodBitEncoding eE (prodBitEncoding NB NB)) NB)
  {Δ Θ : Type} {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ}
  (Kd : DescLabels bits (routeTDatum X).slotWidth r arity eΔ eΘ) (bP : Program E ℕ eE NB) (cnt : ℕ)

without_info_trees
set_option hygiene false in
/-- The segment of the word tables of the island cores as a program of the environment, at the route. -/
local notation "𝔓" => coreWtEnvProgram ctxP coresP sitesP (0, 1, (0, false), 0) descsP eΞ ξS readLP offAtP yoffP farP dualP
  Kd.segment.rdsProgram (secondFibreBaseProgram 𝔚) (routeWordWPT X PP) (labelsFibreLenProgram 𝔚 K F)
  (tabWidth (routeWordClasses X M hML hcol hrow) (Fintype.card (Equiv.Perm (ClassVariant D DL DR C)))
    (Fintype.card 𝔊))
  (coreWtKeyTab (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
    (Fintype.equivFin 𝔊) 1) bP cnt (M.blocks * (routeWordClasses X M hML hcol hrow).classes)

without_info_trees
set_option hygiene false in
/-- The places of the readings of the letters of a key at an environment and a context. -/
local notation "𝔰" e:max x:max => fun t k o => posS ξS (fun t => yoffP.run (e, t)) (fun t => offAtP.run (e, t))
  (fun t k => farP.run (e, (t, k))) (fun t k => dualP.run (e, (t, k))) (readLP.run x) t k o

without_info_trees
set_option hygiene false in
/-- The word tables of the keys at a context. -/
local notation "𝔱𝔟" x:max => fun (e' : ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ) (t : ℕ) =>
  match coreWtSplit (nb := M.blocks) (nC := (routeWordClasses X M hML hcol hrow).classes) t with
  | some (col, K') => tabIdx (routeWordClasses X M hML hcol hrow)
      (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C))) (Fintype.equivFin 𝔊)
      ((labelsFibreLenProgram 𝔚 K F).run x)
      (typedAddr e'.2.2.1.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) e'.2.2.1.1 e'.2.2.1.2 e'.2.1)) e'.2.2.1.2 e'.2.1 1
      col K'
  | none => 0

/-- **The segment run by its program is placed at its start** (Lemma 14.36): after the fibres of the readings of the
labels, the word tables of the route and the parts `S`, at the keys of all the cores, with the first fibres of the
readings at the places of the letters and the word tables of the typed program, when the letters of every key are at
most the readings. -/
theorem routeCoreWt_placed (x : Ctx) (e : E) (hctx : ctxP.run e = x) (Sd Td : FoldDefs r)
    (hm : ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run e, a.2.2.2 ≤ (descsP.run e).length)
    (hb : bP.run e = (fibreDefs id (labelsRds 𝔚 K F x)).length + (𝔇 x).length + Sd.length) :
    CoreWtPlaced (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ (Sd ++ (𝔓).run e ++ Td)) (descsP.run e).length cnt
      (M.blocks * (routeWordClasses X M hML hcol hrow).classes) (fun a => a.2.2.2)
      (coreWtBF 𝔚 Kd x (𝔰 e x) false) (coreWtBF 𝔚 Kd x (𝔰 e x) true) (𝔱𝔟 x)
      ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run e) (bP.run e) := by
  have h1 := coreWtEnvProgram_run_le ctxP coresP sitesP (0, 1, (0, false), 0) descsP eΞ ξS readLP offAtP yoffP farP dualP
    Kd.segment.rdsProgram (secondFibreBaseProgram 𝔚) (routeWordWPT X PP) (labelsFibreLenProgram 𝔚 K F)
    (tabWidth (routeWordClasses X M hML hcol hrow) (Fintype.card (Equiv.Perm (ClassVariant D DL DR C)))
      (Fintype.card 𝔊))
    (coreWtKeyTab (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
      (Fintype.equivFin 𝔊) 1) bP cnt (M.blocks * (routeWordClasses X M hML hcol hrow).classes) e hm
  rw [routeCoreWtDefs_eq X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS
    hrG dflt K F ctxP x e hctx] at h1
  subst hctx
  refine coreWtPlaced_of_eq _ _ _ _ _ _ _ (A := fibreDefs id (labelsRds 𝔚 K F (ctxP.run e)) ++ 𝔇 (ctxP.run e) ++ Sd)
    (B := Td) ?_ ?_
  · rw [h1]
    simp only [List.append_assoc]
    rfl
  · rw [hb, List.length_append, List.length_append]

/-- **The part of the segment at the keys of one core** is placed after the keys of the earlier cores, each core with
its sites and one key without letters at the lift `1`. -/
theorem routeCoreWt_placed_core (x : Ctx) (e : E) (hctx : ctxP.run e = x) (Sd Td : FoldDefs r)
    (hm : ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run e, a.2.2.2 ≤ (descsP.run e).length)
    (hb : bP.run e = (fibreDefs id (labelsRds 𝔚 K F x)).length + (𝔇 x).length + Sd.length)
    {i : ℕ} (hi : i < (coresP.run e).length) :
    CoreWtPlaced (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ (Sd ++ (𝔓).run e ++ Td)) (descsP.run e).length cnt
      (M.blocks * (routeWordClasses X M hML hcol hrow).classes) (fun a => a.2.2.2)
      (coreWtBF 𝔚 Kd x (𝔰 e x) false) (coreWtBF 𝔚 Kd x (𝔰 e x) true) (𝔱𝔟 x)
      (coreWtKeys (sitesP.run ((coresP.run e)[i], e)) 1)
      (bP.run e + (((coresP.run e).take i).flatMap fun c => sitesP.run (c, e) ++ [(0, 1, (0, false), 0)]).length *
        coreWtWidth (descsP.run e).length (M.blocks * (routeWordClasses X M hML hcol hrow).classes)) := by
  have h := routeCoreWt_placed X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP
    hrS hrG dflt e₀ ps hE K F ctxP coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP Kd bP cnt x e hctx Sd Td
    hm hb
  rw [coreWtKeysProgram_run] at h
  exact coreWtPlaced_core _ _ _ _ _ _ _ (fun c => sitesP.run (c, e) ++ [(0, 1, (0, false), 0)]) (coresP.run e) h hi

/-- **The tables of a key at a node of the program are word tables of the route** (Lemma 14.36): at a node of the
program, the index of the word table at the key of the subdivision lies in the word tables of the route. -/
theorem routeCoreWt_tab_lt (x : Ctx) (e' : ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ)
    (hjb : e'.2.2.1.1 < (PP.run x).length) (col : Fin M.blocks)
    (K' : Fin (routeWordClasses X M hML hcol hrow).classes) :
    tabIdx (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
        (Fintype.equivFin 𝔊) ((labelsFibreLenProgram 𝔚 K F).run x)
        (typedAddr e'.2.2.1.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) e'.2.2.1.1 e'.2.2.1.2 e'.2.1)) e'.2.2.1.2 e'.2.1 1
        col K' < (labelsFibreLenProgram 𝔚 K F).run x + (𝔇 x).length := by
  have h1 := tabIdx_lt (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
    (Fintype.equivFin 𝔊) ((labelsFibreLenProgram 𝔚 K F).run x)
    (typedAddr e'.2.2.1.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) e'.2.2.1.1 e'.2.2.1.2 e'.2.1)) e'.2.2.1.2 e'.2.1 1
    col K'
  have h2 := typedAddr_lt_length_deco 𝔗 (𝔛).letterOf
    (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) hjb
    (stripLift 𝔗 (𝔛).letterOf (PP.run x) e'.2.2.1.1 e'.2.2.1.2 e'.2.1)
  have h3 : (𝔇 x).length = (typedDecoProgram 𝔗 (𝔛).letterOf
      (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) (PP.run x)).length *
      tabWidth (routeWordClasses X M hML hcol hrow) (Fintype.card (Equiv.Perm (ClassVariant D DL DR C)))
        (Fintype.card 𝔊) := by
    simp only [routeWordTabsDefs, wordTabsDefs, length_tabDefs]
  have h4 : (typedAddr e'.2.2.1.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) e'.2.2.1.1 e'.2.2.1.2 e'.2.1) + 1) *
      tabWidth (routeWordClasses X M hML hcol hrow) (Fintype.card (Equiv.Perm (ClassVariant D DL DR C)))
        (Fintype.card 𝔊) ≤ (typedDecoProgram 𝔗 (𝔛).letterOf
      (routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)) (PP.run x)).length *
      tabWidth (routeWordClasses X M hML hcol hrow) (Fintype.card (Equiv.Perm (ClassVariant D DL DR C)))
        (Fintype.card 𝔊) := Nat.mul_le_mul_right _ h2
  omega

set_option maxHeartbeats 3000000 in
/-- **The relations of the word tables of the route are preserved** at every index among them, when they are at the
indices after the fibres of the readings. -/
theorem routeCoreWt_pres_of_range (x : Ctx) (rest : FoldDefs r) {op : Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth}
    (hpres : ∀ j < (𝔇 x).length, PreservesRelation op (FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x)
      (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest) ((labelsFibreLenProgram 𝔚 K F).run x + j)))
    (n : ℕ) (h₁ : (labelsFibreLenProgram 𝔚 K F).run x ≤ n) (h₂ : n < (labelsFibreLenProgram 𝔚 K F).run x + (𝔇 x).length) :
    PreservesRelation op (FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x)
      (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ rest) n) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₁
  exact hpres j (Nat.lt_of_add_lt_add_left h₂)

/-- **The tables of the keys lie before the segment** (Lemma 14.36): at a key at a node of the program, every table
is a word table of the route, before the start of the segment. -/
theorem routeCoreWt_tabOf_lt (x : Ctx) (e : E) (Sd : FoldDefs r)
    (hb : bP.run e = (fibreDefs id (labelsRds 𝔚 K F x)).length + (𝔇 x).length + Sd.length)
    (e' : ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ) (hjb : e'.2.2.1.1 < (PP.run x).length) (t : ℕ) :
    (𝔱𝔟 x) e' t < bP.run e := by
  have hL := length_fibreDefs_labels 𝔚 K F x
  have h2 : 2 ≤ (fibreDefs id (labelsRds 𝔚 K F x)).length := by
    rw [length_fibreDefs]; omega
  beta_reduce
  split
  · rename_i col K' _
    have := routeCoreWt_tab_lt X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP
      hrS hrG dflt e₀ ps hE K F x e' hjb col K'
    omega
  · omega

/-- **The tables of the keys of a core lie before its part of the segment** (the restricted `htabLt` of
`routeCoreSegWordTables`): at keys at nodes of the program, every word table of a key lies before any start after the
start of the segment. -/
theorem routeCoreWt_htabLt (x : Ctx) (e : E) (Sd : FoldDefs r)
    (hb : bP.run e = (fibreDefs id (labelsRds 𝔚 K F x)).length + (𝔇 x).length + Sd.length)
    (keys : List (ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ))
    (hjb : ∀ e' ∈ keys, e'.2.2.1.1 < (PP.run x).length) (k : ℕ) :
    ∀ e' ∈ keys, ∀ (col : Fin M.blocks) (K' : Fin (routeWordClasses X M hML hcol hrow).classes),
      tabIdx (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
        (Fintype.equivFin 𝔊) ((labelsFibreLenProgram 𝔚 K F).run x)
        (typedAddr e'.2.2.1.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) e'.2.2.1.1 e'.2.2.1.2 e'.2.1)) e'.2.2.1.2 e'.2.1 1
        col K' < bP.run e + k := by
  intro e' he' col K'
  have h := routeCoreWt_tab_lt X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP
    hrS hrG dflt e₀ ps hE K F x e' (hjb e' he') col K'
  have hL := length_fibreDefs_labels 𝔚 K F x
  omega

/-- A table below the number of the tables is the table of a column and a class. -/
theorem exists_coreWtTOf {nb nC t : ℕ} (ht : t < nb * nC) : ∃ (col : Fin nb) (K' : Fin nC), t = coreWtTOf col K' := by
  refine ⟨(finProdFinEquiv.symm ⟨t, ht⟩).1, (finProdFinEquiv.symm ⟨t, ht⟩).2, ?_⟩
  have e := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (⟨t, ht⟩ : Fin (nb * nC)))
  simp only [finProdFinEquiv_apply_val] at e
  unfold coreWtTOf
  rw [Nat.mul_comm]
  omega

/-- **The tables of a key at a node of the program are among the word tables of the route.** -/
theorem routeCoreWt_tabOf_mem (x : Ctx) (e' : ℕ × Equiv.Perm (ClassVariant D DL DR C) × (ℕ × Bool) × ℕ)
    (hjb : e'.2.2.1.1 < (PP.run x).length) (t : ℕ) (ht : t < M.blocks * (routeWordClasses X M hML hcol hrow).classes) :
    (labelsFibreLenProgram 𝔚 K F).run x ≤ (𝔱𝔟 x) e' t ∧ (𝔱𝔟 x) e' t < (labelsFibreLenProgram 𝔚 K F).run x + (𝔇 x).length := by
  obtain ⟨col, K', rfl⟩ := exists_coreWtTOf ht
  have h := routeCoreWt_tab_lt X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP
    hrS hrG dflt e₀ ps hE K F x e' hjb col K'
  have hle := le_tabIdx (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
    (Fintype.equivFin 𝔊) ((labelsFibreLenProgram 𝔚 K F).run x)
    (typedAddr e'.2.2.1.1 (stripLift 𝔗 (𝔛).letterOf (PP.run x) e'.2.2.1.1 e'.2.2.1.2 e'.2.1)) e'.2.2.1.2 e'.2.1 1
    col K'
  beta_reduce
  rw [coreWtSplit_tOf]
  exact ⟨(Nat.le_add_right _ _).trans hle, h⟩

set_option maxHeartbeats 6000000 in
/-- **The segment run by its program has the facts of the fold** (Lemmas 12.4 and 14.36): when the domain is
preserved, the keys are at nodes of the program, the first fibres of the readings of the letters lie before the
segment, the agreements of the letters are preserved and the word tables of the route are preserved. -/
theorem routeCoreWt_preFacts (x : Ctx) (e : E) (hctx : ctxP.run e = x) (Sd Td : FoldDefs r)
    {op : Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth → Fin (routeTDatum X).slotWidth →
      Fin (routeTDatum X).slotWidth} (hdom : PreservesRelation op (Dom x))
    (hm : ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run e, a.2.2.2 ≤ (descsP.run e).length)
    (hb : bP.run e = (fibreDefs id (labelsRds 𝔚 K F x)).length + (𝔇 x).length + Sd.length)
    (hjb : ∀ a ∈ (coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run e, a.2.2.1.1 < (PP.run x).length)
    (hbF : ∀ i (hi : i < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run e).length),
      ∀ k < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run e)[i].2.2.2, ∀ j < cnt,
        coreWtBF 𝔚 Kd x (𝔰 e x) false ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run e)[i] k + j <
            bP.run e ∧
          coreWtBF 𝔚 Kd x (𝔰 e x) true ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run e)[i] k + j <
            bP.run e)
    (hclEq : ∀ i (hi : i < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run e).length),
      ∀ k < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run e)[i].2.2.2,
        PreservesRelation op (FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x)
          (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ (Sd ++ (𝔓).run e ++ Td))
          (bP.run e + i * coreWtWidth (descsP.run e).length (M.blocks * (routeWordClasses X M hML hcol hrow).classes) +
            k)))
    (hpres : ∀ j < (𝔇 x).length, PreservesRelation op (FoldRel (Dom x) (fun _ _ => False) (labelsLab 𝔚 K F x)
      (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ (Sd ++ (𝔓).run e ++ Td)) ((labelsFibreLenProgram 𝔚 K F).run x + j))) :
    PreFacts op (Dom x) (labelsLab 𝔚 K F x) (fibreDefs id (labelsRds 𝔚 K F x) ++ 𝔇 x ++ (Sd ++ (𝔓).run e ++ Td))
      (bP.run e) ((𝔓).run e) := by
  have hpl := routeCoreWt_placed X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK
    hWP hrS hrG dflt e₀ ps hE K F ctxP coresP sitesP descsP eΞ ξS readLP offAtP yoffP farP dualP Kd bP cnt x e hctx
    Sd Td hm hb
  have h1 := coreWtEnvProgram_run_le ctxP coresP sitesP (0, 1, (0, false), 0) descsP eΞ ξS readLP offAtP yoffP farP dualP
    Kd.segment.rdsProgram (secondFibreBaseProgram 𝔚) (routeWordWPT X PP) (labelsFibreLenProgram 𝔚 K F)
    (tabWidth (routeWordClasses X M hML hcol hrow) (Fintype.card (Equiv.Perm (ClassVariant D DL DR C)))
      (Fintype.card 𝔊))
    (coreWtKeyTab (routeWordClasses X M hML hcol hrow) (Fintype.equivFin (Equiv.Perm (ClassVariant D DL DR C)))
      (Fintype.equivFin 𝔊) 1) bP cnt (M.blocks * (routeWordClasses X M hML hcol hrow).classes) e hm
  rw [routeCoreWtDefs_eq X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS
    hrG dflt K F ctxP x e hctx] at h1
  have hgoal : (𝔓).run e = coreWtDefs (r := r) (descsP.run e).length cnt
      (M.blocks * (routeWordClasses X M hML hcol hrow).classes) (fun a => a.2.2.2)
      (coreWtBF 𝔚 Kd x (𝔰 e x) false) (coreWtBF 𝔚 Kd x (𝔰 e x) true) (𝔱𝔟 x)
      ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run e) (bP.run e) := by
    rw [h1]
    subst hctx
    rfl
  have key : ∀ i (hi : i < ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run e).length),
      ((coreWtKeysProgram coresP sitesP (0, 1, (0, false), 0)).run e)[i].2.2.1.1 < (PP.run x).length :=
    fun i hi => hjb _ (List.getElem_mem hi)
  have hP := preFacts_coreWtDefs op hpl hdom (fun i hi => hm _ (List.getElem_mem hi)) hbF
    (fun i hi t _ => routeCoreWt_tabOf_lt X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀
      hMK hWP hrS hrG dflt e₀ ps hE K F bP x e Sd hb _ (key i hi) t) hclEq (fun i hi t ht =>
      routeCoreWt_pres_of_range X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP
        hrS hrG dflt e₀ ps hE K F Dom x _ hpres _
        (routeCoreWt_tabOf_mem X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS
          hrG dflt e₀ ps hE K F x _ (key i hi) t ht).1
        (routeCoreWt_tabOf_mem X M hML hcol hrow arity stP cutsP NTP KDP S st mk letterCup PP MKP WP hpos₀ hMK hWP hrS
          hrG dflt e₀ ps hE K F x _ (key i hi) t ht).2)
  rwa [← hgoal] at hP

end Route

end SymPlGH.Record.Direct
