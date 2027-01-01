module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootAssembly
public import SymPlGH.Paper.Section14RecordPlusEntryPrivHPTupleOpenData

/-!
# The data of a private entry of the kit along a change of the context (Lemma 14.37)

The data of a private entry of the kit at a tuple (`PrivTupKit`) and its root data (`PrivRootKit`) depend on the
context only through the expression with its decorated program, the base of the walk, the word program and the
expression at the input. So data at an input `x` give data at an input `x'` of another context whose programs read the
same values there (`PrivTupKit.recontext`, `PrivRootKit.recontext`). The data of premises whose type unfolds through
local definitions to `RouteEntryTupleOpenA` are read by `tuple_dataZ%`.
-/

@[expose] public section

namespace SymPlGH.Record.Direct

open Lean Elab Meta in
/-- `tuple_dataZ% O`: for `O` whose type unfolds, through definitions and local definitions, to
`RouteEntryTupleOpenA a₁ … aₙ`, the term `RouteEntryTupleOpenA.data a₁ … aₙ O`; the agreement of the types is checked
by the kernel. -/
elab "tuple_dataZ% " o:term:max : term => do
  let o ← Term.elabTerm o none
  Term.synthesizeSyntheticMVarsNoPostponing
  let o ← instantiateMVars o
  let mut ty ← instantiateMVars (← inferType o)
  while !ty.getAppFn.isConstOf ``RouteEntryTupleOpenA do
    match ty with
    | .letE _ _ v b _ => ty := (b.instantiate1 v).headBeta
    | .mdata _ b => ty := b
    | _ =>
      let some ty' ← unfoldDefinition? ty | throwError "tuple_dataZ%: the type is not `RouteEntryTupleOpenA`"
      ty := ty'.headBeta
  let .const _ us := ty.getAppFn | throwError "tuple_dataZ%: the type is not an application of a constant"
  let e := mkAppN (mkConst ``RouteEntryTupleOpenA.data us) (ty.getAppArgs.push o)
  let _ ← inferType e
  return e

end SymPlGH.Record.Direct

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.UnitEquation
  SymPlGH.Record SymPlGH.Core SymPlGH.Bridge SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits occKeyLBits slotLBits idColLetterBits TDBase tdBaseBits)
open scoped BigOperators


variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐑" => routeTyping X
local notation "𝐱" => kitExtra X B V
local notation "𝐭𝐛𝐥" => plusIslandTableI X B V
local notation "𝐫𝐚𝐢𝐥" => routeRail X
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

variable
    {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (plusTDatum X 𝐑 𝐱).signature u v)
  (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ)
  (val : ScalarLedger Γ k →* (routeLetters X).K.Kˣ)
  (hval : ∀ c ∈ plusEntryF X 𝐑 𝐱 Gx, ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c)
  {Ctx : Type} (cb : BitEncoding Ctx) (wsOf : Ctx → WordProgram) (cOf : Ctx → CExpr (plusRD X 𝐑 𝐱).signature)
  (exprDecoP : Program Ctx (CExpr (plusRD X 𝐑 𝐱).signature × DecoProgram) cb
    (prodBitEncoding compressBits decoProgramBits))
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum
    (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) 𝐫𝐚𝐢𝐥
    𝐭𝐛𝐥).letterOf x).val)





/-- The lift group. -/
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
/-- The typed datum of the expansion. -/
local notation "𝐑𝐓" => plusTDatum X 𝐑 𝐱
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐱)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐱).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The matrices of the coupons of the datum of the expansion. -/
local notation "𝐦𝐚𝐭" => routeMat (plusCore X 𝐑 𝐱) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
/-- The number of labels. -/
local notation "𝐝" => textLabelCount (plusTDatum X 𝐑 𝐱)
/-- The code of the lists by the labels. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X 𝐑 𝐱)
/-- The datum letters of the expansion are dual to their duals. -/
local notation "𝐡𝐝₀" => (plusCore X 𝐑 𝐱).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐗" => datumExpansionAt (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) 𝐫𝐚𝐢𝐥 𝐭𝐛𝐥
/-- The chosen tables. -/
local notation "𝐓𝐛" => plusTabsAt X 𝐑 𝐱 Gx val hval
/-- The chosen probe tables. -/
local notation "𝐏𝐭" => plusPtAt X 𝐑 𝐱 Gx val hval
/-- The chosen read tables. -/
local notation "𝐑𝐝" => plusRdAt X 𝐑 𝐱 Gx val hval
/-- The action of the twists on the slot permutations. -/
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
/-- The program of the domain of an entry. -/
local notation "𝐝𝐨𝐦" => plusDomP (𝐓𝐋𝐔) (datumExpansionAt (plusLo X 𝐑 𝐱) 𝐡𝐝₀ 𝐫𝐚𝐢𝐥 𝐭𝐛𝐥)
      letterP letter_run (𝐫𝐝) (𝐜𝐨𝐝𝐞)
  (fun k ρ => (𝐑𝐓).LiftNatural (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (𝐦𝐚𝐭)
    (plusTwist X 𝐑 𝐱) ρ k) exprDecoP

variable
  (islP : Program (WEnvL 𝐓𝐛 (plusGl X 𝐑) (plusRD X 𝐑 𝐱) 𝐇 𝐝 × (WFrame (LiftSt 𝐇 𝐑𝐓.Perms) (List (Tok 𝐑𝐓 × (𝐇 × 𝐇))) ×
      List (Tok 𝐑𝐓 × (𝐇 × 𝐇)))) (Fin (plusML X 𝐑 𝐱).blocks → 𝐓𝐛.Entry)
    (prodBitEncoding (wenvLBits 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱) 𝐇 𝐝)
      (prodBitEncoding (wgFrBits (liftStBits 𝐑𝐓 𝐇) (aToksBits 𝐑𝐓 𝐇)) (aToksBits 𝐑𝐓 𝐇)))
    (colBits 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k)))
  (tabOP : Program (WEnvL 𝐓𝐛 (plusGl X 𝐑) (plusRD X 𝐑 𝐱) 𝐇 𝐝 × WFrame (LiftSt 𝐇 𝐑𝐓.Perms) (List (Tok 𝐑𝐓 × (𝐇 × 𝐇))))
    (List (Tok 𝐑𝐓 × (𝐇 × 𝐇)))
    (prodBitEncoding (wenvLBits 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k) (plusGl X 𝐑) (plusRD X 𝐑 𝐱) 𝐇 𝐝)
      (wgFrBits (liftStBits 𝐑𝐓 𝐇) (aToksBits 𝐑𝐓 𝐇))) (aToksBits 𝐑𝐓 𝐇))
  (islandTokP : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (closeL localL : ℕ → Bool)


variable (s₀ : Σ a : Fin 𝐑𝐓.letters, Fin (𝐑𝐓.readerCount a)) (KT Cw ew : ℕ)
  (baseP : Program (Ctx × List (Fin 𝐝)) (TDBase 𝐓𝐛 (plusGl X 𝐑))
    (prodBitEncoding cb (listBitEncoding (finBitEncoding 𝐝))) (tdBaseBits 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k)
      (plusGl X 𝐑)))


variable {Ctx' : Type} (cb' : BitEncoding Ctx') (wsOf' : Ctx' → WordProgram)
  (cOf' : Ctx' → CExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature)
  (exprDecoP' : Program Ctx' (CExpr (plusRD X (routeTyping X) (kitExtra X B V)).signature × DecoProgram) cb'
    (prodBitEncoding compressBits decoProgramBits))
  (baseP' : Program (Ctx' × List (Fin (textLabelCount (plusTDatum X (routeTyping X) (kitExtra X B V)))))
    (TDBase (plusTabsAt X (routeTyping X) (kitExtra X B V) Gx val hval) (plusGl X (routeTyping X)))
    (prodBitEncoding cb' (listBitEncoding (finBitEncoding (textLabelCount (plusTDatum X (routeTyping X)
      (kitExtra X B V)))))) (tdBaseBits (plusTabsAt X (routeTyping X) (kitExtra X B V) Gx val hval)
      (EvenProg.scalarLedgerOps Γ k) (plusGl X (routeTyping X))))

attribute [local irreducible] plusCore plusTD

variable {X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokP closeL localL s₀ KT Cw ew
  baseP cb' wsOf' cOf' exprDecoP' baseP'}

/-- **The data of a private entry of the kit at a tuple along a change of the context**: data at `x` give data at
`x'` when the programs of the second context read at `x'` the expression with its decorated program, the base of the
walk, the word program and the expression read at `x`. -/
def PrivTupKit.recontext {x : Ctx} {x' : Ctx'} {ys : List (Fin 𝐝)}
    (Dt : PrivTupKit X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokP closeL
      localL s₀ KT Cw ew baseP x ys)
    (hed : exprDecoP'.run x' = exprDecoP.run x) (hb : baseP'.run (x', ys) = baseP.run (x, ys))
    (hws : wsOf' x' = wsOf x) (hc : cOf' x' = cOf x) :
    PrivTupKit X B V Gx Γ k val hval cb' wsOf' cOf' exprDecoP' letterP letter_run islP tabOP islandTokP closeL
      localL s₀ KT Cw ew baseP' x' ys :=
  { Dt with
    henv := by rw [plusEnvInP_run, hed, hb, ← plusEnvInP_run]; exact Dt.henv
    hexp := by rw [hws, hc]; exact Dt.hexp }

/-- **The root data of a private entry of the kit along a change of the context.** -/
theorem PrivRootKit.recontext {x : Ctx} {x' : Ctx'} {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ}
    {z : Fin ps.length → Fin 𝐝}
    (Dt : PrivTupKit X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokP closeL
      localL s₀ KT Cw ew baseP x (List.ofFn z))
    (hed : exprDecoP'.run x' = exprDecoP.run x) (hb : baseP'.run (x', List.ofFn z) = baseP.run (x, List.ofFn z))
    (hws : wsOf' x' = wsOf x) (hc : cOf' x' = cOf x)
    (Dr : PrivRootKit X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokP closeL
      localL s₀ KT Cw ew baseP x (E := E) z Dt) :
    PrivRootKit X B V Gx Γ k val hval cb' wsOf' cOf' exprDecoP' letterP letter_run islP tabOP islandTokP closeL
      localL s₀ KT Cw ew baseP' x' (E := E) z (Dt.recontext hed hb hws hc) :=
  { Dr with inputs := ⟨Dr.inputs.hflIn⟩ }


/-- **The base program pulled back along a program of the contexts.** -/
def privPullBase (p : Program Ctx' Ctx cb' cb) :
    Program (Ctx' × List (Fin 𝐝)) (TDBase 𝐓𝐛 (plusGl X 𝐑))
      (prodBitEncoding cb' (listBitEncoding (finBitEncoding 𝐝))) (tdBaseBits 𝐓𝐛 (EvenProg.scalarLedgerOps Γ k)
        (plusGl X 𝐑)) :=
  baseP.comp ((p.comp (projectFirst cb' (listBitEncoding (finBitEncoding 𝐝)))).fanout
    (projectSecond cb' (listBitEncoding (finBitEncoding 𝐝))))

theorem privPullBase_run (p : Program Ctx' Ctx cb' cb) {x : Ctx} {x' : Ctx'} (hp : p.run x' = x)
    (ys : List (Fin 𝐝)) : (privPullBase (baseP := baseP) p).run (x', ys) = baseP.run (x, ys) := by
  simp only [privPullBase, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, hp]

/-- **The data of a private entry of the kit pulled back along a program of the contexts**: `recontext` at the base
program pulled back along a program reading `x` at `x'`. -/
def PrivTupKit.pull {x : Ctx} {x' : Ctx'} {ys : List (Fin 𝐝)}
    (Dt : PrivTupKit X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokP closeL
      localL s₀ KT Cw ew baseP x ys)
    (p : Program Ctx' Ctx cb' cb) (hp : p.run x' = x)
    (hed : exprDecoP'.run x' = exprDecoP.run x) (hws : wsOf' x' = wsOf x) (hc : cOf' x' = cOf x) :
    PrivTupKit X B V Gx Γ k val hval cb' wsOf' cOf' exprDecoP' letterP letter_run islP tabOP islandTokP closeL
      localL s₀ KT Cw ew (privPullBase (baseP := baseP) p) x' ys :=
  Dt.recontext hed (privPullBase_run (baseP := baseP) p hp ys) hws hc

/-- **The root data of a private entry of the kit pulled back along a program of the contexts.** -/
theorem PrivRootKit.pull {x : Ctx} {x' : Ctx'} {E : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ}
    {z : Fin ps.length → Fin 𝐝}
    (Dt : PrivTupKit X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokP closeL
      localL s₀ KT Cw ew baseP x (List.ofFn z))
    (p : Program Ctx' Ctx cb' cb) (hp : p.run x' = x)
    (hed : exprDecoP'.run x' = exprDecoP.run x) (hws : wsOf' x' = wsOf x) (hc : cOf' x' = cOf x)
    (Dr : PrivRootKit X B V Gx Γ k val hval cb wsOf cOf exprDecoP letterP letter_run islP tabOP islandTokP closeL
      localL s₀ KT Cw ew baseP x (E := E) z Dt) :
    PrivRootKit X B V Gx Γ k val hval cb' wsOf' cOf' exprDecoP' letterP letter_run islP tabOP islandTokP closeL
      localL s₀ KT Cw ew (privPullBase (baseP := baseP) p) x' (E := E) z
      (Dt.pull p hp hed hws hc) :=
  PrivRootKit.recontext Dt hed (privPullBase_run (baseP := baseP) p hp (List.ofFn z)) hws hc Dr

section DomCongr

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB PB)

/-- **The domain of an entry depends on the input only through its expression with its decorated program.** -/
theorem plusDomP_congr {Ctx Ctx' : Type} {cb : BitEncoding Ctx} {cb' : BitEncoding Ctx'} {L : ExactFieldPresentation}
    {RT R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT R₀.letters H)
    (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d : ℕ} (readers : Fin R₀.letters → ℕ)
    (code : RT.Perms ↪ Fin d) (natural : Fin R₀.signature.coupons → H → Prop)
    (exprDecoP : Program Ctx (CExpr R₀.signature × DecoProgram) cb (prodBitEncoding compressBits decoProgramBits))
    (exprDecoP' : Program Ctx' (CExpr R₀.signature × DecoProgram) cb' (prodBitEncoding compressBits decoProgramBits))
    {x : Ctx} {x' : Ctx'} (h : exprDecoP'.run x' = exprDecoP.run x) (y : List (Fin d)) :
    (plusDomP T X letterP letter_run readers code natural exprDecoP').run (x', y) =
      (plusDomP T X letterP letter_run readers code natural exprDecoP).run (x, y) := by
  simp only [plusDomP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, h]

end DomCongr

end SymPlGH.Paper.Section14Record
