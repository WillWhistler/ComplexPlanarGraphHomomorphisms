module

public import SymPlGH.Even.Direct.Seed.SeedOwners
public import SymPlGH.Even.Direct.Seed.SeedIdentities
public import SymPlGH.Even.Direct.Core.CoreExpr

/-!
# The seed with every owner on its own block, as a program

Lemma 14.23. Moving every owner of a
state onto its own block (`ownerize`) is a program (`ownerizeProgram`): it appends an empty word and one block of
copies per node to the word program, and moves the recipe of the `k`-th node by the base of its block on the
postfix serialization of the recipe (`exprShiftProgram`: the word addresses of the tokens are moved). The seed program of
the design writes the seed state with every owner on its own block (`seedOwnerProgramOf`, `seedOwnerProgramOf_run`),
and its two seed fields of `MoveIdentities` hold (`seedOwner_moveFields`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct.SeedKit
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run addP addP_run)
open SymPlGH.Record.Direct.CoreProg (exprTokensP exprTokensP_run exprOfTokensProgram exprOfTokensProgram_run tokP tokP_run
  borProgram borProgram_run)

/-! ## Moving the words of a recipe on its tokens -/

/-- A token with its word addresses moved: the source and target of a coupon, the word of an identity, a cup or a
cap. -/
def Token.shiftWords (o : ℕ) (t : Token) : Token :=
  if t.1 = 0 then (t.1, t.2.1, t.2.2.1 + o, t.2.2.2 + o)
  else if t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 then (t.1, t.2.1 + o, t.2.2.1, t.2.2.2) else t

/-- **The serialization of a moved recipe** is the serialization with its tokens moved. -/
theorem serialize_shiftWords (o : ℕ) : ∀ e : Expr, (e.shiftWords o).serialize = e.serialize.map (Token.shiftWords o)
  | .coupon _ _ _ => by simp [Expr.shiftWords, Expr.serialize, Token.shiftWords]
  | .identity _ => by simp [Expr.shiftWords, Expr.serialize, Token.shiftWords]
  | .cup _ => by simp [Expr.shiftWords, Expr.serialize, Token.shiftWords]
  | .cap _ => by simp [Expr.shiftWords, Expr.serialize, Token.shiftWords]
  | .comp f g => by
      simp [Expr.shiftWords, Expr.serialize, serialize_shiftWords o f, serialize_shiftWords o g, Token.shiftWords]
  | .tensor f g => by
      simp [Expr.shiftWords, Expr.serialize, serialize_shiftWords o f, serialize_shiftWords o g, Token.shiftWords]

/-- The bit encoding of a token with a number. -/
abbrev ownerTokBits : BitEncoding (Token × ℕ) := prodBitEncoding tokenBits NB

/-- One token with its word addresses moved, as a program. -/
def tokShiftProgram : Program (Token × ℕ) Token ownerTokBits tokenBits :=
  let t := projectFirst tokenBits NB
  let o := projectSecond tokenBits NB
  let k := (projectFirst NB (prodBitEncoding NB (prodBitEncoding NB NB))).comp t
  let rest3 := (projectSecond NB (prodBitEncoding NB (prodBitEncoding NB NB))).comp t
  let a := (projectFirst NB (prodBitEncoding NB NB)).comp rest3
  let rest2 := (projectSecond NB (prodBitEncoding NB NB)).comp rest3
  let b := (projectFirst NB NB).comp rest2
  let c := (projectSecond NB NB).comp rest2
  ifProgram (isNatProgram k 0) (tokP k a (addP b o) (addP c o))
    (ifProgram (borProgram (isNatProgram k 1) (borProgram (isNatProgram k 2) (isNatProgram k 3))) (tokP k (addP a o) b c) t)

/-- Running the program `tokShiftProgram` on `(t, o)` returns `Token.shiftWords o t`. -/
@[simp] theorem tokShiftProgram_run (t : Token) (o : ℕ) : tokShiftProgram.run (t, o) = Token.shiftWords o t := by
  obtain ⟨k, a, b, c⟩ := t
  simp only [tokShiftProgram, ifProgram_run, isNatProgram_run, borProgram_run, tokP_run, addP_run, Program.comp_run, projectFirst_run,
    projectSecond_run, Token.shiftWords]
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases h123 : k = 1 ∨ k = 2 ∨ k = 3
    · rcases h123 with rfl | rfl | rfl <;> simp
    · have h1 : k ≠ 1 := fun h => h123 (Or.inl h)
      have h2 : k ≠ 2 := fun h => h123 (Or.inr (Or.inl h))
      have h3 : k ≠ 3 := fun h => h123 (Or.inr (Or.inr h))
      simp [h0, h1, h2, h3]

/-- **A recipe with its word addresses moved**, as a program on its tokens. -/
def exprShiftProgram : Program (Expr × ℕ) Expr (prodBitEncoding exprBits NB) exprBits :=
  exprOfTokensProgram ((mapWith tokShiftProgram).comp ((exprTokensP.comp (projectFirst exprBits NB)).fanout
      (projectSecond exprBits NB)))
    (fun p => p.1.shiftWords p.2) fun p => by
      simp [mapWith_run, serialize_shiftWords]

/-- Running the program `exprShiftProgram` on `(e, o)` returns `e.shiftWords o`. -/
@[simp] theorem exprShiftProgram_run (e : Expr) (o : ℕ) : exprShiftProgram.run (e, o) = e.shiftWords o := rfl

/-! ## Every owner on its own block, as a program -/

/-- The bit encoding of a node label. -/
abbrev ownerLabelBits : BitEncoding (ℕ ⊕ Expr) := sumBitEncoding natBitEncoding exprBits

/-- The bit encoding of a list of ports. -/
abbrev ownerPortsBits : BitEncoding (List (ℕ × Bool)) :=
  listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)

/-- **The node at position `k` on its block**, as a program. -/
def ownerAtP (Z F : ℕ) : Program (ℕ × MacroVertex) MacroVertex (prodBitEncoding NB macroVertexBits) macroVertexBits :=
  let k := projectFirst NB macroVertexBits
  let v := projectSecond NB macroVertexBits
  let label := (projectFirst ownerLabelBits ownerPortsBits).comp v
  let ports := (projectSecond ownerLabelBits ownerPortsBits).comp v
  let isR := (twoWaySumProgram (constant natBitEncoding boolBitEncoding false)
    (constant exprBits boolBitEncoding true)).comp label
  let recipe := (twoWaySumProgram (constant natBitEncoding exprBits (.identity 0))
    (Program.identity exprBits)).comp label
  let off := affine F (Z + 1) k
  (ifProgram isR ((sumInr natBitEncoding exprBits).comp (exprShiftProgram.comp (recipe.fanout off))) label).fanout ports

/-- Running the program `ownerAtP Z F` on `(k, v)` returns `ownerAt Z F k v`. -/
@[simp] theorem ownerAtP_run (Z F k : ℕ) (v : MacroVertex) : (ownerAtP Z F).run (k, v) = ownerAt Z F k v := by
  rcases v with ⟨l | r, ps⟩
  · simp [ownerAtP, ifProgram_run, ownerAt]
  · simp only [ownerAtP, ifProgram_run, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
      twoWaySumProgram_run_inr, constant_run, Program.identity_run, affine_run, exprShiftProgram_run, sumInr_run,
      ↓reduceIte, ownerAt_inr]
    congr 3
    unfold copyBase
    ring

/-- The bit encoding of a word program. -/
abbrev ownerWordsBits : BitEncoding WordProgram := listBitEncoding wordNodeBits

/-- The bit encoding of the rest of the owner state. -/
abbrev ownerRestBits : BitEncoding (List WiringEvent × (List StrandStart × (List Expr × List NestingEntry))) :=
  prodBitEncoding (listBitEncoding wiringEventBits)
    (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
      (prodBitEncoding (listBitEncoding exprBits)
        (listBitEncoding (prodBitEncoding natBitEncoding
          (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))))))

/-- The bit encoding of the ribbon table. -/
abbrev ownerRibbonsBits : BitEncoding (List (ℕ × ℕ)) := listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)

/-- **Every owner on its own block**, as a program. -/
def ownerizeProgram (Z F : ℕ) : Program MacroState MacroState macroStateBits macroStateBits :=
  let drawing := projectFirst macroBits ownerRestBits
  let rest := projectSecond macroBits ownerRestBits
  let prog := (projectFirst ownerWordsBits
    (prodBitEncoding ownerRibbonsBits (listBitEncoding macroVertexBits))).comp drawing
  let pair := (projectSecond ownerWordsBits
    (prodBitEncoding ownerRibbonsBits (listBitEncoding macroVertexBits))).comp drawing
  let ribbons := (projectFirst ownerRibbonsBits (listBitEncoding macroVertexBits)).comp pair
  let nodes := (projectSecond ownerRibbonsBits (listBitEncoding macroVertexBits)).comp pair
  let blocks := (flatMapList (constant macroVertexBits ownerWordsBits (copyBlock Z F))).comp nodes
  let tail := (consFramedList wordNodeBits).comp ((constant macroStateBits wordNodeBits .empty).fanout blocks)
  let newProg := (appendFramedList wordNodeBits).comp (prog.fanout tail)
  let newNodes := (mapFramedList (ownerAtP Z F)).comp ((enumerateFramedList macroVertexBits).comp nodes)
  (newProg.fanout (ribbons.fanout newNodes)).fanout rest

/-- Running the program `ownerizeProgram Z F` on `m` returns `ownerize Z F m`. -/
@[simp] theorem ownerizeProgram_run (Z F : ℕ) (m : MacroState) : (ownerizeProgram Z F).run m = ownerize Z F m := by
  obtain ⟨⟨ws, ribs, vs⟩, rest⟩ := m
  simp only [ownerizeProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    flatMapList_run, constant_run, consFramedList_run, appendFramedList_run, mapFramedList_run,
    enumerateFramedList_run, ownerize, ownerProgram]
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_mapIdx]

/-! ## The seed program with every owner on its own block -/

section Programs

open SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct.SeedMap SymPlGH.UnitEquation
open scoped NumberField

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') {ι : D.presentation.field.K →+* K'}
  {block : ℕ → ℕ → D.presentation.field.K} {field : Bool → ℕ → ℕ → D.presentation.field.K}
  (E : EntranceCoupons T ι block field) (fieldsOf : Bool → List (ℕ → D.presentation.field.K))
  (legal : Bool → List ℕ → ℕ → Prop) (rootOrder : ℕ) (hVS : E.VertexStates fieldsOf legal)

/-- **The seed program** (for Lemma 14.13): the seed state of the input with every owner on its own block, with
the empty ledger. -/
def seedOwnerProgramOf (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :
    Program (Input D) (DirectState MacroState G k) (InputBits D) (directStateBits macroStateBits G k) :=
  (((ownerizeProgram (seedProgram T E).length E.fixedWords.length).comp
      (projectFirst macroStateBits (scalarLedgerBits G k))).fanout
    (projectSecond macroStateBits (scalarLedgerBits G k))).comp (seedProgramOf T E fieldsOf legal rootOrder hVS G k)

/-- **The seed program writes the seed state with every owner on its own block.** -/
theorem seedOwnerProgramOf_run (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) (hT : 0 < rootOrder)
    (roots : FieldRoots T fieldsOf rootOrder) (hlegal : SitesLegal (D := D) legal)
    (bound : MarksBounded (D := D) fieldsOf) (x : Input D) (well : (board D x).WellFormed) :
    (seedOwnerProgramOf T E fieldsOf legal rootOrder hVS G k).run x =
      ((seedPlanOf x well seedName (seedStateOf T E fieldsOf legal rootOrder hVS x)).ownerState T E seedName, 1) := by
  simp only [seedOwnerProgramOf, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ownerizeProgram_run]
  rw [seedProgramOf_run T E fieldsOf legal rootOrder hVS G k hT roots hlegal bound x well]
  rfl

/-- **The seed state of the program denotes the live map at the clock `0`** (the field `seedDenotes` of
`MoveIdentities`, Lemma 14.23). -/
theorem seedOwnerProgramOf_denotes (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ)
    (qne : (T.q : K') ≠ 0) (hT : 0 < rootOrder) (roots : FieldRoots T fieldsOf rootOrder)
    (hlegal : SitesLegal (D := D) legal) (bound : MarksBounded (D := D) fieldsOf) (x : Input D) :
    StateDenotes T ((seedOwnerProgramOf T E fieldsOf legal rootOrder hVS G k).run x).1
      (liveMapAt (fun y => dartShore y) x 0) ((seedOwnerProgramOf T E fieldsOf legal rootOrder hVS G k).run x).1 := by
  rw [seedOwnerProgramOf_run T E fieldsOf legal rootOrder hVS G k hT roots hlegal bound x x.val.property.1.1]
  exact seed_owner_denotes T E (fun y => dartShore y) x x.val.property.1.1 _ qne
    (fun u => (seedStateOf_spec T E fieldsOf legal rootOrder hVS roots hlegal bound x u).1)
    (fun u => (seedStateOf_spec T E fieldsOf legal rootOrder hVS roots hlegal bound x u).2.1)
    (fun _ _ => rfl) E.fixedOld E.zBased

/-- **The outside factor times the value of the seed state is the value of the input** (the field `seedValue` of
`MoveIdentities`, Lemma 14.34): the seed state with its owners on their blocks has the value of the seed state. -/
theorem seedOwnerProgramOf_value (d : ℕ) [NumberField (Fld D d)]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d))))
    {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (embedding : ScalarLedger G k →* S.unit (Fld D d))
    (qne : (T.q : K') ≠ 0) (hq : T.q = q) (hT : 0 < rootOrder) (roots : FieldRoots T fieldsOf rootOrder)
    (hlegal : SitesLegal (D := D) legal) (bound : MarksBounded (D := D) fieldsOf)
    (hblock : ∀ a b (ha : a < q) (hb : b < q), block a b = D.presentation.block ⟨a,ha⟩ ⟨b,hb⟩)
    (hleft : ∀ (j : Fin D.presentation.leftFields.length) (c : Fin q),
      (fieldsOf false).getD j.val (fun _ => 0) c.val = D.presentation.leftFields.get j c)
    (hright : ∀ (j : Fin D.presentation.rightFields.length) (c : Fin q),
      (fieldsOf true).getD j.val (fun _ => 0) c.val = D.presentation.rightFields.get j c) (x : Input D) :
    ι (fieldedValue D.presentation x.val.val.val.val) =
      ι ((factorProgramOf T E fieldsOf legal rootOrder hVS d).run x) *
        (ι (ledgerValue S embedding ((seedOwnerProgramOf T E fieldsOf legal rootOrder hVS G k).run x).2) *
          stateDenote T.alphabet ((seedOwnerProgramOf T E fieldsOf legal rootOrder hVS G k).run x).1) := by
  have h := seedProgramOf_value T E fieldsOf legal rootOrder hVS d S embedding (G := G) (k := k) qne hq hT roots
    hlegal bound hblock hleft hright x
  rw [seedOwnerProgramOf_run T E fieldsOf legal rootOrder hVS G k hT roots hlegal bound x x.val.property.1.1,
    SeedPlan.ownerState_denote]
  rw [seedProgramOf_run T E fieldsOf legal rootOrder hVS G k hT roots hlegal bound x x.val.property.1.1] at h
  exact h

/-- **The two seed fields of `MoveIdentities`** for a design whose seed is the seed program with every owner on its
own block and whose outside factor is the factor program (for Lemma 14.13). -/
theorem seedOwner_moveFields (d : ℕ) [NumberField (Fld D d)]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d))))
    {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (embedding : ScalarLedger G k →* S.unit (Fld D d))
    (design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits)
    (hseed : design.seed = seedOwnerProgramOf T E fieldsOf legal rootOrder hVS G k)
    (hfactor : design.factor = factorProgramOf T E fieldsOf legal rootOrder hVS d)
    (qne : (T.q : K') ≠ 0) (hq : T.q = q) (hT : 0 < rootOrder) (roots : FieldRoots T fieldsOf rootOrder)
    (hlegal : SitesLegal (D := D) legal) (bound : MarksBounded (D := D) fieldsOf)
    (hblock : ∀ a b (ha : a < q) (hb : b < q), block a b = D.presentation.block ⟨a,ha⟩ ⟨b,hb⟩)
    (hleft : ∀ (j : Fin D.presentation.leftFields.length) (c : Fin q),
      (fieldsOf false).getD j.val (fun _ => 0) c.val = D.presentation.leftFields.get j c)
    (hright : ∀ (j : Fin D.presentation.rightFields.length) (c : Fin q),
      (fieldsOf true).getD j.val (fun _ => 0) c.val = D.presentation.rightFields.get j c) :
    (∀ x, StateDenotes T (design.seed.run x).1 (liveMapAt (fun y => dartShore y) x 0) (design.seed.run x).1) ∧
    (∀ x, ι (fieldedValue D.presentation x.val.val.val.val) =
      ι (design.factor.run x) * (ι (ledgerValue S embedding (design.seed.run x).2) *
        stateDenote T.alphabet (design.seed.run x).1)) := by
  rw [hseed, hfactor]
  exact ⟨seedOwnerProgramOf_denotes T E fieldsOf legal rootOrder hVS G k qne hT roots hlegal bound,
    seedOwnerProgramOf_value T E fieldsOf legal rootOrder hVS d S embedding qne hq hT roots hlegal bound hblock hleft
      hright⟩

end Programs

end SymPlGH.Record.Direct
