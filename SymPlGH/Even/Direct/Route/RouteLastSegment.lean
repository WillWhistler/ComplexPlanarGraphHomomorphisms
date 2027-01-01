module

public import SymPlGH.Even.Direct.Route.RouteLegSegment
public import SymPlGH.Even.Direct.TD.TDLastLeg
public import SymPlGH.Evaluation.Odd.Record.Row.RowLastIndex

/-!
# The segment of the last letters of the inputs of the tokens at the route

See Lemma 14.37 (the old current of a transport is the last letter of
its input, read at the bounded end) and Lemma 14.36 (at a fixed local node), with Lemma 12.4.

The last letters of the inputs of the tokens are the labels of a segment with one label per token (`lastSeg`): the
label of a token is the reader index of the last letter of the input selection of the node at the token, read back
(`slotReaderIdx`) from the slot that the program of the last letter at the typed datum (`tdLastP`) returns at the codes
of the variables read off the tuple (`routeLastLab`). At the root token of a node reached by the walk the label is the
reader index of the last letter of its input selection (`routeLastLab_visit`), and the labels are label congruences on
the domain (`lastSeg_congruent`): the slot of the last letter is a leg of the node at the length of its input
(`lastValue_eq_legValue`, `routeVisit_legs_congruent`), the letters of the input are one word on the domain, so the
reader index separates the slots of its last letter (`labelCongruence_lastReaderIdx`), and at a token that is the root
of no node the label is constant.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false


namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  SmallToks ntok WRes wgRsBits)

/-! ## The facts of the frames of the walk at the lifts at a tuple -/


section Frames

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (leafRP leafOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (wgRsBits (aToksBits RT H) Tb LB))
  (islandColP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
      (aToksBits RT H))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool)
  {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀)
  (mvProgram : ATokMoveEP T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d))
  (PT : DecoProgram) {Z : Type} (DZ : Z → DecoReading RT)
  (A : Z → LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
  (tm : (z : Z) → (A z).Sel → DecoSel RT RT.Perms)
  (Cw ew : ℕ)

local notation "EL" => WEnvL Tb Gl R₀ H d

/-- The selected words at the lifts at the readings of the tuples, with their terms `tm`. -/
local notation "ALZ" => A

variable {Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X letterP
  letter_run code code₀ mvProgram PT DZ A tm Cw ew}

/-- **At the root token of a node reached from a root, the program of the last letter returns the slot of the last
letter of the input selection of the node** (`tdLastP_run_visit` under the facts of the frames of the walk at the
lifts at a tuple). -/
theorem TDLegFrames.lastP_run_visit
    (hlit : ∀ z, tm z (((ALZ) z).lit []) = DecoSel.lit (retypeSel T readers hreaders []))
    (hdenT : ∀ z σ, ((ALZ) z).den σ = untypeSel readers un hun (DecoSel.den PT (DZ z) (tm z σ)))
    (hnd : ∀ z σ, EvenProg.NoDupRef (tm z σ)) {x : I} {y : List (Fin d)} {c : CExpr R₀.signature} {P₀ : DecoProgram}
    {b : EvenProg.TDBase Tb Gl} {z : Z}
    {HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → ((ALZ) z).Sel → ((ALZ) z).Sel}
    {isIslandC : CExpr R₀.signature → Bool}
    (F : TDLegFrames Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
      envInP X letterP letter_run code code₀ mvProgram PT DZ A tm Cw ew x y c P₀ b z HoutL isIslandC)
    (rV : ℕ) (hs : Fintype.card (Σ a : Fin R₀.letters, Fin (readers a)) ≤ rV) (dflt : Fin rV)
    (eSl : BitEncoding (Σ a : Fin R₀.letters, Fin (readers a)))
    (v₀ : RowVisit R₀.signature H Z (fun z => ((ALZ) z).Sel) d) (hv₀ : v₀.node = c) (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1) (hy₀ : v₀.y z = y) (hσ₀ : v₀.σ z = ((ALZ) z).lit [])
    {v : RowVisit R₀.signature H Z (fun z => ((ALZ) z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q) (j : ℕ) :
    (tdLastP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X
        letterP letter_run code code₀ mvProgram Cw ew rV hs dflt eSl).run (((x, y), EvenProg.rootAt q v.node), j) =
      lastValue hs dflt (((ALZ) z).den (v.σ z)) :=
  tdLastP_run_visit Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
    envInP X letterP letter_run code code₀ mvProgram PT DZ A tm hlit hdenT hnd F.hK F.lens F.vals rV hs dflt eSl F.K0 F.K1
    Cw ew x y c P₀ b F.henv F.hy F.e F.he z HoutL F.HL isIslandC F.hisl F.C F.C' F.lv F.ops F.so F.hfl F.hCw F.hew
    F.hLW F.hJB F.hKn F.hact1 F.hact' F.hmv₀ F.hone v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀ F.hctx F.hC F.hsl hv j

/-- **At a token that is the root of no node reached from a root, the program of the last letter returns `dflt`**
(`tdLastProgram_run_idle` under the facts of the frames of the walk at the lifts at a tuple). -/
theorem TDLegFrames.lastP_run_idle
    (hlit : ∀ z, tm z (((ALZ) z).lit []) = DecoSel.lit (retypeSel T readers hreaders [])) {x : I} {y : List (Fin d)}
      {c : CExpr R₀.signature} {P₀ : DecoProgram}
    {b : EvenProg.TDBase Tb Gl} {z : Z}
    {HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → ((ALZ) z).Sel → ((ALZ) z).Sel}
    {isIslandC : CExpr R₀.signature → Bool}
    (F : TDLegFrames Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
      envInP X letterP letter_run code code₀ mvProgram PT DZ A tm Cw ew x y c P₀ b z HoutL isIslandC)
    (rV : ℕ) (hs : Fintype.card (Σ a : Fin R₀.letters, Fin (readers a)) ≤ rV) (dflt : Fin rV)
    (eSl : BitEncoding (Σ a : Fin R₀.letters, Fin (readers a)))
    (v₀ : RowVisit R₀.signature H Z (fun z => ((ALZ) z).Sel) d) (hv₀ : v₀.node = c) (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1) (hy₀ : v₀.y z = y) (hσ₀ : v₀.σ z = ((ALZ) z).lit []) (p : ℕ)
    (hp : ∀ (v : RowVisit R₀.signature H Z (fun z => ((ALZ) z).Sel) d) (q : ℕ),
      RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
        (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q → EvenProg.rootAt q v.node ≠ p) (j : ℕ) :
    (tdLastP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X
        letterP letter_run code code₀ mvProgram Cw ew rV hs dflt eSl).run (((x, y), p), j) = dflt :=
  tdLastProgram_run_idle Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
    envInP X letterP letter_run code code₀ mvProgram A tm hlit rV hs dflt eSl F.K0 F.K1 Cw ew x y c P₀ b
    F.henv F.hy F.e F.he z HoutL F.HL isIslandC F.hisl F.C F.C' F.lv F.ops F.so F.hfl F.hCw F.hew F.hLW F.hJB F.hKn
    F.hact1 F.hact' F.hmv₀ F.hone v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀ p hp j

end Frames

/-! ## The last letters of the tokens at the route -/

section Last

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ}
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  (hq : (C.datum f conj).slotWidth ≤ q) {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d)
  (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (M : MoritaLines (C.datum f conj) laws)
  (τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t)))
  (X : CompressedExpansion (C₀.datum f conj).signature) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
  (Φ : Finset (C.datum f conj).sorts) (words : List GroupWordNode) (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  {Context : Type} (arity : Context → ℕ)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island)
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
    (CExpr.selectOf X (RW x).ws (RW x).hE) j)

set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The selection algebras at the cast tuples of a context. -/
local notation "𝔸" x => routeAL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The output handles at the cast tuples of a context. -/
local notation "ℍ" x => routeHoutL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => RouteD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island arity RW harity x

variable {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {lawsT : (C.datum f conj).Laws}
  {MT : MoritaLines (C.datum f conj) lawsT} {hsizeT : ∀ b, 0 < MT.size b} (Tb : EvenTables MT hsizeT Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (leafRP leafOP : Program (WEnvL Tb Gl (C₀.datum f conj) (Equiv.Perm V) d ×
      WFrame (LiftSt (Equiv.Perm V) (C.datum f conj).Perms)
        (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))))
    (WRes (Fin MT.blocks → Tb.Entry) (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))))
    (prodBitEncoding (wenvLBits Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d)
      (wgFrBits (liftStBits (C.datum f conj) (Equiv.Perm V)) (aToksBits (C.datum f conj) (Equiv.Perm V))))
    (wgRsBits (aToksBits (C.datum f conj) (Equiv.Perm V)) Tb LB))
  (islandColP : Program (WEnvL Tb Gl (C₀.datum f conj) (Equiv.Perm V) d ×
      (WFrame (LiftSt (Equiv.Perm V) (C.datum f conj).Perms)
        (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))) ×
      List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V)))) (Fin MT.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d)
      (prodBitEncoding (wgFrBits (liftStBits (C.datum f conj) (Equiv.Perm V))
        (aToksBits (C.datum f conj) (Equiv.Perm V))) (aToksBits (C.datum f conj) (Equiv.Perm V)))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (bits : BitEncoding Context)
  (envInP : Program (Context × List (Fin d))
    (((CExpr (C₀.datum f conj).signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding bits (listBitEncoding (finBitEncoding d)))
    (EvenProg.envLInBits Tb LB Gl (R₀ := C₀.datum f conj) (d := d)))
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ}
  (code₀ : (C₀.datum f conj).Perms ↪ Fin d₀) (Cw ew By Kd r : ℕ) (hd : d ≤ r)
  (hs : Fintype.card (Σ a : Fin (C₀.datum f conj).letters, Fin (readers a)) ≤ r) (dl : Fin r)
  (eSl : BitEncoding (Σ a : Fin (C₀.datum f conj).letters, Fin (readers a)))
  (codesP : Program (Context × List (Fin q)) (List (Fin d)) (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
    (listBitEncoding (finBitEncoding d)))


set_option hygiene false in
/-- The program of the last letter at the typed datum of the route. -/
local notation "𝕃" => tdLastP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) readers
  hreaders un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X letterP letter_run code code₀
  (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act) Cw ew r hs dl eSl

/-- **The label of the last letters** at a context, a label `ℓ` and a tuple of the record (Lemma 14.37): the reader
index of the last letter of the input of the node at the token `ℓ`, read back from the slot that the program of the
last letter returns at the codes of the variables read off the tuple. -/
def routeLastLab (x : Context) (ℓ : ℕ) (a : Fin (arity x) → Fin q) : Fin r :=
  slotReaderIdx hs dl ((𝕃).run (((x, codesP.run (x, List.ofFn a)), ℓ / 1), ℓ % 1))

set_option hygiene false in
/-- The labels of the last letters. -/
local notation "𝕝" => routeLastLab C f conj s C₀ act readers hreaders code X carries arity Tb LB Gl un hun leafRP
  leafOP islandColP islandTokProgram bits envInP letterP letter_run code₀ Cw ew r hs dl eSl codesP

/-- **The segment of the last letters of the tokens** (Lemmas 12.4 and 14.37): one label per token of `toksP`, the
label `ℓ` being the reader index of the last letter of the input of the node at the token `ℓ` (`routeLastLab`), read
by the query of the legs at one leg per token (`legQueryProgram`), every label read with the values `List.finRange r`. -/
def lastSeg {α : Type} {eα : BitEncoding α} (toksP : Program Context (List α) bits (listBitEncoding eα)) :
    LabelSegment bits q r arity :=
  uniformSegment (legMarkersProgram 1 toksP) (List.finRange r) (𝕝)
    ((ofFiniteDomain (finBitEncoding r) (finBitEncoding r) (slotReaderIdx hs dl)).comp (legQueryProgram 1 codesP (𝕃)))
    (fun x ℓ a => by rw [Program.comp_run, legQueryProgram_run, ofFiniteDomain_run]; rfl)

/-- **The labels of the segment of the last letters are the labels of the last letters** (`routeLastLab`). -/
theorem lastSeg_lab {α : Type} {eα : BitEncoding α} (toksP : Program Context (List α) bits (listBitEncoding eα)) :
    (lastSeg C f conj s C₀ act readers hreaders code X carries arity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram
      bits envInP letterP letter_run code₀ Cw ew r hs dl eSl codesP toksP).lab = 𝕝 := by
  unfold lastSeg uniformSegment
  rfl

variable (hunlo : ∀ l a, un ((routeLiftedU C f conj s C₀).lo l a) = a)
  (hS : (routeLiftedU C f conj s C₀).ActsOnSorts readers hreaders act)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)

set_option hygiene false in
/-- The walk at the typed datum at every context. -/
local notation "𝕋𝔻" => ∀ x, RouteLegTD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island RW Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP letter_run
  code₀ Cw ew hunlo hS hτ x

set_option hygiene false in
/-- The selection algebras of the walk of the text at a context are those of the walk at the typed datum. -/
local notation "𝕙" x => funext (RouteLegTD.hAL (TD x))


/-- **The label of the last letters at the root token of a node of the walk is the reader index of the last letter of
its input selection** (Lemma 14.37): the node is read on the tuples of the text (`RowVisitsAt.exists_comap`) and at the
selection algebra of the walk at the typed datum (`RowVisitsAt.recastAL`), where the program of the last letter
returns it at the codes of the tuple (`TDLegFrames.lastP_run_visit`). -/
theorem routeLastLab_visit (TD : 𝕋𝔻)
    (hcodes : ∀ x a, (𝔻 x) a → codesP.run (x, List.ofFn a) = List.ofFn ((RW x).cz ((𝕔 x) a))) (x : Context)
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    {t : ℕ} (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t) :
    ∀ z, (𝔻 x) z → (𝕝) x (EvenProg.rootAt t v.node) z = lastReaderIdx hs dl (((𝔸 x) z).den (v.σ z)) := by
  intro a ha
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisitsAt.exists_comap (𝕔 x) hv
  dsimp only [RowVisit.comap]
  have hv₂ := RowVisitsAt.recastAL (𝕙 x) (TD x).hHoutL (TD x).hinP (TD x).houtP (TD x).hws hv₁
  have hF := ((TD x).frames ((𝕔 x) a) ha).lastP_run_visit (hlit := fun _ => by rfl)
      (hdenT := fun z _ => by rw [(TD x).hPT, (TD x).hDT z]; rfl) (hnd := fun _ σ => by exact σ.2) r hs dl eSl
    ((RW x).root.recastAL (𝕙 x)) rfl
    (TD x).hoff₀ rfl rfl (RowVisit.recastAL_lit (𝕙 x) _ _ ((TD x).hσ₀ _)) hv₂ 0
  rw [RowVisit.recastAL_node] at hF
  have hw : (((x, codesP.run (x, List.ofFn a)), EvenProg.rootAt t v₁.node / 1), EvenProg.rootAt t v₁.node % 1) =
      (((x, List.ofFn ((RW x).cz ((𝕔 x) a))), EvenProg.rootAt t v₁.node), 0) := by
    rw [hcodes x a ha, Nat.div_one, Nat.mod_one]
  have h₂ : lastValue hs dl
        ((liftSelReliftTD X.letterOf (TD x).tl (TD x).loT hτ (TD x).P₀ ((TD x).D₀ ((𝕔 x) a)) un (TD x).hcount
          ((TD x).vals ((𝕔 x) a)) (TD x).κ hun hunlo (TD x).hlo (TD x).hdual (TD x).hmate hS).den ((v₁.recastAL (𝕙
            x)).σ ((𝕔 x) a))) =
      lastValue hs dl (((RW x).AL ((𝕔 x) a)).den (v₁.σ ((𝕔 x) a))) :=
    congrArg (lastValue hs dl) (RowVisit.den_recastAL (𝕙 x) v₁ ((𝕔 x) a))
  exact congrArg (slotReaderIdx hs dl) ((congrArg (𝕃).run hw).trans (hF.trans h₂))

include hd in
/-- **The labels of the segment of the last letters are label congruences on the domain** (Lemmas 12.4 and 14.37).
At a token that is the root of a node reached by the walk, the label is the reader index of the last letter of its
input selection (`routeLastLab_visit`). The slot of that letter is its leg at the position before the length of its
input (`lastValue_eq_legValue`), a label congruence on the tuples of the text (`routeVisit_legs_congruent`) read
through the cast of the tuples, and the letters of the input are the input word of the node on the domain, so its
reader index is a label congruence (`labelCongruence_lastReaderIdx`). At a token that is the root of no such node the
label is constant on the domain (`TDLegFrames.lastP_run_idle`). -/
theorem lastSeg_congruent (TD : 𝕋𝔻)
    (hcodes : ∀ x a, (𝔻 x) a → codesP.run (x, List.ofFn a) = List.ofFn ((RW x).cz ((𝕔 x) a)))
    (hpos : ∀ a, 0 < readers a) (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
    (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
      (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k) (hact1 : ∀ t, act t 1 = 1)
    {α : Type} {eα : BitEncoding α} (toksP : Program Context (List α) bits (listBitEncoding eα)) :
    (lastSeg C f conj s C₀ act readers hreaders code X carries arity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram
      bits envInP letterP letter_run code₀ Cw ew r hs dl eSl codesP toksP).Congruent op fun x => 𝔻 x := by
  intro x lv hlv
  have hlv' : lv ∈ (List.range ((legMarkersProgram 1 toksP).run x).length).map fun ℓ => (ℓ, List.finRange r) := by
    rw [← uniformSegment_rdsP_run (legMarkersProgram 1 toksP) (List.finRange r) (𝕝)
      ((ofFiniteDomain (finBitEncoding r) (finBitEncoding r) (slotReaderIdx hs dl)).comp (legQueryProgram 1 codesP (𝕃)))
      (fun x ℓ a => by rw [Program.comp_run, legQueryProgram_run, ofFiniteDomain_run]; rfl) x]
    exact hlv
  obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hlv'
  rw [lastSeg_lab]
  show SymPlGH.Core.LabelCongruence op (𝔻 x) ((𝕝) x ℓ)
  have hDx : PreservesRelation op (𝔻 x) := preservesRelation_comp op (𝕔 x) (fun _ _ _ => rfl) (RW x).hD
  by_cases hvis : ∃ (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q)
      (fun z => ((𝔸 x) z).Sel) d) (t : ℕ),
      RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t ∧
        EvenProg.rootAt t v.node = ℓ
  · obtain ⟨v, t, hv, hp⟩ := hvis
    have hlab := routeLastLab_visit C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
      couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP
      letter_run code₀ Cw ew r hs dl eSl codesP hunlo hS hτ TD hcodes x hv
    rw [hp] at hlab
    obtain ⟨v₁, hv₁, rfl⟩ := RowVisitsAt.exists_comap (𝕔 x) hv
    intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
    have hy₀ : ∀ z, (List.ofFn ((RW x).cz z)).length ≤ nVars (RW x).c := fun z => by
      have h := ((TD x).frames ((𝕔 x) a) ha).hy
      rw [List.length_ofFn] at h ⊢
      exact h
    obtain ⟨E, qs, hE'⟩ := expands_of_rowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL
      carries island X (RW x).root ⟨_, _, (RW x).hE⟩ v₁ hv₁.row_visits
    have hlet := (routeVisit_posCodeIn (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M)
      (mat := routeMat C₀ f conj) (A := A) (act := act) (hreaders := hreaders) (hpos := hpos) (hcount := hcount)
      (hq := hq) (code := code) (hr := hrd) (hrL := hrL) (hτ := hτ) (X := X) (ws := (RW x).ws) (wp := (RW x).wp)
      (Asel := Asel) (inProgram := (RW x).inProgram) (outP := (RW x).outP) (hinP := (RW x).hinP) (houtP := (RW x).houtP)
      (hE := (RW x).hE) (Φ := Φ) (π := (RW x).π) (hτπ := (RW x).hτπ) (hπ := (RW x).hπ) (G := (RW x).G)
      (hΦ := (RW x).hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop) (closed := (RW x).closed)
      (dflt := (RW x).dflt) (D := (RW x).D) (hD := (RW x).hD) (hDt := (RW x).hDt) (cz := (RW x).cz)
      (hdec := (RW x).hdec) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (couponOutL := couponOutL)
      (couponLetters := couponLetters) (O := (RW x).O) (Qo := (RW x).Qo) (Q := (RW x).Q) (hQc := (RW x).hQc)
      (hQt := (RW x).hQt) (hQ1 := fun z hz ρ g y off σ h => (RW x).hQ1 z hz ρ g y off _ σ h) (hact1 := hact1)
      (hwb := (RW x).hwb) (hout := (RW x).hout) (hcoup := (RW x).hcoup) (hnat := (RW x).hnat)
      (hunt := (RW x).hunt) (off₀ := (RW x).off₀) (σ₀ := (RW x).σ₀) (hQ₀ := (RW x).hQ₀) (hden₀ := (RW x).hden₀)
      (hfit₀ := (RW x).hfit₀) (ℓ₀ := (RW x).ℓ₀) (hℓ₀ := (RW x).hℓ₀) (sv := (RW x).sv) (Wm := (RW x).Wm)
      (lit := (RW x).lit) (refOK := (RW x).refOK) (htv := (RW x).htv) (hrail := (RW x).hrail)
      (hcover := (RW x).hcover₀) (carries := carries) (island := island) (S' := routeSignatureM C₀ f conj)
 hv₁.row_visits hE').1
    have hcong := routeVisit_legs_congruent (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M)
      (mat := routeMat C₀ f conj) (A := A) (act := act) (hreaders := hreaders) (hpos := hpos) (hcount := hcount)
      (hq := hq) (code := code) (hr := hrd) (hrL := hrL) (hτ := hτ) (X := X) (ws := (RW x).ws) (wp := (RW x).wp)
      (Asel := Asel) (inProgram := (RW x).inProgram) (outP := (RW x).outP) (hinP := (RW x).hinP) (houtP := (RW x).houtP)
      (hE := (RW x).hE) (Φ := Φ) (π := (RW x).π) (hτπ := (RW x).hτπ) (hπ := (RW x).hπ) (G := (RW x).G)
      (hΦ := (RW x).hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop) (closed := (RW x).closed)
      (dflt := (RW x).dflt) (D := (RW x).D) (hD := (RW x).hD) (hDt := (RW x).hDt) (cz := (RW x).cz)
      (hdec := (RW x).hdec) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (couponOutL := couponOutL)
      (couponLetters := couponLetters) (O := (RW x).O) (Qo := (RW x).Qo) (Q := (RW x).Q) (hQc := (RW x).hQc)
      (hQt := (RW x).hQt) (hQ1 := fun z hz ρ g y off σ h => (RW x).hQ1 z hz ρ g y off _ σ h) (hact1 := hact1)
      (hwb := (RW x).hwb) (hout := (RW x).hout) (hcoup := (RW x).hcoup) (hnat := (RW x).hnat)
      (hunt := (RW x).hunt) (off₀ := (RW x).off₀) (σ₀ := (RW x).σ₀) (hQ₀ := (RW x).hQ₀) (hden₀ := (RW x).hden₀)
      (hfit₀ := (RW x).hfit₀) (ℓ₀ := (RW x).ℓ₀) (hℓ₀ := (RW x).hℓ₀) (sv := (RW x).sv) (Wm := (RW x).Wm)
      (lit := (RW x).lit) (refOK := (RW x).refOK) (htv := (RW x).htv) (hrail := (RW x).hrail)
      (hcover := (RW x).hcover₀) (carries := carries) (island := island) (S' := routeSignatureM C₀ f conj) 0
      E.1.length hd hs
      dl hy₀ hv₁.row_visits hE' (E.1.length - 1)
    have heq : ∀ z, (𝔻 x) z → lastValue hs dl (((RW x).AL ((𝕔 x) z)).den (v₁.σ ((𝕔 x) z))) =
        legValue 0 r hd hs dl (v₁.y ((𝕔 x) z))
          ((((RW x).AL ((𝕔 x) z)).den (v₁.σ ((𝕔 x) z))).take E.1.length) (E.1.length - 1) := by
      intro z hz
      refine lastValue_eq_legValue hd hs dl _ _ ?_
      have h := congrArg List.length (hlet ((𝕔 x) z) hz)
      simp only [TSel.letters, List.length_map] at h
      exact h
    have hval : SymPlGH.Core.LabelCongruence op (𝔻 x)
        (fun z => lastValue hs dl (((RW x).AL ((𝕔 x) z)).den (v₁.σ ((𝕔 x) z)))) :=
      labelCongruence_congr_on op (labelCongruence_comap op (𝕔 x) (fun _ _ _ => rfl) hcong) hDx
        (fun z hz => heq z hz)
    have hidx := labelCongruence_lastReaderIdx hs dl (fun z => ((RW x).AL ((𝕔 x) z)).den (v₁.σ ((𝕔 x) z))) E.1
      (fun z hz => hlet ((𝕔 x) z) hz) hval
    exact labelCongruence_congr_on op hidx hDx (fun z hz => hlab z hz) a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  · refine labelCongruence_const_on op (slotReaderIdx hs dl dl) hDx fun a ha => ?_
    have hp : ∀ (v₂ : RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
        (RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE)
        (fun z => (liftSelReliftTD X.letterOf (TD x).tl (TD x).loT hτ (TD x).P₀ ((TD x).D₀ z) un (TD x).hcount
          ((TD x).vals z) (TD x).κ hun hunlo (TD x).hlo (TD x).hdual (TD x).hmate hS).Sel) d) (k : ℕ),
        RowVisitsAt code act (EvenProg.inPC (routeLiftedU C f conj s C₀) X (eraseDecorated (TD x).P₀))
          (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated (TD x).P₀)) (eraseDecorated (TD x).P₀)
          (fun z => (liftSelReliftTD X.letterOf (TD x).tl (TD x).loT hτ (TD x).P₀ ((TD x).D₀ z) un (TD x).hcount
          ((TD x).vals z) (TD x).κ hun hunlo (TD x).hlo (TD x).hdual (TD x).hmate hS)) (TD x).HoutL carries island
            ((RW x).root.recastAL (𝕙 x)) v₂ k →
        EvenProg.rootAt k v₂.node ≠ ℓ / 1 := by
      intro v₂ k hv₂ hk
      have h₁ := RowVisitsAt.recastAL (𝕙 x).symm (TD x).hHoutL.symm (TD x).hinP.symm (TD x).houtP.symm
        (TD x).hws.symm hv₂
      rw [RowVisit.recastAL_symm] at h₁
      exact hvis ⟨_, k, RowVisitsAt.comap (𝕔 x) h₁, by rw [← Nat.div_one ℓ]; exact hk⟩
    have hF := ((TD x).frames ((𝕔 x) a) ha).lastP_run_idle (hlit := fun _ => by rfl) r hs dl eSl ((RW x).root.recastAL
      (𝕙
      x)) rfl
      (TD x).hoff₀ rfl rfl (RowVisit.recastAL_lit (𝕙 x) _ _ ((TD x).hσ₀ _)) (ℓ / 1) hp (ℓ % 1)
    exact congrArg (slotReaderIdx hs dl)
      ((congrArg (fun w => (𝕃).run (((x, w), ℓ / 1), ℓ % 1)) (hcodes x a ha)).trans hF)

end Last

end SymPlGH.Record.Direct
