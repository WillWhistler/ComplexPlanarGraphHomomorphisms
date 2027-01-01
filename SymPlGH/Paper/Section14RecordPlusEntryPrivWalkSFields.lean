module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupleOpen
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryKfOut
public import SymPlGH.Even.Direct.RouteCore.RouteCoreWalkR

/-!
# The strip and table-entry premises of the data of an entry at a tuple

Among the premises of the data of an entry at a tuple (`RouteEntryTupleOpen`), along the outputs of the island cores:
no transport is reached where the condition `Qo` excludes the transport label (`tupleOpen_hntT`); the frame program
`rtFrProgram` retypes the input of every word leaf (`tupleOpen_hrtP`); the program of the island-core entries `kfOP`
outputs the output of the typed image of every entry other than a strip on the retyped input, when `Qo` reads the
entry among the listed entries with short ports and oracle value (`tupleOpen_hkfOT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB lensOf windowsOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits NoDupRef SmallToks ntok occKeyLBits slotLBits idColLetterBits smallToks_lit smallToks_ref
  smallToks_cat)

section Fields

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders]
  {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (xl : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {Am : H → Matrix RT.Reg RT.Reg L.K} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T Am act readers hreaders τ)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (xl x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (xl x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (xl (dualLetter x)) = (T.σ (xl x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  (leafP : Program (RT.Perms × SelWord RT) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × RT.Perms × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (EvenProg.eBits Tb LB))
  (capFbP : Program (Word × RT.Perms × SelWord RT × SelWord RT × Fin M.blocks) Tb.Entry
      (prodBitEncoding (listBitEncoding EvenProg.letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (EvenProg.eBits Tb LB))
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb)
  (clP : Program ℕ (Fin RT.letters) NB (finBitEncoding RT.letters))
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding EvenProg.letterBits NB) NB)
  (gateEP : Program (Letter × ℕ × RT.Perms) Pt.LEntry
    (prodBitEncoding EvenProg.letterBits (prodBitEncoding NB permsBits)) (EvenProg.plBits Pt LB))
  (idEP : Program ((Σ a : Fin RT.letters, Fin (RT.readerCount a)) × RT.Perms × Fin M.blocks) Pt.Entry
    (prodBitEncoding EvenProg.slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (EvenProg.peBits Pt LB))
  (s₀ : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (WG WI : ℕ) (trLabel : ℕ)
  (letProgram : Program ((H × RT.Perms × H) × (Σ a : Fin R₀.letters, Fin (readers a))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H)))
      (idColLetterBits readers)) (colBits Tb LB))
  (emptyP : Program (H × RT.Perms × H) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (liftBits H) (prodBitEncoding permsBits (liftBits H))) (colBits Tb LB)) (LKi : ℕ)
  (occTP : Program (ℕ × Option (Fin d) × H × RT.Perms × H × List (Σ a : Fin R₀.letters, Fin (readers a)))
    ((Fin M.blocks → Tb.Entry) × List (Σ a : Fin R₀.letters, Fin (readers a))) (occKeyLBits RT R₀.letters readers d)
    (prodBitEncoding (colBits Tb LB) (listBitEncoding (slotLBits R₀.letters readers)))) (mI : ℕ)
  (rdP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (colBits Tb LB))
  (rdOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (List (Tok RT × (H × H)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H))
  (islP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
      (aToksBits RT H))) (colBits Tb LB))
  (rtP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))))
  (tabOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (List (Tok RT × (H × H)))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT H))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool)
  {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (lo₀ : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a)) (rail : Letter → Bool)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = ((datumExpansionAt lo₀ hd₀ rail table₀).letterOf x).val)
  (code : RT.Perms ↪ Fin d) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (Im : T.CouponImage mat)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOut k g su).letters = RT.signature.output k)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (hr : ∀ a, RT.readerCount a ≤ d)
  (stripL : ℕ → Bool) (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry)
  (gateE : Letter → ℕ → RT.Perms → Pt.LEntry)
  (idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry)
  (leafCol : RT.Perms → SelWord RT → Fin M.blocks → Tb.Entry)
  (letE : H → RT.Perms → H → (Σ a : Fin R₀.letters, Fin (readers a)) → Fin M.blocks → Tb.Entry)
  (emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry)
  (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
  (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a))
  (WL : WordLines M) (Aw : H → Matrix RT.Reg RT.Reg L.K)
  (closeL localL leafL : ℕ → Bool)
  (KT Cw ew : ℕ) (c₀ : Fin M.blocks) (hrL : ∀ a, readers a ≤ d)
  (wsOf : I → WordProgram) (cOf : I → CExpr R₀.signature)
  (x : I) (ys : List (Fin d)) {E : OExpr R₀.signature [] []} {ps : List ℕ} (z : Fin ps.length → Fin d)
  (rec : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E → L.K)
  (P₀ P₁ : DecoProgram) (D₀ : DecoReading R₀) (vz : ℕ → RT.Perms) (κ : ℕ → H) (Or Ir : ℕ → DecoSel RT RT.Perms)
  (Qn Qb Qo : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop) (isIslandC : CExpr R₀.signature → Bool)
  (c : CExpr R₀.signature) (e : WEnvL Tb Gl R₀ H d)

set_option quotPrecheck false
set_option hygiene false

without_info_trees
/-- The expansion of the route, with unread rail caps. -/
local notation "XR" => datumExpansionAt lo₀ hd₀ rail table₀
without_info_trees
/-- The word program of the environment. -/
local notation "WS" => eraseDecorated P₀
without_info_trees
local notation "PT" => typedDecoProgram T xl tl P₁
without_info_trees
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
without_info_trees
local notation "ART" => liftSelReliftTD xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
without_info_trees
local notation "HC" => refCons_typed T un xl tl P₁ (DT) hmate hdual
  (hlo : ∀ x l, (DT).lo (tl x l) = T.lo l (xl x)) hunlo
without_info_trees
local notation "HO" => rtOut xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
without_info_trees
/-- Retyping keeps the untyped selected words at the typed program. -/
local notation "RTD" => untypeSel_den_retypeRef xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual
without_info_trees
/-- The typed terms of the typed decorated program. -/
local notation "AL" => liftSelTyped T readers hreaders un hun act (PT) (DT) hunlo hS (HC)
without_info_trees
/-- The typed terms with the move of the relifting algebra. -/
local notation "AM" => LiftSelAlg.withMove (AL) (ART).move (ART).den_move
without_info_trees
local notation "EL" => WEnvL Tb Gl R₀ H d
without_info_trees
local notation "INP" => EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)
without_info_trees
local notation "IP" => EvenProg.inPC T (XR) (WS)
without_info_trees
local notation "OP" => EvenProg.outPC T (XR) (WS)
without_info_trees
/-- The coupon outputs at the lifts read from the coupon outputs of the typed datum. -/
local notation "OUTL" => couponOutLOf T readers hreaders un hun Im couponOut
without_info_trees
/-- The output handle of the walk at the lifts of the nodes at the typed program of `P₁`. -/
local notation "HR" => tdHoutLR laws T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Im lo₀ table₀ (WS)
  couponOut cl tr trLabel hr (OUTL) code xl P₁ stripL Or Ir
without_info_trees
/-- The condition at the nodes outside the island cores: `Qn`, no strip coupons, the table entries transports. -/
local notation "QT" => fun (s : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) =>
  Qn s y off ρ ∧ isStripT stripL trLabel s = false ∧ TDLeafOK trLabel s
without_info_trees
/-- The condition of the walk at the typed datum at the blocks. -/
local notation "TDW" => TDWalkC T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) (XR) (WS) (OP)
  carriesC isIslandC (QT) Qb Qo
without_info_trees
/-- The inputs of the read caps and the transports at their oracle words. -/
local notation "INW" => InputW T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) (IP) Or Ir trLabel
without_info_trees
/-- The condition of the walk at the blocks: `TDWalkC` with the inputs at their oracle words. -/
local notation "CC" => fun (s : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (t : H)
  (σ : (ART).Sel) => (TDW) s y off ρ h t σ ∧ (INW) s y off ρ h t σ
without_info_trees
/-- The condition of the walk along the outputs of the island cores. -/
local notation "CC'" => TDWalkC' T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (RTD) (XR) (WS) (OP) Qo
without_info_trees
/-- The consistent labellings at the lifts. -/
local notation "CONS" => fun (ρ : H) {_u _v : List (Fin R₀.letters)}
  (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature _u _v) ℓ =>
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat Aw act readers ρ e ℓ
without_info_trees
/-- The line words at the lifts: the letters of the port words are lines at every lift. -/
local notation "LINE" => fun (_ : H) {u v : List (Fin R₀.letters)}
  (_ : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v) =>
    (∀ a ∈ u, ∀ l, M.isLine (T.lo l a)) ∧ ∀ a ∈ v, ∀ l, M.isLine (T.lo l a)
without_info_trees
/-- The selected parts kept at the lifts. -/
local notation "KEEPS" => fun (_ : H) {_u _v : List (Fin R₀.letters)}
  (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature _u _v) => T.KeepsSelL readers hreaders (OUTL) laws mat Aw act e
without_info_trees
/-- The full rows at the lifts, the rows of the walk. -/
local notation "ROWL" => fun ρ {_u _v} e ℓ h s tu tv eu ev c =>
  WL.fullRowOfL T readers hreaders mat Aw hsize ρ e ℓ h s tu tv eu ev c
without_info_trees
/-- The handle of the occurrences of the route. -/
local notation "OCCH" => routeOccH Tb R₀ d T readers hreaders un hun act (PT) (DT) hunlo hS (HC) (OUTL) (ROWL)
  (routeOccOK M T readers hreaders (OUTL) mat Aw act) hrep code
without_info_trees
/-- The hook of the island cores of the route at the lifts. -/
local notation "IHL" => routeIHL Tb T readers hreaders act code (IP) (OP) (WS) (AM) Pi Ri closeL localL stripL LH SH PH
without_info_trees
/-- The handle of the readers of the route. -/
local notation "RDH" => routeRdH Tb R₀ d T readers hreaders un hun act (PT) (DT) hunlo hS (HC) couponOut carries leaf
  Im (OUTL) (ROWL) (routeOccROK M T readers mat Aw act) hrepR code

/-- **No transport is reached along the outputs of the island cores** where the condition `Qo` excludes the transport
label (the premise `hntT`). -/
theorem tupleOpen_hntT (hQ : ∀ l a b y off ρ, Qo (.table l a b) y off ρ → l ≠ trLabel) :
    ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (τ : (ART).Sel), (CC') (.table l a b)
      (EvenProg.yseg ys v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → l ≠ trLabel :=
  fun l a b _ _ _ off ρ _ hC => hQ l a b _ off ρ (NodesFit.here _ _ _ off ρ hC.1)

include hlo hdual hmate in
/-- **The frame program retypes the input of every word leaf** (the premise `hrtP` at `rtP := rtFrProgram`), on a table of
the environment reading the references, at the context of the typed decorated program. -/
theorem tupleOpen_hrtP (hact1 : ∀ g, act 1 g = g) (htab : TabReads T un (PT) (DT) e.2.1.2) {vals' : List RT.Perms}
    (hctx : e.2.2.1.1.1 = ((PT), lensOf (PT), vals')) :
    ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → IsWordNode s → (∀ l a b, s ≠ .table l a b) → ∀ off (ρ t
      : H) (τ : (ART).Sel), (CC') s (EvenProg.yseg ys v s) off ρ τ →
      (rtFrProgram Tb LB Gl R₀ d T readers hreaders un hun act).run (e, (5, EvenProg.rootAt q s, v, off, (ρ, 1, t),
        encTyped T un e.2.1.2 τ.1)) = (e, (5, EvenProg.rootAt q s, v, off, (ρ, 1, t), encTyped T un e.2.1.2 ((fun
        _ ρ τ => rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ τ) s ρ τ).1)) :=
  fun _ q v _ _ _ _ off ρ t τ _ => rtFrProgram_encTyped Tb LB Gl xl tl loT P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
    (HC) hact1 e htab hctx 5 (EvenProg.rootAt q _) v off (ρ, 1, t) τ

/-- **The program of the island-core entries outputs the output of the typed image of every entry other than a strip**
(the premise `hkfOT` at `kfOP`, `kfOP_run_walk`): along the outputs of the island cores, when `Qo` reads at every
table other than a strip an entry of the table among the listed entries `KFE`, an oracle value of at most `KT` letters
and ports of at most `Kw` letters, on an environment with the windows of bound `Kw`, the words of the typed program,
the context, the slots and the oracle tokens of the typed decorated program. -/
theorem tupleOpen_hkfOT (DT₀ : DecoReading RT) (hDT : DT₀.lo = (DT).lo)
    (hlo' : ∀ x l, (DT).lo (tl x l) = T.lo l (lo₀ x)) (hmate' : ∀ x, T.σ (lo₀ (dualLetter x)) = (T.σ (lo₀ x))⁻¹)
    (hdual' : ∀ x l, tl (dualLetter x) (T.σ (lo₀ x) * l) = dualLetter (tl x l)) (KFE : List (ℕ × Word × Word))
    (Kw KT' KI : ℕ) (hKI : Kw ≤ KI) (hact1 : ∀ g, act 1 g = g)
    (hrtL : ∀ (l : H) (σ : DecoSel RT RT.Perms), NoDupRef σ →
      SelWord.letters (DecoSel.den (PT) (DT) (retypeRef T readers hreaders un hun act (PT) (DT) xl P₁ l σ)) =
        T.word ((untypeSel readers un hun (DecoSel.den (PT) (DT) σ)).map Sigma.fst) l)
    (hc : e.1.1.1 = c.tokens) (hwins : e.2.2.2.1 = windowsOf Kw (eraseDecorated (PT)))
    (hwords : ∀ j, (eraseDecorated (PT)).word j = (typedProgram T lo₀ tl (WS)).word j)
    {lens : List ℕ} {vals' : List RT.Perms} {Ks : ℕ}
    (hctx : e.2.2.1.1.1 = ((PT), lens, vals')) (hfits : EvenProg.DCtx.Fits ((PT), lens, vals') (DT))
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks (DT) ((PT).word j)) (hks : 1 ≤ Ks)
    (hturns : ∀ off, EvenProg.otAt e.2.2.2.2.1 off = (Or off).tokens) (hOr : ∀ off, NoDupRef (Or off))
    (hdw : ∀ l us vs us₂ vs₂ e₁ e₂, table₀ l us vs = some e₁ → table₀ l us₂ vs₂ = some e₂ →
      us.map lo₀ = us₂.map lo₀ → vs.map lo₀ = vs₂.map lo₀ →
        (⟨_, _, e₁⟩ : Σ a b, OExpr R₀.signature a b) = ⟨_, _, e₂⟩)
    (hQ : ∀ l a b y off ρ, Qo (.table l a b) y off ρ → stripL l = false →
      ∃ e₀, table₀ l (portWordAt (WS) a) (portWordAt (WS) b) = some e₀ ∧
        (l, portWordAt (WS) a, portWordAt (WS) b) ∈ KFE ∧ (DecoSel.den (PT) (DT) (Or off)).length ≤ KT' ∧
          (portWordAt (WS) a).length ≤ Kw ∧ (portWordAt (WS) b).length ≤ Kw) :
    ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (t : H) (τ : (ART).Sel), (CC')
      (.table l a b) (EvenProg.yseg ys v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → stripL l = false →
      (kfOP Tb LB Gl d T readers hreaders un hun DT₀ Im lo₀ tl table₀ couponOut hr KFE Kw KT' KI).run (e, (5,
        EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b), v, off, (ρ, 1, t), encTyped T un e.2.1.2
        (rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ τ).1)) = encTyped T un e.2.1.2
      (kfOutT laws T Im lo₀ table₀ (PT) (DT) couponOut l (portWordAt (WS) a) (portWordAt (WS) b) ρ (selTurns hr
        (DecoSel.den (PT) (DT) (Or off))) (rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ τ).1) :=
  fun l a b q v hs off ρ t τ hC hl => kfOP_run_walk Tb LB Gl d T readers hreaders un hun Im lo₀ tl table₀ couponOut hr
    KFE Kw KT' KI act (PT) (DT) hunlo hS (HC) xl P₁ hd₀ rail DT₀ hDT hlo' hmate' hdual' hKI hact1 hrtL Or c e hc hwins
    hwords hctx hfits hsl hks hturns hOr hdw stripL Qo ys hQ l a b q v hs off ρ t τ (NodesFit.here _ _ _ off ρ hC.1)
    hC.2 hl

/-- **The program of the strips outputs the output of the typed image of every strip entry kept on its oracle value**
(the premise `hstripOT`): along the outputs of the island cores, when `Qo` gives the strip table an entry and the
program `stripOP` computes the kept output at every frame of the node whose input has the typed letters of the input
word of the node from its left lift. -/
theorem tupleOpen_hstripOT (hact1 : ∀ g, act 1 g = g)
    (hrtL : ∀ (l : H) (σ : DecoSel RT RT.Perms), NoDupRef σ →
      SelWord.letters (DecoSel.den (PT) (DT) (retypeRef T readers hreaders un hun act (PT) (DT) xl P₁ l σ)) =
        T.word ((untypeSel readers un hun (DecoSel.den (PT) (DT) σ)).map Sigma.fst) l)
    (stripOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))) (List (Tok RT × (H
      × H))) (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))) (aToksBits RT
      H))
    (hQt : ∀ l a b y off ρ, Qo (.table l a b) y off ρ → stripL l = true →
      ∃ e₀, table₀ l (portWordAt (WS) a) (portWordAt (WS) b) = some e₀)
    (hSt : ∀ l a b y off (ρ : H) (σ : DecoSel RT RT.Perms), Qo (.table l a b) y off ρ → stripL l = true →
      NoDupRef σ → SelWord.letters (DecoSel.den (PT) (DT) σ) =
        T.word ((portWordAt (WS) a).map lo₀) (leftLift T.σ ((portWordAt (WS) a).map lo₀) ρ) →
      ∀ (t p yv : ℕ) (t' : H), stripOP.run (e, (t, p, yv, off, (ρ, 1, t'), encTyped T un e.2.1.2 σ)) =
        encTyped T un e.2.1.2 (kfOutST laws T (PT) (DT) Im lo₀ table₀ couponOut l (portWordAt (WS) a)
          (portWordAt (WS) b) ρ (selTurns hr (DecoSel.den (PT) (DT) (Or off))) (Or off) σ)) :
    ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → ∀ off (ρ : H) (t : H) (τ : (ART).Sel), (CC')
      (.table l a b) (EvenProg.yseg ys v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → stripL l = true →
      stripOP.run (e, (5, EvenProg.rootAt q (CExpr.table (S := R₀.signature) l a b), v, off, (ρ, 1, t), encTyped T un
      e.2.1.2 (rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ τ).1)) = encTyped T un e.2.1.2
      (kfOutST laws T (PT) (DT) Im lo₀ table₀ couponOut l (portWordAt (WS) a) (portWordAt (WS) b) ρ (selTurns hr
      (DecoSel.den (PT) (DT) (Or off))) (Or off) (rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ
      τ).1) := by
  intro l a b q v _ off ρ t τ hC hl
  have hq := NodesFit.here _ _ _ off ρ hC.1
  obtain ⟨e₀, he₀⟩ := hQt l a b _ off ρ hq hl
  have hE : CExpr.expandVars (XR) (WS) (.table l a b) = some (⟨_, _, e₀⟩, []) := by
    have he' : (XR).table l (portWordAt (WS) a) (portWordAt (WS) b) = some e₀ := he₀
    simp only [CExpr.expandVars, he']
    rfl
  have hw : TSel.letters ((AL).den τ) = (portWordAt (WS) a).map lo₀ := hC.2 hE
  have hrt := letters_rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ hact1 hrtL ρ τ
  rw [hw] at hrt
  exact hSt l a b _ off ρ _ hq hl (rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ ρ τ).2 hrt 5 _ v t

/-- **The output port word of every strip table exceeds the runs of its oracle value by at most the bound of the
words** (the premise `hLWstrip`): along the outputs of the island cores, when `Qo` bounds the output port word of a
strip table by the runs of its oracle value and a bound `Kb` at most the bound of the words of the walk. -/
theorem tupleOpen_hLWstrip (Kb : ℕ) (hKb : Kb ≤ tdCapLWK Tb LB Gl R₀ H d KT e)
    (hSp : ∀ l a b y off (ρ : H), Qo (.table l a b) y off ρ → stripL l = true → l ≠ trLabel →
      ∀ e', table₀ l (portWordAt (eraseDecorated P₀) a) (portWordAt (eraseDecorated P₀) b) = some e' →
        ∃ x y', Or off = .cat x y' ∧
          (portWordAt (eraseDecorated P₀) b).length ≤ DecoSel.len (PT) x + DecoSel.len (PT) y' + Kb) :
    ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → l ≠ trLabel → stripL l = true → ∀ off (ρ : H)
      (τ : (ART).Sel), (CC') (.table l a b) (EvenProg.yseg ys v (CExpr.table (S := R₀.signature) l a b)) off ρ τ → ∀
      e', table₀ l (portWordAt (eraseDecorated P₀) a) (portWordAt (eraseDecorated P₀) b) = some e' → ∃ x y', Or off =
      .cat x y' ∧ (portWordAt (eraseDecorated P₀) b).length ≤ DecoSel.len (PT) x + DecoSel.len (PT) y' + tdCapLWK Tb
      LB Gl R₀ H d KT e :=
  fun l a b _ _ _ hne hl off ρ _ hC e' he =>
    (hSp l a b _ off ρ (NodesFit.here _ _ _ off ρ hC.1) hl hne e' he).imp fun _ ⟨y', h₁, h₂⟩ =>
      ⟨y', h₁, h₂.trans (Nat.add_le_add_left hKb _)⟩

end Fields

end SymPlGH.Record.Direct
