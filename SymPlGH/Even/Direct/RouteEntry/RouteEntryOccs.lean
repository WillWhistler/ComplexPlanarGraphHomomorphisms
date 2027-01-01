module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupleData
public import SymPlGH.Even.Direct.Route.RouteOccHandle
public import SymPlGH.Even.Direct.Route.RouteReaderOutsR
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryLetIn
public import SymPlGH.Util.WithoutInfoTrees

/-!
# The occurrences of the walk of an entry at a tuple of the domain

Lemma 14.37 (a lifted occurrence is initialised with its decoded key and its occurrence factors, with the
representatives of the transition table), at the lifts of the letters (Section 14).

The table of the occurrences of the walk is the table of the occurrences at the lifts (`routeOccTP`) with the
representatives `hrep` of the rows of the coupons, for inputs of at most `mI` letters, where `mI` bounds the lengths
of the input words of the coupons. Under the condition of the walk at an occurrence of the expression of the
environment the input of the occurrence has the letters of the input word of its coupon (`hletF₁_of_tdWalkC`,
`hletO_of_tdWalkC'`), so at most `mI` letters (`length_le_of_expandVars_occ`, `tdEntry_occ_len`, `tdEntry_occ_len'`).
The program of the occurrences then computes the handle of the occurrences (`tdEntry_occC`), and its output program,
retyped at the right lift, computes the output of the walk at the relift (`tdEntry_occO`, `tdEntry_occO'`): the
output handle reads its input through its untyped selected word (`rtOut_tdHoutLR_reader`), and retyping the annotated
tokens of a term retypes the term (`rtAToks_encTyped`). These are the fields `hoccC`, `hoccO`, `hoccO'` of the data of
an entry at a tuple.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB lensOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  permsBits swBits NoDupRef SmallToks ntok occKeyLBits slotLBits idColLetterBits smallToks_lit smallToks_ref
  smallToks_cat)

section Length

/-- **An input with the letters of the input word of an occurrence has at most `mI` letters**, when `mI` bounds the
lengths of the input words of the coupons. -/
theorem length_le_of_expandVars_occ {L : ExactFieldPresentation} {R₀ : RecordDatum L} {readers : Fin R₀.letters → ℕ}
    {X : CompressedExpansion R₀.signature} {ws : WordProgram} {k : Fin R₀.signature.coupons}
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws (.occ k) = some (E, ps))
    {tu : TSel readers} (hL : TSel.letters tu = E.1) {mI : ℕ}
    (hmI : ∀ j, (R₀.signature.input j).length ≤ mI) : tu.length ≤ mI := by
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, rfl⟩ := hE
  have h : (TSel.letters tu).length ≤ mI := by
    rw [hL]
    exact hmI k
  simpa [TSel.letters] using h

end Length

section Occ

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

variable {P₀ P₁ : DecoProgram} {D₀ : DecoReading R₀} {vz : ℕ → RT.Perms} {κ : ℕ → H}
  {Or Ir : ℕ → DecoSel RT RT.Perms} {c : CExpr R₀.signature} {b : EvenProg.TDBase Tb Gl}
  {e : WEnvL Tb Gl R₀ H d} {vals : List RT.Perms} {Ks : ℕ} {isIslandC : CExpr R₀.signature → Bool}
  {Qn Qb Qo : CExpr R₀.signature → List (Fin d) → ℕ → H → Prop}

variable {Tb} {LB} {Gl} {R₀} {H} {d} {T} {readers} {hreaders} {un} {hun} {act} {xl} {tl} {loT} {hτ} {hcount} {hunlo}
  {hlo} {hdual} {hmate} {hS} {leafP} {LK} {cupFbP} {capFbP} {Pt} {Rd} {clP} {trProgram} {gateEP} {idEP} {s₀} {WG} {WI}
  {trLabel} {letProgram} {emptyP} {LKi} {occTP} {mI} {rdP} {rdOP} {islP} {rtP} {tabOP} {islandTokProgram} {carriesC} {eI} {envInP}
  {lo₀} {hd₀} {rail} {table₀} {letterP} {letter_run} {code} {code₀} {Im} {couponOut} {couponLetters} {cl} {tr} {hr}
  {stripL} {carries} {leaf} {gateE} {idE} {leafCol} {letE} {emptyE} {lo'} {hd'} {hF'} {WL} {Aw} {closeL} {localL}
  {leafL} {KT} {Cw} {ew} {c₀} {hrL} {wsOf} {cOf} {x} {ys} {z} {rec}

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

without_info_trees
/-- The table of the occurrences of the walk with the representatives `hrep`. -/
local notation "OCCTP" => routeOccTP Tb LB R₀ d T readers hreaders (OUTL) (ROWL)
  (routeOccOK M T readers hreaders (OUTL) mat Aw act) hrep code mI
without_info_trees
/-- The output handle at the typed algebra. -/
local notation "HL" => tdHoutL (laws := laws) T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Im lo₀ table₀ (WS)
  couponOut cl tr trLabel hr (OUTL) code Or Ir

/-- **Under the condition of the walk at an occurrence its input has at most `mI` letters** (Lemma 14.37): the condition
gives the letters of the input word of the coupon on the input, where the condition `Qn` at a node gives its
expansion. -/
theorem tdEntry_occ_len (hQn : ∀ s y' off ρ, Qn s y' off ρ → ∃ (E' : Σ u v, OExpr R₀.signature u v) (ps' : List ℕ),
      CExpr.expandVars (XR) (WS) s = some (E', ps'))
    (hmI : ∀ j, (R₀.signature.input j).length ≤ mI) :
    ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (ρ : H) (h : RT.Perms) (t : H) (σ : (ART).Sel),
      (TDW) (.occ k) (EvenProg.yseg (ys) v (.occ k)) off ρ h t σ → ((AL).den σ).length ≤ mI := by
  intro k q v hs off ρ h t σ hC
  obtain ⟨E', ps', hE, hL⟩ := hletF₁_of_tdWalkC T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo
    hlo hdual hmate hS (XR) (WS) (OP) carriesC isIslandC (ys) c (QT) Qb Qo
    (fun s y' off ρ hq => hQn s y' off ρ hq.1) (.occ k) q v hs trivial trivial off ρ h t σ hC
  exact length_le_of_expandVars_occ hE hL hmI

/-- **Under the condition of the walk along the outputs of the island cores at an occurrence its input has at most
`mI` letters** (Lemma 14.37), where the condition `Qo` at a node gives its expansion. -/
theorem tdEntry_occ_len' (hQo : ∀ s y' off ρ, Qo s y' off ρ → ∃ (E' : Σ u v, OExpr R₀.signature u v) (ps' : List ℕ),
      CExpr.expandVars (XR) (WS) s = some (E', ps'))
    (hmI : ∀ j, (R₀.signature.input j).length ≤ mI) :
    ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (ρ : H) (τ : (ART).Sel),
      (CC') (.occ k) (EvenProg.yseg (ys) v (.occ k)) off ρ τ → ((AL).den τ).length ≤ mI := by
  intro k q v hs off ρ τ hC
  obtain ⟨E', ps', hE, hL⟩ := hletO_of_tdWalkC' T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo
    hlo hdual hmate hS (XR) (WS) (OP) (ys) c Qo hQo (.occ k) q v hs trivial off ρ τ hC
  exact length_le_of_expandVars_occ hE hL hmI

/-- **The column equation of the occurrences of the walk** (Lemma 14.37; the field `hoccC` of the data of
an entry at a tuple): with the table of the occurrences at the representatives `hrep` and the bound `mI` of the input
words of the coupons, the program of the occurrences computes the handle of the occurrences of the route. -/
theorem tdEntry_occC (hrep : ∀ (k : Fin R₀.signature.coupons) (g : RT.Perms) (ρ : H) (h : RT.Perms) (s : H)
    (tu : List (Σ a : Fin R₀.letters, Fin (readers a))) (col : Fin M.blocks)
    (eu : tu.map Sigma.fst = R₀.signature.input k)
    (ev : (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders (OUTL)) k g ρ h
      tu).map Sigma.fst = R₀.signature.output k), routeOccOK M T readers hreaders (OUTL) mat Aw act k g ρ h s tu →
    ∃ x : Tb.Entry, Tb.Represents x (WL.fullRowOfL T readers hreaders mat Aw hsize ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g h s tu
      (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders (OUTL)) k g ρ h tu) eu ev col))
    (hocc : occTP = OCCTP) (hQn : ∀ s y' off ρ, Qn s y' off ρ → ∃ (E' : Σ u v, OExpr R₀.signature u v) (ps' : List ℕ),
      CExpr.expandVars (XR) (WS) s = some (E', ps'))
    (hmI : ∀ j, (R₀.signature.input j).length ≤ mI)
    (he : (EvenProg.envLP Tb LB Gl T (XR) letterP letter_run code act code₀).run (((c, P₀), ys), b) = e)
    (hctx : e.2.2.1.1.1 = ((PT), lensOf (PT), vals)) (hfits : EvenProg.DCtx.Fits ((PT), lensOf (PT), vals) (DT))
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks (DT) ((PT).word j)) (hks : 1 ≤ Ks) :
    ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel),
    (CC) (.occ k) (EvenProg.yseg ys v (.occ k)) off st.1 st.2.1 st.2.2 σ →
      (occBPL Tb LB Gl R₀ d readers un hun occTP mI).run
          (e, (0, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1)) =
        fun col => (OCCH) (.occ k) (EvenProg.yseg ys v (.occ k)) off st.1 st.2.1 st.2.2 σ col := by
  subst hocc
  intro k q v hs off st σ hC
  exact occBPL_routeOccTP_walk Tb LB Gl R₀ d T readers hreaders un hun act (PT) (DT) hunlo hS (HC) (OUTL) (ROWL)
    (routeOccOK M T readers hreaders (OUTL) mat Aw act) hrep code (XR) letterP letter_run code₀ c P₀ (ys) b e
    he hctx hfits hsl hks mI k q v hs off st σ (tdEntry_occ_len hQn hmI k q v hs off st.1 st.2.1 st.2.2 σ hC.1)

/-- **The output equation of the occurrences of the walk at the relift** (Lemma 14.37; the field `hoccO` of
the data of an entry at a tuple): the output program of the occurrences, retyped at the right lift of the state,
computes the output of the retyping handle on the input moved by the label of the state. -/
theorem tdEntry_occO (hrep : ∀ (k : Fin R₀.signature.coupons) (g : RT.Perms) (ρ : H) (h : RT.Perms) (s : H)
    (tu : List (Σ a : Fin R₀.letters, Fin (readers a))) (col : Fin M.blocks)
    (eu : tu.map Sigma.fst = R₀.signature.input k)
    (ev : (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders (OUTL)) k g ρ h
      tu).map Sigma.fst = R₀.signature.output k), routeOccOK M T readers hreaders (OUTL) mat Aw act k g ρ h s tu →
    ∃ x : Tb.Entry, Tb.Represents x (WL.fullRowOfL T readers hreaders mat Aw hsize ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g h s tu
      (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders (OUTL)) k g ρ h tu) eu ev col))
    (hocc : occTP = OCCTP) (hQn : ∀ s y' off ρ, Qn s y' off ρ → ∃ (E' : Σ u v, OExpr R₀.signature u v) (ps' : List ℕ),
      CExpr.expandVars (XR) (WS) s = some (E', ps'))
    (hmI : ∀ j, (R₀.signature.input j).length ≤ mI)
    (he : (EvenProg.envLP Tb LB Gl T (XR) letterP letter_run code act code₀).run (((c, P₀), ys), b) = e)
    (hctx : e.2.2.1.1.1 = ((PT), lensOf (PT), vals)) (hfits : EvenProg.DCtx.Fits ((PT), lensOf (PT), vals) (DT))
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks (DT) ((PT).word j)) (hks : 1 ≤ Ks)
    (htab : TabReads T un (PT) (DT) e.2.1.2) :
    ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel),
    (CC) (.occ k) (EvenProg.yseg ys v (.occ k)) off st.1 st.2.1 st.2.2 σ →
      (rtAToksProgram T readers hreaders un hun act).run ((st.1, e.2.2.1.1.1.2.1), (occOutLP Tb LB Gl R₀ d T readers hreaders
        un hun occTP
        mI).run
          (e, (0, EvenProg.rootAt q (.occ k), v, off, st, encTyped T un e.2.1.2 σ.1))) =
        encTyped T un e.2.1.2 ((HO (HR)) (.occ k) (EvenProg.yseg ys v (.occ k)) off st.1
          ((ART).move st.2.1 (permLift (IP (.occ k)) st.1) σ)).1 := by
  subst hocc
  intro k q v hs off st σ hC
  have hden : (AL).den ((ART).move st.2.1 (permLift ((IP) (.occ k)) st.1) σ) =
      (AL).den ((AL).move st.2.1 (permLift ((IP) (.occ k)) st.1) σ) :=
    ((ART).den_move _ _ σ).trans ((AL).den_move _ _ σ).symm
  have hH : (HL) (.occ k) (EvenProg.yseg (ys) v (.occ k)) off st.1
      ((ART).move st.2.1 (permLift ((IP) (.occ k)) st.1) σ) =
      (HL) (.occ k) (EvenProg.yseg (ys) v (.occ k)) off st.1
        ((AL).move st.2.1 (permLift ((IP) (.occ k)) st.1) σ) := by
    simp only [tdHoutL]
    rw [hden]
  rw [occOutLP_routeOccTP_walk Tb LB Gl R₀ d T readers hreaders un hun act (PT) (DT) hunlo hS (HC) (OUTL) (ROWL)
      (routeOccOK M T readers hreaders (OUTL) mat Aw act) hrep code (XR) letterP letter_run code₀ c P₀ (ys) b
      e he hctx hfits hsl hks Im lo₀ table₀ couponOut cl tr trLabel hr Or Ir mI k q v hs off st σ
      (tdEntry_occ_len hQn hmI k q v hs off st.1 st.2.1 st.2.2 σ hC.1),
    rtAToksProgram_run, rtAToks_encTyped xl tl loT P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS (HC)
      (act_one_of hτ.act hτ.mul) htab (fun a => by rw [hctx]; exact CompileProg.lensOf_getD _ a),
    rtOut_tdHoutLR_reader xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS Im lo₀ table₀ (WS) couponOut cl
      tr trLabel hr (OUTL) code stripL Or Ir (s := .occ k) (_root_.Or.inl ⟨k, rfl⟩), hH]

/-- **The output equation of the occurrences of the walk along the outputs of the island cores at the relift**
(Lemma 14.37; the field `hoccO'` of the data of an entry at a tuple): at the label `1` the output program
of the occurrences, retyped at the right lift, computes the output of the retyping handle on the input itself. -/
theorem tdEntry_occO' (hrep : ∀ (k : Fin R₀.signature.coupons) (g : RT.Perms) (ρ : H) (h : RT.Perms) (s : H)
    (tu : List (Σ a : Fin R₀.letters, Fin (readers a))) (col : Fin M.blocks)
    (eu : tu.map Sigma.fst = R₀.signature.input k)
    (ev : (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders (OUTL)) k g ρ h
      tu).map Sigma.fst = R₀.signature.output k), routeOccOK M T readers hreaders (OUTL) mat Aw act k g ρ h s tu →
    ∃ x : Tb.Entry, Tb.Represents x (WL.fullRowOfL T readers hreaders mat Aw hsize ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g h s tu
      (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders (OUTL)) k g ρ h tu) eu ev col))
    (hocc : occTP = OCCTP) (hQo : ∀ s y' off ρ, Qo s y' off ρ → ∃ (E' : Σ u v, OExpr R₀.signature u v) (ps' : List ℕ),
      CExpr.expandVars (XR) (WS) s = some (E', ps'))
    (hmI : ∀ j, (R₀.signature.input j).length ≤ mI)
    (he : (EvenProg.envLP Tb LB Gl T (XR) letterP letter_run code act code₀).run (((c, P₀), ys), b) = e)
    (hctx : e.2.2.1.1.1 = ((PT), lensOf (PT), vals)) (hfits : EvenProg.DCtx.Fits ((PT), lensOf (PT), vals) (DT))
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks (DT) ((PT).word j)) (hks : 1 ≤ Ks)
    (htab : TabReads T un (PT) (DT) e.2.1.2) :
    ∀ k q v, EvenProg.SubAt c 0 0 (.occ k) q v → ∀ off (ρ : H) (t : H) (τ : (ART).Sel),
    (CC') (.occ k) (EvenProg.yseg ys v (.occ k)) off ρ τ →
      (rtAToksProgram T readers hreaders un hun act).run ((ρ, e.2.2.1.1.1.2.1), (occOutLP Tb LB Gl R₀ d T readers hreaders un
        hun occTP mI).run
          (e, (5, EvenProg.rootAt q (.occ k), v, off, (ρ, 1, t), encTyped T un e.2.1.2 τ.1))) =
        encTyped T un e.2.1.2 ((HO (HR)) (.occ k) (EvenProg.yseg ys v (.occ k)) off ρ τ).1 := by
  subst hocc
  intro k q v hs off ρ t τ hC
  rw [occOutLP_routeOccTP_walk_one Tb LB Gl R₀ d T readers hreaders un hun act (PT) (DT) hunlo hS (HC) (OUTL) (ROWL)
      (routeOccOK M T readers hreaders (OUTL) mat Aw act) hrep code (XR) letterP letter_run code₀ c P₀ (ys) b
      e he hctx hfits hsl hks Im lo₀ table₀ couponOut cl tr trLabel hr Or Ir mI k q v hs off ρ t τ
      (tdEntry_occ_len' hQo hmI k q v hs off ρ τ hC),
    rtAToksProgram_run, rtAToks_encTyped xl tl loT P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS (HC)
      (act_one_of hτ.act hτ.mul) htab (fun a => by rw [hctx]; exact CompileProg.lensOf_getD _ a),
    rtOut_tdHoutLR_reader xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS Im lo₀ table₀ (WS) couponOut cl
      tr trLabel hr (OUTL) code stripL Or Ir (s := .occ k) (_root_.Or.inl ⟨k, rfl⟩)]

end Occ

end SymPlGH.Record.Direct
