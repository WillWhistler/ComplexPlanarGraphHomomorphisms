module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripLeftIdent
public import SymPlGH.Even.Direct.Typed.TypedAddrMoveSel
public import SymPlGH.Even.Direct.TD.TDReKeyMove
public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeyOrReached
public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleAt
public import SymPlGH.Even.Direct.RouteStrip.RouteStripHandleFacts
public import SymPlGH.Even.Direct.RouteStrip.RouteStripWordMap
public import SymPlGH.Even.Direct.DecoSelMirrors

/-!
# The selected word of the left outer identity of a word subdivision at the typed copy of its node

See Lemma 14.36 (the word tables at the visits: the left identity uses the top label of the right arm, the union
over its fibres read at the member `μ`) and Lemma 14.37, in the labelled frame of Lemmas 13.19 and 13.25.

The left outer identity of a word subdivision is read on the beginning of the output of its strip coupon, on its moved
input, moved by the top label of the rest; the moves by the unit keep the selected words
(`RowVisit.outSel_strip_leftIdent_den`). At the walk of the route in the relifting algebra, when the oracle value
begins with the typed copy of the node `j` at a lift `λ c` under the unit, that beginning is the untyped selected word
of the copy (`routeStripLeftIdent_out_den`). The copy at `λ c` under the unit reads the untyped selected word of the
copy at `λ` (`untypeSel_den_shift`), and at the lift `λ` of the copy that word moved by the top label `τ` is the
selected word of the copy at `λ` under `τ` (`selWord_moveSel_den_typedAddr_one`). So when the left lift of the left
outer identity is `λ`, its selected word read at that lift is the typed copy of `j` at `λ` under the top label
(`routeStripLeftIdent_sel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

section LeftDen

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (readers : Fin n → ℕ)
  {S : CouponSignature n} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}

namespace RowVisit

variable (v : RowVisit S H Z (fun z => (AL z).Sel) d) {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {C : CExpr S}

/-- **The output of the left outer identity of a word subdivision is the beginning of the output of its strip coupon
on its moved input, moved by the top label of the rest** (Lemmas 13.25 and 14.37): when the moves by the unit keep the
selected words, the output of the strip coupon on the input of the subdivision moved by the unit begins with a word
`pre` of the length of the input of the left identity, and that identity keeps the selected word of its input. -/
theorem outSel_strip_leftIdent_den (hact1 : ∀ t, act t 1 = 1) (hmv1 : ∀ (l : H) x, mv 1 l x = x) (z : Z)
    (pre rest : List (Σ a : Fin n, Fin (readers a)))
    (hS : (AL z).den (HoutL z (.table l a b) ((v.y z).take (nVars (CExpr.table (S := S) l a b))) v.off v.ρ
      ((AL z).move 1 (permLift (inProgram (.table l a b)) v.ρ) (v.σ z))) = pre ++ rest)
    (hid : ∀ y' off' ρ' σ', (AL z).den (HoutL z (.identity w₁) y' off' ρ' σ') = (AL z).den σ')
    (hlen : inLen ws (CExpr.identity (S := S) w₁) = pre.length) :
    ((v.compR code act inProgram outP ws AL HoutL (.table l a b) (.tensor (.identity w₁) (.tensor C
        (.identity w₂)))).tensorL code act inProgram outP ws AL (.identity w₁) (.tensor C (.identity w₂))).outSel readers
        code act inProgram outP ws AL HoutL z =
      mv (topCL code act inProgram outP (.tensor C (.identity w₂))
          (((v.y z).drop (nVars (CExpr.table (S := S) l a b))).drop (nVars (CExpr.identity (S := S) w₁))) v.ρ)
        (permLift (inProgram (.identity w₁)) (permLift (outP (.tensor C (.identity w₂))) v.ρ)) pre := by
  simp only [outSel, RowVisit.tensorL, RowVisit.compR, outOL, hact1, mul_one]
  rw [hid, (AL z).den_move, hmv1, (AL z).den_move, (AL z).den_take, hS, hlen, List.take_left]

end RowVisit

end LeftDen

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)

section Key

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (C.datum f conj) laws q) (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A)
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ}
  {N : ℕ} (Wk : CoreWalk (C.datum f conj) (routeSignatureM C₀ f conj) (Equiv.Perm R) d'
    ((routeLifted C f conj s).moveSel readers hreaders) (Fin N → Fin q))
  (Ev : CoreEval Wk M hsize Λ val)
  (ok : Equiv.Perm R → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
  (un : Fin (C.datum f conj).letters → Fin (2 * names.length))
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLifted C f conj s).lo l a) = a)
  (lo : Letter → Fin (2 * names.length)) (tl : Letter → Equiv.Perm R → Letter) (P : DecoProgram)
  (DT : (Fin N → Fin q) → DecoReading (C.datum f conj))
  (hmate : ∀ x, (routeLifted C f conj s).σ (lo (dualLetter x)) = ((routeLifted C f conj s).σ (lo x))⁻¹)
  (hdl : ∀ x l, tl (dualLetter x) ((routeLifted C f conj s).σ (lo x) * l) = dualLetter (tl x l))
  (hlo : ∀ z x l, (DT z).lo (tl x l) = (routeLifted C f conj s).lo l (lo x))
  (hS' : (routeLifted C f conj s).ActsOnSorts readers hreaders Wk.act)
  (hcons : ∀ z (a : ℕ) (m : (C.datum f conj).Perms) (b : Bool),
    SelWord.letters (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z) (.ref a m b)) =
      (routeLifted C f conj s).word ((SelWord.letters (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P)
        (DT z) (.ref a m b))).map un) (refLift (routeLifted C f conj s) un (typedDecoProgram (routeLifted C f conj s)
          lo tl P) (DT z) a b))
  {mat : ∀ k, Matrix (WordIdx (routeLifted C f conj s).dim ((C₀.datum f conj).signature.output k))
    (WordIdx (routeLifted C f conj s).dim ((C₀.datum f conj).signature.input k)) L.K}
  (I : (routeLifted C f conj s).CouponImage mat) (lo₀ : Letter → Fin (2 * names.length))
  (table₀ : ℕ → (u v : Word) → Option (OExpr (C₀.datum f conj).signature (u.map lo₀) (v.map lo₀)))
  (couponOut : Fin (C.datum f conj).signature.coupons → (C.datum f conj).Perms → SelWord (C.datum f conj) →
    SelWord (C.datum f conj))
  (cl : ℕ → Fin (C.datum f conj).letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ)
  (hr' : ∀ a, (C.datum f conj).readerCount a ≤ d')
  (couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (stripL : ℕ → Bool) (Or Ir : (Fin N → Fin q) → ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)
  (hd₀ : ∀ x, lo₀ (dualLetter x) = (C₀.datum f conj).withMirrors.dual (lo₀ x)) (rail : Letter → Bool)
  (lo' : Letter → Fin (C.datum f conj).letters) (hrL : ∀ a, readers a ≤ d')
  (wp : CExpr (C₀.datum f conj).signature → List ℕ)


set_option hygiene false in
/-- The reading of the typed program at a tuple, at the typed datum. -/
local notation "𝔻" z:max => tdReading (R₀ := C₀.datum f conj) (D₀Z z) loT un hcount (vZ z) P Wk.act κ

set_option hygiene false in
/-- The relifting algebra at a tuple. -/
local notation "𝔸" z:max => liftSelReliftTD (R₀ := C₀.datum f conj) lo tl loT hτ P (D₀Z z) un hcount (vZ z) κ hun
  hunlo hlo' hdl hmate hS'

set_option hygiene false in
/-- The retyping handle at the lifts of the nodes at a tuple, over the datum, read at the expressions over the datum
with mirrors. -/
local notation "ℍ" z:max => pushSig (C₀.datum f conj).embedIdx (rtOut (R₀ := C₀.datum f conj) lo tl loT hτ P (D₀Z z) un
  hcount (vZ z) κ hun hunlo hlo' hdl hmate hS'
  (tdHoutLR (R₀ := C₀.datum f conj) laws (routeLifted C f conj s) readers hreaders un hun Wk.act
    (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) hunlo hS'
    (refCons_typed (routeLifted C f conj s) un lo tl P (𝔻 z) hmate hdl
      (hlo' : ∀ x l, (𝔻 z).lo (tl x l) = (routeLifted C f conj s).lo l (lo x)) hunlo)
    I lo₀ table₀ Wk.ws couponOut cl tr trLabel hr' couponOutLₚ Wk.code lo P stripL (Or z) (Ir z)))

include hunlo hmate hdl in
/-- **The output of the left outer identity of a word subdivision in the relifting algebra is the untyped beginning of
its oracle value, moved by the top label of the rest** (Lemmas 13.25, 14.36 and 14.37): at a walk
whose algebras are the relifting algebras at the typed readings of the tuples and whose output handle retypes the
outputs of the handle at the lifts of the nodes, at a word subdivision whose oracle value at the strip coupon is
`x · y` with `x` of the length of the left outer identity, the left outer identity outputs the untyped selected word of
`x` moved by the top label of the tensor product of the child and the right outer identity, at the left lift of the
left outer identity. -/
theorem routeStripLeftIdent_out_den {w : CoreVisit.Of Wk}
    (loT : Letter → Fin (C.datum f conj).letters) {τ : Equiv.Perm R → Equiv.Perm (Σ s, Fin ((C.datum f conj).slots s))}
    (hτ : SlotTwist (routeLifted C f conj s) A Wk.act readers hreaders τ)
    (D₀Z : (Fin N → Fin q) → DecoReading (C₀.datum f conj))
    (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
    (vZ : (Fin N → Fin q) → ℕ → (C.datum f conj).Perms) (κ : ℕ → Equiv.Perm R)
    (hlo' : ∀ x l, loT (tl x l) = (routeLifted C f conj s).lo l (lo x))
    (couponOutLₚ : Equiv.Perm R → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers)
    (hAL : ∀ z, Wk.AL z = 𝔸 z) (hHout : ∀ z, HEq (Wk.HoutL z) (ℍ z))
    (hO : ∀ z off, EvenProg.NoDupRef (Or z off)) {l : ℕ} {a b w₁ w₂ : ℕ × Bool}
    {Cc : CExpr (routeSignatureM C₀ f conj)} (hl : l ≠ trLabel) (hs : stripL l = true)
    (table₀ₘ : ℕ → (u v : Word) → Option (OExpr (routeSignatureM C₀ f conj) (u.map lo₀) (v.map lo₀)))
    (htab : table₀ₘ = mirrorTable (R := C₀.datum f conj) lo₀ table₀)
    {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ}
    (hE : CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws
      (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) = some (E, ps))
    (hUt : ∀ l' (u v : Word) (e' : OExpr (C₀.datum f conj).signature (u.map lo₀) (v.map lo₀)),
      table₀ l' u v = some e' → Expr.Untwisted (routeLifted C f conj s).σ e')
    (hA1 : A 1 = 1)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt (R := C₀.datum f conj) lo₀ hd₀ rail table₀)
      (letterCupOf (R := C₀.datum f conj) lo₀ hd₀) Wk.ws c)
    (hQt : ∀ z, D z → ∃ y, routeQt (R₀ := C₀.datum f conj) (routeLifted C f conj s) readers Wk.act
      (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) lo₀ hd₀ rail table₀ Wk.ws trLabel hr' Wk.code A lo'
      tl hrL wp (laws := laws) (mat := mat) (Or z) (Ir z) (.table l a b) y w.row.off w.row.ρ)
 :
    ∀ z, D z → ∀ x y : DecoSel (C.datum f conj) (C.datum f conj).Perms, Or z w.row.off = .cat x y →
      DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) x = (portWordAt Wk.ws w₁).length →
      RowVisit.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL
      ((w.row.compR Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL (.table l a b) (.tensor (.identity w₁)
        (.tensor Cc (.identity w₂)))).tensorL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL (.identity w₁)
        (.tensor Cc (.identity w₂))) z =
      (routeLifted C f conj s).moveSel readers hreaders
        (topCL Wk.code Wk.act Wk.inProgram Wk.outP (.tensor Cc (.identity w₂))
          (((w.row.y z).drop (nVars (CExpr.table (S := routeSignatureM C₀ f conj) l a b))).drop
            (nVars (CExpr.identity (S := routeSignatureM C₀ f conj) w₁))) w.row.ρ)
        (permLift (Wk.inProgram (.identity w₁)) (permLift (Wk.outP (.tensor Cc (.identity w₂))) w.row.ρ))
        (untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) x)) := by
  intro z hz x y hOr hx
  subst htab
  obtain ⟨⟨exm, hem⟩, -⟩ := strip_table_of_expand (R := (C₀.datum f conj).withMirrors) lo₀ hd₀ rail
    (mirrorTable (R := C₀.datum f conj) lo₀ table₀) Wk.ws hE
  obtain ⟨ex, he, -⟩ := (mirrorTable_eq_some (R := C₀.datum f conj) lo₀ table₀ l _ _ exm).mp hem
  have hU := hUt _ _ _ ex he
  obtain ⟨yq, hq⟩ := hQt z hz
  obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp (routeQt_slotLabels_isSome (R₀ := C₀.datum f conj)
    (routeLifted C f conj s) readers hreaders Wk.act (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) I lo₀
    hd₀ rail table₀ Wk.ws trLabel hr' Wk.code A lo' tl hrL wp hA1 (act_one_of hτ.act hτ.mul) hwp (Or z) (Ir z) hq ex
    hU he)
  have key : ∀ {A₁ A₂ : LiftSelAlg (2 * names.length) readers (C.datum f conj).Perms (Equiv.Perm R)
      ((routeLifted C f conj s).moveSel readers hreaders)} (_ : A₁ = A₂) {σ₁ : A₁.Sel} {σ₂ : A₂.Sel},
      HEq σ₁ σ₂ → A₁.den σ₁ = A₂.den σ₂ := by
    intro A₁ A₂ hA σ₁ σ₂ h
    subst hA
    obtain rfl := eq_of_heq h
    rfl
  obtain ⟨σ', hσ'⟩ : ∃ σ' : (𝔸 z).Sel, HEq σ'
      ((Wk.AL z).move 1 (permLift (Wk.inProgram (.table l a b)) w.row.ρ) (w.row.σ z)) :=
    ⟨cast (congrArg LiftSelAlg.Sel (hAL z)) _, cast_heq _ _⟩
  obtain ⟨rest, hrest⟩ := den_rtOut_strip_prefix (R₀ := C₀.datum f conj) (T := routeLifted C f conj s) lo tl loT hτ P
    (D₀Z z) un hcount (vZ z) κ hun hunlo hlo' hdl hmate hS' I lo₀ table₀ Wk.ws couponOut cl tr trLabel hr' couponOutLₚ
    Wk.code
    stripL (Or z) (Ir z) (hO z) hl hs ((w.row.y z).take (nVars (CExpr.table (S := routeSignatureM C₀ f conj) l a b)))
    w.row.off
    w.row.ρ σ' hOr he hU hℓ
  have hS1 : (Wk.AL z).den (Wk.HoutL z (.table l a b)
      ((w.row.y z).take (nVars (CExpr.table (S := routeSignatureM C₀ f conj) l a b))) w.row.off w.row.ρ
      ((Wk.AL z).move 1 (permLift (Wk.inProgram (.table l a b)) w.row.ρ) (w.row.σ z))) =
      untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) x) ++
        (show TSel readers from rest) := by
    have h1 := den_outOL_algEq Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (hAL z) (hHout z) (.table l a b)
      ((w.row.y z).take (nVars (CExpr.table (S := routeSignatureM C₀ f conj) l a b))) w.row.off w.row.ρ hσ'.symm
    refine h1.trans ((congrArg (𝔸 z).den (congrFun (congrFun (congrFun (congrFun
      (pushHout_table (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A)
      (readers := readers) (hreaders := hreaders) (Wk := Wk) (un := un) (hun := hun) (hunlo := hunlo) (lo := lo)
      (tl := tl) (P := P) (hmate := hmate) (hdl := hdl) (hS' := hS') (I := I) (lo₀ := lo₀) (table₀ := table₀)
      (couponOut := couponOut) (cl := cl) (tr := tr) (trLabel := trLabel) (hr' := hr') (stripL := stripL) (Or := Or)
      (Ir := Ir) (loT := loT) (hτ := hτ) (D₀Z := D₀Z) (hcount := hcount) (vZ := vZ) (κ := κ) (hlo' := hlo')
      (couponOutLₚ := couponOutLₚ) (z := z) (l := l) (a := a) (b := b)) _) _) _) σ')).trans hrest)
  have hid : ∀ y' off' ρ' σ'', (Wk.AL z).den (Wk.HoutL z (.identity w₁) y' off' ρ' σ'') = (Wk.AL z).den σ'' := by
    intro y' off' ρ' σ''
    obtain ⟨σ₃, h₃⟩ : ∃ σ₃ : (𝔸 z).Sel, HEq σ₃ σ'' := ⟨cast (congrArg LiftSelAlg.Sel (hAL z)) _, cast_heq _ _⟩
    have h1 := den_outOL_algEq Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (hAL z) (hHout z) (.identity w₁) y' off' ρ'
      h₃.symm
    exact h1.trans ((den_pushHout_identity (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A)
      (readers := readers) (hreaders := hreaders) (Wk := Wk) (un := un) (hun := hun) (hunlo := hunlo) (lo := lo)
      (tl := tl) (P := P) (hmate := hmate) (hdl := hdl) (hS' := hS') (I := I) (lo₀ := lo₀) (table₀ := table₀)
      (couponOut := couponOut) (cl := cl) (tr := tr) (trLabel := trLabel) (hr' := hr') (stripL := stripL) (Or := Or)
      (Ir := Ir) (loT := loT) (hτ := hτ) (D₀Z := D₀Z) (hcount := hcount) (vZ := vZ) (κ := κ) (hlo' := hlo')
      (couponOutLₚ := couponOutLₚ) (z := z) (hO := hO z) (w := w₁) (ys := y')
      (off := off') (ρ := ρ') (σ := σ₃)).trans (key (hAL z).symm h₃))
  have hlen : inLen Wk.ws (CExpr.identity (S := routeSignatureM C₀ f conj) w₁) =
      (untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) x)).length := by
    show (portWordAt Wk.ws w₁).length = _
    rw [untypeSel, List.length_map, ← DecoSel.len_eq, hx]
  exact RowVisit.outSel_strip_leftIdent_den readers w.row (act_one_of_slotTwist hτ)
    (fun l' x' => (routeLifted C f conj s).moveSel_one readers hreaders l' x') z _ rest hS1 hid hlen

set_option hygiene false in
/-- The left lift of the left outer identity of the word subdivision `w`. -/
local notation "𝕝" => permLift (Wk.inProgram (.identity w₁)) (permLift (Wk.outP (.tensor Cc (.identity w₂))) w.row.ρ)

set_option maxHeartbeats 2000000 in
include hunlo hmate hdl in
/-- **The selected word of the left outer identity of a word subdivision at its left lift is the typed copy of its
node under the top label of the rest** (Lemmas 13.19, 13.25, 14.36 and 14.37): under the premises of
`routeStripLeftIdent_out_den`, at a word subdivision whose oracle value at the strip coupon begins with the typed copy
of the node `j` at the lift `λ c` under the unit, `λ` the left lift of the left outer identity, and whose node `j` has
the length of the port of the left outer identity, the selected word of the left outer identity read at `λ` is the
typed copy of `j` at `λ` under the top label of the tensor product of the child and the right outer identity. -/
theorem routeStripLeftIdent_sel {w : CoreVisit.Of Wk}
    (loT : Letter → Fin (C.datum f conj).letters) {τ : Equiv.Perm R → Equiv.Perm (Σ s, Fin ((C.datum f conj).slots s))}
    (hτ : SlotTwist (routeLifted C f conj s) A Wk.act readers hreaders τ)
    (D₀Z : (Fin N → Fin q) → DecoReading (C₀.datum f conj))
    (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
    (vZ : (Fin N → Fin q) → ℕ → (C.datum f conj).Perms) (κ : ℕ → Equiv.Perm R)
    (hlo' : ∀ x l, loT (tl x l) = (routeLifted C f conj s).lo l (lo x))
    (couponOutLₚ : Equiv.Perm R → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers)
    (hAL : ∀ z, Wk.AL z = 𝔸 z) (hHout : ∀ z, HEq (Wk.HoutL z) (ℍ z))
    (hO : ∀ z off, EvenProg.NoDupRef (Or z off)) {l : ℕ} {a b w₁ w₂ : ℕ × Bool}
    {Cc : CExpr (routeSignatureM C₀ f conj)} (hl : l ≠ trLabel) (hs : stripL l = true)
    (table₀ₘ : ℕ → (u v : Word) → Option (OExpr (routeSignatureM C₀ f conj) (u.map lo₀) (v.map lo₀)))
    (htab : table₀ₘ = mirrorTable (R := C₀.datum f conj) lo₀ table₀)
    {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ}
    (hE : CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws
      (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) = some (E, ps))
    (hUt : ∀ l' (u v : Word) (e' : OExpr (C₀.datum f conj).signature (u.map lo₀) (v.map lo₀)),
      table₀ l' u v = some e' → Expr.Untwisted (routeLifted C f conj s).σ e')
    (hA1 : A 1 = 1)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt (R := C₀.datum f conj) lo₀ hd₀ rail table₀)
      (letterCupOf (R := C₀.datum f conj) lo₀ hd₀) Wk.ws c)
    (hQt : ∀ z, D z → ∃ y, routeQt (R₀ := C₀.datum f conj) (routeLifted C f conj s) readers Wk.act
      (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) lo₀ hd₀ rail table₀ Wk.ws trLabel hr' Wk.code A lo'
      tl hrL wp (laws := laws) (mat := mat) (Or z) (Ir z) (.table l a b) y w.row.off w.row.ρ)
    (j : ℕ) (c : Equiv.Perm R)
    (hOr : ∀ z, D z → ∃ y, Or z w.row.off = .cat (.cat (.ref (typedAddr j (𝕝 * c)) 1 true) (.lit [])) y)
    (hx : P.len j = (portWordAt Wk.ws w₁).length) :
    ∀ z, D z →
      (routeLifted C f conj s).selWord readers hreaders
        (RowVisit.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL
          ((w.row.compR Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL (.table l a b) (.tensor (.identity w₁)
            (.tensor Cc (.identity w₂)))).tensorL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL (.identity w₁)
            (.tensor Cc (.identity w₂))) z) 𝕝 =
        DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z)
          (.ref (typedAddr j 𝕝) (topCL Wk.code Wk.act Wk.inProgram Wk.outP (.tensor Cc (.identity w₂))
            (((w.row.y z).drop (nVars (CExpr.table (S := routeSignatureM C₀ f conj) l a b))).drop
              (nVars (CExpr.identity (S := routeSignatureM C₀ f conj) w₁))) w.row.ρ) true) := by
  intro z hz
  obtain ⟨y, hy⟩ := hOr z hz
  have hlen : DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P)
      (DecoSel.cat (R := C.datum f conj) (G := (C.datum f conj).Perms) (.ref (typedAddr j (𝕝 * c)) 1 true)
        (.lit [])) = (portWordAt Wk.ws w₁).length := by
    simp only [DecoSel.len, List.length_nil, add_zero]
    exact (len_typedAddr_deco (routeLifted C f conj s) lo tl P hmate hdl _ _).trans hx
  have h := routeStripLeftIdent_out_den C f conj s laws C₀ A readers hreaders Wk D un hun hunlo lo tl P hmate hdl hS'
    I lo₀ table₀ couponOut cl tr trLabel hr' stripL Or Ir hd₀ rail lo' hrL wp loT hτ D₀Z hcount vZ κ hlo' couponOutLₚ
    hAL hHout hO hl hs table₀ₘ htab hE hUt hA1 hwp hQt z hz _ y hy hlen
  rw [h]
  have hcat : untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z)
      (DecoSel.cat (R := C.datum f conj) (G := (C.datum f conj).Perms) (.ref (typedAddr j (𝕝 * c)) 1 true)
        (.lit []))) =
      untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z)
        (.ref (typedAddr j 𝕝) 1 true)) := by
    have hs1 := untypeSel_den_shift (R₀ := C₀.datum f conj) (T := routeLifted C f conj s) (A := A) (act := Wk.act)
      (readers := readers) (hreaders := hreaders) lo tl loT hτ P (D₀Z z) un hcount (vZ z) κ hun hunlo hlo' hdl c j 𝕝 1
      true
    rw [act_one_of_slotTwist hτ] at hs1
    simp only [DecoSel.den, List.append_nil]
    exact hs1
  rw [hcat]
  exact selWord_moveSel_den_typedAddr_one (R₀ := C₀.datum f conj) (routeLifted C f conj s) readers hreaders un hun
    Wk.act hS' lo tl P (𝔻 z) hmate hdl hlo' hunlo (act_one_of hτ.act hτ.mul) j 𝕝 _

include hunlo hmate hdl in
/-- **The selected word of the left outer identity of a word subdivision on an empty node is empty, as is the typed
copy of the node** (Lemmas 13.25 and 14.36): under the premises on the algebras and the handle of
`routeStripLeftIdent_out_den`, when the node `j` and the port of the left outer identity are empty. -/
theorem routeStripLeftIdent_sel_nil {w : CoreVisit.Of Wk}
    (loT : Letter → Fin (C.datum f conj).letters) {τ : Equiv.Perm R → Equiv.Perm (Σ s, Fin ((C.datum f conj).slots s))}
    (hτ : SlotTwist (routeLifted C f conj s) A Wk.act readers hreaders τ)
    (D₀Z : (Fin N → Fin q) → DecoReading (C₀.datum f conj))
    (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
    (vZ : (Fin N → Fin q) → ℕ → (C.datum f conj).Perms) (κ : ℕ → Equiv.Perm R)
    (hlo' : ∀ x l, loT (tl x l) = (routeLifted C f conj s).lo l (lo x))
    (couponOutLₚ : Equiv.Perm R → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers)
    (hAL : ∀ z, Wk.AL z = 𝔸 z) (hHout : ∀ z, HEq (Wk.HoutL z) (ℍ z))
    (hO : ∀ z off, EvenProg.NoDupRef (Or z off)) {l : ℕ} {a b w₁ w₂ : ℕ × Bool}
    {Cc : CExpr (routeSignatureM C₀ f conj)} (j : ℕ) (hj : P.len j = 0)
    (hx : (portWordAt Wk.ws w₁).length = 0) :
    ∀ z,
      (routeLifted C f conj s).selWord readers hreaders
        (RowVisit.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL
          ((w.row.compR Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL (.table l a b) (.tensor (.identity w₁)
            (.tensor Cc (.identity w₂)))).tensorL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL (.identity w₁)
            (.tensor Cc (.identity w₂))) z) 𝕝 =
        DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z)
          (.ref (typedAddr j 𝕝) (topCL Wk.code Wk.act Wk.inProgram Wk.outP (.tensor Cc (.identity w₂))
            (((w.row.y z).drop (nVars (CExpr.table (S := routeSignatureM C₀ f conj) l a b))).drop
              (nVars (CExpr.identity (S := routeSignatureM C₀ f conj) w₁))) w.row.ρ) true) := by
  intro z
  have key : ∀ {A₁ A₂ : LiftSelAlg (2 * names.length) readers (C.datum f conj).Perms (Equiv.Perm R)
      ((routeLifted C f conj s).moveSel readers hreaders)} (_ : A₁ = A₂) {σ₁ : A₁.Sel} {σ₂ : A₂.Sel},
      HEq σ₁ σ₂ → A₁.den σ₁ = A₂.den σ₂ := by
    intro A₁ A₂ hA σ₁ σ₂ h
    subst hA
    obtain rfl := eq_of_heq h
    rfl
  have hid : ∀ y' off' ρ' σ'', (Wk.AL z).den (Wk.HoutL z (.identity w₁) y' off' ρ' σ'') = (Wk.AL z).den σ'' := by
    intro y' off' ρ' σ''
    obtain ⟨σ₃, h₃⟩ : ∃ σ₃ : (𝔸 z).Sel, HEq σ₃ σ'' := ⟨cast (congrArg LiftSelAlg.Sel (hAL z)) _, cast_heq _ _⟩
    have h1 := den_outOL_algEq Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (hAL z) (hHout z) (.identity w₁) y' off' ρ'
      h₃.symm
    exact h1.trans ((den_pushHout_identity (C := C) (f := f) (conj := conj) (s := s) (laws := laws) (C₀ := C₀) (A := A)
      (readers := readers) (hreaders := hreaders) (Wk := Wk) (un := un) (hun := hun) (hunlo := hunlo) (lo := lo)
      (tl := tl) (P := P) (hmate := hmate) (hdl := hdl) (hS' := hS') (I := I) (lo₀ := lo₀) (table₀ := table₀)
      (couponOut := couponOut) (cl := cl) (tr := tr) (trLabel := trLabel) (hr' := hr') (stripL := stripL) (Or := Or)
      (Ir := Ir) (loT := loT) (hτ := hτ) (D₀Z := D₀Z) (hcount := hcount) (vZ := vZ) (κ := κ) (hlo' := hlo')
      (couponOutLₚ := couponOutLₚ) (z := z) (hO := hO z) (w := w₁) (ys := y')
      (off := off') (ρ := ρ') (σ := σ₃)).trans (key (hAL z).symm h₃))
  have h := RowVisit.outSel_strip_leftIdent_den readers w.row (code := Wk.code) (act := Wk.act) (inProgram := Wk.inProgram)
    (outP := Wk.outP) (ws := Wk.ws) (AL := Wk.AL) (HoutL := Wk.HoutL) (l := l) (a := a) (b := b) (C := Cc) (w₂ := w₂)
    (act_one_of_slotTwist hτ)
    (fun l' x' => (routeLifted C f conj s).moveSel_one readers hreaders l' x') z [] _ (List.nil_append _).symm hid
    (by show (portWordAt Wk.ws w₁).length = 0; exact hx)
  rw [h]
  have hl0 : (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z)
      (.ref (typedAddr j 𝕝) (topCL Wk.code Wk.act Wk.inProgram Wk.outP (.tensor Cc (.identity w₂))
        (((w.row.y z).drop (nVars (CExpr.table (S := routeSignatureM C₀ f conj) l a b))).drop
          (nVars (CExpr.identity (S := routeSignatureM C₀ f conj) w₁))) w.row.ρ) true)).length = 0 := by
    rw [← DecoSel.len_eq]
    simp only [DecoSel.len]
    exact (len_typedAddr_deco (routeLifted C f conj s) lo tl P hmate hdl _ _).trans hj
  exact (List.eq_nil_of_length_eq_zero hl0).symm

include hunlo hmate hdl in
/-- **The selected word of the left outer identity of every reached word subdivision, from its split strip value**
(Lemmas 13.19, 13.25, 14.36 and 14.37): under the premises of `routeStripLeftIdent_sel`, at
every reached word subdivision whose key lists a node `n` read forward and then as its dual, with the facts of
its split strip value (`StripKeyRelift`) at a key of the kind `3` (`hKR`), the oracle of the walk read at each tuple as
the typed oracle over the split table at the values of that tuple (`hOrT`, `hvalZ`), its rows (`hrows`), its strip
words (`hsw`), the condition `routeQt` at its strip coupon (`hQt`) and its ports with the far word of `n` (`hports`),
the selected word of its left outer identity read at the left lift `λ` of that identity is the typed copy of `n` at
`λ` under the top label of the tensor product of the child and the right outer identity. -/
theorem routeStripLeftIdent_key_reached
    (loT : Letter → Fin (C.datum f conj).letters) {τ : Equiv.Perm R → Equiv.Perm (Σ s, Fin ((C.datum f conj).slots s))}
    (hτ : SlotTwist (routeLifted C f conj s) A Wk.act readers hreaders τ)
    (D₀Z : (Fin N → Fin q) → DecoReading (C₀.datum f conj))
    (hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a)
    (vZ : (Fin N → Fin q) → ℕ → (C.datum f conj).Perms) (κ : ℕ → Equiv.Perm R)
    (hlo' : ∀ x l, loT (tl x l) = (routeLifted C f conj s).lo l (lo x))
    (couponOutLₚ : Equiv.Perm R → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers)
    (hAL : ∀ z, Wk.AL z = 𝔸 z) (hHout : ∀ z, HEq (Wk.HoutL z) (ℍ z))
    (hO : ∀ z off, EvenProg.NoDupRef (Or z off))
    (hUt : ∀ l' (u v : Word) (e' : OExpr (C₀.datum f conj).signature (u.map lo₀) (v.map lo₀)),
      table₀ l' u v = some e' → Expr.Untwisted (routeLifted C f conj s).σ e')
    (hA1 : A 1 = 1)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt (R := C₀.datum f conj) lo₀ hd₀ rail table₀)
      (letterCupOf (R := C₀.datum f conj) lo₀ hd₀) Wk.ws c)
    (table₀ₘ : ℕ → (u v : Word) → Option (OExpr (routeSignatureM C₀ f conj) (u.map lo₀) (v.map lo₀)))
    (htab : table₀ₘ = mirrorTable (R := C₀.datum f conj) lo₀ table₀)
    (st : ℕ × ℕ → Equiv.Perm R × Fin (2 * names.length)) (tw : ℕ → Equiv.Perm R)
    (htr : ∀ l, stripL l = true → l ≠ trLabel)
    {leafL : ℕ → Bool} {nC : ℕ} {carriesW : Fin (routeSignatureM C₀ f conj).coupons → Bool}
    (p₀ : CoreVisit.Of Wk × ℕ × ℕ) (Tm : List (ℕ × DecoSel (C₀.datum f conj).withMirrors ℕ))
    (Xk : CompressedExpansion (C₀.datum f conj).signature) (hXlo : Xk.letterOf = lo) (wsK : WordProgram)
    (wpK : CExpr (C₀.datum f conj).signature → List ℕ)
    (hreaders₀ : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) =
      (C₀.datum f conj).readerCount a)
    (valZ : (Fin N → Fin q) → ℕ → (C.datum f conj).Perms) (cK : CExpr (C₀.datum f conj).signature)
    (Tmb : List (ℕ × DecoSel (C₀.datum f conj) ℕ)) (hTm : Tm = turnsToMirrors Tmb)
    (hKR : ∀ (valK : ℕ → (C.datum f conj).Perms), valK 0 = 1 → ∀ w tv st' l a b rest n,
      CoreReachedAt Wk Ev leafL nC carriesW p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) rest → stripL l = true →
      (Tmb.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
      StripKeyRelift (routeLifted C f conj s) Xk wsK wpK hreaders₀ P st tw stripL trLabel Tmb valK cK w.row.ρ
        w.row.off n ∧ (wordKinds stripL trLabel cK).getD w.row.off 0 = 3)
    (hvalZ : ∀ z, valZ z 0 = 1)
    (hOrT : ∀ w tv st' l a b rest, CoreReachedAt Wk Ev leafL nC carriesW p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) rest → stripL l = true → ∀ z, Or z w.row.off =
        tdOracleL (routeLifted C f conj s) Xk.letterOf hreaders₀ P
          (tableOracle (normTurns P.len (wordKinds stripL trLabel cK) Tmb) (valZ z))
          (slotLiftsC (routeLifted C f conj s) Xk wsK wpK (EvenProg.outPC (routeLifted C f conj s) Xk wsK) 1 cK)
          w.row.off)
    (hE : ∀ w tv st' l a b w₁ Cc w₂, CoreReachedAt Wk Ev leafL nC carriesW p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      ∃ (E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v) (ps : List ℕ),
        CExpr.expandVars (datumExpansionAt lo₀ hd₀ rail table₀ₘ) Wk.ws
          (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) = some (E, ps))
    (hsw : ∀ w tv st' l a b w₁ Cc w₂, CoreReachedAt Wk Ev leafL nC carriesW p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      StripWords Wk.ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))))
    (hQt : ∀ w tv st' l a b w₁ Cc w₂, CoreReachedAt Wk Ev leafL nC carriesW p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      ∀ z, D z → ∃ y, routeQt (R₀ := C₀.datum f conj) (routeLifted C f conj s) readers Wk.act
        (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z) lo₀ hd₀ rail table₀ Wk.ws trLabel hr' Wk.code A
        lo' tl hrL wp (laws := laws) (mat := mat) (Or z) (Ir z) (.table l a b) y w.row.off w.row.ρ)
    (hports : ∀ w tv st' l a b w₁ Cc w₂ n, CoreReachedAt Wk Ev leafL nC carriesW p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      (Tm.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) →
      ∃ (A₀ : ℕ) (Y : Word), portWordAt Wk.ws a = enlargedLegWord A₀ ∧
        portWordAt Wk.ws b = Y ++ (enlargedLegWord A₀ ++ WordNode.dualWord Y) ∧
        ((decoWordAt P n true).map Prod.fst).map lo = Y.map lo) :
    ∀ w tv st' l a b w₁ Cc w₂ n, CoreReachedAt Wk Ev leafL nC carriesW p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) → stripL l = true →
      (Tm.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) → ∀ z, D z →
      (routeLifted C f conj s).selWord readers hreaders
        (RowVisit.outSel readers Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL
          ((w.row.compR Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL (.table l a b) (.tensor (.identity w₁)
            (.tensor Cc (.identity w₂)))).tensorL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL (.identity w₁)
            (.tensor Cc (.identity w₂))) z)
        (permLift (Wk.inProgram (.identity w₁)) (permLift (Wk.outP (.tensor Cc (.identity w₂))) w.row.ρ)) =
        DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (𝔻 z)
          (.ref (typedAddr n (permLift (Wk.inProgram (.identity w₁)) (permLift (Wk.outP (.tensor Cc (.identity w₂)))
            w.row.ρ))) (topCL Wk.code Wk.act Wk.inProgram Wk.outP (.tensor Cc (.identity w₂))
            (((w.row.y z).drop (nVars (CExpr.table (S := routeSignatureM C₀ f conj) l a b))).drop
              (nVars (CExpr.identity (S := routeSignatureM C₀ f conj) w₁))) w.row.ρ) true) := by
  subst hXlo
  intro w tv st' l a b w₁ Cc w₂ n hR hnode hs hlk
  have hlkb : (Tmb.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) := by
    rw [hTm] at hlk
    exact (getD_lookup_turnsToMirrors_iff Tmb w.row.off n).mp hlk
  obtain ⟨E, ps, hE'⟩ := hE w tv st' l a b w₁ Cc w₂ hR hnode hs
  obtain ⟨A₀, Y, hsa, hsb, hY⟩ := hports w tv st' l a b w₁ Cc w₂ n hR hnode hs hlk
  have hjw := strip_target_length hsa hsb P Xk.letterOf n true hY
  obtain ⟨hw₁', -⟩ := strip_outer_length (hsw w tv st' l a b w₁ Cc w₂ hR hnode hs) (P.len n) _ hjw rfl
  have hsome : Tmb.lookup w.row.off = some (.cat (.ref n 0 true) (.ref n 0 false)) := by
    cases h : Tmb.lookup w.row.off with
    | none => rw [h] at hlkb; simp at hlkb
    | some σ => rw [h] at hlkb; exact congrArg some hlkb
  by_cases hn : P.len n = 0
  · exact fun z _ => routeStripLeftIdent_sel_nil C f conj s laws C₀ A readers hreaders Wk un hun hunlo Xk.letterOf tl
      P hmate hdl hS' I lo₀ table₀ couponOut cl tr trLabel hr' stripL Or Ir loT hτ D₀Z hcount vZ κ hlo' couponOutLₚ
      hAL hHout hO n hn (hw₁'.trans hn) z
  refine routeStripLeftIdent_sel C f conj s laws C₀ A readers hreaders Wk D un hun hunlo Xk.letterOf tl P hmate hdl hS'
    I lo₀ table₀ couponOut cl tr trLabel hr' stripL Or Ir hd₀ rail lo' hrL wp loT hτ D₀Z hcount vZ κ hlo' couponOutLₚ
    hAL hHout hO (htr l hs) hs table₀ₘ htab hE' hUt hA1 hwp (hQt w tv st' l a b w₁ Cc w₂ hR hnode hs) n
    ((permLift (Wk.inProgram (.identity w₁)) (permLift (Wk.outP (.tensor Cc (.identity w₂))) w.row.ρ))⁻¹ * w.row.ρ)
    (fun z _ => ?_) hw₁'.symm
  obtain ⟨⟨-, -, hP1, hR1⟩, hk3⟩ := hKR (valZ z) (hvalZ z) w tv st' l a b
    (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) n hR hnode hs hlkb
  have hlk' : (normTurns P.len (wordKinds stripL trLabel cK) Tmb).lookup w.row.off =
      some (.cat (.cat (.ref n 0 true) (.lit [])) (.cat (.ref n 0 false) (.lit []))) := by
    rw [lookup_normTurns, hsome, hk3, Option.map_some, normAt_strip, stripNorm_pair P.len n 0 hn]
  have hO' := tdOracleL_tableOracle_stripAt (routeLifted C f conj s) Xk.letterOf hreaders₀ P hmate
    (normTurns P.len (wordKinds stripL trLabel cK) Tmb) (valZ z) (hvalZ z)
    (slotLiftsC (routeLifted C f conj s) Xk wsK wpK (EvenProg.outPC (routeLifted C f conj s) Xk wsK) 1 cK)
    w.row.off n hlk' w.row.ρ 1 (by simpa [decoSelLetters] using hP1) (by simpa [decoSelLetters] using hR1) hn
  rw [hOrT w tv st' l a b (.tensor (.identity w₁) (.tensor Cc (.identity w₂))) hR hnode hs z, hO',
    mul_inv_cancel_left, inv_one, one_mul]
  exact ⟨_, rfl⟩

end Key

end SymPlGH.Record.Direct
