module

public import SymPlGH.Even.Direct.TermPar4Leaves
public import SymPlGH.Even.Direct.TermAtomsWalk
public import SymPlGH.Even.Direct.RouteCore.RouteCoreHandles

/-!
# Four terms retyped at a lift are keyed jointly

Lemmas 14.36 and 14.37, at the typed datum, read in the labelled frame of Lemmas 13.25, 13.28 and 14.37.

The output handle of the walk at the lifts of the nodes reads every leaf on its input retyped token by token from the
left lift of its untyped letters (`rtR`, `tdHoutLR`). Four pruned terms keyed jointly at a lift stay keyed jointly when
they are retyped from that lift (`par4_retypeRef`): an explicit word is typed at its lifts, which keeps the letters the
same at the four tuples; a reference to the typed copy of a node is moved to the copy at the lift of its port, its
member moved by the twist between the two copies, which keeps the pairs that key it, since the member read at the port
of the new copy is the member read at the port of the old one; a concatenation is retyped by its parts, the second
from the lift after the first, which retyping keeps. Retyping commutes with pruning (`pruneSel_retypeRef`). So the
retyped inputs of a leaf are keyed jointly (`par4_rtR`), and the outputs of the handle at the lifts of the nodes at
four tuples are keyed jointly where the outputs of `tdHoutLS` are (`par4_tdHoutLR`), at every leaf, including the
leaves inside the island cores, which are read by the outputs of the walk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

section Retype

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {q : ℕ} (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (pv : Fin 4 → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : Fin 4 → DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (hun : ∀ x, RT.readerCount x = readers (untyped x))
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hpos : ∀ a, 0 < readers a) (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
  (hκ : ∀ i u, TypesNode T lo st tw P i u → TypesNode T lo st tw P i (κ i))
  (hΓ : ∀ j h, pv j h ∈ Γ) (hpvr : ∀ j h, (pv j h).right = tw h)
  (hpv4 : ∀ h, Comm4 hτ hq hop fun j => pv j h) (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label)
  (hS : T.ActsOnSorts readers hreaders act)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" j => tdReading (D₀ j) loT untyped hcount (fun h => (pv j h).left) P act κ
set_option quotPrecheck false in
local notation "AL4" j => liftSelTyped T readers hreaders untyped hun act PT (DT j) hunlo hS
  (refCons_typed T untyped lo tl P (DT j) hmate hdual (tdReading_lo_typed lo tl loT P untyped hcount κ (D₀ j)
    (fun h => (pv j h).left) hlo) hunlo)

include hmate hdual in
/-- **Retyping commutes with pruning** at the typed decorated program. -/
theorem pruneSel_retypeRef (DT' : DecoReading RT) : ∀ (l : H) (σ : DecoSel RT RT.Perms),
    pruneSel PT (retypeRef T readers hreaders untyped hun act PT DT' lo P l σ) =
      retypeRef T readers hreaders untyped hun act PT DT' lo P l (pruneSel PT σ)
  | _, .lit _ => rfl
  | l, .ref a k b => by
      by_cases hz : a = 0 ∨ (PT).len a = 0
      · rcases hz with ha | h0
        · subst ha
          by_cases h0 : (PT).len 0 = 0
          · simp [retypeRef, pruneSel, h0, untypeSel, LiftedLetters.selWord]
          · simp [retypeRef, pruneSel, h0]
        · simp [retypeRef, pruneSel, h0, untypeSel, LiftedLetters.selWord]
      · rw [not_or] at hz
        obtain ⟨ha, h0⟩ := hz
        have hlen : (PT).len a = P.len ((a - 1) / Fintype.card H) := by
          conv_lhs => rw [← typedAddr_addrLift (H := H) (Nat.one_le_iff_ne_zero.mpr ha)]
          exact len_typedAddr_deco T lo tl P hmate hdual _ _
        have hlen' : (PT).len (typedAddr ((a - 1) / Fintype.card H)
            (portLiftAt T lo P ((a - 1) / Fintype.card H) b l)) = P.len ((a - 1) / Fintype.card H) :=
          len_typedAddr_deco T lo tl P hmate hdual _ _
        have h0' : P.len ((a - 1) / Fintype.card H) ≠ 0 := hlen ▸ h0
        simp [retypeRef, pruneSel, ha, h0, hlen', h0']
  | l, .cat x y => by
      simp only [retypeRef, pruneSel, den_pruneSel]
      rw [pruneSel_retypeRef DT' l x, pruneSel_retypeRef DT' _ y]
  | _, .dupRef _ _ _ _ => rfl

include hτ hmate hdual in
/-- **Four terms keyed jointly at a lift are keyed jointly when retyped from the lift**, where retyping keeps the
untyped selected words (`hrtD`). -/
theorem par4_retypeRef
    (hrtD : ∀ (w : Fin 4) (l : H) (σ : DecoSel RT RT.Perms), NoDupRef σ →
      untypeSel readers untyped hun (DecoSel.den PT (DT w) (retypeRef T readers hreaders untyped hun act PT (DT w) lo P
        l σ)) = untypeSel readers untyped hun (DecoSel.den PT (DT w) σ))
    {l : H} {σ : Fin 4 → DecoSel RT RT.Perms}
    (h : Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ l σ) :
    Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ l
      (fun w => retypeRef T readers hreaders untyped hun act PT (DT w) lo P l (σ w)) := by
  induction h with
  | @lit l s hs =>
      refine Par4.lit fun j => ?_
      rw [LiftedLetters.letters_selWord T readers hreaders _ l rfl,
        LiftedLetters.letters_selWord T readers hreaders _ l rfl,
        letters_untypeSel, letters_untypeSel, hs j]
  | @ref l a b k hr =>
      by_cases hz : a = 0 ∨ (PT).len a = 0
      · have e : (fun w => retypeRef T readers hreaders untyped hun act PT (DT w) lo P l (.ref a (k w) b)) =
            fun w => .ref a (k w) b := funext fun w => by simp [retypeRef, hz]
        rw [e]
        exact Par4.ref hr
      · rw [not_or] at hz
        obtain ⟨ha, h0⟩ := hz
        have e : (fun w => retypeRef T readers hreaders untyped hun act PT (DT w) lo P l (.ref a (k w) b)) =
            fun w => .ref (typedAddr ((a - 1) / Fintype.card H) (portLiftAt T lo P ((a - 1) / Fintype.card H) b l))
              (act ((addrLift H a)⁻¹ * portLiftAt T lo P ((a - 1) / Fintype.card H) b l)⁻¹ (k w)) b :=
          funext fun w => by simp [retypeRef, ha, h0]
        rw [e]
        refine Par4.ref ?_
        rcases hr with hz | ⟨i, ν, x, rfl, hx, hrr, hT, hA, hc⟩
        · left
          rw [len_typedAddr_deco T lo tl P hmate hdual]
          rw [← typedAddr_addrLift (H := H) (Nat.one_le_iff_ne_zero.mpr ha),
            len_typedAddr_deco T lo tl P hmate hdual] at hz
          exact hz
        · right
          refine ⟨i, portLiftAt T lo P i b l, x, by rw [typedAddr_div], hx, hrr, hT, fun j => ?_, hc⟩
          rw [typedAddr_div, addrLift_typedAddr, inv_mul_cancel, inv_one, act_one_of hτ.act hτ.mul]
          exact hA j
  | @cat l x y hx hy ihx ihy =>
      have e : (fun w => retypeRef T readers hreaders untyped hun act PT (DT w) lo P l (.cat (x w) (y w))) =
          fun w => .cat (retypeRef T readers hreaders untyped hun act PT (DT w) lo P l (x w))
            (retypeRef T readers hreaders untyped hun act PT (DT w) lo P
              (selPerm T untyped (DecoSel.den PT (DT 0) (x 0)) * l) (y w)) := funext fun w => by
        simp only [retypeRef]
        rw [Par4.selPerm_eq lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hx w]
      rw [e]
      have hs : selPerm T untyped (DecoSel.den PT (DT 0)
          (retypeRef T readers hreaders untyped hun act PT (DT 0) lo P l (x 0))) =
          selPerm T untyped (DecoSel.den PT (DT 0) (x 0)) := by
        rw [selPerm_eq_map T readers untyped hun, selPerm_eq_map T readers untyped hun,
          hrtD 0 l (x 0) (Par4.noDupRef lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hx 0)]
      refine Par4.cat ihx ?_
      rw [hs]
      exact ihy

include hτ hmate hdual in
/-- **The retyped inputs of a leaf at four tuples are keyed jointly** at the left lift of the input word, when the
inputs have the letters of that word and their pruned terms are keyed jointly there. -/
theorem par4_rtR
    (hrtD : ∀ (w : Fin 4) (l : H) (σ : DecoSel RT RT.Perms), NoDupRef σ →
      untypeSel readers untyped hun (DecoSel.den PT (DT w) (retypeRef T readers hreaders untyped hun act PT (DT w) lo P
        l σ)) = untypeSel readers untyped hun (DecoSel.den PT (DT w) σ))
    {u : List (Fin R₀.letters)} (ρ : H) (σ : (w : Fin 4) → (AL4 w).Sel)
    (hσ : ∀ w, ((AL4 w).den (σ w)).map Sigma.fst = u)
    (hP : Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (leftLift T.σ u ρ)
      (fun w => pruneSel PT (σ w).1)) :
    Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (leftLift T.σ u ρ)
      (fun w => pruneSel PT (rtR T readers hreaders untyped hun act PT (DT w) hunlo hS
        (refCons_typed T untyped lo tl P (DT w) hmate hdual (tdReading_lo_typed lo tl loT P untyped hcount κ (D₀ w)
          (fun h => (pv w h).left) hlo) hunlo) lo P ρ (σ w)).1) := by
  have e : (fun w => pruneSel PT (rtR T readers hreaders untyped hun act PT (DT w) hunlo hS
      (refCons_typed T untyped lo tl P (DT w) hmate hdual (tdReading_lo_typed lo tl loT P untyped hcount κ (D₀ w)
        (fun h => (pv w h).left) hlo) hunlo) lo P ρ (σ w)).1) =
      fun w => retypeRef T readers hreaders untyped hun act PT (DT w) lo P (leftLift T.σ u ρ)
        (pruneSel PT (σ w).1) := funext fun w => by
    rw [rtR_val T readers hreaders untyped hun act PT (DT w) hunlo hS _ lo P (act_one_of hτ.act hτ.mul),
      pruneSel_retypeRef (hmate := hmate) (hdual := hdual) ..]
    congr 2
    exact hσ w
  rw [e]
  exact par4_retypeRef (hrtD := hrtD) (h := hP) (hmate := hmate) (hdual := hdual) (hτ := hτ) ..

variable {laws : RT.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
  (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  {X : CompressedExpansion R₀.signature} (stripL : ℕ → Bool) (inProgram outP : CExpr R₀.signature → H)
  (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
  (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
  (hleafU : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
    {qs : List ℕ}, CExpr.expandVars X ws c = some (E, qs) → wordPerm T.σ E.1 = wordPerm T.σ E.2.1)

set_option quotPrecheck false in
local notation "HC" j => refCons_typed T untyped lo tl P (DT j) hmate hdual
  (tdReading_lo_typed lo tl loT P untyped hcount κ (D₀ j) (fun h => (pv j h).left) hlo) hunlo

include hun hpos hlo hdual hsd hmate hκ hΓ hpvr hpv4 hinj hunlo hinP houtP hleafU in
/-- **The outputs of the handle at the lifts of the nodes at four readings are keyed jointly**
(Lemmas 13.25, 14.36 and 14.37), at every leaf whose inputs at the four readings have the letters of the input
word and are keyed jointly at its left lift, when the outputs of `tdHoutLS` on the retyped inputs take the same
branches
as in `par4_tdHoutLS` and retyping keeps the untyped selected words (`hrtD`). -/
theorem par4_tdHoutLR [RT.PrincipalReaders]
    (Or Ir : Fin 4 → ℕ → DecoSel RT RT.Perms) (hO : ∀ w off, NoDupRef (Or w off))
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hcl : ∀ (Y : Word) (N : ℕ), T.σ (untyped (cl (trW tr Y N))) = 1)
    (hcU : ∀ k g (su : SelWord RT), su.letters.map untyped = (RT.signature.input k).map untyped →
      (couponOut k g su).letters.map untyped = (RT.signature.output k).map untyped)
    (hc_l : ∀ k g g' (su su' : SelWord RT), su.letters = su'.letters →
      su.letters.map untyped = (RT.signature.input k).map untyped →
        (couponOut k g su).letters = (couponOut k g' su').letters)
    (s : CExpr R₀.signature) (hs : IsLeafC s) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws s = some (E, ps)) (y : Fin 4 → List (Fin d)) (off : ℕ) (ρ : H)
    (σ : (w : Fin 4) → (AL4 w).Sel) (hσ : ∀ w, ((AL4 w).den (σ w)).map Sigma.fst = E.1)
    (hreadU : ∀ a, s = .read a → ∀ w, ∃ t : Fin d, (y w).head? = some t ∧ t.val < readers a)
    (hselU : ∀ ls, s = .select ls → ∀ w, ∃ ℓ, readsLabelsL R₀.signature RT.Perms readers ls (y w) = some ℓ)
    (hcup : ∀ q', s = .cup q' →
      Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (permLift (outP s) ρ) (fun w => pruneSel PT (Or w off)))
    (hEin : ∀ lab a b, s = .table lab a b → E.1 = (portWordAt ws a).map lo₀)
    (hkf : ∀ lab a b, s = .table lab a b → ∀ e (hU : Expr.Untwisted T.σ e),
      table₀ lab (portWordAt ws a) (portWordAt ws b) = some e → ∀ w,
        (slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
          (selTurns hr (DecoSel.den PT (DT w) (Or w off)))).isSome =
        (slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
          (selTurns hr (DecoSel.den PT (DT 0) (Or 0 off)))).isSome)
    (htr : ∀ lab a b, s = .table lab a b → lab = trLabel → (∃ i fb, (∀ w, ∃ g, Ir w off = .ref i g fb) ∧ ∀ w,
        SelWord.letters (slotSel (trCurT T lo tl P cl tr i fb) (selTurns hr (DecoSel.den PT (DT w) (Or w off)))) =
          SelWord.letters (slotSel (trCurT T lo tl P cl tr i fb) (selTurns hr (DecoSel.den PT (DT 0) (Or 0 off))))) ∨
      ∀ w i g fb, Ir w off ≠ .ref i g fb)
    (hstrip : isStripT stripL trLabel s = true →
      (∃ x z : Fin 4 → DecoSel RT RT.Perms, (∀ w, Or w off = .cat (x w) (z w)) ∧
        Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (permLift (outP s) ρ) (fun w => pruneSel PT (x w)) ∧
        Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ
          (permLift (selPerm T untyped (DecoSel.den PT (DT 0) (z 0))) ρ) (fun w => pruneSel PT (z w))) ∨
      ∀ w x z, Or w off ≠ .cat x z)
    (hout0 : ((AL4 0).den (tdHoutLR T readers hreaders untyped hun act PT (DT 0) hunlo hS (HC 0) I lo₀ table₀ ws
      couponOut cl tr trLabel hr couponOutL code lo P (laws := laws) stripL (Or 0) (Ir 0) s (y 0) off ρ
      (σ 0))).map
        Sigma.fst = E.2.1)
    (hrtD : ∀ (w : Fin 4) (l : H) (σ : DecoSel RT RT.Perms), NoDupRef σ →
      untypeSel readers untyped hun (DecoSel.den PT (DT w) (retypeRef T readers hreaders untyped hun act PT (DT w) lo P
        l σ)) = untypeSel readers untyped hun (DecoSel.den PT (DT w) σ))
    (hP : Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (permLift (inProgram s) ρ)
      (fun w => pruneSel PT (σ w).1)) :
    Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ (permLift (outP s) ρ)
      (fun w => pruneSel PT (tdHoutLR T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) I lo₀ table₀ ws
        couponOut cl tr trLabel hr couponOutL code lo P (laws := laws) stripL (Or w) (Ir w) s (y w) off ρ
        (σ w)).1) := by
  have hσ' : ∀ w, ((AL4 w).den (rtR T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) lo P ρ
      (σ w))).map Sigma.fst = E.1 := fun w => by
    rw [den_rtR T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) lo P (act_one_of hτ.act hτ.mul) (hrtD w)
      ρ (σ w)]
    exact hσ w
  have hl : permLift (inProgram s) ρ = leftLift T.σ E.1 ρ := by
    rw [hinP s hE]
    rfl
  have hP' := par4_rtR (hrtD := hrtD) (ρ := ρ) (σ := σ) (hσ := hσ) (hP := hl ▸ hP)
    (hmate := hmate) (hdual := hdual) (hlo := hlo) (hunlo := hunlo) (hS := hS) (hun := hun) (hτ := hτ) ..
  rw [← hl] at hP'
  exact par4_tdHoutLS lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hun hlo hdual hmate hunlo hpos hsd hκ hΓ
    hpvr hpv4 hinj hS I lo₀ table₀ ws couponOut cl tr trLabel hr couponOutL code stripL inProgram outP hinP houtP hleafU Or Ir
    hO couponLetters hcl hcU hc_l s hs hE y off ρ
    (fun w => rtR T readers hreaders untyped hun act PT (DT w) hunlo hS (HC w) lo P ρ (σ w)) hσ' hreadU hselU hcup
    hEin hkf htr hstrip hout0 hP'

end Retype

end SymPlGH.Record.Direct
