module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryShort

/-!
# The short explicit outputs of the leaves and blocks of the walk at the relift from the letters of their inputs

Lemma 14.37, at the lifts of the letters (Section 14).

Under the condition of the walk at a leaf the leaf expands and its input carries the letters of the input word of the
expansion (the condition `LetIn` of the walk at the relift). Then the retyped input of the leaf has a short explicit
output (`leafShort_relift`): at an occurrence the output word of its coupon, at a layer of readers the layer, at a
table entry the output port word, are short. So the premises `hshO`, `hshF₁` of `TDLegWalk.ofKRRS` hold
(`hshO_relift`, `hshF₁_relift`); at a block reading an occurrence by a layer of readers the input of the occurrence
has the input letters of its coupon and the layer is the output word of the coupon, so the occurrence outputs the
letters of the layer and both outputs are short (`hshF₂_relift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef SmallToks ntok)

section Relift

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders]
  {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (xl : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {Am : H → Matrix RT.Reg RT.Reg L.K} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T Am act readers hreaders τ) (P₁ : DecoProgram) (D₀ : DecoReading R₀)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vz : ℕ → RT.Perms) (κ : ℕ → H)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (xl x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (xl x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (xl (dualLetter x)) = (T.σ (xl x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) (inProgram : CExpr R₀.signature → H)
  (carriesC : Fin R₀.signature.coupons → Bool) (isIslandC : CExpr R₀.signature → Bool) (y : List (Fin d))
  (c : CExpr R₀.signature) (X : CompressedExpansion R₀.signature)
  (couponLettersL : ∀ ρ k g (tu : TSel readers), TSel.letters tu = R₀.signature.input k →
    TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)
  (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOut k g su).letters = RT.signature.output k)
  (hX : X.letterOf = lo₀)

local notation "PT" => typedDecoProgram T xl tl P₁
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
set_option quotPrecheck false in
local notation "HC" => refCons_typed T un xl tl P₁ (DT) hmate hdual
  (hlo : ∀ x l, (DT).lo (tl x l) = T.lo l (xl x)) hunlo
set_option quotPrecheck false in
local notation "HO" => rtOut xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
set_option quotPrecheck false in
/-- The output handle of the walk at the lifts of the nodes at the typed program of `P₁`. -/
local notation "HR" => tdHoutLR laws T readers hreaders un hun act (PT) (DT) hunlo hS (HC) I lo₀ table₀ ws couponOut
  cl tr trLabel hr couponOutL code xl P₁ stripL Or Ir
set_option quotPrecheck false in
/-- The explicit outputs of the leaves are short. -/
local notation "LS" => LeafShort laws T readers hreaders un hun act (PT) (DT) hunlo hS (HC) I lo₀ table₀ ws couponOut
  trLabel hr couponOutL code stripL
set_option quotPrecheck false in
/-- The retyping of an input at a right lift. -/
local notation "RR" => rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁

/-- A retyped input at the relift has the untyped letters of the input. -/
theorem letters_rr (ρ : H) (σ : (ART).Sel) :
    TSel.letters ((ART).den (RR ρ σ)) = TSel.letters ((ART).den σ) :=
  letters_den_rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (act_one_of hτ.act hτ.mul)
    (untypeSel_den_retypeRef xl tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual) ρ σ

/-- A moved input at the relift has the untyped letters of the input. -/
theorem letters_move_relift (g : RT.Perms) (l : H) (σ : (ART).Sel) :
    TSel.letters ((ART).den ((ART).move g l σ)) = TSel.letters ((ART).den σ) := by
  rw [(ART).den_move]
  exact T.letters_moveSel readers hreaders g l _

include hX couponLettersL couponLetters in
/-- **A leaf whose input has the letters of the input word of its expansion has a short explicit output on the
retyped input**, when the output words of the coupons, the layers of readers and the output port words of the
entries of the table at the leaf are short. -/
theorem leafShort_relift {LW : ℕ} {s : CExpr R₀.signature} (hs : IsLeafC s) (y' : List (Fin d)) (off : ℕ) (ρ : H)
    (σ : (ART).Sel) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws s = some (E, ps)) (hL : TSel.letters ((ART).den σ) = E.1)
    (hout : ∀ k, (R₀.signature.output k).length ≤ LW) (hls : ∀ ls, s = .select ls → ls.length ≤ LW)
    (htab : ∀ l a b, s = .table l a b → l ≠ trLabel → stripL l = false → ∀ e,
      table₀ l (portWordAt ws a) (portWordAt ws b) = some e → (portWordAt ws b).length ≤ LW)
    (htabS : ∀ l a b, s = .table l a b → l ≠ trLabel → stripL l = true → ∀ e,
      table₀ l (portWordAt ws a) (portWordAt ws b) = some e →
        ∃ x y, Or off = .cat x y ∧ (portWordAt ws b).length ≤ DecoSel.len (PT) x + DecoSel.len (PT) y + LW) :
    LS LW Or s y' off ρ (RR ρ σ) := by
  have hrt := letters_rr T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual hmate hS ρ σ
  cases s with
  | occ k =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      exact leafShort_occ T readers hreaders un hun act (PT) (DT) hunlo hS (HC) I lo₀ table₀ ws couponOut trLabel hr
        couponOutL code Or couponLettersL k y' off ρ _ (hrt.trans hL) (hout k)
  | select ls =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      exact leafShort_select T readers hreaders un hun act (PT) (DT) hunlo hS (HC) I lo₀ table₀ ws couponOut trLabel hr
        couponOutL code Or ls y' off ρ _ (hrt.trans hL) (hls ls rfl)
  | table l a b =>
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, -, rfl, -⟩ := hE
      have hL' : TSel.letters ((liftSelTyped T readers hreaders un hun act (PT) (DT) hunlo hS (HC)).den σ) =
          (portWordAt ws a).map X.letterOf := hL
      refine leafShort_table T readers hreaders un hun act (PT) (DT) hunlo hS (HC) I lo₀ table₀ ws couponOut trLabel
        hr couponOutL code Or couponLetters l a b y' off ρ _ ?_ (htab l a b rfl) (htabS l a b rfl)
      rw [letters_rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ (act_one_of hτ.act hτ.mul)
        (letters_den_retypeRef xl tl loT P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate) ρ σ, hL', hX]
  | read a => trivial
  | identity w => trivial
  | cup w => trivial
  | cap w => trivial
  | comp f g => exact hs.elim
  | tensor f g => exact hs.elim

include hX couponLettersL couponLetters in
/-- **The premise `hshO` of `TDLegWalk.ofKRRS`**: under the condition `C'` every leaf expands with the letters of
its input word on its input (`LetIn`). -/
theorem hshO_relift {LW : ℕ} (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (ART).Sel → Prop)
    (hlet : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → ∀ off ρ (τ' : (ART).Sel),
      C' s (EvenProg.yseg y v s) off ρ τ' → ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
        CExpr.expandVars X ws s = some (E, ps) ∧ TSel.letters ((ART).den τ') = E.1)
    (hout : ∀ k, (R₀.signature.output k).length ≤ LW)
    (hls : ∀ ls q v, EvenProg.SubAt c 0 0 (.select ls) q v → ls.length ≤ LW)
    (htab : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → l ≠ trLabel → stripL l = false → ∀ e,
      table₀ l (portWordAt ws a) (portWordAt ws b) = some e → (portWordAt ws b).length ≤ LW)
    (htabS : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → l ≠ trLabel → stripL l = true →
      ∀ off ρ (τ' : (ART).Sel), C' (.table l a b) (EvenProg.yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ τ' →
      ∀ e, table₀ l (portWordAt ws a) (portWordAt ws b) = some e →
        ∃ x y', Or off = .cat x y' ∧ (portWordAt ws b).length ≤ DecoSel.len (PT) x + DecoSel.len (PT) y' + LW) :
    ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → ∀ off ρ (τ' : (ART).Sel),
      C' s (EvenProg.yseg y v s) off ρ τ' → LS LW Or s (EvenProg.yseg y v s) off ρ (RR ρ τ') := by
  intro s q v hs hl off ρ τ' hC
  obtain ⟨E, ps, hE, hL⟩ := hlet s q v hs hl off ρ τ' hC
  exact leafShort_relift T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual hmate hS I lo₀
    table₀ ws couponOut trLabel hr couponOutL code stripL Or X couponLettersL couponLetters hX hl _ off ρ τ'
    hE hL hout (fun ls h => hls ls q v (by subst h; exact hs)) (fun l a b h => htab l a b q v (by subst h; exact hs))
    (fun l a b h hne hst e he => by subst h; exact htabS l a b q v hs hne hst off ρ τ' hC e he)

include hX couponLettersL couponLetters in
/-- **The premise `hshF₁` of `TDLegWalk.ofKRRS`**: under the condition `C` every leaf block expands with the letters of
its input word on its input (`LetIn`), which a move keeps. -/
theorem hshF₁_relift {LW : ℕ} (C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ART).Sel → Prop)
    (hlet : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → EvenProg.BlockL carriesC isIslandC s →
      ∀ off ρ h t (σ : (ART).Sel), C s (EvenProg.yseg y v s) off ρ h t σ →
        ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
          CExpr.expandVars X ws s = some (E, ps) ∧ TSel.letters ((ART).den σ) = E.1)
    (hout : ∀ k, (R₀.signature.output k).length ≤ LW)
    (hls : ∀ ls q v, EvenProg.SubAt c 0 0 (.select ls) q v → ls.length ≤ LW)
    (htab : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → l ≠ trLabel → stripL l = false → ∀ e,
      table₀ l (portWordAt ws a) (portWordAt ws b) = some e → (portWordAt ws b).length ≤ LW)
    (hk : ∀ l a b q v, EvenProg.SubAt c 0 0 (.table l a b) q v → ∀ off ρ h t (σ : (ART).Sel),
      C (.table l a b) (EvenProg.yseg y v (CExpr.table (S := R₀.signature) l a b)) off ρ h t σ → l = trLabel) :
    ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → EvenProg.BlockL carriesC isIslandC s →
      ∀ off ρ h t (σ : (ART).Sel), C s (EvenProg.yseg y v s) off ρ h t σ →
        LS LW Or s (EvenProg.yseg y v s) off ρ (RR ρ ((ART).move h (permLift (inProgram s) ρ) σ)) := by
  intro s q v hs hl hb off ρ h t σ hC
  obtain ⟨E, ps, hE, hL⟩ := hlet s q v hs hl hb off ρ h t σ hC
  exact leafShort_relift T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual hmate hS I lo₀
    table₀ ws couponOut trLabel hr couponOutL code stripL Or X couponLettersL couponLetters hX hl _ off ρ _ hE
    ((letters_move_relift T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual hmate hS h _
      σ).trans hL) hout (fun ls h' => hls ls q v (by subst h'; exact hs))
    (fun l a b h' => htab l a b q v (by subst h'; exact hs))
    (fun l a b h' hne => by subst h'; exact absurd (hk l a b q v hs off ρ h t σ hC) hne)

include couponLettersL in
/-- **The premise `hshF₂` of `TDLegWalk.ofKRRS`**: at a block reading an occurrence by a layer of readers, when the
input of the block has the input letters of the coupon and the layer is the output word of the coupon, the occurrence
outputs the letters of the layer on the retyped input, and both explicit outputs are short when the output words of
the coupons are. -/
theorem hshF₂_relift {LW : ℕ} (C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ART).Sel → Prop)
    (hlet : ∀ k ls q v, EvenProg.SubAt c 0 0 (.comp (.occ k) (.select ls)) q v → ∀ off ρ h t (σ : (ART).Sel),
      C (.comp (.occ k) (.select ls)) (EvenProg.yseg y v (.comp (.occ k) (.select ls))) off ρ h t σ →
        TSel.letters ((ART).den σ) = R₀.signature.input k ∧ ls = R₀.signature.output k)
    (hout : ∀ k, (R₀.signature.output k).length ≤ LW) :
    ∀ k ls q v, EvenProg.SubAt c 0 0 (.comp (.occ k) (.select ls)) q v →
      ∀ off ρ h t (σ : (ART).Sel),
        C (.comp (.occ k) (.select ls)) (EvenProg.yseg y v (.comp (.occ k) (.select ls))) off ρ h t σ →
        LS LW Or (.occ k) ((EvenProg.yseg y v (.comp (.occ k) (.select ls))).take (nVars (.occ k))) off ρ
            (RR ρ ((ART).move h (permLift (inProgram (.comp (.occ k) (.select ls))) ρ) σ)) ∧
          LS LW Or (.select ls) ((EvenProg.yseg y v (.comp (.occ k) (.select ls))).drop (nVars (.occ k)))
            (off + nWord (.occ k)) ρ (RR ρ ((HO (HR)) (.occ k)
              ((EvenProg.yseg y v (.comp (.occ k) (.select ls))).take (nVars (.occ k))) off ρ
              ((ART).move h (permLift (inProgram (.comp (.occ k) (.select ls))) ρ) σ))) := by
  intro k ls q v _ off ρ h t σ hC
  obtain ⟨hin, rfl⟩ := hlet k ls q v ‹_› off ρ h t σ hC
  have hrt := fun (ρ' : H) (σ' : (ART).Sel) =>
    letters_rr T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual hmate hS ρ' σ'
  have hm := (letters_move_relift T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual hmate
    hS h (permLift (inProgram (.comp (.occ k) (.select (R₀.signature.output k)))) ρ) σ).trans hin
  refine ⟨leafShort_occ T readers hreaders un hun act (PT) (DT) hunlo hS (HC) I lo₀ table₀ ws couponOut trLabel hr
    couponOutL code Or couponLettersL k _ off ρ _ ((hrt ρ _).trans hm) (hout k),
    leafShort_select T readers hreaders un hun act (PT) (DT) hunlo hS (HC) I lo₀ table₀ ws couponOut trLabel hr
    couponOutL code Or _ _ _ ρ _ ?_ (hout k)⟩
  refine ((hrt ρ _).trans ((hrt ρ _).trans ?_))
  show TSel.letters ((liftSelTyped T readers hreaders un hun act (PT) (DT) hunlo hS (HC)).den
    (tdHoutLS T readers hreaders un hun act (PT) (DT) hunlo hS (HC) I lo₀ table₀ ws couponOut cl tr trLabel hr
      (laws := laws) couponOutL code stripL Or Ir (.occ k) _ off ρ (RR ρ _))) = _
  rw [tdHoutLS_of_not T readers hreaders un hun act (PT) (DT) hunlo hS (HC) I lo₀ table₀ ws couponOut cl tr trLabel hr
      (laws := laws) couponOutL code stripL Or Ir (c := .occ k) rfl,
    den_tdHoutL_occ T readers hreaders un hun act (PT) (DT) hunlo hS (HC) I lo₀ table₀ ws couponOut cl tr trLabel hr
      couponOutL code (laws := laws) Or Ir k]
  exact couponLettersL ρ k _ _ ((hrt ρ _).trans hm)

end Relift

end SymPlGH.Record.Direct
