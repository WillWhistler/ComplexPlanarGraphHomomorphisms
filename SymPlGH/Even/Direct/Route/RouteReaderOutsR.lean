module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreRelift
public import SymPlGH.Even.Direct.TD.TDWalkLeaves

/-!
# The outputs of the occurrences and of the reader blocks at the relift

Lemma 14.37, at the lifts of the letters (Section 13).

At the relift the walk outputs a block by the handle retyping its outputs (`rtOut` of `tdHoutLR`). At an occurrence, a
reader and a layer of readers, and at an occurrence read by a layer of readers at its output, the handle at the lifts of
the nodes is the output handle `tdHoutL` on the retyped input (no strip coupon) reading its input through its untyped
selected word (`tdHoutL_rtR_eq`), so on every input the output of the relifting algebra is the output of the typed
algebra retyped at the right lift (`rtOut_tdHoutLR_reader`, `outOL_reader_relift`). With the output programs of the
occurrences and of the readers computing the outputs of the typed algebra, the walk at the relift retypes them at the
right lift (`rtAToks_encTyped`): the hypotheses `hoccO`, `hoccO'`, `hrdO`, `hrdO'` of the walk at the relift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Relift

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws} {H : Type}
    [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (P : DecoProgram) (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms) (κ : ℕ → H)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  {d : ℕ} {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
  (tr : Letter → ℕ → ℕ) (trLabel : ℕ) (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT untyped hcount vals P act κ
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS
set_option quotPrecheck false in
local notation "HC" => refCons_typed T untyped lo tl P DT hmate hdual
  (hlo : ∀ x l, (DT).lo (tl x l) = T.lo l (lo x)) hunlo
set_option quotPrecheck false in
local notation "AL" => liftSelTyped T readers hreaders untyped hun act PT DT hunlo hS HC
set_option quotPrecheck false in
local notation "RT1" ρ:max σ:max => rtR T readers hreaders untyped hun act PT DT hunlo hS HC lo P ρ σ
set_option quotPrecheck false in
local notation "HL" => tdHoutL (laws := laws) T readers hreaders untyped hun act PT DT hunlo hS HC I lo₀ table₀ ws
  couponOut cl tr trLabel hr couponOutL code Or Ir
set_option quotPrecheck false in
local notation "HR" => tdHoutLR laws T readers hreaders untyped hun act PT DT hunlo hS HC I lo₀ table₀ ws couponOut cl
  tr trLabel hr couponOutL code lo P stripL Or Ir
set_option quotPrecheck false in
local notation "HO" => rtOut lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS HR

include hτ in
/-- **At an occurrence, a reader and a layer of readers the output handle reads its input through its untyped selected
word only**, so it is kept by retyping the input. -/
theorem tdHoutL_rtR_eq {s : CExpr R₀.signature} (hs : (∃ k, s = .occ k) ∨ (∃ a, s = .read a) ∨ ∃ ls, s = .select ls)
    (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel) :
    HL s y off ρ (RT1 ρ σ) = HL s y off ρ σ := by
  have hd := den_rtR T readers hreaders untyped hun act PT DT hunlo hS HC lo P (act_one_of hτ.act hτ.mul)
    (untypeSel_den_retypeRef lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual) ρ σ
  rcases hs with ⟨k, rfl⟩ | ⟨a, rfl⟩ | ⟨ls, rfl⟩
  · simp only [tdHoutL]
    rw [hd]
  · rfl
  · simp only [tdHoutL]
    rw [hd]

include hτ in
/-- **At an occurrence, a reader and a layer of readers the retyping output handle is the output handle retyped at
the right lift**, on every input. -/
theorem rtOut_tdHoutLR_reader {s : CExpr R₀.signature}
    (hs : (∃ k, s = .occ k) ∨ (∃ a, s = .read a) ∨ ∃ ls, s = .select ls)
    (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel) :
    HO s y off ρ σ = RT1 ρ (HL s y off ρ σ) := by
  have hst : isStripT stripL trLabel s = false := by
    rcases hs with ⟨k, rfl⟩ | ⟨a, rfl⟩ | ⟨ls, rfl⟩ <;> rfl
  show RT1 ρ (HR s y off ρ σ) = RT1 ρ (HL s y off ρ σ)
  unfold tdHoutLR
  rw [tdHoutLS_of_not T readers hreaders untyped hun act PT DT hunlo hS HC I lo₀ table₀ ws couponOut cl tr trLabel
    hr (laws := laws) couponOutL code stripL Or Ir hst y off ρ _,
    tdHoutL_rtR_eq lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS I lo₀ table₀ ws couponOut cl tr
      trLabel hr couponOutL code Or Ir hs y off ρ σ]

variable (inProgram outP : CExpr R₀.signature → H) (carriesC : Fin R₀.signature.coupons → Bool)
  (isIslandC : CExpr R₀.signature → Bool)

include hτ in
/-- **At a reader block the output of the relifting algebra is the output of the typed algebra retyped at the right
lift** (Section 13 and Lemma 14.37), on every input: the output handles of the occurrences, the readers
and the layers of readers read their inputs through their untyped selected words. -/
theorem outOL_reader_relift : ∀ (s : CExpr R₀.signature), IsReaderBlock carriesC isIslandC s →
    ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel),
      outOL code act inProgram outP ws (ART) HO s y off ρ σ = RT1 ρ (outOL code act inProgram outP ws (AL) HL s y off ρ σ)
  | .read a, _, y, off, ρ, σ => rtOut_tdHoutLR_reader lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual
      hmate hS I lo₀ table₀ ws couponOut cl tr trLabel hr couponOutL code stripL Or Ir
        (_root_.Or.inr (_root_.Or.inl ⟨a, rfl⟩)) y
      off ρ σ
  | .select ls, _, y, off, ρ, σ => rtOut_tdHoutLR_reader lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual
      hmate hS I lo₀ table₀ ws couponOut cl tr trLabel hr couponOutL code stripL Or Ir
        (_root_.Or.inr (_root_.Or.inr ⟨ls, rfl⟩)) y
      off ρ σ
  | .comp f g, hrb, y, off, ρ, σ => by
      obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode hrb.2
      change HO (.select ls) (y.drop (nVars (.occ k))) (off + nWord (.occ k)) ρ
          (HO (.occ k) (y.take (nVars (.occ k))) off ρ σ) =
        RT1 ρ (HL (.select ls) (y.drop (nVars (.occ k))) (off + nWord (.occ k)) ρ
          (HL (.occ k) (y.take (nVars (.occ k))) off ρ σ))
      have e₁ := rtOut_tdHoutLR_reader lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS I lo₀
        table₀ ws couponOut cl tr trLabel hr couponOutL code stripL Or Ir (laws := laws) (s := .occ k)
        (_root_.Or.inl ⟨k, rfl⟩) (y.take (nVars (.occ k))) off ρ σ
      have e₂ := rtOut_tdHoutLR_reader lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS I lo₀
        table₀ ws couponOut cl tr trLabel hr couponOutL code stripL Or Ir (laws := laws) (s := .select ls)
        (_root_.Or.inr (_root_.Or.inr ⟨ls, rfl⟩)) (y.drop (nVars (.occ k))) (off + nWord (.occ k)) ρ
        (RT1 ρ (HL (.occ k) (y.take (nVars (.occ k))) off ρ σ))
      have e₃ := tdHoutL_rtR_eq lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS I lo₀ table₀ ws
        couponOut cl tr trLabel hr couponOutL code Or Ir (laws := laws) (s := .select ls)
        (_root_.Or.inr (_root_.Or.inr ⟨ls, rfl⟩)) (y.drop (nVars (.occ k))) (off + nWord (.occ k)) ρ
        (HL (.occ k) (y.take (nVars (.occ k))) off ρ σ)
      exact (congrArg (HO (.select ls) (y.drop (nVars (.occ k))) (off + nWord (.occ k)) ρ) e₁).trans
        (e₂.trans (congrArg (fun x => RT1 ρ x) e₃))
  | .occ _, hrb, _, _, _, _ => hrb.elim
  | .table _ _ _, hrb, _, _, _, _ => hrb.elim
  | .identity _, hrb, _, _, _, _ => hrb.elim
  | .cup _, hrb, _, _, _, _ => hrb.elim
  | .cap _, hrb, _, _, _, _ => hrb.elim
  | .tensor _ _, hrb, _, _, _, _ => hrb.elim

end Relift

end SymPlGH.Record.Direct
