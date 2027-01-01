module

public import SymPlGH.Even.Direct.TD.TDLegWalkKRR
public import SymPlGH.Even.Direct.TD.TDTrace
public import SymPlGH.Even.Direct.TD.TDWalkCaps

/-!
# The small tokens of the outputs of the walk at the relift

Lemma 14.37 (the bounds of the walk are taken in the size of its
environment), at the lifts of the letters (Section 14).

The walk at the relifting algebra keeps its terms small token by token (`SmallToks LW JB`): its explicit words have at
most `LW` letters and its nodes are at most `JB`. A retyped term is small where the term is, when the bound `JB` of the
nodes is a multiple of the order of the lifts (`smallToks_rtR`); the retyping keeps the number of tokens (`ntok_rtR`).
The output handle at the lifts of the nodes (`tdHoutLR`) has small outputs on small inputs at every leaf whose explicit
output is short (`LeafShort`: the output selection of an occurrence and of a layer of readers, and the output of the
typed image of a table entry off the transport label, have at most `LW` letters): `smallToks_tdHoutLR`. So the outputs
of the leaves and of the blocks of the walk, retyped at their right lifts (`rtOut`), are small (`hblkO_relift`,
`hblkF_relift`); a block is a leaf, or an occurrence read by a layer of readers at its output.

The caps of the walk at the relift (`tdCapK1R`, `tdCapJBR`) are those of the typed datum with the bound of the nodes
multiplied by the order of the lifts: the size of the bound grows by at most the size of the order
(`size_card_mul_tdCapJB_le`), and the other bounds are monotone in the constant `K1` (`tdWalkCapsR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef SmallToks ntok smallToks_lit smallToks_cat)

/-! ## The handle at the lifts of the nodes -/

section Handle

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  (lo : Letter → Fin R₀.letters) (P : DecoProgram)

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

/-- **A retyped input is small where the input is**, at a bound of the nodes that is a multiple of the order of the
lifts. -/
theorem smallToks_rtR {LW JB : ℕ} (hJB : Fintype.card H ∣ JB) (ρ : H) (τ : (AL).Sel) (h : SmallToks LW JB τ.1) :
    SmallToks LW JB (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ τ).1 := by
  cases hs : staleRef T readers hreaders un hun PT DT lo P (leftLift T.σ (TSel.letters ((AL).den τ)) ρ) τ.1 with
  | true =>
      simp only [rtR, hs, ↓reduceIte]
      exact smallToks_retypeRef T readers hreaders un hun act PT DT lo P hJB _ _ h
  | false =>
      simp only [rtR, hs, Bool.false_eq_true, ↓reduceIte]
      exact h

/-- A retyped input has the tokens of the input. -/
theorem ntok_rtR (ρ : H) (τ : (AL).Sel) :
    ntok (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ τ).1 = ntok τ.1 := by
  cases hs : staleRef T readers hreaders un hun PT DT lo P (leftLift T.σ (TSel.letters ((AL).den τ)) ρ) τ.1 with
  | true =>
      simp only [rtR, hs, ↓reduceIte]
      exact ntok_retypeRef T readers hreaders un hun act PT DT lo P _ _
  | false => simp only [rtR, hs, Bool.false_eq_true, ↓reduceIte]

omit [Fintype H] in
/-- **The output of a table entry through its typed image is small** on a small input when the output selected word
of the typed image is short. -/
theorem smallToks_kfOutT {LW JB : ℕ} (l : ℕ) (u v : Word) (ρ : H) (τ : List (Fin d)) (σ : (decoAlg PT DT).Sel)
    (hq : SmallToks LW JB σ)
    (hlen : ∀ e (hU : Expr.Untwisted T.σ e) ℓ, table₀ l u v = some e →
      slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) τ = some ℓ →
        (outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ (DecoSel.den PT DT σ)).length ≤ LW) :
    SmallToks LW JB (kfOutT laws T I lo₀ table₀ PT DT couponOut l u v ρ τ σ) := by
  unfold kfOutT
  cases he : table₀ l u v with
  | none => exact hq
  | some e =>
      by_cases hU : Expr.Untwisted T.σ e
      · simp only [hU, ↓reduceDIte]
        cases hs : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) τ with
        | none => exact hq
        | some ℓ =>
            show SmallToks LW JB (DecoSel.lit _ : DecoSel RT RT.Perms)
            rw [smallToks_lit]
            exact hlen e hU ℓ he hs
      · simp only [hU, ↓reduceDIte]
        exact hq

omit [Fintype H] in
/-- **The output of a strip kept on a small oracle value is small** on a small input when the oracle value is a pair
of runs and the output selected word of the typed image is at most the two runs and the cap long. -/
theorem smallToks_kfOutST {LW JB : ℕ} (l : ℕ) (u v : Word) (ρ : H) (τ : List (Fin d)) (σo : DecoSel RT RT.Perms)
    (ho : SmallToks LW JB σo) (σ : (decoAlg PT DT).Sel) (hq : SmallToks LW JB σ)
    (hlen : ∀ e (hU : Expr.Untwisted T.σ e) ℓ, table₀ l u v = some e →
      slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) τ = some ℓ → ∃ x y, σo = .cat x y ∧
        (outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ (DecoSel.den PT DT σ)).length ≤
          DecoSel.len PT x + DecoSel.len PT y + LW) :
    SmallToks LW JB (kfOutST laws T PT DT I lo₀ table₀ couponOut l u v ρ τ σo σ) := by
  unfold kfOutST
  cases he : table₀ l u v with
  | none => exact hq
  | some e =>
      by_cases hU : Expr.Untwisted T.σ e
      · simp only [hU, ↓reduceDIte]
        cases hs : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) τ with
        | none => exact hq
        | some ℓ =>
            obtain ⟨x, y, rfl, hl⟩ := hlen e hU ℓ he hs
            rw [smallToks_cat] at ho
            exact smallToks_stripOutT PT x y _ ho.1 ho.2 hl
      · simp only [hU, ↓reduceDIte]
        exact hq

variable (laws) in
/-- **The explicit output of a leaf is short** (Section 14): at an occurrence the output selection of its coupon, at
a layer of readers its output selection, at a table entry off the transport label the output selected word of its
typed image have at most `LW` letters, at a strip entry (`stripL`) at most `LW` more than the two runs of its
oracle value; the other leaves output no new explicit word. -/
def LeafShort (stripL : ℕ → Bool) (LW : ℕ) (Or : ℕ → DecoSel RT RT.Perms) :
    CExpr R₀.signature → List (Fin d) → ℕ → H → (AL).Sel → Prop
  | .occ k, y, _, ρ, σ => (couponOutL ρ k (((y.head?).bind (SymPlGH.Evaluation.Odd.Record.Expr.decodePerm code)).getD
      1) ((AL).den σ)).length ≤ LW
  | .select ls, y, _, ρ, σ => ∀ ℓ, readsLabelsL R₀.signature RT.Perms readers ls y = some ℓ →
      (T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ ((AL).den σ)).length ≤ LW
  | .table l a b, _, off, ρ, σ => l ≠ trLabel → ∀ e (hU : Expr.Untwisted T.σ e) ℓ,
      table₀ l (portWordAt ws a) (portWordAt ws b) = some e →
      slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU) (selTurns hr (DecoSel.den PT DT (Or off))) =
        some ℓ →
        (stripL l = false →
          (outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ (DecoSel.den PT DT σ.1)).length ≤ LW) ∧
        (stripL l = true → ∃ x y, Or off = .cat x y ∧
          (outSel couponOut (LiftedLetters.typedImage I ρ e hU) ℓ (DecoSel.den PT DT σ.1)).length ≤
            DecoSel.len PT x + DecoSel.len PT y + LW)
  | _, _, _, _, _ => True

/-- **With the strips on their oracle values the output handle is small at a leaf** with a short explicit output, on
a small input, for small oracle values without slots of a duplication. -/
theorem smallToks_tdHoutLS {LW JB : ℕ} (hLW : 1 ≤ LW) (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms)
    (hO : ∀ off, NoDupRef (Or off)) (hOr : ∀ off, SmallToks LW JB (Or off)) {s : CExpr R₀.signature}
    (hs : IsLeafC s) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel) (hq : SmallToks LW JB σ.1)
    (hsh : LeafShort laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut trLabel hr
      couponOutL code stripL LW Or s y off ρ σ) :
    SmallToks LW JB (tdHoutLS T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
      trLabel hr (laws := laws) couponOutL code stripL Or Ir s y off ρ σ).1 := by
  cases hst : isStripT stripL trLabel s with
  | true =>
      cases s with
      | table l a b =>
          obtain ⟨hl, hsl⟩ := isStripT_table.mp hst
          rw [tdHoutLS_eq_strip T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
            trLabel hr (laws := laws) couponOutL code stripL Or Ir hst y off ρ σ]
          erw [memoHoutST_strip T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr (laws := laws) stripL Or Ir hl hsl
            a b ρ off σ.1]
          rw [toAL_of_noDupRef T readers hreaders un hun act PT DT hunlo hS hcons
              (noDupRef_kfOutST T PT DT I lo₀ table₀ couponOut (laws := laws) l _ _ ρ _ (Or off) (hO off) σ.1 σ.2)]
          exact smallToks_kfOutST T PT DT I lo₀ table₀ couponOut (laws := laws) l _ _ ρ _ (Or off) (hOr off) σ.1 hq
            (fun e hU ℓ he hs => (hsh hl e hU ℓ he hs).2 hsl)
      | _ => simp [isStripT] at hst
  | false =>
      rw [tdHoutLS_of_not T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
        hr (laws := laws) couponOutL code stripL Or Ir hst y off ρ σ]
      cases s with
      | occ k =>
          exact smallToks_tdHoutL_occ T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl
            tr trLabel hr couponOutL code (laws := laws) Or Ir k y off ρ σ hsh
      | read a =>
          exact smallToks_tdHoutL_read T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl
            tr trLabel hr couponOutL code (laws := laws) hLW Or Ir a y off ρ σ
      | select ls =>
          exact smallToks_tdHoutL_select T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut
            cl tr trLabel hr couponOutL code (laws := laws) Or Ir ls y off ρ σ hsh
      | identity w =>
          exact smallToks_tdHoutL_word T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl
            tr trLabel hr couponOutL code (laws := laws) hLW Or Ir hO hOr (c := .identity w) trivial y off ρ σ hq
      | cup w =>
          exact smallToks_tdHoutL_word T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl
            tr trLabel hr couponOutL code (laws := laws) hLW Or Ir hO hOr (c := .cup w) trivial y off ρ σ hq
      | cap w =>
          exact smallToks_tdHoutL_word T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl
            tr trLabel hr couponOutL code (laws := laws) hLW Or Ir hO hOr (c := .cap w) trivial y off ρ σ hq
      | table l a b =>
          by_cases hl : l = trLabel
          · exact smallToks_tdHoutL_word T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut
              cl tr trLabel hr couponOutL code (laws := laws) hLW Or Ir hO hOr (c := .table l a b) hl y off ρ σ hq
          · rw [tdHoutL_word T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
              trLabel hr couponOutL code (laws := laws) Or Ir hO (c := .table l a b) trivial y off ρ σ]
            have e : memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws PT DT couponOut cl tr trLabel hr Or Ir
                (.table l a b) ρ off σ.1 = kfOutT laws T I lo₀ table₀ PT DT couponOut l (portWordAt ws a)
                  (portWordAt ws b) ρ (selTurns hr (DecoSel.den PT DT (Or off))) σ.1 :=
              ite_eq_right_of_eq_false _ _ (eq_false hl)
            rw [e]
            have hnst : stripL l = false := by simpa [isStripT, hl] using hst
            exact smallToks_kfOutT T PT DT I lo₀ table₀ couponOut (laws := laws) l _ _ ρ _ σ.1 hq
              (fun e hU ℓ he hs => (hsh hl e hU ℓ he hs).1 hnst)
      | comp f g => exact hs.elim
      | tensor f g => exact hs.elim

/-- **The output handle at the lifts of the nodes is small at a leaf** on a small input whose retyping has a short
explicit output there, at a bound of the nodes that is a multiple of the order of the lifts. -/
theorem smallToks_tdHoutLR {LW JB : ℕ} (hLW : 1 ≤ LW) (hJB : Fintype.card H ∣ JB) (stripL : ℕ → Bool)
    (Or Ir : ℕ → DecoSel RT RT.Perms) (hO : ∀ off, NoDupRef (Or off)) (hOr : ∀ off, SmallToks LW JB (Or off))
    {s : CExpr R₀.signature} (hs : IsLeafC s) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel)
    (hq : SmallToks LW JB σ.1)
    (hsh : LeafShort laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut trLabel hr
      couponOutL code stripL LW Or s y off ρ (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ σ)) :
    SmallToks LW JB (tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
      trLabel hr couponOutL code lo P stripL Or Ir s y off ρ σ).1 :=
  smallToks_tdHoutLS T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
    couponOutL code hLW stripL Or Ir hO hOr hs y off ρ _
    (smallToks_rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P hJB ρ σ hq) hsh

omit [Fintype H] in
/-- At a leaf the output selected word of a node is the output of the handle. -/
theorem outOL_of_leaf {mv : RT.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) →
      List (Σ a : Fin R₀.letters, Fin (readers a))} (inProgram outP : CExpr R₀.signature → H)
    (A : LiftSelAlg R₀.letters readers RT.Perms H mv)
    (HoutL : CExpr R₀.signature → List (Fin d) → ℕ → H → A.Sel → A.Sel) {s : CExpr R₀.signature} (hs : IsLeafC s)
    (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : A.Sel) :
    outOL code act inProgram outP ws A HoutL s y off ρ σ = HoutL s y off ρ σ := by
  cases s with
  | comp f g => exact hs.elim
  | tensor f g => exact hs.elim
  | _ => rfl

end Handle

/-! ## The leaves and the blocks of the walk at the relift -/

section Relift

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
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
  (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel RT RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (carriesC : Fin R₀.signature.coupons → Bool) (isIslandC : CExpr R₀.signature → Bool) (y : List (Fin d))
  (c : CExpr R₀.signature)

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

/-- **The retyped output of the handle at the lifts of the nodes is small at a leaf** on a small input whose retyping
has a short explicit output there. -/
theorem smallToks_rtOut_tdHoutLR [RT.PrincipalReaders] {LW JB : ℕ} (hLW : 1 ≤ LW) (hJB : Fintype.card H ∣ JB)
    (hO : ∀ off, NoDupRef (Or off)) (hOr : ∀ off, SmallToks LW JB (Or off)) {s : CExpr R₀.signature}
    (hs : IsLeafC s) (y' : List (Fin d)) (off : ℕ) (ρ : H) (σ : (ART).Sel) (hq : SmallToks LW JB σ.1)
    (hsh : LS LW Or s y' off ρ (RR ρ σ)) :
    SmallToks LW JB ((HO (HR)) s y' off ρ σ).1 :=
  smallToks_rtR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) xl P₁ hJB ρ _
    (smallToks_tdHoutLR T readers hreaders un hun act (PT) (DT) hunlo hS (HC) I lo₀ table₀ ws couponOut cl tr trLabel
      hr couponOutL code xl P₁ hLW hJB stripL Or Ir hO hOr hs y' off ρ σ hq hsh)

/-- **The outputs of the leaves of the walk at the relift are small** (`hblkO` of `TDLegWalk.ofKRR`): at every leaf
under the condition `C'` whose retyped input has a short explicit output. -/
theorem hblkO_relift [RT.PrincipalReaders] {LW JB : ℕ} (hLW : 1 ≤ LW) (hJB : Fintype.card H ∣ JB)
    (hO : ∀ off, NoDupRef (Or off))
    (hOr : ∀ off, SmallToks LW JB (Or off)) (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (ART).Sel → Prop)
    (hsh : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → ∀ off ρ (τ : (ART).Sel),
      C' s (EvenProg.yseg y v s) off ρ τ → LS LW Or s (EvenProg.yseg y v s) off ρ (RR ρ τ)) :
    ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → ∀ off ρ (τ : (ART).Sel), True →
      SmallToks LW JB τ.1 → C' s (EvenProg.yseg y v s) off ρ τ →
      SmallToks LW JB ((HO (HR)) s (EvenProg.yseg y v s) off ρ τ).1 :=
  fun s q v hs hl off ρ τ _ hq hC =>
    smallToks_rtOut_tdHoutLR T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual hmate hS I
      lo₀ table₀ ws couponOut cl tr trLabel hr couponOutL code stripL Or Ir hLW hJB hO hOr hl _ off ρ τ hq
      (hsh s q v hs hl off ρ τ hC)

/-- **The outputs of the blocks of the walk at the relift are small** (`hblkF` of `TDLegWalk.ofKRR`): a block is a
leaf, whose moved and retyped input has a short explicit output, or an occurrence read by a layer of readers at its
output (`eq_of_occReadNode`), whose two leaves have short explicit outputs. -/
theorem hblkF_relift [RT.PrincipalReaders] {LW JB : ℕ} (hLW : 1 ≤ LW) (hJB : Fintype.card H ∣ JB)
    (hO : ∀ off, NoDupRef (Or off))
    (hOr : ∀ off, SmallToks LW JB (Or off))
    (C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ART).Sel → Prop)
    (hsh₁ : ∀ s q v, EvenProg.SubAt c 0 0 s q v → IsLeafC s → EvenProg.BlockL carriesC isIslandC s →
      ∀ off ρ h t (σ : (ART).Sel), C s (EvenProg.yseg y v s) off ρ h t σ →
        LS LW Or s (EvenProg.yseg y v s) off ρ (RR ρ ((ART).move h (permLift (inProgram s) ρ) σ)))
    (hsh₂ : ∀ k ls q v, EvenProg.SubAt c 0 0 (.comp (.occ k) (.select ls)) q v →
      ∀ off ρ h t (σ : (ART).Sel),
        C (.comp (.occ k) (.select ls)) (EvenProg.yseg y v (.comp (.occ k) (.select ls))) off ρ h t σ →
        LS LW Or (.occ k) ((EvenProg.yseg y v (.comp (.occ k) (.select ls))).take (nVars (.occ k))) off ρ
            (RR ρ ((ART).move h (permLift (inProgram (.comp (.occ k) (.select ls))) ρ) σ)) ∧
          LS LW Or (.select ls) ((EvenProg.yseg y v (.comp (.occ k) (.select ls))).drop (nVars (.occ k)))
            (off + nWord (.occ k)) ρ (RR ρ ((HO (HR)) (.occ k)
              ((EvenProg.yseg y v (.comp (.occ k) (.select ls))).take (nVars (.occ k))) off ρ
              ((ART).move h (permLift (inProgram (.comp (.occ k) (.select ls))) ρ) σ)))) :
    ∀ s q v, EvenProg.SubAt c 0 0 s q v → EvenProg.BlockL carriesC isIslandC s →
      ∀ off ρ h t (σ : (ART).Sel), True → SmallToks LW JB σ.1 → C s (EvenProg.yseg y v s) off ρ h t σ →
      SmallToks LW JB (outOL code act inProgram outP ws (ART) (HO (HR)) s (EvenProg.yseg y v s) off ρ
        ((ART).move h (permLift (inProgram s) ρ) σ)).1 := by
  intro s q v hs hb off ρ h t σ _ hq hC
  have hm := smallToks_liftSelReliftTD_move T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual
    hmate hS hJB h (permLift (inProgram s) ρ) σ hq
  have key : ∀ {s' : CExpr R₀.signature}, IsLeafC s' → ∀ (y' : List (Fin d)) (off' : ℕ) (ρ' : H) (σ' : (ART).Sel),
      SmallToks LW JB σ'.1 → LS LW Or s' y' off' ρ' (RR ρ' σ') → SmallToks LW JB ((HO (HR)) s' y' off' ρ' σ').1 :=
    fun hl y' off' ρ' σ' hq' hsh =>
      smallToks_rtOut_tdHoutLR T readers hreaders un hun act xl tl loT hτ P₁ D₀ hcount vz κ hunlo hlo hdual hmate hS
        I lo₀ table₀ ws couponOut cl tr trLabel hr couponOutL code stripL Or Ir hLW hJB hO hOr hl y' off' ρ' σ' hq' hsh
  by_cases hl : IsLeafC s
  · rw [outOL_of_leaf readers act ws code inProgram outP (ART) (HO (HR)) hl]
    exact key hl _ off ρ _ hm (hsh₁ s q v hs hl hb off ρ h t σ hC)
  · cases s with
    | comp f g =>
        obtain ⟨k, ls, rfl, rfl, _⟩ := eq_of_occReadNode hb.2
        have h2 := hsh₂ k ls q v hs off ρ h t σ hC
        have h1 := key (s' := .occ k) trivial _ off ρ _ hm h2.1
        exact key (s' := .select ls) trivial _ _ ρ _ h1 h2.2
    | tensor f g => exact hb.elim
    | _ => exact absurd trivial hl

end Relift

/-! ## The caps of the walk at the relift -/

section Caps

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : EvenProg.LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Fintype H] [DecidableEq H] (d : ℕ)

local notation "EL" => EvenProg.WEnvL Tb Gl R₀ H d

variable (RT) in
/-- **The constant `K1` of the caps at the relift**: `K1` of the typed datum and the size of the order of the
lifts. -/
def tdCapK1R : ℕ := tdCapK1 RT + Nat.size (Fintype.card H)

/-- **The nodes of the references of the tokens of the walk at the relift**: the bound of the typed datum times the
order of the lifts. -/
def tdCapJBR (e : EL) : ℕ := Fintype.card H * tdCapJB Tb LB Gl R₀ H d e

/-- The bound of the nodes at the relift is a multiple of the order of the lifts (`hJBH`). -/
theorem dvd_tdCapJBR (e : EL) : Fintype.card H ∣ tdCapJBR Tb LB Gl R₀ H d e :=
  dvd_mul_right _ _

/-- **The size of the bound of the nodes at the relift** grows by at most the size of the order of the lifts
(`hJB` at `K1 = tdCapK1R`). -/
theorem size_tdCapJBR_le (e : EL) :
    Nat.size (tdCapJBR Tb LB Gl R₀ H d e) ≤ (EvenProg.wenvLBits Tb LB Gl R₀ H d).size e + tdCapK1R RT H := by
  rw [Nat.size_le]
  unfold tdCapJBR tdCapJB tdCapK1R
  have h1 : Fintype.card H < 2 ^ Nat.size (Fintype.card H) := Nat.lt_size_self _
  have h2 : 2 ^ ((EvenProg.wenvLBits Tb LB Gl R₀ H d).size e + tdCapK1 RT) - 1 <
      2 ^ ((EvenProg.wenvLBits Tb LB Gl R₀ H d).size e + tdCapK1 RT) :=
    Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  calc Fintype.card H * (2 ^ ((EvenProg.wenvLBits Tb LB Gl R₀ H d).size e + tdCapK1 RT) - 1)
      < 2 ^ Nat.size (Fintype.card H) * 2 ^ ((EvenProg.wenvLBits Tb LB Gl R₀ H d).size e + tdCapK1 RT) :=
        mul_lt_mul'' h1 h2 (Nat.zero_le _) (Nat.zero_le _)
    _ = 2 ^ ((EvenProg.wenvLBits Tb LB Gl R₀ H d).size e + (tdCapK1 RT + Nat.size (Fintype.card H))) := by
        rw [← pow_add]
        congr 1
        omega

end Caps

end SymPlGH.Record.Direct
