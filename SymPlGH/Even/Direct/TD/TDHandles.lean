module

public import SymPlGH.Even.Direct.Lifted.LiftedIdMemo
public import SymPlGH.Even.Direct.Typed.TypedImageSel
public import SymPlGH.Evaluation.Odd.Record.LiftedBlocksS
public import SymPlGH.Evaluation.Odd.Record.TypedMemoHandle

/-!
# The handles of the walk at the lifts at the typed datum

Lemma 14.37, at the lifts of the letters
(Lemmas 14.24 and 14.34). The walk at the lifts reads every block of the compressed expression by a handle on
the selected words at the lifts (`HL`) and the output selection of every leaf by an output handle (`HoutL`). At the
typed datum the selected words at the lifts are typed terms over the typed decorated program without the slots of the
duplications of COPY (`liftSelTyped`).

The handle of the blocks (`tdHL`) reads an occurrence by its handle at the label and the twist, and every other block,
the island cores included, by the composite step of the column of the identity of the typed term of its input at the
label and the twist (`tdIdCol`, `idTermCol`) with its handle at the label and the twist `1` on the moved input
(`tdH11`, `blockHLS`): an island core by the hook of its island at its input and output, any other block by its handle
there (the word handle at a word node, the leaf tables at a reader, a layer of readers and an occurrence read at its
output). The island cores are read at the label and the twist `1` only, as their hook is (Lemma 14.37).

The output handle is (`tdHoutL`):
* at an occurrence, the explicit output selection of its coupon at the lifts, at the label of its variable;
* at a reader and at a layer of readers, the explicit slots of their variables, as the untyped evaluator reads them
  (`readsLabelsL`: the labels at the lifts of a layer of readers read off the tuple);
* at a word node, the output of the word handle at the typed datum (`memoHoutS`), a typed term, kept as it is where it
  has no slot of a duplication (`toAL`), which holds where the oracle values have none (`noDupRef_memoHoutS`,
  `tdHoutL_word`).
The explicit outputs are typed from the left lift of their output words, every letter at the lift of its position
(`litAt`, Lemma 14.24), so they keep the lifts of their positions (`liftUniform_tdHoutL_occ`,
`liftUniform_tdHoutL_read`,
`liftUniform_tdHoutL_select`). The handle denotes the untyped selected word of the output at a word node
(`den_tdHoutL_word`) and the explicit outputs at the other leaves (`den_tdHoutL_occ`, `den_tdHoutL_read`,
`den_tdHoutL_select`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The labels at the lifts of a layer of readers -/

section ReadsL

variable {n : ℕ} {S : CouponSignature n} {G : Type} [One G] {d : ℕ}

variable (S G) in
/-- **The labels at the lifts of a layer of readers** at the tuple of their slots: every slot below the number of
readers of its letter, the other labels `1`. -/
def readsLabelsL (readers : Fin n → ℕ) : (ls : List (Fin n)) → List (Fin d) →
    Option (Expr.Labels G readers (readsOn (S := S) ls))
  | [], _ => some (1 : G)
  | a :: w, t :: y =>
      if ht : t.val < readers a then
        (readsLabelsL readers w y).map fun ℓw =>
          (show Expr.Labels G readers (readsOn (S := S) (a :: w)) from ((1 : G), ((1 : G), ⟨t.val, ht⟩), ℓw))
      else none
  | _ :: _, [] => none

end ReadsL

/-! ## The output handle -/

section Out

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

open Classical in
/-- **A typed term as a selected word at the lifts**: itself where it has no slot of a duplication, else the explicit
word it denotes. -/
def toAL (τ : DecoSel RT RT.Perms) : (AL).Sel :=
  (if h : NoDupRef τ then ⟨τ, h⟩ else ⟨.lit (DecoSel.den PT DT τ), trivial⟩ : {τ : DecoSel RT RT.Perms // NoDupRef τ})

/-- A typed term as a selected word at the lifts denotes the untyped selected word of the term. -/
theorem den_toAL (τ : DecoSel RT RT.Perms) :
    (AL).den (toAL T readers hreaders un hun act PT DT hunlo hS hcons τ) =
      untypeSel readers un hun (DecoSel.den PT DT τ) := by
  unfold toAL
  by_cases h : NoDupRef τ
  · simp only [h, ↓reduceDIte]
    rfl
  · simp only [h, ↓reduceDIte]
    rfl

/-- A selection without repeated references is its own handle. -/
theorem toAL_of_noDupRef {τ : DecoSel RT RT.Perms} (h : NoDupRef τ) :
    toAL T readers hreaders un hun act PT DT hunlo hS hcons τ = ⟨τ, h⟩ := by
  unfold toAL
  simp only [h, ↓reduceDIte]
  rfl

omit [Fintype H] in
/-- The typed selected word of a selected word at a lift has its length. -/
theorem length_selWord : ∀ (tw : TSel readers) (l : H), (T.selWord readers hreaders tw l).length = tw.length
  | [], _ => rfl
  | ⟨a, i⟩ :: rest, l => by
      simp only [LiftedLetters.selWord, List.length_cons, length_selWord rest]

/-- **An explicit selected word at the lifts typed from a lift** (Lemma 14.24): every letter typed at its running
lift from `l`. -/
def litAt (l : H) (tv : TSel readers) : (AL).Sel := ⟨.lit (T.selWord readers hreaders tv l), trivial⟩

/-- An explicit selected word typed from a lift denotes the selected word. -/
theorem den_litAt (l : H) (tv : TSel readers) :
    (AL).den (litAt T readers hreaders un hun act PT DT hunlo hS hcons l tv) = tv :=
  untypeSel_selWord T readers hreaders un hun hunlo tv l

variable {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) (cl : ℕ → Fin RT.letters)
  (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)

omit [Fintype H] in
/-- **The output of the word handle at the typed datum has no slot of a duplication** where its input and the oracle
values have none. -/
theorem noDupRef_memoHoutS (Or Ir : ℕ → DecoSel RT RT.Perms) (hO : ∀ off, NoDupRef (Or off))
    (c : CExpr R₀.signature) (ρ : H) (off : ℕ) (σ : (decoAlg PT DT).Sel) (hσ : NoDupRef σ) :
    NoDupRef (memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws PT DT couponOut cl tr trLabel hr Or Ir c ρ off σ) := by
  cases c with
  | identity _ => exact hσ
  | cup _ => exact hO off
  | cap _ =>
      show NoDupRef (DecoSel.lit ([] : SelWord RT))
      trivial
  | table l s t =>
      change NoDupRef (if l = trLabel then _ else _ : (decoAlg PT DT).Sel)
      by_cases hl : l = trLabel
      · rw [ite_eq_left hl]
        cases h : Ir off with
        | ref i g fb =>
            show NoDupRef (DecoSel.cat (DecoSel.lit _) (DecoSel.take PT DT _ σ))
            exact ⟨trivial, EvenProg.noDupRef_take PT DT _ σ hσ⟩
        | lit _ => exact hσ
        | cat _ _ => exact hσ
        | dupRef _ _ _ _ => exact hσ
      · rw [ite_eq_right hl]
        unfold kfOutT
        cases he : table₀ l (portWordAt ws s) (portWordAt ws t) with
        | none => exact hσ
        | some e =>
            by_cases hU : Expr.Untwisted T.σ e
            · simp only [hU, ↓reduceDIte]
              cases hs : slotLabels (laws := laws) (LiftedLetters.typedImage I ρ e hU)
                  (selTurns hr (DecoSel.den PT DT (Or off))) with
              | none => exact hσ
              | some ℓ =>
                  show NoDupRef (DecoSel.lit _)
                  trivial
            · simp only [hU, ↓reduceDIte]
              exact hσ
  | occ _ => exact hσ
  | read _ => exact hσ
  | select _ => exact hσ
  | comp _ _ => exact hσ
  | tensor _ _ => exact hσ

variable (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  (code : RT.Perms ↪ Fin d)

/-- **The output handle of the walk at the lifts at the typed datum** (Lemmas 14.24 and 14.37): at an
occurrence the output selection of its coupon at the lifts at the label of its variable, on its input; at a reader and
a layer of readers the slots of their variables; these explicit words typed from the left lift of their output words;
at a word node the output of the word handle at the typed datum on the typed term of its input. -/
def tdHoutL (Or Ir : ℕ → DecoSel RT RT.Perms) :
    CExpr R₀.signature → List (Fin d) → ℕ → H → (AL).Sel → (AL).Sel
  | .occ k, y, _, ρ, σ =>
      litAt T readers hreaders un hun act PT DT hunlo hS hcons (leftLift T.σ (R₀.signature.output k) ρ)
        (couponOutL ρ k (((y.head?).bind (Expr.decodePerm code)).getD 1) ((AL).den σ))
  | .read a, y, _, ρ, _ =>
      match y.head? with
      | some t => if ht : t.val < readers a then
          litAt T readers hreaders un hun act PT DT hunlo hS hcons (leftLift T.σ [a] ρ) [⟨a, ⟨t.val, ht⟩⟩]
        else (AL).lit []
      | none => (AL).lit []
  | .select ls, y, _, ρ, σ =>
      match readsLabelsL R₀.signature RT.Perms readers ls y with
      | some ℓ => litAt T readers hreaders un hun act PT DT hunlo hS hcons (leftLift T.σ ls ρ)
          (T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ ((AL).den σ))
      | none => (AL).lit []
  | c, _, off, ρ, σ => toAL T readers hreaders un hun act PT DT hunlo hS hcons
      (memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws PT DT couponOut cl tr trLabel hr Or Ir c ρ off σ.1)

/-- At an occurrence the output handle denotes the output selection of its coupon at the label of its variable. -/
theorem den_tdHoutL_occ (Or Ir : ℕ → DecoSel RT RT.Perms) (k : Fin R₀.signature.coupons) (y : List (Fin d))
    (off : ℕ) (ρ : H) (σ : (AL).Sel) :
    (AL).den (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
      trLabel hr
      couponOutL code Or Ir (.occ k) y off ρ σ) =
      couponOutL ρ k (((y.head?).bind (Expr.decodePerm code)).getD 1) ((AL).den σ) :=
  den_litAt T readers hreaders un hun act PT DT hunlo hS hcons _ _

/-- At a reader the output handle denotes the slot of its variable. -/
theorem den_tdHoutL_read (Or Ir : ℕ → DecoSel RT RT.Perms) (a : Fin R₀.letters) (y : List (Fin d)) (off : ℕ)
    (ρ : H) (σ : (AL).Sel) :
    (AL).den (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
      trLabel hr
      couponOutL code Or Ir (.read a) y off ρ σ) =
      match y.head? with
      | some t => if ht : t.val < readers a then [⟨a, ⟨t.val, ht⟩⟩] else []
      | none => [] := by
  simp only [tdHoutL]
  split
  · split_ifs
    · exact den_litAt T readers hreaders un hun act PT DT hunlo hS hcons _ _
    · exact (AL).den_lit _
  · exact (AL).den_lit _

/-- At a layer of readers the output handle denotes the output selection of the layer at the labels of its slots. -/
theorem den_tdHoutL_select (Or Ir : ℕ → DecoSel RT RT.Perms) (ls : List (Fin R₀.letters)) (y : List (Fin d))
    (off : ℕ) (ρ : H) (σ : (AL).Sel)
    (ℓ : Expr.Labels RT.Perms readers (readsOn (S := R₀.signature) ls))
    (hℓ : readsLabelsL R₀.signature RT.Perms readers ls y = some ℓ) :
    (AL).den (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
      trLabel hr
      couponOutL code Or Ir (.select ls) y off ρ σ) =
      T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ ((AL).den σ) := by
  simp only [tdHoutL, hℓ]
  exact den_litAt T readers hreaders un hun act PT DT hunlo hS hcons _ _

/-- **At a word node the output handle denotes the untyped selected word of the output of the word handle at the
typed datum** on the typed term of its input. -/
theorem den_tdHoutL_word (Or Ir : ℕ → DecoSel RT RT.Perms) {c : CExpr R₀.signature} (hc : IsWordNode c)
    (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel) :
    (AL).den (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
      trLabel hr
      couponOutL code Or Ir c y off ρ σ) =
      untypeSel readers un hun (DecoSel.den PT DT
        (memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws PT DT couponOut cl tr trLabel hr Or Ir c ρ off σ.1)) := by
  cases c with
  | occ k => exact hc.elim
  | read a => exact hc.elim
  | select ls => exact hc.elim
  | comp f g => exact hc.elim
  | tensor f g => exact hc.elim
  | _ => exact den_toAL T readers hreaders un hun act PT DT hunlo hS hcons _

/-- **At a word node the output handle is the output of the word handle at the typed datum** where the oracle values
have no slot of a duplication. -/
theorem tdHoutL_word (Or Ir : ℕ → DecoSel RT RT.Perms) (hO : ∀ off, NoDupRef (Or off)) {c : CExpr R₀.signature}
    (hc : IsWordNode c) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ : (AL).Sel) :
    (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
      trLabel hr
      couponOutL code Or Ir c y off ρ σ).1 =
      memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws PT DT couponOut cl tr trLabel hr Or Ir c ρ off σ.1 := by
  have h := noDupRef_memoHoutS T PT DT I lo₀ table₀ ws couponOut cl tr trLabel hr (laws := laws)
    Or Ir hO c ρ off σ.1 σ.2
  cases c with
  | occ k => exact hc.elim
  | read a => exact hc.elim
  | select ls => exact hc.elim
  | comp f g => exact hc.elim
  | tensor f g => exact hc.elim
  | _ =>
      show (toAL T readers hreaders un hun act PT DT hunlo hS hcons _).1 = _
      rw [toAL_of_noDupRef T readers hreaders un hun act PT DT hunlo hS hcons h]

/-! ## The handle of the blocks -/

variable {M : MoritaLines RT laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (Tb : EvenTables M hsize Λ val)
  (letE : H → RT.Perms → H → (Σ a : Fin R₀.letters, Fin (readers a)) → Fin M.blocks → Tb.Entry)
  (emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry) (inProgram outP : CExpr R₀.signature → H)
  (isIslandC : CExpr R₀.signature → Bool)

/-- **The column of the identity of the input at the typed datum** at a right lift, a label and a twist: the column of
the identity of its typed term (`idTermCol`). -/
def tdIdCol (ρ : H) (h : RT.Perms) (s : H) (σ : (AL).Sel) : Fin M.blocks → Tb.Entry :=
  idTermCol Tb T readers un hun act letE emptyE PT DT σ.1 h s ρ

/-- **The handle of a block at the label and the twist `1` at the typed datum** on its moved input: an island core by
the hook of its island `IH` at its input and its output under the output handle `HoutL`, any other block by the handle
`BH` at the label and the twist `1` (at a word node the word handle at the typed datum, at a reader, a layer of readers
and an occurrence read at its output their leaf tables). -/
def tdH11 (IH : CExpr R₀.signature → List (Fin d) → ℕ → H → (AL).Sel → (AL).Sel → Fin M.blocks → Tb.Entry)
    (BH : CExpr R₀.signature → List (Fin d) → ℕ → H → (AL).Sel → Fin M.blocks → Tb.Entry)
    (HoutL : CExpr R₀.signature → List (Fin d) → ℕ → H → (AL).Sel → (AL).Sel)
    (c : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : (AL).Sel) (col : Fin M.blocks) : Tb.Entry :=
  if isIslandC c then IH c y off ρ τ (outOL code act inProgram outP ws (AL) HoutL c y off ρ τ) col
  else BH c y off ρ τ col

end Out

end SymPlGH.Record.Direct
