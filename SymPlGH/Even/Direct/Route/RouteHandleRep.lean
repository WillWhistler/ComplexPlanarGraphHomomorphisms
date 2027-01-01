module

public import SymPlGH.Even.Direct.Route.RouteReaderHandle
public import SymPlGH.Even.Direct.Typed.TypedImageSel
public import SymPlGH.Even.Direct.Route.RouteIslandHandle
public import SymPlGH.Even.Direct.TD.TDWalkLeaves
public import SymPlGH.Even.Direct.Lifted.LiftedIdMemo
public import SymPlGH.Evaluation.Odd.Record.LiftedBlocksS

/-!
# The handles of the walk at the lifts at the typed datum represent their rows

For Lemma 14.37: a lifted occurrence is initialised with its decoded key and its occurrence factors; at the lifts of
the letters (Lemma 14.24).

* A typed term whose references keep the lifts of their positions from a lift (`LiftUniform`) denotes the selected word
  of its untyped selected word at that lift (`den_eq_selWord_of_liftUniform`).
* The handle of the occurrences represents the row of an occurrence at the lifts (`routeOccH_rep`): the entry of the
  table of the occurrences at the decoded key (`occHL_rep`).
* The handle of the blocks (`tdHL`) represents the row at the lifts of a block other than an occurrence where the
  handle at the label and the twist `1` represents the row of the node there on the moved input
  (`tdHL_rep_of_ne_occ`): the identity column of the typed term of the input represents the row of the identity of its
  selected word at the label and the twist (`idTermCol_rep`), and the label and the twist split off
  (`blockHLS_rep`, by `fullRowOfL_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)

/-! ## Terms typed at the lifts of their positions -/

section Uniform

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x))

variable {T readers hreaders un hun} {PT : DecoProgram} {DT : DecoReading RT}

/-- **A term whose references keep the lifts of their positions from a lift denotes the selected word of its untyped
selected word at that lift** (Lemma 13.25), when every reference has the typed word of its untyped word from its start
lift. -/
theorem den_eq_selWord_of_liftUniform (hunlo : ∀ l a, un (T.lo l a) = a)
    (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
      T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b)) :
    ∀ (σ : DecoSel RT RT.Perms) (l : H), LiftUniform T un PT DT l σ →
      T.selWord readers hreaders (untypeSel readers un hun (DecoSel.den PT DT σ)) l = DecoSel.den PT DT σ
  | .lit s, l, h => selWord_untypeSel T readers hreaders un hun hunlo s _ l h
  | .ref a m b, l, h => by
      change refLift T un PT DT a b = l at h
      subst h
      exact selWord_untypeSel T readers hreaders un hun hunlo _ _ _ (hcons a m b)
  | .cat x y, l, h => by
      rw [DecoSel.den_cat, untypeSel_append,
        LiftedLetters.selWord_append T readers hreaders _ _ l (selPerm T un (DecoSel.den PT DT x) * l)
          (by rw [selPerm_eq_letters T readers un hun]),
        den_eq_selWord_of_liftUniform hunlo hcons x l h.1, den_eq_selWord_of_liftUniform hunlo hcons y _ h.2]
  | .dupRef _ _ _ _, _, h => h.elim

end Uniform

/-! ## The handle of the blocks off the occurrences -/

section Blocks

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  (W : WordLines M)
  (mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K)
  (A : H → Matrix RT.Reg RT.Reg L.K)
  (letE : H → RT.Perms → H → (Σ a : Fin R₀.letters, Fin (readers a)) → Fin M.blocks → Tb.Entry)
  (emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry)

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons

end Blocks

/-! ## The occurrences -/

section Occ

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  (rowL : H → ∀ {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H →
    ∀ tu tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow)
  (occOK : Fin R₀.signature.coupons → RT.Perms → H → RT.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) →
    Prop)
  (hrep : ∀ (k : Fin R₀.signature.coupons) (g : RT.Perms) (ρ : H) (h : RT.Perms) (s : H)
    (tu : List (Σ a : Fin R₀.letters, Fin (readers a))) (col : Fin M.blocks)
    (eu : tu.map Sigma.fst = R₀.signature.input k)
    (ev : (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders couponOutL) k g ρ h
      tu).map Sigma.fst = R₀.signature.output k), occOK k g ρ h s tu →
    ∃ x : Tb.Entry, Tb.Represents x (rowL ρ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) g h s tu
      (EvenProg.occOutL T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders couponOutL) k g ρ h tu) eu ev
      col))
  (code : RT.Perms ↪ Fin d)

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons

/-- **The handle of the occurrences represents the row of an occurrence at the lifts** (Lemma 14.37: a lifted occurrence
is initialised with its decoded key; the hypothesis `hleaf` of `evalOL_spec` at the occurrences): at every
labelling agreeing with the tuple, on the untyped selected word of the input, when the condition `occOK` of the table
holds at the decoded label. -/
theorem routeOccH_rep (hrL : ∀ a, readers a ≤ d) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
    (k : Fin R₀.signature.coupons) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.occ k) = some (E, ps))
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2) (y : List (Fin d))
    (hy : Agrees code hrL E.2.2 ℓ ps y) (off : ℕ) (ρ : H) (h : RT.Perms) (s : H) (σ : (AL).Sel)
    (eu : ((AL).den σ).map Sigma.fst = E.1) (tv : List (Σ a : Fin R₀.letters, Fin (readers a)))
    (ev : tv.map Sigma.fst = E.2.1) (col : Fin M.blocks)
    (htv : tv = T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ
      (T.moveSel readers hreaders h (leftLift T.σ E.1 ρ) ((AL).den σ)))
    (hok : ∀ g, (y.head?).bind (SymPlGH.Evaluation.Odd.Record.Expr.decodePerm code) = some g →
      occOK k g ρ h s ((AL).den σ)) :
    Tb.Represents (routeOccH Tb R₀ d T readers hreaders un hun act P D hunlo hS hcons couponOutL rowL occOK hrep code
        (.occ k) y off ρ h s σ col)
      (rowL ρ E.2.2 ℓ h s ((AL).den σ) tv eu ev col) :=
  EvenProg.occHL_rep Tb T.σ (T.moveSel readers hreaders) (T.outSelL readers hreaders couponOutL) rowL occOK hrep code
    hrL X ws k hE ℓ y hy ρ h s ((AL).den σ) eu tv ev col htv hok

end Occ

end SymPlGH.Record.Direct
