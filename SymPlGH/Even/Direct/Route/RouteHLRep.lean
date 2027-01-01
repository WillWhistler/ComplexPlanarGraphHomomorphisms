module

public import SymPlGH.Even.Direct.Route.RouteReadRep
public import SymPlGH.Even.Direct.Route.RouteWordRep

/-!
# The handle of the blocks at the typed datum represents the rows of the leaves of the evaluator

Lemma 14.37, at the lifts of the letters (Lemma 14.24): the leaf hypothesis of the evaluator at the lifts (`hleaf` of
`entry_value_at`) at the handle of the blocks
of the walk at the typed datum (`tdHL`).

* At the label and the twist `1` the handle of a leaf other than an occurrence is the hook of its island at an island
  core, the word handle at a word node and the handle of the readers at a block read by the readers (`routeH11_rep`).
* At a label and a twist the handle of an occurrence is the handle of the occurrences, and the handle of any other leaf
  is the composite step of the identity column of its input with its handle at the label and the twist `1` on the moved
  input (`routeHL_rep`, by `tdHL_rep_of_ne_occ`).

The representations of the kinds are `routeOccH_rep` (occurrences), `routeIH_rep` (island cores), `tdBH_word_rep`
(word nodes) and `routeRdH_rep` (blocks read by the readers).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section HL

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {R₀ : RecordDatum L} {H : Type}
  [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))) (ws : WordProgram)
  (lo' : Letter → Fin RT.letters) (hd' : ∀ a, lo' (dualLetter a) = RT.dual (lo' a))
  (hF' : ∀ a, Forced RT laws (letterCapOf lo' hd' a)) (Tb : EvenTables M hsize Λ val)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry)
  (letterH : Letter → RT.Perms → (decoAlg P D).Sel → Fin M.blocks → Tb.Entry)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) (gateE : Letter → ℕ → RT.Perms → Pt.LEntry)
  (idE : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → RT.Perms → Fin M.blocks → Pt.Entry)
  (Or Ir : ℕ → DecoSel RT RT.Perms) (W : WordLines M) (A : H → Matrix RT.Reg RT.Reg L.K) (code : RT.Perms ↪ Fin d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  (inProgram outP : CExpr R₀.signature → H) (isIslandC : CExpr R₀.signature → Bool)
  (IH : CExpr R₀.signature → List (Fin d) → ℕ → H →
    (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel →
    (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel → Fin M.blocks → Tb.Entry)
  (rdH : CExpr R₀.signature → List (Fin d) → ℕ → H →
    (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel → Fin M.blocks → Tb.Entry)
  (HoutL : CExpr R₀.signature → List (Fin d) → ℕ → H →
    (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel →
    (liftSelTyped T readers hreaders un hun act P D hunlo hS hcons).Sel)

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons

/-- The handle at the label and the twist `1` at the typed datum, with the word handle and the handle of the readers
as its block handle. -/
local notation "H11" => tdH11 T readers hreaders un hun act P D hunlo hS hcons ws code Tb inProgram outP isIslandC IH
  (tdBH T readers hreaders un hun act P D hunlo hS hcons I lo₀ table₀ ws lo' hd' hF' Tb couponOut carries leaf letterH
    cl tr trLabel hr Pt Rd gateE idE Or Ir rdH) HoutL

variable (letE : H → RT.Perms → H → (Σ a : Fin R₀.letters, Fin (readers a)) → Fin M.blocks → Tb.Entry)
  (emptyE : H → RT.Perms → H → Fin M.blocks → Tb.Entry)
  (occH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (liftSelTyped T readers hreaders un hun act P D
    hunlo hS hcons).Sel → Fin M.blocks → Tb.Entry)

end HL

end SymPlGH.Record.Direct
