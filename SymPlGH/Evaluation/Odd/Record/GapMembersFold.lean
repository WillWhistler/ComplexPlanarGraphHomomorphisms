module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVerticesSize

/-!
# The members at the vertices and at the caps by a stack reading of the tokens

Lemma 15.24 (the component reached at the gap of a vertex; for a step at `g` the preceding state is evaluated at the
inverse image under `α_g` of the required component), Theorem 15.20.

The members keyed at the vertices of a tree state (`treeGapsOf`) and at the caps of a cap system (`capGapsOf`) are
read from the postfix tokens of the expression with their labels. A map of members is coded by a natural. The reading
of a tree state keeps, for every vertex, the code of the map from the member where the state is read to the member
keyed at the vertex: a coupon starts with the identity, a juxtaposition keeps the maps of both factors, and the
insertion of a coupon with empty input and label `g` precomposes the maps of the vertices before it with the move by
`g⁻¹` (`gapStep`, `foldl_gapStep`, `gapCodes`). The reading of a cap system lists, coupon by coupon in the order of
the tokens, the code of the map to the member of the coupon, which the label of the coupon then moves on (`capStepG`,
`foldl_capStepG`, `capRun`). Both readings run on the stacks of the vertex reading (`TreeFold.Entry`, a map code as a
coded vertex `vc`), whose sizes grow at most polynomially along any word of tokens (`gapStep_prefixBound`,
`capStepG_prefixBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace GapFold

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open TreeFold (Desc Entry VCode tensorDesc leafDesc descOf okS okE OkV OkD OkI cS cE cV cD)

local notation "dflt" => ((0, ([], (0, []))) : Entry)

/-- **The tables of the member reading**: the codes of the coupons with empty input, the code of the identity map,
and at finitely many keys (a label code, a map code) the code of the map precomposed with the move by the inverse of
the label (`backVal`) and postcomposed with the move by the label (`fwdVal`). -/
structure GTables where
  emptyIn : List ℕ
  idCode : ℕ
  keys : List (ℕ × ℕ)
  backVal : ℕ × ℕ → ℕ
  fwdVal : ℕ × ℕ → ℕ

variable (T : GTables)

/-- The code of a map precomposed with the move by the inverse of a label; zero off the keys. -/
def GTables.back (c f : ℕ) : ℕ := if (c, f) ∈ T.keys then T.backVal (c, f) else 0

/-- The code of a map postcomposed with the move by a label; zero off the keys. -/
def GTables.fwd (c f : ℕ) : ℕ := if (c, f) ∈ T.keys then T.fwdVal (c, f) else 0

/-- A map code as a coded vertex. -/
def vc (f : ℕ) : VCode := (f, ([], []))

/-- **The step of a composition on the map codes**: at a coupon with empty input inserted at a gap the maps of the
vertices before it are precomposed with the move by the inverse of its label, at a coupon attached at a letter they
are kept, and in both cases the coupon starts with the identity; a reader keeps the maps. -/
def stepCodes (vs : List VCode) (d : Desc) : List VCode :=
  if d.1 = 7 then
    (if d.2.getD 1 0 ∈ T.emptyIn then vs.map (fun x => vc (T.back (d.2.getD 5 0) x.1)) else vs) ++ [vc T.idCode]
  else vs

/-- **One token of the member reading of a tree state.** -/
def gapStep (st : List Entry) (tl : ExprToken × List ℕ) : List Entry :=
  if tl.1.1 = 3 then
    (0, (stepCodes T ((st[1]?.getD dflt).2.1) ((st[0]?.getD dflt).2.2), (3, []))) :: st.drop 2
  else if tl.1.1 = 4 then
    (0, ((st[1]?.getD dflt).2.1 ++ (st[0]?.getD dflt).2.1,
      tensorDesc (tl.2.getD 0 0) ((st[1]?.getD dflt).2.2) ((st[0]?.getD dflt).2.2))) :: st.drop 2
  else if tl.1.1 = 0 then (0, ([vc T.idCode], leafDesc tl.1 tl.2)) :: st
  else (0, ([], leafDesc tl.1 tl.2)) :: st

/-! ## What the readings compute -/

section Spec

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **The map codes at the coupons of an expression in the order of its tokens**, from the map code `F`, each
coupon moving it on by its label; with the map code after the expression. -/
def capRun : ℕ → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e → List ℕ × ℕ
  | F, _, _, .coupon _, g => ([F], T.fwd (code g).val F)
  | F, _, _, .comp f g, ℓ =>
      ((capRun F f ℓ.2.1).1 ++ (capRun (capRun F f ℓ.2.1).2 g ℓ.2.2).1, (capRun (capRun F f ℓ.2.1).2 g ℓ.2.2).2)
  | F, _, _, .tensor f g, ℓ =>
      ((capRun F f ℓ.2.1).1 ++ (capRun (capRun F f ℓ.2.1).2 g ℓ.2.2).1, (capRun (capRun F f ℓ.2.1).2 g ℓ.2.2).2)
  | F, _, _, _, _ => ([], F)

variable (hin : ∀ k : Fin S.coupons, k.val ∈ T.emptyIn ↔ S.input k = [])

end Spec

/-! ## The size envelopes -/

/-- **Bounds of the member tables**: the identity code and the table values below `2 ^ B`. -/
structure GBound (B : ℕ) : Prop where
  id_lt : T.idCode < 2 ^ B
  back_lt : ∀ key, T.backVal key < 2 ^ B
  fwd_lt : ∀ key, T.fwdVal key < 2 ^ B

variable {T}

/-- A bound of the member tables at `B` holds at every larger bound. -/
theorem GBound.mono {B B' : ℕ} (hT : GBound T B) (h : B ≤ B') : GBound T B' := by
  have hp : 2 ^ B ≤ 2 ^ B' := Nat.pow_le_pow_right (by omega) h
  exact ⟨by have := hT.id_lt; omega, fun k => by have := hT.back_lt k; omega, fun k => by have := hT.fwd_lt k; omega⟩

/-- The backward member codes of tables bounded at `B` are below `2 ^ B`. -/
theorem back_lt {B : ℕ} (hT : GBound T B) (c f : ℕ) : T.back c f < 2 ^ B := by
  unfold GTables.back
  split_ifs
  · exact hT.back_lt _
  · exact Nat.two_pow_pos B

/-- The forward member codes of tables bounded at `B` are below `2 ^ B`. -/
theorem fwd_lt {B : ℕ} (hT : GBound T B) (c f : ℕ) : T.fwd c f < 2 ^ B := by
  unfold GTables.fwd
  split_ifs
  · exact hT.fwd_lt _
  · exact Nat.two_pow_pos B

local notation "StB" => listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
    (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))))
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))
local notation "TLB" => prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
  (listBitEncoding natBitEncoding)

end GapFold

end SymPlGH.Evaluation.Odd.Record
