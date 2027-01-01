module

public import SymPlGH.Even.Direct.Route.RouteLeafBase

/-!
# The leaf handle of the typed datum and its program

Lemma 14.37 (at a node of kind F the local multilinear map gives zero or a fixed multiple of a fixed vector; along
a reused word each result is remembered by word node, orientation, finite local data and accumulated permutation), at
the typed datum of the route.

**The leaf handle.** A leaf of the evaluator is read by the entry of its full row (`routeLeafTD`): an identity by the
column of the identity of its selected word, the tensor steps of the entries of the rows of its letters ending at the
entry of the row of the empty word (`EvenProg.idWordCol` at `EvenProg.idLetR`, `EvenProg.idNilR`), every other leaf by
an entry representing its row (`routeLeafBase`).

**The leaf program.** The identity leaves are computed by a capped fold of tensor steps over the reversed word, the
entries of the letters read off a fixed table on the twists and the letters (`routeLeafTDP`, `EvenProg.idWordColProgram`).
It computes the identity column at every twist and selected word (`routeLeafTDP_run`), of weight linear in the size of
the word (`routeLeafTDCol_cw`), and this column is the identity leaf of the handle at the label `1`
(`routeLeafTDCol_eq`): the three facts of the leaves read by the passes of the walk.

**The representation.** The rows of the leaves other than the identities and the rows of the identities of single
letters and of the empty word are finitely many (`leafRows_finite`, `idLeafRows_finite`), so their coefficients against
the representatives are finitely many and nonzero (`routeLeafTDScales_finite`). On every ledger paying them the leaf
handle represents the row of every leaf at a line expression at its output selection (`routeLeafTD_rep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The rows of the identities of single letters and of the empty word -/

section IdRows

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  (W : WordLines M) (hsize : ∀ b, 0 < M.size b)

/-- **The rows of the identities of single letters and of the empty word** at every twist and column. -/
def idLeafRows : Set M.FullRow :=
  (⋃ (h : R.Perms) (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks), {idRowR hsize W h [x] c}) ∪
    ⋃ (h : R.Perms) (c : Fin M.blocks), {idRowR hsize W h [] c}

/-- **The rows of the identities of single letters and of the empty word are finitely many.** -/
theorem idLeafRows_finite : (idLeafRows W hsize).Finite := by
  unfold idLeafRows
  refine Set.Finite.union ?_ ?_
  · repeat' (apply Set.finite_iUnion; intro)
    exact Set.finite_singleton _
  · repeat' (apply Set.finite_iUnion; intro)
    exact Set.finite_singleton _

/-- **The coefficients of the rows of the leaves of the typed datum** against the representatives `rep`: those of the
leaves other than the identities (`leafScales`) and those of the identities of single letters and of the empty word. -/
def routeLeafTDScales {m : ℕ} (rep : Fin m → M.FullRow) : Set L.K :=
  leafScales W hsize rep ∪ rowScales (idLeafRows W hsize) rep

end IdRows

/-! ## The leaf handle, its program and the facts of the leaves -/

section Handle

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (W : WordLines M) (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (LB : LedgerOps Λ)

/-- **The leaf handle of the typed datum** (Lemma 14.37): an identity is read by the column of the identity of its
selected word, from the entries of the rows of its letters and of the empty word; every other leaf by an entry
representing its row at its output selection. -/
def routeLeafTD : ∀ {u v : List (Fin R.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e → R.Perms → SelWord R → Fin M.blocks →
      Tb.Entry :=
  EvenProg.leafWithId Tb (idLetR Tb W) (idNilR Tb W) (routeLeafBase Tb W couponOut)

/-- **The column of the identity leaf** at a twist and a selected word. -/
def routeLeafTDCol (h : R.Perms) (s : SelWord R) : Fin M.blocks → Tb.Entry :=
  idWordCol Tb (idLetR Tb W) (idNilR Tb W) h s

/-- **The leaf program of the typed datum** (Section 14): the capped fold of tensor steps over the reversed selected
word, the entries of the letters and of the empty word read off fixed tables. -/
def routeLeafTDP : Program (R.Perms × SelWord R) (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits)
    (EvenProg.colBits Tb LB) :=
  idWordColProgram Tb (idLetR Tb W) (idNilR Tb W) LB

/-- The constant of the weight of the identity leaves of the typed datum. -/
def routeLeafTDLK : ℕ := idWordLK Tb (idLetR Tb W) (idNilR Tb W) LB

/-- **The leaf program computes the column of the identity leaf** (the fact `hleafP` of the walk). -/
theorem routeLeafTDP_run (h : R.Perms) (s : SelWord R) :
    (routeLeafTDP Tb W LB).run (h, s) = routeLeafTDCol Tb W h s :=
  EvenProg.idWordColProgram_run Tb _ _ LB h s

/-- **The weight of the column of the identity leaf is linear in the size of the selected word** (the fact `hleafW` of
the walk). -/
theorem routeLeafTDCol_cw (h : R.Perms) (s : SelWord R) :
    EvenProg.cw Tb LB (routeLeafTDCol Tb W h s) ≤ routeLeafTDLK Tb W LB * ((swBits (R := R)).size s + 1) :=
  EvenProg.cw_idWordCol_le Tb _ _ LB h s

/-- **The column of the identity leaf is the identity leaf of the handle at the label `1`** (the fact `hleafCol` of
the walk). -/
theorem routeLeafTDCol_eq (h : R.Perms) (s : SelWord R) :
    routeLeafTDCol Tb W h s = fun col =>
      routeLeafTD Tb W couponOut (SymPlGH.Evaluation.Odd.Record.Expr.id (SelWord.letters s)) (1 : R.Perms) h s col :=
  rfl

variable {carries : Fin R.signature.coupons → Bool}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  (couponSel : CouponSelL laws couponOut carries M.isLine)
  (hbankT : ∀ {u v : List (Fin R.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R.signature u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (su sv : SelWord R)
    (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
    R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
    sv = outSel couponOut e ℓ (SelWord.move h su) → InLines Tb.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))

include couponLetters couponSel hbankT in
/-- **The leaf handle of the typed datum represents the row of every leaf** at a line expression at its output
selection (the leaf hypothesis of the evaluator, Lemma 14.37), on every ledger paying the coefficients of the rows of
the leaves (`routeLeafTDScales`): the rows of the identities of line letters and of the empty word are in the lines,
so their entries represent them (`EvenProg.idLetR_rep`, `EvenProg.idNilR_rep`), and `routeLeaf_rep` applies. -/
theorem routeLeafTD_rep (hpay : ∀ c ∈ routeLeafTDScales W hsize Tb.rep, ∃ a : Λ, ((val a : L.Kˣ) : L.K) = c) :
    ∀ {u v : List (Fin R.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R.signature u v)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (su sv : SelWord R)
      (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) →
      Tb.Represents (routeLeafTD Tb W couponOut e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c) := by
  have hpayI : ∀ x ∈ idLeafRows W hsize, InLines Tb.rep x → ∃ y : Tb.Entry, Tb.Represents y x :=
    fun x hx hin => EvenProg.exists_represents_of_inLines Tb hin fun c' r hc' e' =>
      hpay c' (Or.inr ⟨hc', x, hx, r, e'⟩)
  have hlet : ∀ (h : R.Perms) (x : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks), M.isLine x.1 →
      Tb.Represents (idLetR Tb W h x c) (W.fullRowOf hsize (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1])
        (1 : R.Perms) h [x] (SelWord.move h [x]) rfl (SelWord.letters_move h [x]) c) := by
    intro h x c hx
    refine EvenProg.idLetR_rep Tb W (hpayI _ (Or.inl ?_) ?_)
    · simp only [Set.mem_iUnion]
      exact ⟨h, x, c, rfl⟩
    · exact hbankT (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) (1 : R.Perms) h [x] (SelWord.move h [x]) rfl
        (SelWord.letters_move h [x]) c rfl (keepsSel_id [x.1]) (by simpa [LineExpr] using hx) rfl
  have hnil : ∀ (h : R.Perms) (c : Fin M.blocks), Tb.Represents (idNilR Tb W h c)
      (W.fullRowOf hsize (SymPlGH.Evaluation.Odd.Record.Expr.id []) (1 : R.Perms) h [] [] rfl rfl c) := by
    intro h c
    refine EvenProg.idNilR_rep Tb W (hpayI _ (Or.inr ?_) ?_)
    · simp only [Set.mem_iUnion]
      exact ⟨h, c, rfl⟩
    · exact hbankT (SymPlGH.Evaluation.Odd.Record.Expr.id []) (1 : R.Perms) h [] (SelWord.move h [])
        rfl (SelWord.letters_move h []) c rfl (keepsSel_id []) (by simp [LineExpr]) rfl
  intro u v e ℓ h su sv eu ev c hl hc hline hsv
  exact routeLeaf_rep Tb W couponOut couponLetters couponSel hbankT (idLetR Tb W) (idNilR Tb W) hlet hnil
    (fun c hc => hpay c (Or.inl hc)) e ℓ h su sv eu ev c hl hc hline hsv

end Handle

end SymPlGH.Record.Direct
