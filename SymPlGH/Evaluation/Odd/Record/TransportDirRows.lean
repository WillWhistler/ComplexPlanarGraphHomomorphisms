module

public import SymPlGH.Evaluation.Odd.Record.TransportRows
public import SymPlGH.Evaluation.Odd.Record.TransportWordNode
public import SymPlGH.Evaluation.Odd.Record.ReadCupRows

@[expose] public section

attribute [local simp] Function.swap

/-!
# The rows of a transport with two bounded ends through the read-off of its bent strip

Lemma 14.37 (a transport with its current arguments read at two bounded
ends is the bent strip of its travelling word, the incoming `N` leg restricted at its own position, a bounded
operation), Lemma 14.36 (a composition is nonzero exactly when both children are; a tensor exactly
when the second child is nonzero at `c` and the first is nonzero at `b_H`), Lemma 14.37 (the read-off tables),
Lemma 13.23 (the cap turns return their columns).

The unbending of a map into `Yᵛ N' Y` read at the ends of its parts is nonzero at a column exactly when the map read at
its output is, when the readers of the cap read diagonal slots and the cap turn of the selected word returns the columns
at which its second half is defined (`WordLines.fullRowOf_unbendRead_ne_zero_iff`): the identity of `N' Y` and the cap
are then defined at the column and at the left block of `N' Y`, and the identity of `Y` at the left block of `Yᵛ N' Y`,
by the return of the cap turn.

So, at the twist `1`, the row of a transport with two bounded ends at a selected input `Y p, N i` (`[s]` its old
current) and a selected output `N' j, Y p'` is nonzero exactly when the full row read off at `[s]` of the probe row of
the nested subdivision (the bent strip) at the selected word `ν N' j Y p'` is, `ν` on `Yᵛ` with the mirrored slots of
`Y p` (`WordLines.fullRowOf_transportFoldS_ne_zero_iff`). For the transport read at its new current, with the cap of `Y`
against `Yᵛ` the genuine cap of the dual word over a letter map whose duals have the transposed lines, `ν` is the
mirror `mirSel` of `Y p` (`WordLines.fullRowOf_transportReadS_ne_zero_iff`). The probe row of the bent strip is in the
bank of the probe tables (`inLinesP_prow_trNest`), and the read-off at `[s]` of a row of the bank is nonzero exactly
when its representative is sent by the read table to a line (`ReadTables.readRow_ne_zero_iff`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (Letter Word dualLetter castSource OExpr Forced trW readsOn readsPos unbendCap unbendRead
  foldWord foldDual length_foldWord length_foldDual)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b}

/-- The full row of an identity at a label equal to `1` is its full row at the label `1`. -/
theorem WordLines.fullRowOf_id_label (W : WordLines M) (w : List (Fin R.letters)) {t : R.Perms} (ht : t = 1)
    (h : R.Perms) (su sv : SelWord R) (eu : su.letters = w) (ev : sv.letters = w) (c : Fin M.blocks) :
    W.fullRowOf hsize (Expr.id (S := R.signature) w) t h su sv eu ev c =
      W.fullRowOf hsize (Expr.id (S := R.signature) w) 1 h su sv eu ev c := by
  subst ht
  rfl

variable (laws) in
/-- **The rows of a cap read at its input** (U5d; Lemma 14.36; Lemma 13.23): at consistent
labels, on an input selected word of line letters, nonzero at a column exactly when its readers read the slots of the
input, these are diagonal about the middle `n`, and the second half of the input has a left block at the column. -/
def CapReadRows (W : WordLines M) (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
    {u : List (Fin R.letters)} (C : OExpr R.signature u []) (n : ℕ) : Prop :=
  ∀ (ℓC : Expr.Labels R.Perms R.readerCount (Expr.comp (readsOn (S := R.signature) u) C)),
    R.ConsistentNode laws (Expr.comp (readsOn (S := R.signature) u) C) ℓC →
    ∀ (su : SelWord R) (eu : su.letters = u)
      (ev : (outSel couponOut (Expr.comp (readsOn (S := R.signature) u) C) ℓC (SelWord.move 1 su)).letters = []),
    (∀ s ∈ su, M.isLine s.1) → ∀ c : Fin M.blocks,
    W.fullRowOf hsize (Expr.comp (readsOn (S := R.signature) u) C) ℓC 1 su _ eu ev c ≠ 0 ↔
      R.Agree u (readsPos u ℓC.2.1) (R.posOf su) ∧ TurnDiag n (R.posOf su) ∧ (M.leftOf (su.drop n) c).isSome

section Unbend

variable {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {capG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [lo N y, lo (tr y N) (dualLetter y)] []}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- **The unbending of a map into `Yᵛ N' Y`, read at the ends of its parts, is nonzero at a column exactly when the
map read at its output is** (Lemmas 14.36, 14.37 and 13.23): at the twist `1`, at a consistent labelling and an
input selected word of line letters, `μ` the output selected word of the identity of `Y` beside the map, when the
readers of the cap read the first half of `μ`, its slots are diagonal, and its cap turn returns every column at which
its second half is defined; the map is a forced line expression and the cap has the rows of a read cap. -/
theorem WordLines.fullRowOf_unbendRead_ne_zero_iff (W : WordLines M) (ML : MultLines M hsize)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (Y : Word) (N : ℕ)
    (Tm : Expr R.signature [cl N] (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)))
    (hFT : Forced R laws Tm) (hlT : LineExpr M Tm)
    (hcapR : CapReadRows (hsize := hsize) laws W couponOut (unbendCap lo tr capG Y N) Y.length)
    (ℓ : Expr.Labels R.Perms R.readerCount (unbendRead lo tr capG cl Y N Tm))
    (hc : R.ConsistentNode laws (unbendRead lo tr capG cl Y N Tm) ℓ)
    (su : SelWord R) (eu : su.letters = foldWord lo tr Y N ++ [cl N])
    (μ : SelWord R) (hμ : μ = outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
      (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su))
    (hκ : ∀ ℓ2 : Expr.Labels R.Perms R.readerCount (Expr.tensor
        (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
        (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))), HEq ℓ.2.2 ℓ2 →
      R.Agree (foldWord lo tr Y N ++ foldDual lo tr Y N) (readsPos _ ℓ2.2.1.2.1)
        (R.posOf (μ.take (Y.length + Y.length))))
    (hdiag : TurnDiag Y.length (R.posOf (μ.take (Y.length + Y.length))))
    (hret : ∀ c₂ : Fin M.blocks, (M.leftOf ((μ.take (Y.length + Y.length)).drop Y.length) c₂).isSome →
      M.leftOf (μ.take (Y.length + Y.length)) c₂ = some c₂)
    (ev : (outSel couponOut (unbendRead lo tr capG cl Y N Tm) ℓ (SelWord.move 1 su)).letters =
      cl (trW tr Y N) :: foldWord lo tr Y N)
    (e₂ : SelWord.letters (su.drop Y.length) = [cl N])
    (f₂ : SelWord.letters (μ.drop Y.length) = foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N))
    (col : Fin M.blocks) :
    W.fullRowOf hsize (unbendRead lo tr capG cl Y N Tm) ℓ 1 su _ eu ev col ≠ 0 ↔
      W.fullRowOf hsize (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2 1 (su.drop Y.length) (μ.drop Y.length)
        e₂ f₂ col ≠ 0 := by
  classical
  subst hμ
  -- lengths
  have lenY : (foldWord lo tr Y N).length = Y.length := length_foldWord lo tr Y N
  have lenD : (foldDual lo tr Y N).length = Y.length := length_foldDual lo tr Y N
  have hsulen : su.length = Y.length + 1 := by
    have := congrArg List.length eu
    simpa [SelWord.letters, lenY] using this
  -- the parts keep the selected parts
  have hRCks : KeepsSel laws couponOut
      (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N))
      (unbendCap lo tr capG Y N)) :=
    keepsSel_comp couponLetters (keepsSel_of_isReads couponLetters _ (isReads_readsOn _)) (keepsSel_nil_target _)
  have hBks : KeepsSel laws couponOut (Expr.comp Tm (readsOn (S := R.signature) _)) :=
    keepsSel_comp_reads couponLetters _ _ (isReads_readsOn _)
  have ksF := keepsSel_tensor couponLetters (keepsSel_id (laws := laws) (couponOut := couponOut) (foldWord lo tr Y N))
    hBks
  have ksG0 := keepsSel_tensor couponLetters hRCks
    (keepsSel_id (laws := laws) (couponOut := couponOut) (cl (trW tr Y N) :: foldWord lo tr Y N))
  have ksG := (keepsSel_castSource (laws := laws) (couponOut := couponOut) (List.append_assoc _ _ _) _).mpr ksG0
  -- lines
  have lV : ∀ a ∈ foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N), M.isLine a :=
    (LineExpr.letters hlT).2
  have lN : ∀ a ∈ [cl N], M.isLine a := (LineExpr.letters hlT).1
  have lD : ∀ a ∈ foldDual lo tr Y N, M.isLine a := fun a ha => lV a (List.mem_append_left _ ha)
  have lX : ∀ a ∈ cl (trW tr Y N) :: foldWord lo tr Y N, M.isLine a := fun a ha => lV a (List.mem_append_right _ ha)
  have lY : ∀ a ∈ foldWord lo tr Y N, M.isLine a := fun a ha => lX a (List.mem_cons_of_mem _ ha)
  have lU : ∀ a ∈ foldWord lo tr Y N ++ [cl N], M.isLine a := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact lY a ha
    · exact lN a ha
  have lYD : ∀ a ∈ foldWord lo tr Y N ++ foldDual lo tr Y N, M.isLine a := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact lY a ha
    · exact lD a ha
  have hlu := lines_of_letters eu lU
  -- the top label of the map read at its output
  have htopB : R.topLabel (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2 = 1 := by
    change ℓ.2.1.2.2.1 = 1
    rw [hc.1.2.1.2.2, SymPlGH.Record.Direct.readsOn_topLabel _ _ hc.1.2.1.2.1, topLabel_forced Tm _ hFT hc.1.2.1.1,
      mul_one]
  -- the output selected word of the first tensor product
  have hμ : outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N)) (Expr.comp Tm (readsOn (S := R.signature) _)))
      ℓ.2.1 (SelWord.move 1 su) = su.take Y.length ++
        outSel couponOut (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2 (su.drop Y.length) := by
    change outSel couponOut (Expr.id (foldWord lo tr Y N)) ℓ.2.1.2.1
        (SelWord.move (R.topLabel (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2)
          ((SelWord.move 1 su).take (foldWord lo tr Y N).length)) ++
      outSel couponOut (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2
        ((SelWord.move 1 su).drop (foldWord lo tr Y N).length) = _
    rw [htopB, SelWord.move_one, SelWord.move_one, lenY]
    rfl
  have hAlen : (su.take Y.length).length = Y.length := by rw [List.length_take, hsulen]; omega
  -- the composite rule
  have em : (outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
      (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).letters =
        foldWord lo tr Y N ++ (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)) :=
    letters_outSel couponLetters _ _ _ (by rw [SelWord.move_one]; exact eu)
  have lM : ∀ a ∈ foldWord lo tr Y N ++ (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)),
      M.isLine a := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact lY a ha
    · exact lV a ha
  refine (W.fullRowOf_comp_ne_zero_iff hsize _ _ ℓ hc ksF ksG su eu em ev (lines_of_letters em lM)
    (lines_of_letters ev lX) col).trans ?_
  -- the identity of `Y` beside the map read at its output
  have e₁ : SelWord.letters (su.take (foldWord lo tr Y N).length) = foldWord lo tr Y N := by
    rw [SelWord.letters_take, eu, List.take_left' rfl]
  have e₂' : SelWord.letters (su.drop (foldWord lo tr Y N).length) = [cl N] := by
    rw [SelWord.letters_drop, eu, List.drop_left' rfl]
  have hmY : SelWord.move (Expr.top (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2 * 1)
      (su.take (foldWord lo tr Y N).length) = su.take (foldWord lo tr Y N).length := by
    rw [← R.topLabel_eq_top, htopB, mul_one, SelWord.move_one]
  have e₁' : SelWord.letters (SelWord.move (Expr.top (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2 * 1)
      (su.take (foldWord lo tr Y N).length)) = foldWord lo tr Y N := by rw [hmY, e₁]
  have f₁ : (outSel couponOut (Expr.id (S := R.signature) (foldWord lo tr Y N)) ℓ.2.1.2.1
      (SelWord.move (Expr.top (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2 * 1)
        (su.take (foldWord lo tr Y N).length))).letters = foldWord lo tr Y N := e₁'
  have f₂' : (outSel couponOut (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2
      (SelWord.move 1 (su.drop (foldWord lo tr Y N).length))).letters =
        foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N) :=
    letters_outSel couponLetters _ _ _ (by rw [SelWord.move_one]; exact e₂')
  have hFrow := W.fullRowOf_tensor_ne_zero_iff hsize (Expr.id (S := R.signature) (foldWord lo tr Y N))
    (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1 hc.1 (keepsSel_id _) hBks su eu e₁ e₂' e₁' f₁ f₂' em
    (lines_of_letters e₁ lY) (lines_of_letters e₁' lY) (lines_of_letters f₁ lY) (lines_of_letters f₂' lV) col
  have hbent : W.fullRowOf hsize (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2 1
      (su.drop (foldWord lo tr Y N).length) _ e₂' f₂' col =
      W.fullRowOf hsize (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2 1 (su.drop Y.length)
        ((outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
          (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).drop Y.length) e₂ f₂ col := by
    refine (W.fullRowOf_sel_congr hsize _ _ 1 (by rw [lenY]) ?_ e₂' f₂' col).trans rfl
    rw [hμ, SelWord.move_one, lenY, List.drop_left' hAlen]
  have hidY : ∀ c₁, W.fullRowOf hsize (Expr.id (S := R.signature) (foldWord lo tr Y N)) ℓ.2.1.2.1 1
      (SelWord.move (Expr.top (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2 * 1)
        (su.take (foldWord lo tr Y N).length)) _ e₁' f₁ c₁ ≠ 0 ↔ (M.leftOf (su.take Y.length) c₁).isSome := by
    intro c₁
    rw [W.fullRowOf_id_label _ hc.1.1]
    refine (W.fullRowOf_id_ne_zero_iff' hsize _
      (sv := outSel couponOut (Expr.id (S := R.signature) (foldWord lo tr Y N)) ℓ.2.1.2.1
        (SelWord.move (Expr.top (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2 * 1)
          (su.take (foldWord lo tr Y N).length))) rfl e₁' f₁ (lines_of_letters e₁' lY) c₁).trans ?_
    rw [hmY, lenY]
    exact Iff.rfl
  -- the read cap beside the identity of `N' Y`
  obtain ⟨ℓG0, hqG, houtG, hconsG, _⟩ := castSource_labels (laws := laws) (couponOut := couponOut)
    (List.append_assoc (foldWord lo tr Y N) (foldDual lo tr Y N) (cl (trW tr Y N) :: foldWord lo tr Y N))
    (Expr.tensor (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N))
      (unbendCap lo tr capG Y N)) (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))) ℓ.2.2
  have hcG0 := hconsG.mp hc.2.1
  erw [W.fullRowOf_cast_source hsize (List.append_assoc _ _ _) _ ℓG0 ℓ.2.2 hqG 1 _ _ em _ col]
  have hsv' : outSel couponOut (unbendRead lo tr capG cl Y N Tm) ℓ (SelWord.move 1 su) =
      outSel couponOut (Expr.tensor (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N))
        (unbendCap lo tr capG Y N)) (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))) ℓG0
        (SelWord.move 1 (outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
          (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su))) := by
    simp only [SelWord.move_one]
    exact houtG _
  erw [W.fullRowOf_sv_congr _ ℓG0 1 _ hsv' _ _ col]
  have hlen2 : (foldWord lo tr Y N ++ foldDual lo tr Y N).length = Y.length + Y.length := by
    rw [List.length_append, lenY, lenD]
  have eu₀ : SelWord.letters (outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
      (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)) =
        (foldWord lo tr Y N ++ foldDual lo tr Y N) ++ (cl (trW tr Y N) :: foldWord lo tr Y N) :=
    em.trans (List.append_assoc _ _ _).symm
  have e₁g : SelWord.letters ((outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
      (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).take
        (foldWord lo tr Y N ++ foldDual lo tr Y N).length) = foldWord lo tr Y N ++ foldDual lo tr Y N := by
    rw [SelWord.letters_take, eu₀, List.take_left' rfl]
  have e₂g : SelWord.letters ((outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
      (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).drop
        (foldWord lo tr Y N ++ foldDual lo tr Y N).length) = cl (trW tr Y N) :: foldWord lo tr Y N := by
    rw [SelWord.letters_drop, eu₀, List.drop_left' rfl]
  have hmD : SelWord.move (Expr.top (Expr.id (S := R.signature) (cl (trW tr Y N) :: foldWord lo tr Y N)) ℓG0.2.2 * 1)
      ((outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
        (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).take
          (foldWord lo tr Y N ++ foldDual lo tr Y N).length) =
      (outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
        (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).take
          (foldWord lo tr Y N ++ foldDual lo tr Y N).length := by
    change SelWord.move (ℓG0.2.2 * 1) _ = _
    rw [show ℓG0.2.2 = 1 from hcG0.2.1, mul_one, SelWord.move_one]
  have e₁'g : SelWord.letters (SelWord.move (Expr.top (Expr.id (S := R.signature)
      (cl (trW tr Y N) :: foldWord lo tr Y N)) ℓG0.2.2 * 1)
      ((outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
        (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).take
          (foldWord lo tr Y N ++ foldDual lo tr Y N).length)) = foldWord lo tr Y N ++ foldDual lo tr Y N := by
    rw [hmD, e₁g]
  have f₁g := letters_outSel couponLetters
    (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
    ℓG0.2.1 _ e₁'g
  have f₂g : (outSel couponOut (Expr.id (S := R.signature) (cl (trW tr Y N) :: foldWord lo tr Y N)) ℓG0.2.2
      (SelWord.move 1 ((outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
        (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).drop
          (foldWord lo tr Y N ++ foldDual lo tr Y N).length))).letters = cl (trW tr Y N) :: foldWord lo tr Y N :=
    letters_outSel couponLetters _ _ _ (by rw [SelWord.move_one]; exact e₂g)
  rw [W.fullRowOf_tensor_ne_zero_iff hsize _ _ ℓG0 hcG0 hRCks (keepsSel_id _) _ eu₀ e₁g e₂g e₁'g f₁g f₂g (hsv' ▸ ev)
    (lines_of_letters e₁g lYD) (lines_of_letters e₁'g lYD)
    (lines_of_letters f₁g (fun a ha => absurd ha List.not_mem_nil)) (lines_of_letters f₂g lX) col, hFrow, hbent]
  -- the identity of `N' Y` and the read cap
  have hidX : W.fullRowOf hsize (Expr.id (S := R.signature) (cl (trW tr Y N) :: foldWord lo tr Y N)) ℓG0.2.2 1
      ((outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
        (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).drop
          (foldWord lo tr Y N ++ foldDual lo tr Y N).length) _ e₂g f₂g col ≠ 0 ↔
      (M.leftOf ((outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
        (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).drop
          (Y.length + Y.length)) col).isSome := by
    rw [W.fullRowOf_id_label _ hcG0.2.1]
    refine (W.fullRowOf_id_ne_zero_iff' hsize _
      (sv := outSel couponOut (Expr.id (S := R.signature) (cl (trW tr Y N) :: foldWord lo tr Y N)) ℓG0.2.2
        (SelWord.move 1 ((outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
          (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).drop
            (foldWord lo tr Y N ++ foldDual lo tr Y N).length))) (SelWord.move_one _) e₂g f₂g
      (lines_of_letters e₂g lX) col).trans ?_
    rw [hlen2]
  have hcapRow : ∀ c₂, W.fullRowOf hsize
      (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
      ℓG0.2.1 1 (SelWord.move (Expr.top (Expr.id (S := R.signature)
        (cl (trW tr Y N) :: foldWord lo tr Y N)) ℓG0.2.2 * 1)
        ((outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
          (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).take
            (foldWord lo tr Y N ++ foldDual lo tr Y N).length)) _ e₁'g f₁g c₂ ≠ 0 ↔
      (M.leftOf (((outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
        (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).take
          (Y.length + Y.length)).drop Y.length) c₂).isSome := by
    intro c₂
    have hsvC := congrArg (outSel couponOut (Expr.comp (readsOn (S := R.signature)
      (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N)) ℓG0.2.1)
      (SelWord.move_one (SelWord.move (Expr.top (Expr.id (S := R.signature)
        (cl (trW tr Y N) :: foldWord lo tr Y N)) ℓG0.2.2 * 1)
        ((outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
          (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).take
            (foldWord lo tr Y N ++ foldDual lo tr Y N).length))).symm
    rw [W.fullRowOf_sv_congr _ ℓG0.2.1 1 _ hsvC _ _ c₂,
      hcapR ℓG0.2.1 hcG0.1 _ e₁'g _ (lines_of_letters e₁'g lYD) c₂, hmD, hlen2]
    have hA := hκ ℓG0 hqG
    exact ⟨fun h => h.2.2, fun h => ⟨hA, hdiag, h⟩⟩
  simp only [hidY, hidX, hcapRow]
  -- the selected words of the parts
  have hOB : outSel couponOut (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2
      (SelWord.move 1 (su.drop (foldWord lo tr Y N).length)) =
      (outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N)) (Expr.comp Tm (readsOn (S := R.signature) _)))
        ℓ.2.1 (SelWord.move 1 su)).drop Y.length := by
    rw [hμ, SelWord.move_one, lenY, List.drop_left' hAlen]
  have hOX : outSel couponOut (Expr.id (S := R.signature) (cl (trW tr Y N) :: foldWord lo tr Y N)) ℓG0.2.2
      (SelWord.move 1 ((outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
        (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).drop
          (foldWord lo tr Y N ++ foldDual lo tr Y N).length)) =
      (outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N)) (Expr.comp Tm (readsOn (S := R.signature) _)))
        ℓ.2.1 (SelWord.move 1 su)).drop (Y.length + Y.length) := by
    rw [SelWord.move_one, hlen2]
    rfl
  rw [hOB, hOX]
  -- the map read at its output is nonzero only where its output selected word has a left block
  have hBout : W.fullRowOf hsize (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2 1 (su.drop Y.length)
      ((outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
        (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).drop Y.length) e₂ f₂ col ≠ 0 →
      (M.leftOf ((outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
        (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).drop Y.length) col).isSome := by
    intro hne
    rw [ML.fullRowOf_eq_readRow W _ ℓ.2.1.2.2 _ _ e₂ f₂ (lines_of_letters e₂ lN) (lines_of_letters f₂ lV) col] at hne
    cases hl : M.leftOf ((outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
        (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).drop Y.length) col with
    | none =>
        rw [ML.prow_eq_zero_of_leftOf _ _ 1 _ f₂ col hl, M.readRow_zero] at hne
        exact absurd rfl hne
    | some _ => rfl
  generalize hBo : outSel couponOut (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2 (su.drop Y.length) = Bo
    at hμ
  have hd1 : (outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
      (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).drop Y.length = Bo := by
    rw [hμ, List.drop_left' hAlen]
  have hYY : Y.length + Y.length = (su.take Y.length).length + Y.length := by rw [hAlen]
  have hd2 : (outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
      (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).drop (Y.length + Y.length) =
      Bo.drop Y.length := by
    rw [hμ, hYY, List.drop_length_add_append]
  have ht3 : (outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
      (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).take (Y.length + Y.length) =
      su.take Y.length ++ Bo.take Y.length := by
    rw [hμ, hYY, List.take_length_add_append]
  have hd3 : ((outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
      (Expr.comp Tm (readsOn (S := R.signature) _))) ℓ.2.1 (SelWord.move 1 su)).take (Y.length + Y.length)).drop
        Y.length = Bo.take Y.length := by
    rw [ht3, List.drop_left' hAlen]
  constructor
  · rintro ⟨⟨hB, -⟩, -⟩
    exact hB
  · intro hB
    have hBo1 := hBout hB
    rw [hd1] at hBo1
    obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp hBo1
    have hsplit := MoritaLines.leftOf_append (M := M) (Bo.take Y.length) (Bo.drop Y.length) col
    rw [List.take_append_drop, hc₁] at hsplit
    obtain ⟨c₂, hc₂, hc₂₁⟩ := Option.bind_eq_some_iff.mp hsplit.symm
    have hr := hret c₂ (by rw [hd3, hc₂₁]; rfl)
    rw [ht3, MoritaLines.leftOf_append, hc₂₁, Option.bind_some] at hr
    exact ⟨⟨hB, c₁, by rw [hd1]; exact hc₁, by rw [hr]; rfl⟩, by rw [hd2, hc₂]; rfl, c₂, by rw [hd2]; exact hc₂,
      by rw [hd3, hc₂₁]; rfl⟩

end Unbend

section Core

variable {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {cupG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [] [lo (tr y N) (dualLetter y), lo N y]}
  {capG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [lo N y, lo (tr y N) (dualLetter y)] []}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- The positions of a selected word followed by a second word are those of its first `n` letters followed by the
second word, when the first `n` letters spell the first word. -/
theorem appendPos_posOf_take (w : List (Fin R.letters)) (su ν : SelWord R)
    (hw : SelWord.letters (su.take w.length) = w) :
    R.appendPos w (R.posOf su) (R.posOf ν) = R.posOf (su.take w.length ++ ν) := by
  rw [posOf_append, hw]
  funext k
  unfold RecordDatum.appendPos
  split_ifs with hk
  · exact (posOf_take_lt su w.length k hk).symm
  · rfl

/-- **The rows of a transport with two bounded ends are the read-off at its old current of the probe row of its bent
strip** (Lemmas 14.37 and 14.36): at the twist `1`, at a consistent labelling of the transport fold, a
selected input `Y p, N i` of line letters with `su.drop |Y| = [s]` and a selected output `N' j, Y p'`, the row at a
column is nonzero exactly when the full row read off at `[s]` of the probe row of the nested subdivision at the selected
word `ν N' j Y p'` is, `ν` a selected word on `Yᵛ` whose slots are the mirror of those of `Y p` and whose cap turn with
`Y p` returns every column at which `ν` is defined, when the cap of `Y` against `Yᵛ` has the rows of a read cap, under
the laws of the cups and caps of the letters at their currents of `WordLines.fullRowOf_unbendRead_nest`; the letters of
`Y` satisfy `Q`, at which the letter transports are natural. -/
theorem WordLines.fullRowOf_transportFoldS_ne_zero_iff (W : WordLines M) (ML : MultLines M hsize)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (hFcup : ∀ N y, Forced R laws (cupG N y)) (hFcap : ∀ N y, Forced R laws (capG N y)) {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ M, R.NaturalCoupon laws (tp x M))
    (cups : ∀ N y, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (cupG N y)
      (SymPlGH.Record.Direct.cupRep 1))
    (caps : ∀ N y, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (capG N y)
      (SymPlGH.Record.Direct.capRep 1))
    (hcapT : ∀ N y (p : ℕ → ℕ), p 0 ≠ p 1 → pieceCapT laws lo tr capG hFcap N y p = 0)
    (hdual : ∀ (y : Letter) (M : ℕ), R.letterDim (lo (tr y M) (dualLetter y)) = R.letterDim (lo M y))
    (Y : Word) (N : ℕ) (hY : ∀ y ∈ Y, Q y)
    (hlF : LineExpr M (SymPlGH.Record.Direct.transportFoldS lo cl tr tp tin tout Y N))
    (hcupY : ∀ s ∈ trSteps tr Y N, LineExpr M (cupG s.1 s.2))
    (hcapR : CapReadRows (hsize := hsize) laws W couponOut (unbendCap lo tr capG Y N) Y.length)
    (ℓF : Expr.Labels R.Perms R.readerCount (SymPlGH.Record.Direct.transportFoldS lo cl tr tp tin tout Y N))
    (hcF : R.ConsistentNode laws (SymPlGH.Record.Direct.transportFoldS lo cl tr tp tin tout Y N) ℓF)
    (su sv : SelWord R) (eu : su.letters = foldWord lo tr Y N ++ [cl N])
    (ev : sv.letters = cl (trW tr Y N) :: foldWord lo tr Y N)
    (ν : SelWord R) (hνl : ν.letters = foldDual lo tr Y N)
    (hdiag : TurnDiag Y.length (R.posOf (su.take Y.length ++ ν)))
    (hret : ∀ c₂ : Fin M.blocks, (M.leftOf ν c₂).isSome → M.leftOf (su.take Y.length ++ ν) c₂ = some c₂)
    (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (hs : su.drop Y.length = [s])
    (es : SelWord.letters [s] = [cl N])
    (eνs : SelWord.letters (ν ++ sv) = PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr
      Y.reverse N [cl (innerPort tr Y.reverse N)])
    (ℓ₀ : Expr.Labels R.Perms R.readerCount (trNest lo cl tr tp tin tout cupG Y N))
    (hc₀ : R.ConsistentNode laws (trNest lo cl tr tp tin tout cupG Y N) ℓ₀) (col : Fin M.blocks) :
    W.fullRowOf hsize (SymPlGH.Record.Direct.transportFoldS lo cl tr tp tin tout Y N) ℓF 1 su sv eu ev col ≠ 0 ↔
      M.readRow hsize [s] es col (ML.prow (trNest lo cl tr tp tin tout cupG Y N) ℓ₀ 1 (ν ++ sv) eνs col) ≠ 0 := by
  classical
  have lenY : (foldWord lo tr Y N).length = Y.length := length_foldWord lo tr Y N
  have lenD : (foldDual lo tr Y N).length = Y.length := length_foldDual lo tr Y N
  have hsulen : su.length = Y.length + 1 := by
    have := congrArg List.length eu
    simpa [SelWord.letters, lenY] using this
  have hAlen : (su.take Y.length).length = Y.length := by rw [List.length_take, hsulen]; omega
  have hνlen : ν.length = Y.length := by
    have := congrArg List.length hνl
    simpa [SelWord.letters, lenD] using this
  have hYt : SelWord.letters (su.take (foldWord lo tr Y N).length) = foldWord lo tr Y N := by
    rw [SelWord.letters_take, eu, List.take_left' rfl]
  have hFT := forced_trNestW (cl := cl) (tin := tin) (tout := tout) hFcup natural Y N hY
  have hlT := (lineExpr_trBent (tr := tr) (tp := tp) (tin := tin) (tout := tout) (cupG := cupG) Y N hlF hcupY).1
  -- the labels of the unbending: the bent transport read at `ν sv`
  obtain ⟨ℓT, hcT⟩ := exists_consistent_forced (laws := laws) _ hFT
  have hνt : SelWord.letters (ν ++ sv) = foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N) := by
    rw [SelWord.letters_append, hνl, ev]
  let ℓR := RecordDatum.readsLabelsOf _ (ν ++ sv) hνt
  have hcR := RecordDatum.consistent_readsLabelsOf laws _ _ hνt
  let ℓB : Expr.Labels R.Perms R.readerCount (trBent lo cl tr tp tin tout cupG Y N) :=
    (R.topLabel (readsOn (S := R.signature) _) ℓR * R.topLabel (trNestW lo cl tr tp tin tout cupG Y N) ℓT, ℓT, ℓR)
  have hcB : R.ConsistentNode laws (trBent lo cl tr tp tin tout cupG Y N) ℓB := ⟨hcT, hcR, rfl⟩
  have htB : R.topLabel (trBent lo cl tr tp tin tout cupG Y N) ℓB = 1 := by
    change R.topLabel (readsOn (S := R.signature) _) ℓR * R.topLabel (trNestW lo cl tr tp tin tout cupG Y N) ℓT = 1
    rw [SymPlGH.Record.Direct.readsOn_topLabel _ _ hcR, topLabel_forced _ _ hFT hcT, mul_one]
  -- the read cap at the selection of `Y` and `ν`
  obtain ⟨ℓcap, hccap⟩ := exists_consistent_forced (laws := laws) _ (forced_unbendCap (laws := laws) hFcap Y N)
  have hκt : SelWord.letters (su.take Y.length ++ ν) = foldWord lo tr Y N ++ foldDual lo tr Y N := by
    rw [SelWord.letters_append, hνl, ← lenY, hYt]
  let ℓRr := RecordDatum.readsLabelsOf _ (su.take Y.length ++ ν) hκt
  have hcRr := RecordDatum.consistent_readsLabelsOf laws _ _ hκt
  let ℓG0 : Expr.Labels R.Perms R.readerCount (Expr.tensor
      (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
      (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))) :=
    (R.topLabel (unbendCap lo tr capG Y N) ℓcap * R.topLabel (readsOn (S := R.signature) _) ℓRr *
      R.topLabel (Expr.id (S := R.signature) (cl (trW tr Y N) :: foldWord lo tr Y N)) 1,
      (R.topLabel (unbendCap lo tr capG Y N) ℓcap * R.topLabel (readsOn (S := R.signature) _) ℓRr, ℓRr, ℓcap), 1)
  have hcG0 : R.ConsistentNode laws (Expr.tensor
      (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
      (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))) ℓG0 := ⟨⟨hcRr, hccap, rfl⟩, rfl, rfl⟩
  obtain ⟨ℓg, hgG, hcg⟩ := castSource_labels_rev (laws := laws)
    (List.append_assoc (foldWord lo tr Y N) (foldDual lo tr Y N) (cl (trW tr Y N) :: foldWord lo tr Y N)) _ ℓG0
  obtain ⟨ℓ0, h0, hout0, -, -⟩ := castSource_labels (laws := laws) (couponOut := couponOut)
    (List.append_assoc (foldWord lo tr Y N) (foldDual lo tr Y N) (cl (trW tr Y N) :: foldWord lo tr Y N)) _ ℓg
  have h0G : ℓ0 = ℓG0 := eq_of_heq (h0.symm.trans hgG)
  subst h0G
  -- the labels of the unbending
  let ℓU : Expr.Labels R.Perms R.readerCount
      (unbendRead lo tr capG cl Y N (trNestW lo cl tr tp tin tout cupG Y N)) :=
    (R.topLabel (castSource (List.append_assoc (foldWord lo tr Y N) (foldDual lo tr Y N)
        (cl (trW tr Y N) :: foldWord lo tr Y N)) (Expr.tensor
          (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
          (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N)))) ℓg *
      (R.topLabel (Expr.id (S := R.signature) (foldWord lo tr Y N)) 1 *
        R.topLabel (trBent lo cl tr tp tin tout cupG Y N) ℓB),
      (R.topLabel (Expr.id (S := R.signature) (foldWord lo tr Y N)) 1 *
        R.topLabel (trBent lo cl tr tp tin tout cupG Y N) ℓB, 1, ℓB), ℓg)
  have hcU : R.ConsistentNode laws (unbendRead lo tr capG cl Y N (trNestW lo cl tr tp tin tout cupG Y N)) ℓU :=
    ⟨⟨rfl, hcB, rfl⟩, hcg.mpr hcG0, rfl⟩
  -- the readers of the bent transport read `ν sv`, those of the cap `Y p` and `ν`
  have hRpos : readsPos _ ℓR = R.posOf (ν ++ sv) := by
    rw [RecordDatum.readsPos_eq_posOf couponOut _ ℓR (ν ++ sv) hνt,
      RecordDatum.outSel_readsLabelsOf couponOut _ _ hνt _ hνt]
  have hRrpos : readsPos _ ℓRr = R.posOf (su.take Y.length ++ ν) := by
    rw [RecordDatum.readsPos_eq_posOf couponOut _ ℓRr _ hκt, RecordDatum.outSel_readsLabelsOf couponOut _ _ hκt _ hκt]
  have hq : ∀ k : Fin (foldDual lo tr Y N).length, R.posOf ν k < R.readerCount ((foldDual lo tr Y N).get k) :=
    posOf_lt_readerCount ν hνl
  have hout : R.Agree (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)) (readsPos _ ℓU.2.1.2.2.2.2)
      (R.appendPos (foldDual lo tr Y N) (R.posOf ν) (R.posOf sv)) := by
    intro k _
    change readsPos _ ℓR k = _
    rw [hRpos, posOf_append, hνl]
  have hAP : R.appendPos (foldWord lo tr Y N) (R.posOf (SelWord.move 1 su)) (R.posOf ν) =
      R.posOf (su.take Y.length ++ ν) := by
    rw [SelWord.move_one, appendPos_posOf_take _ su ν hYt, lenY]
  have hcap' : ∀ ℓ2 : Expr.Labels R.Perms R.readerCount (Expr.tensor
      (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
      (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))), HEq ℓU.2.2 ℓ2 →
      R.Agree (foldWord lo tr Y N ++ foldDual lo tr Y N) (readsPos _ ℓ2.2.1.2.1)
        (R.appendPos (foldWord lo tr Y N) (R.posOf (SelWord.move 1 su)) (R.posOf ν)) := by
    intro ℓ2 h2
    have h2G : ℓ2 = ℓG0 := eq_of_heq (h2.symm.trans hgG)
    subst h2G
    intro k _
    change readsPos _ ℓRr k = _
    rw [hRrpos, hAP]
  rw [← W.fullRowOf_unbendRead_nest hsize hFcup hFcap natural cups caps hcapT hdual Y N hY ℓU hcU ℓF hcF 1 su sv eu ev
    (R.posOf ν) (by rw [hAP]; exact hdiag) hq hout hcap' col]
  -- the intermediate selected word and the output
  have hfo : outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
      (Expr.comp (trNestW lo cl tr tp tin tout cupG Y N) (readsOn (S := R.signature) _))) ℓU.2.1 (SelWord.move 1 su) =
      su.take Y.length ++ (ν ++ sv) := by
    change outSel couponOut (Expr.id (foldWord lo tr Y N)) 1
        (SelWord.move (R.topLabel (trBent lo cl tr tp tin tout cupG Y N) ℓB)
          ((SelWord.move 1 su).take (foldWord lo tr Y N).length)) ++
      outSel couponOut (readsOn (S := R.signature) _) ℓR (outSel couponOut (trNestW lo cl tr tp tin tout cupG Y N) ℓT
        ((SelWord.move 1 su).drop (foldWord lo tr Y N).length)) = _
    rw [htB]
    simp only [SelWord.move_one]
    rw [lenY]
    congr 1
    refine RecordDatum.outSel_readsLabelsOf couponOut _ _ hνt _ ?_
    refine letters_outSel couponLetters _ ℓT _ ?_
    rw [SelWord.letters_drop, eu, ← lenY, List.drop_left' rfl]
  have hμt : (su.take Y.length ++ (ν ++ sv)).take (Y.length + Y.length) = su.take Y.length ++ ν := by
    rw [show Y.length + Y.length = (su.take Y.length).length + Y.length by rw [hAlen], List.take_length_add_append,
      List.take_left' hνlen]
  have hμd : (su.take Y.length ++ (ν ++ sv)).drop Y.length = ν ++ sv := List.drop_left' hAlen
  have hsvU : sv = outSel couponOut (unbendRead lo tr capG cl Y N (trNestW lo cl tr tp tin tout cupG Y N)) ℓU
      (SelWord.move 1 su) := by
    change sv = outSel couponOut _ ℓg (outSel couponOut _ ℓU.2.1 (SelWord.move 1 su))
    rw [hout0, hfo]
    change sv = outSel couponOut (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N))
        (unbendCap lo tr capG Y N)) ℓG0.2.1 (SelWord.move 1 ((su.take Y.length ++ (ν ++ sv)).take
          (foldWord lo tr Y N ++ foldDual lo tr Y N).length)) ++
      (su.take Y.length ++ (ν ++ sv)).drop (foldWord lo tr Y N ++ foldDual lo tr Y N).length
    have hl2 : (foldWord lo tr Y N ++ foldDual lo tr Y N).length = Y.length + Y.length := by
      rw [List.length_append, lenY, lenD]
    rw [outSel_nil_target couponLetters _ _ _ ?_, List.nil_append]
    · rw [hl2, show Y.length + Y.length = (su.take Y.length ++ ν).length by
        rw [List.length_append, hAlen, hνlen], ← List.append_assoc, List.drop_left' rfl]
    · rw [SelWord.move_one, hl2, hμt]
      exact hκt
  rw [W.fullRowOf_sv_congr _ ℓU 1 su hsvU eu ev col]
  -- the unbending is nonzero exactly where the bent transport read at its output is
  have hκ : ∀ ℓ2 : Expr.Labels R.Perms R.readerCount (Expr.tensor
      (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
      (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))), HEq ℓU.2.2 ℓ2 →
      R.Agree (foldWord lo tr Y N ++ foldDual lo tr Y N) (readsPos _ ℓ2.2.1.2.1)
        (R.posOf ((su.take Y.length ++ (ν ++ sv)).take (Y.length + Y.length))) := by
    intro ℓ2 h2
    have h2G : ℓ2 = ℓG0 := eq_of_heq (h2.symm.trans hgG)
    subst h2G
    intro k _
    change readsPos _ ℓRr k = _
    rw [hRrpos, hμt]
  have e₂ : SelWord.letters (su.drop Y.length) = [cl N] := by rw [hs]; exact es
  have f₂ : SelWord.letters ((su.take Y.length ++ (ν ++ sv)).drop Y.length) =
      foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N) := by
    rw [hμd]
    exact hνt
  rw [W.fullRowOf_unbendRead_ne_zero_iff ML couponLetters Y N (trNestW lo cl tr tp tin tout cupG Y N) hFT hlT hcapR
    ℓU hcU su eu _ hfo.symm hκ (by rw [hμt]; exact hdiag)
    (fun c₂ hc₂ => by
      rw [hμt] at hc₂ ⊢
      rw [List.drop_left' hAlen] at hc₂
      exact hret c₂ hc₂)
    (hsvU ▸ ev) e₂ f₂ col]
  -- the bent transport read at its output is read off the probe row of the nested subdivision
  have hio := LineExpr.letters hlF
  have hlu₁ : ∀ x ∈ ([s] : SelWord R), M.isLine x.1 :=
    lines_of_letters es fun a ha => hio.1 a (List.mem_append_right _ ha)
  have hlv₁ : ∀ x ∈ ν ++ sv, M.isLine x.1 := by
    refine lines_of_letters hνt fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact isLine_foldDual Y N hcupY a ha
    · exact hio.2 a ha
  obtain ⟨ℓ₀', hc₀', hrow⟩ := ML.prow_trBent Y N ℓB hcB
  have h₀ : ℓ₀' = ℓ₀ :=
    SymPlGH.Record.Direct.forced_unique _ ((SymPlGH.Record.Direct.forced_castTarget _ _).mp hFT) ℓ₀' ℓ₀ hc₀' hc₀
  subst h₀
  change W.fullRowOf hsize (trBent lo cl tr tp tin tout cupG Y N) ℓB 1 (su.drop Y.length)
    ((su.take Y.length ++ (ν ++ sv)).drop Y.length) e₂ f₂ col ≠ 0 ↔ _
  rw [(W.fullRowOf_sel_congr hsize _ ℓB 1 hs hμd e₂ f₂ col).trans rfl,
    ML.fullRowOf_eq_readRow W (trBent lo cl tr tp tin tout cupG Y N) ℓB [s] (ν ++ sv) es hνt hlu₁ hlv₁ col,
    hrow 1 (ν ++ sv) hνt (fun k _ => (congrFun hRpos k).symm) col]

/-- **Expressions equal with their words have the same labellings**, with the same consistency, output selected words
and full rows. -/
theorem exists_labels_of_sigma {u v u' v' : List (Fin R.letters)} {e : OExpr R.signature u v}
    {e' : OExpr R.signature u' v'} (hE : (⟨u, v, e⟩ : Σ u v, OExpr R.signature u v) = ⟨u', v', e'⟩)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    ∃ ℓ' : Expr.Labels R.Perms R.readerCount e', HEq ℓ ℓ' ∧
      (R.ConsistentNode laws e ℓ ↔ R.ConsistentNode laws e' ℓ') ∧
      (∀ (co : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (su : SelWord R),
        outSel co e ℓ su = outSel co e' ℓ' su) ∧
      ∀ (W : WordLines M) (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v)
        (eu' : su.letters = u') (ev' : sv.letters = v') (c : Fin M.blocks),
        W.fullRowOf hsize e ℓ h su sv eu ev c = W.fullRowOf hsize e' ℓ' h su sv eu' ev' c := by
  cases hE
  exact ⟨ℓ, HEq.rfl, Iff.rfl, fun _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩

/-- **The first letter of the output of a transport read is selected at the slot of its bounded read.** -/
theorem posOf_outSel_transportReadS_zero (co : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
    (Y : Word) (N : ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount (SymPlGH.Record.Direct.transportReadS lo cl tr tp tin tout Y N))
    (su : SelWord R) :
    R.posOf (outSel co (SymPlGH.Record.Direct.transportReadS lo cl tr tp tin tout Y N) ℓ su) 0 =
      ℓ.2.2.2.1.2.2.2.val :=
  rfl

/-- **The genuine cap of a word has the rows of a read cap at every expression equal to it with its words** (U5d),
when the read caps of the word have their rows. -/
theorem capReadRows_of_sigma (W : WordLines M) {lo' : Letter → Fin R.letters}
    {letterCap : ∀ a : Letter, OExpr R.signature [lo' (dualLetter a), lo' a] []} (w : Word)
    (hrc : W.ReadCapRows hsize couponOut lo' letterCap w) {u : List (Fin R.letters)} {C : OExpr R.signature u []}
    (hE : (⟨_, _, SymPlGH.Record.Direct.wordCap lo' letterCap w⟩ : Σ u v, OExpr R.signature u v) = ⟨u, [], C⟩) :
    CapReadRows (hsize := hsize) laws W couponOut C w.length := by
  obtain ⟨hu, hrest⟩ := Sigma.mk.inj_iff.mp hE
  subst hu
  obtain ⟨-, hC⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hrest)
  have hC' := eq_of_heq hC
  subst hC'
  exact hrc

/-- **The rows of a transport read at its new current with two bounded ends are the read-off at its old current of
the probe row of its bent strip** (Lemmas 14.37 and 14.36): at the twist `1`, at a consistent labelling,
a selected input `Y p, N i` of line letters with `su.drop |Y| = [s]` and a selected output whose first letter is at the
slot of the bounded read, the row at a column is nonzero exactly when the full row read off at `[s]` of the probe row of
the nested subdivision at the mirror of `Y p` followed by the output is, when the cap of `Y` against `Yᵛ` is the genuine
cap of the dual word over a letter map `lo'` whose read caps have their rows, the duals of its line letters have the
transposed lines and as many slots, under the laws of `WordLines.fullRowOf_unbendRead_nest`. -/
theorem WordLines.fullRowOf_transportReadS_ne_zero_iff (W : WordLines M) (ML : MultLines M hsize)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (hFcup : ∀ N y, Forced R laws (cupG N y)) (hFcap : ∀ N y, Forced R laws (capG N y)) {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ M, R.NaturalCoupon laws (tp x M))
    (cups : ∀ N y, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (cupG N y)
      (SymPlGH.Record.Direct.cupRep 1))
    (caps : ∀ N y, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (capG N y)
      (SymPlGH.Record.Direct.capRep 1))
    (hcapT : ∀ N y (p : ℕ → ℕ), p 0 ≠ p 1 → pieceCapT laws lo tr capG hFcap N y p = 0)
    (hdual : ∀ (y : Letter) (M : ℕ), R.letterDim (lo (tr y M) (dualLetter y)) = R.letterDim (lo M y))
    {lo' : Letter → Fin R.letters} {letterCap : ∀ a : Letter, OExpr R.signature [lo' (dualLetter a), lo' a] []}
    (hDL : M.DualLinesAt lo') (Y : Word) (N : ℕ) (hY : ∀ y ∈ Y, Q y)
    (hcount : ∀ y ∈ Y, R.readerCount (lo' (dualLetter y)) = R.readerCount (lo' y))
    (hlF : LineExpr M (SymPlGH.Record.Direct.transportFoldS lo cl tr tp tin tout Y N))
    (hcupY : ∀ s ∈ trSteps tr Y N, LineExpr M (cupG s.1 s.2))
    (hrc : W.ReadCapRows hsize couponOut lo' letterCap (WordNode.dualWord Y))
    (hcapE : (⟨_, _, SymPlGH.Record.Direct.wordCap lo' letterCap (WordNode.dualWord Y)⟩ :
      Σ u v, OExpr R.signature u v) = ⟨_, _, unbendCap lo tr capG Y N⟩)
    (ℓ : Expr.Labels R.Perms R.readerCount (SymPlGH.Record.Direct.transportReadS lo cl tr tp tin tout Y N))
    (hc : R.ConsistentNode laws (SymPlGH.Record.Direct.transportReadS lo cl tr tp tin tout Y N) ℓ)
    (su sv : SelWord R) (eu : su.letters = foldWord lo tr Y N ++ [cl N])
    (ev : sv.letters = cl (trW tr Y N) :: foldWord lo tr Y N) (hsv : R.posOf sv 0 = ℓ.2.2.2.1.2.2.2.val)
    (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (hs : su.drop Y.length = [s])
    (es : SelWord.letters [s] = [cl N])
    (eνs : SelWord.letters (mirSel lo' Y (su.take Y.length) ++ sv) = PortNest.stripOut
      (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr Y.reverse N [cl (innerPort tr Y.reverse N)])
    (ℓ₀ : Expr.Labels R.Perms R.readerCount (trNest lo cl tr tp tin tout cupG Y N))
    (hc₀ : R.ConsistentNode laws (trNest lo cl tr tp tin tout cupG Y N) ℓ₀) (col : Fin M.blocks) :
    W.fullRowOf hsize (SymPlGH.Record.Direct.transportReadS lo cl tr tp tin tout Y N) ℓ 1 su sv eu ev col ≠ 0 ↔
      M.readRow hsize [s] es col (ML.prow (trNest lo cl tr tp tin tout cupG Y N) ℓ₀ 1
        (mirSel lo' Y (su.take Y.length) ++ sv) eνs col) ≠ 0 := by
  have lenY : (foldWord lo tr Y N).length = Y.length := length_foldWord lo tr Y N
  have hsulen : su.length = Y.length + 1 := by
    have := congrArg List.length eu
    simpa [SelWord.letters, lenY] using this
  have hAlen : (su.take Y.length).length = Y.length := by rw [List.length_take, hsulen]; omega
  -- the words of the cap: `Y` and its dual word over `lo'`
  have hw := congrArg Sigma.fst hcapE
  simp only [SymPlGH.Record.Direct.dualWord_dualWord, List.map_append] at hw
  obtain ⟨hwY, hwD⟩ := List.append_inj hw (by rw [List.length_map, lenY])
  have hYt : SelWord.letters (su.take Y.length) = Y.map lo' := by
    rw [SelWord.letters_take, eu, ← lenY, List.take_left' rfl, hwY]
  -- the mirror of `Y p` on the dual word
  have hνl : (mirSel lo' Y (su.take Y.length)).letters = foldDual lo tr Y N := by
    rw [letters_mirSel Y hcount _ hYt, hwD]
  have hdiag : TurnDiag Y.length (R.posOf (su.take Y.length ++ mirSel lo' Y (su.take Y.length))) := by
    have h := turnDiag_mirSel (lo := lo') Y su (by omega)
    rwa [appendPos_posOf_take (Y.map lo') su _ (by rw [List.length_map]; exact hYt), List.length_map] at h
  have hio := LineExpr.letters hlF
  have hκl : SelWord.letters (su.take Y.length ++ mirSel lo' Y (su.take Y.length)) =
      foldWord lo tr Y N ++ foldDual lo tr Y N := by
    rw [SelWord.letters_append, hνl, SelWord.letters_take, eu, ← lenY, List.take_left' rfl]
  have hlκ : ∀ y ∈ su.take Y.length ++ mirSel lo' Y (su.take Y.length), M.isLine y.1 := by
    refine lines_of_letters hκl fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact hio.1 a (List.mem_append_left _ ha)
    · exact isLine_foldDual Y N hcupY a ha
  have hret : ∀ c₂ : Fin M.blocks, (M.leftOf (mirSel lo' Y (su.take Y.length)) c₂).isSome →
      M.leftOf (su.take Y.length ++ mirSel lo' Y (su.take Y.length)) c₂ = some c₂ := by
    intro c₂ hc₂
    refine hDL.leftOf_capTurn (WordNode.dualWord Y) _ ?_ (by rw [SymPlGH.Record.Direct.length_dualWord]; exact hdiag)
      hlκ c₂ ?_
    · rw [SymPlGH.Record.Direct.dualWord_dualWord, List.map_append, SelWord.letters_append, hYt, hνl, hwD]
    · rw [SymPlGH.Record.Direct.length_dualWord, List.drop_left' hAlen]
      exact hc₂
  have hcapR := capReadRows_of_sigma (laws := laws) (couponOut := couponOut) W (WordNode.dualWord Y) hrc hcapE
  rw [SymPlGH.Record.Direct.length_dualWord] at hcapR
  rw [W.fullRowOf_transportReadS Y N ℓ hc 1 su sv eu ev hsv col]
  exact W.fullRowOf_transportFoldS_ne_zero_iff ML couponLetters hFcup hFcap natural cups caps hcapT hdual Y N hY hlF
    hcupY hcapR ℓ.2.1 hc.1 su sv eu ev _ hνl hdiag hret s hs es eνs ℓ₀ hc₀ col

/-- **The probe row of the bent strip at a selected word of `Yᵛ N' Y` is in the bank of the probe tables**
(Lemma 14.37): it is represented by the letter updates from the identity entries of the inner current
(`stripE_trNest_spec_on`), under the specifications of the gate entries at the letters of `Q` and of the identity
entries, and the bank of the levels of the nested subdivision; the letters of `Y` satisfy `Q`, at which the letter
transports are natural. -/
theorem inLinesP_prow_trNest {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (P : ProbeTables M hsize Λ val)
    (ML : MultLines M hsize) {gateE : Letter → ℕ → R.Perms → P.LEntry}
    {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P.Entry}
    (hFcup : ∀ N y, Forced R laws (cupG N y)) {Q : Letter → Prop}
    (natural : ∀ x, Q x → ∀ M, R.NaturalCoupon laws (tp x M))
    (hgateE : ∀ (y : Letter), Q y → ∀ (M' : ℕ) (h : R.Perms)
      (ℓg : Expr.Labels R.Perms R.readerCount (trGate lo cl tr tp tin tout cupG y M')),
      R.ConsistentNode laws (trGate lo cl tr tp tin tout cupG y M') ℓg →
      P.LRepresents (gateE y M' h) ([lo (tr y M') (dualLetter y)] ++ ([cl (tr y M')] ++ [lo M' y]))
        (ML.lmat (trGate lo cl tr tp tin tout cupG y M') ℓg h))
    (hidE : ∀ (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (t : R.Perms) (c : Fin M.blocks),
      P.Represents (idE s t c) (ML.prow (Expr.id [s.1]) 1 t [s] rfl c))
    (Y : Word) (N : ℕ) (hY : ∀ y ∈ Y, Q y)
    (hlF : LineExpr M (SymPlGH.Record.Direct.transportFoldS lo cl tr tp tin tout Y N))
    (hcupY : ∀ s ∈ trSteps tr Y N, LineExpr M (cupG s.1 s.2))
    (hSB : PortNest.StripBank (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr
      (portW := fun M => [cl M]) (trGate lo cl tr tp tin tout cupG) ML P Y.reverse N
      (Expr.id [cl (innerPort tr Y.reverse N)]) 1)
    (ν sv : SelWord R) (hνl : ν.letters = foldDual lo tr Y N)
    (ev : sv.letters = cl (trW tr Y N) :: foldWord lo tr Y N)
    (eνs : SelWord.letters (ν ++ sv) = PortNest.stripOut (fun y M => lo (tr y M) (dualLetter y)) (fun y M => lo M y) tr
      Y.reverse N [cl (innerPort tr Y.reverse N)])
    (ℓ₀ : Expr.Labels R.Perms R.readerCount (trNest lo cl tr tp tin tout cupG Y N))
    (hc₀ : R.ConsistentNode laws (trNest lo cl tr tp tin tout cupG Y N) ℓ₀) (col : Fin M.blocks) :
    InLinesP P.rep (ML.prow (trNest lo cl tr tp tin tout cupG Y N) ℓ₀ 1 (ν ++ sv) eνs col) := by
  cases sv with
  | nil => simp [SelWord.letters] at ev
  | cons m rest =>
      simp only [SelWord.letters, List.map_cons, List.cons.injEq] at ev
      obtain ⟨hm1, hrestL⟩ := ev
      have hio := LineExpr.letters hlF
      have eC : SelWord.letters [m] = [cl (innerPort tr Y.reverse N)] := by
        simp [SelWord.letters, hm1, innerPort_reverse]
      have hlC : ∀ x ∈ ([m] : SelWord R), M.isLine x.1 := fun x hx => by
        rw [List.mem_singleton.mp hx, hm1]
        exact hio.2 _ List.mem_cons_self
      have hds : (rest.reverse).map Sigma.fst = (foldWord lo tr Y N).reverse := by
        rw [List.map_reverse, hrestL]
      have key := stripE_trNest_spec_on (P := P) (ML := ML) (gateE := gateE) (idE := idE) hFcup natural hgateE hidE
        Y N hY (isLine_foldDual Y N hcupY) (fun x hx => hio.1 x (List.mem_append_left _ hx)) [m] eC hlC
        (fun c₁ => idE m 1 c₁)
        (fun c₁ => idE_inner_rep (P := P) (ML := ML) (idE := idE) hidE _ m (by rw [hm1, innerPort_reverse]) c₁)
        hSB ℓ₀ hc₀ ν rest.reverse hνl hds 1 (fun _ => rfl) col
      have hνlen : ν.length = rest.reverse.length := by
        have h1 := congrArg List.length hνl
        have h2 := congrArg List.length hrestL
        simp only [SelWord.letters, List.length_map, length_foldDual, length_foldWord] at h1 h2
        rw [List.length_reverse, h1, h2]
      have hsvC : stripSel ν rest.reverse [m] = ν ++ (m :: rest) := by
        rw [stripSel_eq _ _ _ hνlen, List.reverse_reverse, List.singleton_append]
      rw [MultLines.prow_sv_congr ML _ ℓ₀ 1 hsvC (ev' := eνs) col] at key
      exact ProbeTables.inLinesP_of_represents P key

end Core

section Read

variable {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {P : ProbeTables M hsize Λ val} {T : EvenTables M hsize Λ val}

/-- **The read-off of a probe row of the bank at a selected letter is nonzero exactly when the row is a nonzero multiple
of a representative that the read table sends to a line** (Lemma 14.37), when the read-offs of the
representatives are in the lines of the row evaluator. -/
theorem ReadTables.readRow_ne_zero_iff (Rd : ReadTables P T) (s : Σ a : Fin R.letters, Fin (R.readerCount a))
    {u : List (Fin R.letters)} (es : SelWord.letters [s] = u) (c : Fin M.blocks) {G : M.PRow}
    (hG : InLinesP P.rep G) (hreadT : ∀ r : Fin P.n, InLines T.rep (M.readRow hsize [s] rfl c (P.rep r))) :
    M.readRow hsize [s] es c G ≠ 0 ↔
      ∃ r : Fin P.n, (∃ μ : L.K, μ ≠ 0 ∧ G = μ • P.rep r) ∧ ∃ x, Rd.rd s c r = some (some x) := by
  rw [MoritaLines.readRow_congr_word hsize [s] es rfl c G]
  constructor
  · intro hne
    rcases hG with h0 | ⟨μ, r, hμ, hGr⟩
    · rw [h0, M.readRow_zero] at hne
      exact absurd rfl hne
    · refine ⟨r, ⟨μ, hμ, hGr⟩, ?_⟩
      rw [hGr, M.readRow_smul] at hne
      have hd := Rd.rd_defined s c r (hreadT r)
      cases hx : Rd.rd s c r with
      | none => exact absurd hx hd
      | some o =>
          cases o with
          | none =>
              rw [Rd.rd_zero s c r hx, smul_zero] at hne
              exact absurd rfl hne
          | some x => exact ⟨x, rfl⟩
  · rintro ⟨r, ⟨μ, hμ, hGr⟩, ⟨g, r'⟩, hx⟩
    rw [hGr, M.readRow_smul, Rd.rd_line s c r g r' hx, smul_smul]
    exact smul_ne_zero (mul_ne_zero hμ (val g).ne_zero) (T.rep_ne r')

end Read

end SymPlGH.Evaluation.Odd.Record
