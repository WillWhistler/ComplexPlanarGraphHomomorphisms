module

public import SymPlGH.Evaluation.Odd.Record.TransportProbe
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCaps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalNodeSteps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalHandles

/-!
# The rows of an unbending, step by step

Lemma 14.37 (bending or unbending
multiplies by the nonzero scalar of the cup or cap of `U` on its line pair), Theorem 14.1.

The unbending of a map `T` into `Yᵛ N' Y`, read at the ends of its parts (`unbendRead`), is the composite of two tensor
products: the identity of `Y` beside `T` read at its output, then the cap of `Y` against `Yᵛ` read at its input beside
the identity of `N' Y`. Its entry in the row evaluator is the composite step of the two tensor steps (`unbendE`), at an
intermediate selected word `μ` (the output selected word of the first tensor product) and the selected word `κ` read
by the readers of the cap. `unbendE_rep` proves that it represents the full row of the unbending at every consistent
labelling, twist, input selected word and column, from the specifications of the entries of the identities, of `T`
read at its output and of the read cap.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (Letter Word dualLetter castSource OExpr Forced trW readsOn unbendCap unbendRead
  foldWord foldDual length_foldWord length_foldDual)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Step

variable (A : SelAlg R) (T : EvenTables M hsize Λ val)

/-- **The entry of the unbending** (Lemma 14.37 and Theorem 14.1): the composite step of the tensor step of the
identity of `Y` (of length `nY`) with the map read at its output, and of the tensor step of the read cap of `Y` against
`Yᵛ` with the identity of `N' Y`, the intermediate selected word being `μ` and the selected word of the readers of the
cap `κ`. -/
def unbendE (nY : ℕ) (idY bentT : R.Perms → A.Sel → Fin M.blocks → T.Entry)
    (capE : R.Perms → A.Sel → A.Sel → Fin M.blocks → T.Entry) (idX : R.Perms → A.Sel → Fin M.blocks → T.Entry)
    (μ κ : A.Sel) (h : R.Perms) (σ : A.Sel) (col : Fin M.blocks) : T.Entry :=
  T.compE (T.tensE (fun c₁ => idY (1 * h) (A.take nY σ) c₁) (bentT h (A.drop nY σ) col))
    (fun c' => T.tensE (fun c₁ => capE (1 * 1) (A.take (nY + nY) μ) κ c₁) (idX 1 (A.drop (nY + nY) μ) c'))

end Step

section Spec

variable {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {capG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [lo N y, lo (tr y N) (dualLetter y)] []}
  {A : SelAlg R} {T : EvenTables M hsize Λ val}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- **The entry of the unbending represents its full row** (Lemma 14.37 and Theorem 14.1): at every consistent
labelling whose readers of the cap read the selected word `κ`, every twist, input selected word and column, when the
intermediate selected word `μ` is the output selected word of the first tensor product, under the specifications of the
entries of the identities of `Y` and of `N' Y`, of the map read at its output (`hbent`, at the output selected words
read by `μ`) and of the read cap (`hcap`), when the map and the cap of `Y` against `Yᵛ` are line expressions, and
the bank of the row evaluator. -/
theorem unbendE_rep (W : WordLines M)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (Y : Word) (N : ℕ) (hcapY : LineExpr M (unbendCap lo tr capG Y N))
    (Tm : Expr R.signature [cl N] (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)))
    (hFT : Forced R laws Tm) (hlT : LineExpr M Tm)
    {idY bentT idX : R.Perms → A.Sel → Fin M.blocks → T.Entry}
    {capE : R.Perms → A.Sel → A.Sel → Fin M.blocks → T.Entry}
    (hidY : IdRep A T idY W (foldWord lo tr Y N)) (hidX : IdRep A T idX W (cl (trW tr Y N) :: foldWord lo tr Y N))
    (μ κ : A.Sel)
    (hbent : ∀ (ℓB : Expr.Labels R.Perms R.readerCount (Expr.comp Tm (readsOn (S := R.signature) _))),
      R.ConsistentNode laws (Expr.comp Tm (readsOn _)) ℓB → ∀ (h' : R.Perms) (σ' : A.Sel) (su' : SelWord R),
      A.den σ' = su' → ∀ (eu' : su'.letters = [cl N]) (sv' : SelWord R), A.den (A.drop Y.length μ) = sv' →
      ∀ (ev' : sv'.letters = foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)),
      sv' = outSel couponOut (Expr.comp Tm (readsOn _)) ℓB (SelWord.move h' su') → ∀ c : Fin M.blocks,
      T.Represents (bentT h' σ' c) (W.fullRowOf hsize (Expr.comp Tm (readsOn _)) ℓB h' su' sv' eu' ev' c))
    (hcap : ∀ (ℓC : Expr.Labels R.Perms R.readerCount (Expr.comp
        (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))),
      R.ConsistentNode laws (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N))
        (unbendCap lo tr capG Y N)) ℓC → ∀ (h h' : R.Perms), h' = h → ∀ (σ' : A.Sel) (su' : SelWord R), A.den σ' = su' →
      ∀ (eu' : su'.letters = foldWord lo tr Y N ++ foldDual lo tr Y N),
      A.den κ = outSel couponOut (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) ℓC.2.1 su' →
      ∀ (sv' : SelWord R) (ev' : sv'.letters = []) (c : Fin M.blocks),
      sv' = outSel couponOut (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N))
        (unbendCap lo tr capG Y N)) ℓC (SelWord.move h' su') →
      T.Represents (capE h σ' κ c) (W.fullRowOf hsize (Expr.comp (readsOn (S := R.signature)
        (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N)) ℓC h' su' sv' eu' ev' c))
    (ℓ : Expr.Labels R.Perms R.readerCount (unbendRead lo tr capG cl Y N Tm))
    (hc : R.ConsistentNode laws (unbendRead lo tr capG cl Y N Tm) ℓ)
    (hκ : ∀ ℓ2 : Expr.Labels R.Perms R.readerCount (Expr.tensor
        (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) (unbendCap lo tr capG Y N))
        (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))), HEq ℓ.2.2 ℓ2 →
      A.den κ = outSel couponOut (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N)) ℓ2.2.1.2.1
        ((A.den μ).take (Y.length + Y.length)))
    (h : R.Perms) (σ : A.Sel) (su : SelWord R) (hσ : A.den σ = su) (eu : su.letters = foldWord lo tr Y N ++ [cl N])
    (hμ : A.den μ = outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N)) (Expr.comp Tm (readsOn _))) ℓ.2.1
      (SelWord.move h su))
    (sv : SelWord R) (ev : sv.letters = cl (trW tr Y N) :: foldWord lo tr Y N)
    (hsv : sv = outSel couponOut (unbendRead lo tr capG cl Y N Tm) ℓ (SelWord.move h su)) (col : Fin M.blocks) :
    T.Represents (unbendE A T Y.length idY bentT capE idX μ κ h σ col)
      (W.fullRowOf hsize (unbendRead lo tr capG cl Y N Tm) ℓ h su sv eu ev col) := by
  subst hsv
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
  -- lines: the output letters of the bent map
  have lV : ∀ a ∈ foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N), M.isLine a :=
    (LineExpr.letters hlT).2
  have lD : ∀ a ∈ foldDual lo tr Y N, M.isLine a := fun a ha => lV a (List.mem_append_left _ ha)
  have lX : ∀ a ∈ cl (trW tr Y N) :: foldWord lo tr Y N, M.isLine a := fun a ha => lV a (List.mem_append_right _ ha)
  have lY : ∀ a ∈ foldWord lo tr Y N, M.isLine a := fun a ha => lX a (List.mem_cons_of_mem _ ha)
  have hlB : LineExpr M (Expr.comp Tm (readsOn (S := R.signature) _)) := ⟨hlT, (lineExpr_readsOn _).mpr lV⟩
  have hlF : LineExpr M (Expr.tensor (Expr.id (foldWord lo tr Y N)) (Expr.comp Tm (readsOn (S := R.signature) _))) :=
    ⟨lY, hlB⟩
  have hlRC : LineExpr M (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N))
      (unbendCap lo tr capG Y N)) := by
    refine ⟨(lineExpr_readsOn _).mpr ?_, hcapY⟩
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact lY a ha
    · exact lD a ha
  have hlG0 : LineExpr M (Expr.tensor (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N))
      (unbendCap lo tr capG Y N)) (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))) := ⟨hlRC, lX⟩
  have hlU : LineExpr M (unbendRead lo tr capG cl Y N Tm) := ⟨hlF, (lineExpr_castSource _ _).mpr hlG0⟩
  have lenY : (foldWord lo tr Y N).length = Y.length := length_foldWord lo tr Y N
  have lenD : (foldDual lo tr Y N).length = Y.length := length_foldDual lo tr Y N
  -- the top label of the map read at its output
  have htopB : ∀ ℓB : Expr.Labels R.Perms R.readerCount (Expr.comp Tm (readsOn (S := R.signature) _)),
      R.ConsistentNode laws (Expr.comp Tm (readsOn (S := R.signature) _)) ℓB →
      R.topLabel (Expr.comp Tm (readsOn (S := R.signature) _)) ℓB = 1 := by
    intro ℓB hcB
    change ℓB.1 = 1
    rw [hcB.2.2, SymPlGH.Record.Direct.readsOn_topLabel _ _ hcB.2.1, topLabel_forced Tm _ hFT hcB.1, mul_one]
  unfold unbendE
  refine compE_rep W T couponLetters _ _ ℓ hc ksF ksG hlU h su eu ev col
    (hbank _ ℓ h su _ eu ev col hc (keepsSel_comp couponLetters ksF ksG) hlU rfl) _ _ ?_ ?_
  · -- the identity of `Y` beside the map read at its output
    intro em
    refine tensE_rep W T couponLetters _ _ ℓ.2.1 hc.1 (keepsSel_id _) hBks hlF h su eu em col
      (hbank _ ℓ.2.1 h su _ eu em col hc.1 ksF hlF rfl) _ _ ?_ ?_
    · intro e₁ f₁ c₁
      exact hidY lY ℓ.2.1.2.1 (1 * h) _ hc.1.1 (by rw [htopB _ hc.1.2.1]) (A.take Y.length σ) _
        (by rw [A.den_take, hσ, lenY]) e₁ _ f₁ c₁ rfl
    · intro e₂ f₂
      refine hbent ℓ.2.1.2.2 hc.1.2.1 h (A.drop Y.length σ) _ (by rw [A.den_drop, hσ, lenY]) e₂ _ ?_ f₂ rfl col
      rw [A.den_drop, hμ]
      change (outSel couponOut (Expr.id (foldWord lo tr Y N)) ℓ.2.1.2.1
          (SelWord.move (R.topLabel (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2)
            ((SelWord.move h su).take (foldWord lo tr Y N).length)) ++
        outSel couponOut (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2
          ((SelWord.move h su).drop (foldWord lo tr Y N).length)).drop Y.length = _
      have hlt : (SelWord.move (R.topLabel (Expr.comp Tm (readsOn (S := R.signature) _)) ℓ.2.1.2.2)
          ((SelWord.move h su).take (foldWord lo tr Y N).length)).length = Y.length := by
        rw [length_move_sel, List.length_take, length_move_sel]
        have := congrArg List.length eu
        simp only [SelWord.letters, List.length_map, List.length_append, List.length_singleton] at this
        rw [lenY, this]
        omega
      change (SelWord.move _ _ ++ _).drop Y.length = _
      rw [List.drop_left' hlt, SelWord.move_drop, lenY]
  · -- the read cap beside the identity of `N' Y`
    intro em c'
    obtain ⟨ℓG0, hqG, houtG, hconsG, _⟩ := castSource_labels (laws := laws) (couponOut := couponOut)
      (List.append_assoc (foldWord lo tr Y N) (foldDual lo tr Y N) (cl (trW tr Y N) :: foldWord lo tr Y N))
      (Expr.tensor (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N))
        (unbendCap lo tr capG Y N)) (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))) ℓ.2.2
    have hcG0 := hconsG.mp hc.2.1
    erw [W.fullRowOf_cast_source hsize (List.append_assoc _ _ _) _ ℓG0 ℓ.2.2 hqG 1 _ _ em _ c']
    have hsv' : outSel couponOut (unbendRead lo tr capG cl Y N Tm) ℓ (SelWord.move h su) =
        outSel couponOut (Expr.tensor (Expr.comp (readsOn (S := R.signature) (foldWord lo tr Y N ++ foldDual lo tr Y N))
          (unbendCap lo tr capG Y N)) (Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))) ℓG0
          (SelWord.move 1 (outSel couponOut (Expr.tensor (Expr.id (foldWord lo tr Y N))
            (Expr.comp Tm (readsOn (S := R.signature) _)))
            ℓ.2.1 (SelWord.move h su))) := by
      rw [SelWord.move_one]
      exact houtG _
    erw [W.fullRowOf_sv_congr _ ℓG0 1 _ hsv' _ _ c']
    have hlen2 : (foldWord lo tr Y N ++ foldDual lo tr Y N).length = Y.length + Y.length := by
      rw [List.length_append, lenY, lenD]
    refine tensE_rep W T couponLetters _ _ ℓG0 hcG0 hRCks (keepsSel_id _) hlG0 1 _ _ _ c'
      (hbank _ ℓG0 1 _ _ _ _ c' hcG0 ksG0 hlG0 rfl) _ _ ?_ ?_
    · intro e₁ f₁ c₁
      refine hcap ℓG0.2.1 hcG0.1 (1 * 1) _ (by rw [show R.topLabel (Expr.id (S := R.signature)
          (cl (trW tr Y N) :: foldWord lo tr Y N)) ℓG0.2.2 = 1 from hcG0.2.1]) (A.take (Y.length + Y.length) μ) _
        (by rw [A.den_take, hμ, hlen2]) e₁ ?_ _ f₁ c₁ rfl
      rw [hκ ℓG0 hqG, hμ, hlen2]
    · intro e₂ f₂
      exact hidX lX ℓG0.2.2 1 1 hcG0.2.1 rfl (A.drop (Y.length + Y.length) μ) _ (by rw [A.den_drop, hμ, hlen2]) e₂ _ f₂
        c' rfl

end Spec

end SymPlGH.Evaluation.Odd.Record
