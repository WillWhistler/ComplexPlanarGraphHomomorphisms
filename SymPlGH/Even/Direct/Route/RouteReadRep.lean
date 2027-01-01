module

public import SymPlGH.Even.Direct.Route.RouteHandleRep
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalExpr
public import SymPlGH.Evaluation.Odd.Record.RowsUntwisted
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCups
public import SymPlGH.Even.Direct.Route.RouteTypedLinks
public import SymPlGH.Even.Direct.RecordIdentify
public import SymPlGH.Evaluation.Odd.Record.LiftedStripRead

/-!
# The handle of the readers represents the rows of the blocks read by the readers

Lemma 14.37, at the lifts of the letters (Section 13).

* At consistent labels at the lifts the labels of a layer agreeing with a tuple are the labels read off the tuple
  (`readsLabelsL_eq`, the label at the root of the layer being `1` by `top_readsOn_of_liftConsistent`); the labels of an
  occurrence read at its output agreeing with a tuple are those read off the tuple (`occReadLabelL_eq`).
* The column at the lifts of an untwisted expression represents its row at the lifts at the label and the twist `1`
  when the evaluator of the typed datum represents the rows of the typed datum and the output at the lifts is the
  output of the typed image (`readsColL_rep`, by `fullRowOfL_typedImage` and `EvenTables.evalE_spec_out`).
* So the handle of the readers represents the row of a reader (`rdHVal_read_rep`), of a layer of readers
  (`rdHVal_select_rep`) and of an occurrence read at its output (`rdHVal_occRead_rep`, the entry of the table of the
  occurrences read at their output).
* The inputs of the occurrences and of the blocks read by the readers have at most `couponArity` and
  `couponArity + 1` letters (`length_input_occ`, `length_input_reader_compressReplayC`), which bounds the untyped
  selected word of an input with these letters (`length_den_le_of_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The labels at the lifts read off a tuple -/

section Labels

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {R₀ : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {readers : Fin R₀.letters → ℕ}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}

variable {d : ℕ} (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)

/-- **The labels at the lifts of a layer of readers agreeing with a tuple are the labels read off the tuple**, at
consistent labels. -/
theorem readsLabelsL_eq (hact : ∀ g, act 1 g = g) : ∀ (ρ : H) (ls : List (Fin R₀.letters))
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (readsOn (S := R₀.signature) ls))
    (y : List (Fin d)),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readsOn ls) ℓ →
    Agrees code hrL (readsOn ls) ℓ (readsSlots ls) y → readsLabelsL R₀.signature RT.Perms readers ls y = some ℓ
  | _, [], ℓ, _, hc, _ => by
      have : ℓ = (1 : RT.Perms) := hc
      exact congrArg some this.symm
  | ρ, a :: w, ℓ, y, hc, hy => by
      have hc' : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.read (S := R₀.signature) a)
            (readsOn w)) ℓ := hc
      obtain ⟨h1, h2, _⟩ := hc'
      have ht := top_readsOn_of_liftConsistent hact ρ (a :: w) ℓ hc
      unfold Agrees at hy
      change List.Forall₂ (fun p t => (code ℓ.1 :: (code ℓ.2.1.1 ::
          SymPlGH.Evaluation.Odd.Record.Expr.readerLetter hrL ℓ.2.1.2 ::
          SymPlGH.Evaluation.Odd.Record.Expr.encode code hrL (readsOn w) ℓ.2.2))[p]? = some t)
        (2 :: (readsSlots w).map (· + 3)) y at hy
      rcases hy with _ | ⟨hp, hrest⟩
      rename_i t y'
      have e2 : t = SymPlGH.Evaluation.Odd.Record.Expr.readerLetter hrL ℓ.2.1.2 := by
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
        exact hp.symm
      have hrest' : Agrees code hrL (readsOn w) ℓ.2.2 (readsSlots w) y' := by
        rw [List.forall₂_map_left_iff] at hrest
        refine hrest.imp fun p s hps => ?_
        simpa only [List.getElem?_cons_succ] using hps
      have IH := readsLabelsL_eq hact ρ w ℓ.2.2 y' h2 hrest'
      have hlt : t.val < readers a := by
        rw [e2]
        exact ℓ.2.1.2.isLt
      simp only [readsLabelsL, hlt, ↓reduceDIte, IH]
      have hx : ℓ.1 = 1 := ht
      have h1x : ℓ.2.1.1 = 1 := h1
      have hv : t.val = (ℓ.2.1.2 : ℕ) := by
        rw [e2]
        rfl
      exact congrArg some (Prod.ext hx.symm (Prod.ext (Prod.ext h1x.symm (Fin.ext hv)) rfl))

/-- **The labels at the lifts of an occurrence read at its output agreeing with a tuple are the labels read off the
tuple**, at consistent labels: the label of the coupon at its variable, at the root by consistency, and the labels of
the layer at the slots of the other variables. -/
theorem occReadLabelL_eq (hact : ∀ g, act 1 g = g) (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters))
    (hv : ls = R₀.signature.output k)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv))
    (ρ : H) (y : List (Fin d))
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (occReadExpr k ls hv) ℓ)
    (hy : Agrees code hrL (occReadExpr k ls hv) ℓ (([0] : List ℕ).map (· + 1) ++ (readsSlots ls).map
      (· + (1 + SymPlGH.Evaluation.Odd.Record.Expr.arity
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R₀.signature) k)))) y) :
    occReadLabelL R₀ d readers code k ls hv y = some ℓ := by
  subst hv
  have hc' : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.comp (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R₀.signature) k)
        (readsOn (R₀.signature.output k))) ℓ := hc
  obtain ⟨_, h2, h3⟩ := hc'
  unfold Agrees at hy
  change List.Forall₂ (fun p t => (code ℓ.1 :: (code ℓ.2.1 ::
      SymPlGH.Evaluation.Odd.Record.Expr.encode code hrL (readsOn (S := R₀.signature) (R₀.signature.output k))
        ℓ.2.2))[p]? = some t) (1 :: (readsSlots (R₀.signature.output k)).map (· + (1 + 1))) y at hy
  rcases hy with _ | ⟨hp, hrest⟩
  rename_i t y'
  have ht : t = code ℓ.2.1 := by
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
    exact hp.symm
  have hrest' : Agrees code hrL (readsOn (S := R₀.signature) (R₀.signature.output k)) ℓ.2.2
      (readsSlots (R₀.signature.output k)) y' := by
    rw [List.forall₂_map_left_iff] at hrest
    refine hrest.imp fun p s hps => ?_
    simpa only [show p + (1 + 1) = p + 1 + 1 from rfl, List.getElem?_cons_succ] using hps
  have hr := readsLabelsL_eq code hrL hact ρ (R₀.signature.output k) ℓ.2.2 y' h2 hrest'
  have htop : ℓ.1 = ℓ.2.1 := by
    rw [h3, top_readsOn_of_liftConsistent hact ρ _ ℓ.2.2 h2, nodeTwist_self, hact, one_mul]
    rfl
  unfold occReadLabelL
  simp only [List.head?_cons, Option.bind_some, ht, SymPlGH.Evaluation.Odd.Record.Expr.decodePerm_code,
    List.drop_succ_cons, List.drop_zero, hr]
  exact congrArg some (Prod.ext htop.symm rfl)

end Labels

/-! ## The columns of the readers represent their rows -/

section Reads

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (Im : T.CouponImage mat)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  (rowL : H → ∀ {u v : List (Fin R₀.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e → RT.Perms → H →
    ∀ tu tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow)
  (occROK : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv) → H →
      TSel readers → Prop)
  (hrepR : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv))
    (ρ : H) (tu : TSel readers) (col : Fin M.blocks) (eu : tu.map Sigma.fst = R₀.signature.input k)
    (ev : (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu).map Sigma.fst = ls),
    occROK k ls hv ℓ ρ tu →
    ∃ x : Tb.Entry, Tb.Represents x (rowL ρ (occReadExpr k ls hv) ℓ 1 1 tu
      (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu) eu ev col))
  (code : RT.Perms ↪ Fin d) (W : WordLines M) (A : H → Matrix RT.Reg RT.Reg L.K) (act : H → RT.Perms → RT.Perms)
  (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOut k g su).letters = RT.signature.output k)
  (couponSel : CouponSelL laws couponOut carries M.isLine)
  (hbankT : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e) (h : RT.Perms) (su sv : SelWord RT)
    (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
    RT.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
    sv = outSel couponOut e ℓ (SelWord.move h su) → InLines Tb.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
  (hleafT : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e) (h : RT.Perms) (su sv : SelWord RT)
    (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
    e.IsLeaf carries → RT.ConsistentNode laws e ℓ → LineExpr M e →
    sv = outSel couponOut e ℓ (SelWord.move h su) →
      Tb.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c))

include couponLetters couponSel hbankT hleafT in
omit [Fintype H] [DecidableEq H] in
/-- **The column at the lifts of an untwisted expression represents its row at the lifts at the label and the twist
`1`** (Section 13): its typed image keeps the selected parts at its nodes and its letters are lines, the labels
are consistent at the lifts, and the output at the lifts is the output of the typed image on the typed input; the
evaluator of the typed datum represents the rows of the typed datum (`EvenTables.evalE_spec_out`). -/
theorem readsColL_rep (hA : TwistLaws RT A act) (hact : ∀ g, act 1 g = g) (ρ : H) {u v : List (Fin R₀.letters)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v)
    (hU : SymPlGH.Evaluation.Odd.Record.Expr.Untwisted T.σ e)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e)
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
    (hsel : SymPlGH.Evaluation.Odd.Record.Expr.SelNodes carries (LiftedLetters.typedImage Im ρ e hU))
    (hline : LineExpr M (LiftedLetters.typedImage Im ρ e hU)) (tu tv : TSel readers) (eu : tu.letters = u)
    (ev : tv.letters = v)
    (hgh : T.selWord readers hreaders tv (leftLift T.σ v ρ) =
      outSel couponOut (LiftedLetters.typedImage Im ρ e hU) (LiftedLetters.typedLabel Im readers hreaders ρ e hU ℓ)
        (T.selWord readers hreaders tu (leftLift T.σ u ρ)))
    (col : Fin M.blocks) :
    Tb.Represents (readsColL Tb R₀ T readers hreaders couponOut carries leaf Im ρ e hU ℓ tu col)
      (W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ 1 1 tu tv eu ev col) := by
  rw [W.fullRowOfL_typedImage T readers hreaders hsize hA Im ρ e hU ℓ 1 tu tv eu ev col]
  exact EvenTables.evalE_spec_out W couponLetters couponSel hbankT hleafT _ _ hsel
    ((LiftedLetters.liftConsistentNode_iff_typed Im laws readers hreaders A hA.one act hact ρ e hU ℓ).mp hc) hline 1
    _ _ _ (by rw [SelWord.move_one]; exact hgh) _ col

omit [Fintype H] [DecidableEq H] in
/-- The letters of a typed word of a word of letters that are lines at every lift are lines. -/
theorem isLine_of_mem_word (ls : List (Fin R₀.letters)) (hl : ∀ (l : H), ∀ a ∈ ls, M.isLine (T.lo l a)) :
    ∀ (l : H), ∀ x ∈ T.word ls l, M.isLine x := by
  induction ls with
  | nil => intro l x hx; exact absurd hx List.not_mem_nil
  | cons a w ih =>
      intro l x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hl l a List.mem_cons_self
      · exact ih (fun l' b hb => hl l' b (List.mem_cons_of_mem a hb)) _ x hx

variable {d}

include couponLetters couponSel hbankT hleafT in
omit [Fintype H] [DecidableEq H] in
/-- **The handle of the readers represents the row of a reader at the lifts** at the label and the twist `1`: at
consistent labels agreeing with the tuple, on an input of its letter, the letter being a line at every lift. -/
theorem rdHVal_read_rep (hA : TwistLaws RT A act) (hact : ∀ g, act 1 g = g) (hrL : ∀ a, readers a ≤ d)
    (a : Fin R₀.letters)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers
      (SymPlGH.Evaluation.Odd.Record.Expr.read (S := R₀.signature) a))
    (y : List (Fin d)) (hy : Agrees code hrL (SymPlGH.Evaluation.Odd.Record.Expr.read a) ℓ [1] y) (ρ : H)
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (SymPlGH.Evaluation.Odd.Record.Expr.read a) ℓ)
    (hlu : ∀ l : H, M.isLine (T.lo l a)) (tu : TSel readers) (eu : tu.letters = [a])
    (ev : (T.outSelL readers hreaders couponOutL ρ (SymPlGH.Evaluation.Odd.Record.Expr.read a) ℓ tu).letters = [a])
    (col : Fin M.blocks) :
    Tb.Represents (rdHVal Tb R₀ d T readers hreaders couponOut carries leaf Im couponOutL rowL occROK hrepR code
        (.read a) y ρ tu col)
      (W.fullRowOfL T readers hreaders mat A hsize ρ (SymPlGH.Evaluation.Odd.Record.Expr.read a) ℓ 1 1 tu _ eu ev
        col) := by
  unfold Agrees at hy
  rcases hy with _ | ⟨hp, hrest⟩
  rename_i t y'
  rcases hrest
  have e1 : t = SymPlGH.Evaluation.Odd.Record.Expr.readerLetter hrL ℓ.2 := by
    change [code ℓ.1, SymPlGH.Evaluation.Odd.Record.Expr.readerLetter hrL ℓ.2][1]? = some t at hp
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
    exact hp.symm
  have hlt : t.val < readers a := by
    rw [e1]
    exact ℓ.2.isLt
  have hℓ : (((1 : RT.Perms), (⟨t.val, hlt⟩ : Fin (readers a))) :
      SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers
        (SymPlGH.Evaluation.Odd.Record.Expr.read (S := R₀.signature) a)) = ℓ := by
    have h1 : ℓ.1 = 1 := hc
    have hv : t.val = ℓ.2.val := by
      rw [e1]
      rfl
    exact Prod.ext h1.symm (Fin.ext hv)
  have hrd : rdHVal Tb R₀ d T readers hreaders couponOut carries leaf Im couponOutL rowL occROK hrepR code (.read a)
      [t] ρ tu col = readsColL Tb R₀ T readers hreaders couponOut carries leaf Im ρ
        (SymPlGH.Evaluation.Odd.Record.Expr.read a) trivial ℓ tu col := by
    simp only [rdHVal, List.head?_cons, hlt, ↓reduceDIte]
    rw [hℓ]
  rw [hrd]
  exact readsColL_rep Tb R₀ T readers hreaders couponOut carries leaf Im W A act couponLetters couponSel hbankT hleafT
    hA hact ρ (SymPlGH.Evaluation.Odd.Record.Expr.read a) trivial ℓ hc trivial (hlu _) tu _ eu ev rfl col

include couponLetters couponSel hbankT hleafT in
omit [Fintype H] [DecidableEq H] in
/-- **The handle of the readers represents the row of a layer of readers at the lifts** at the label and the twist
`1`: at consistent labels agreeing with the tuple, on an input of its letters, the letters being lines at every lift,
when the output at the lifts is the output of the typed image (`LiftedLetters.outSel_typedImage`). -/
theorem rdHVal_select_rep (hA : TwistLaws RT A act) (hact : ∀ g, act 1 g = g) (hrL : ∀ a, readers a ≤ d)
    (ls : List (Fin R₀.letters))
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (readsOn (S := R₀.signature) ls))
    (y : List (Fin d)) (hy : Agrees code hrL (readsOn ls) ℓ (readsSlots ls) y) (ρ : H)
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (readsOn ls) ℓ)
    (hlu : ∀ (l : H), ∀ a ∈ ls, M.isLine (T.lo l a)) (tu : TSel readers) (eu : tu.letters = ls)
    (ev : (T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ tu).letters = ls)
    (hgh : T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ tu)
        (leftLift T.σ ls ρ) =
      outSel couponOut (LiftedLetters.typedImage Im ρ (readsOn ls) (untwisted_readsOn T.σ ls))
        (LiftedLetters.typedLabel Im readers hreaders ρ (readsOn ls) (untwisted_readsOn T.σ ls) ℓ)
        (T.selWord readers hreaders tu (leftLift T.σ ls ρ)))
    (col : Fin M.blocks) :
    Tb.Represents (rdHVal Tb R₀ d T readers hreaders couponOut carries leaf Im couponOutL rowL occROK hrepR code
        (.select ls) y ρ tu col)
      (W.fullRowOfL T readers hreaders mat A hsize ρ (readsOn ls) ℓ 1 1 tu _ eu ev col) := by
  have hℓ := readsLabelsL_eq code hrL hact ρ ls ℓ y hc hy
  have hrd : rdHVal Tb R₀ d T readers hreaders couponOut carries leaf Im couponOutL rowL occROK hrepR code
      (.select ls) y ρ tu col = readsColL Tb R₀ T readers hreaders couponOut carries leaf Im ρ (readsOn ls)
        (untwisted_readsOn T.σ ls) ℓ tu col := by
    simp only [rdHVal, selColL, hℓ]
  rw [hrd]
  refine readsColL_rep Tb R₀ T readers hreaders couponOut carries leaf Im W A act couponLetters couponSel hbankT
    hleafT hA hact ρ (readsOn ls) _ ℓ hc ?_ ?_ tu _ eu ev hgh col
  · rw [typedImage_readsOn Im ρ ls]
    exact selNodes_of_isReads carries _ (isReads_readsOn _)
  · rw [typedImage_readsOn Im ρ ls]
    exact (lineExpr_readsOn _).mpr (isLine_of_mem_word R₀ T ls hlu _)

omit [Fintype H] [DecidableEq H] in
/-- **The handle of the readers represents the row of an occurrence read at its output at the lifts** at the label
and the twist `1` (Lemma 14.37): at consistent labels agreeing with the tuple, the entry of the table of the
occurrences read at their output, where its condition holds. -/
theorem rdHVal_occRead_rep (hact : ∀ g, act 1 g = g) (hrL : ∀ a, readers a ≤ d) (k : Fin R₀.signature.coupons)
    (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv))
    (y : List (Fin d))
    (hy : Agrees code hrL (occReadExpr k ls hv) ℓ (([0] : List ℕ).map (· + 1) ++ (readsSlots ls).map
      (· + (1 + SymPlGH.Evaluation.Odd.Record.Expr.arity
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R₀.signature) k)))) y) (ρ : H)
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (occReadExpr k ls hv) ℓ)
    (tu : TSel readers) (eu : tu.map Sigma.fst = R₀.signature.input k)
    (ev : (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu).map Sigma.fst = ls)
    (hok : occROK k ls hv ℓ ρ tu) (col : Fin M.blocks) :
    Tb.Represents (rdHVal Tb R₀ d T readers hreaders couponOut carries leaf Im couponOutL rowL occROK hrepR code
        (.comp (.occ k) (.select ls)) y ρ tu col)
      (rowL ρ (occReadExpr k ls hv) ℓ 1 1 tu (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu)
        eu ev col) := by
  have hℓ := occReadLabelL_eq (mat := mat) (A := A) (laws := laws) (T := T) code hrL hact k ls hv ℓ ρ y hc hy
  have hrd : rdHVal Tb R₀ d T readers hreaders couponOut carries leaf Im couponOutL rowL occROK hrepR code
      (.comp (.occ k) (.select ls)) y ρ tu col =
        occReadTableL Tb R₀ T readers hreaders couponOutL rowL occROK hrepR k ls hv ℓ ρ tu col := by
    simp only [rdHVal, dite_eq_left hv, hℓ]
  rw [hrd]
  exact occReadTableL_rep Tb R₀ T readers hreaders couponOutL rowL occROK hrepR k ls hv ℓ ρ tu col eu ev hok

end Reads

/-! ## The handle of the readers at a block read by the readers -/

section Handle

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carries : Fin RT.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e → RT.Perms → SelWord RT → Fin M.blocks →
      Tb.Entry)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (Im : T.CouponImage mat)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
  (W : WordLines M) (A : H → Matrix RT.Reg RT.Reg L.K)
  (occROK : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k),
    SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv) → H →
      TSel readers → Prop)
  (hrepR : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv))
    (ρ : H) (tu : TSel readers) (col : Fin M.blocks) (eu : tu.map Sigma.fst = R₀.signature.input k)
    (ev : (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu).map Sigma.fst = ls),
    occROK k ls hv ℓ ρ tu →
    ∃ x : Tb.Entry, Tb.Represents x (W.fullRowOfL T readers hreaders mat A hsize ρ (occReadExpr k ls hv) ℓ 1 1 tu
      (T.outSelL readers hreaders couponOutL ρ (occReadExpr k ls hv) ℓ tu) eu ev col))
  (code : RT.Perms ↪ Fin d)
  (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOut k g su).letters = RT.signature.output k)
  (couponSel : CouponSelL laws couponOut carries M.isLine)
  (hbankT : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e) (h : RT.Perms) (su sv : SelWord RT)
    (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
    RT.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
    sv = outSel couponOut e ℓ (SelWord.move h su) → InLines Tb.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
  (hleafT : ∀ {u v : List (Fin RT.letters)} (e : SymPlGH.Evaluation.Odd.Record.Expr RT.signature u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms RT.readerCount e) (h : RT.Perms) (su sv : SelWord RT)
    (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
    e.IsLeaf carries → RT.ConsistentNode laws e ℓ → LineExpr M e →
    sv = outSel couponOut e ℓ (SelWord.move h su) →
      Tb.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c))

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons

include couponLetters couponSel hbankT hleafT in
omit [DecidableEq H] in
/-- **The handle of the readers represents the row at the lifts of a block read by the readers** at the label and the
twist `1` (Lemma 14.37), at the full rows at the lifts: at consistent labels agreeing with the
tuple, on an input of the input word, the input letters being lines at every lift, when the output at the lifts of a
layer of readers is the output of its typed image and, at a block reading an occurrence at its output, the condition
of the table of the occurrences read at their output holds at consistent labels of that occurrence. -/
theorem routeRdH_rep (X : CompressedExpansion R₀.signature) (ws : WordProgram)
    (carriesC : Fin R₀.signature.coupons → Bool) (isIslandC : CExpr R₀.signature → Bool) (hA : TwistLaws RT A act)
    (hact : ∀ g, act 1 g = g)
    (hrL : ∀ a, readers a ≤ d) {c : CExpr R₀.signature} (hrb : IsReaderBlock carriesC isIslandC c)
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps)) (ρ : H)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers E.2.2) (y : List (Fin d))
    (hy : Agrees code hrL E.2.2 ℓ ps y)
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ)
    (hlu : ∀ (l : H), ∀ a ∈ E.1, M.isLine (T.lo l a)) (off : ℕ) (τ : (AL).Sel)
    (eu : ((AL).den τ).map Sigma.fst = E.1)
    (ev : (T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ ((AL).den τ)).map Sigma.fst = E.2.1)
    (hgh : ∀ (ls : List (Fin R₀.letters))
      (ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (readsOn (S := R₀.signature) ls)),
      ((AL).den τ).map Sigma.fst = ls →
      T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ (readsOn ls) ℓ' ((AL).den τ))
          (leftLift T.σ ls ρ) =
        outSel couponOut (LiftedLetters.typedImage Im ρ (readsOn ls) (untwisted_readsOn T.σ ls))
          (LiftedLetters.typedLabel Im readers hreaders ρ (readsOn ls) (untwisted_readsOn T.σ ls) ℓ')
          (T.selWord readers hreaders ((AL).den τ) (leftLift T.σ ls ρ)))
    (hok : ∀ (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hv : ls = R₀.signature.output k)
      (ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers (occReadExpr (S := R₀.signature) k ls hv)),
      c = .comp (.occ k) (.select ls) →
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (occReadExpr k ls hv) ℓ' →
        occROK k ls hv ℓ' ρ ((AL).den τ))
    (col : Fin M.blocks) :
    Tb.Represents (routeRdH Tb R₀ d T readers hreaders un hun act P D hunlo hS hcons couponOut carries leaf Im
        couponOutL (fun ρ {_u _v} e ℓ h s tu tv eu ev c => W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h s tu tv
          eu ev c) occROK hrepR code c y off ρ τ col)
      (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ 1 1 ((AL).den τ) _ eu ev col) := by
  unfold routeRdH
  cases c with
  | read a =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact rdHVal_read_rep Tb R₀ T readers hreaders couponOut carries leaf Im couponOutL _ occROK hrepR code W A act
        couponLetters couponSel hbankT hleafT hA hact hrL a ℓ y hy ρ hc (fun l => hlu l a List.mem_cons_self) _ eu ev
        col
  | select ls =>
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact rdHVal_select_rep Tb R₀ T readers hreaders couponOut carries leaf Im couponOutL _ occROK hrepR code W A
        act couponLetters couponSel hbankT hleafT hA hact hrL ls ℓ y hy ρ hc hlu _ eu ev (hgh ls ℓ eu) col
  | comp f g =>
      obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode hrb.2
      simp only [CExpr.expandVars] at hE
      split_ifs at hE with hv
      simp only [Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact rdHVal_occRead_rep Tb R₀ T readers hreaders couponOut carries leaf Im couponOutL _ occROK hrepR code A act
        hact hrL k ls hv ℓ y hy ρ hc _ eu ev (hok k ls hv ℓ rfl hc) col
  | occ _ => exact hrb.elim
  | table _ _ _ => exact hrb.elim
  | identity _ => exact hrb.elim
  | cup _ => exact hrb.elim
  | cap _ => exact hrb.elim
  | tensor _ _ => exact hrb.elim

end Handle

/-! ## The lengths of the inputs of the occurrences and the readers -/

section Lengths

variable {n : ℕ} {S : CouponSignature n}

end Lengths

end SymPlGH.Record.Direct
