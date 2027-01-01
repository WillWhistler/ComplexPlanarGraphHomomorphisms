module

public import SymPlGH.Even.Direct.StateTransport
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalTransportFold

/-!
# The transport through a word read relative to the current, over a record datum

Lemma 14.13 (the transport `β_{X,M}` of a current through a word, letter by letter), Lemma 14.24 (a letter keeps its
position through the travelling argument of a transport; the current moves to the new current), Lemma 14.34 (transports
carry the list `1`), Lemma 14.37 (the transport read at its new current), Lemmas 14.24 and 14.36.

For the transport of a current through a word whose letters are read relative to the current (`transportFoldS`) over a
record datum whose letter transports are natural coupons:

* the transport is forced (`forced_transportFoldS`); it is a line expression exactly when its letters and running
  currents are lines, and the parts of a concatenation inherit this (`lineExpr_transportFoldS_append`);
* when every letter transport keeps the position of its travelling letter and carries the slot of the current to the
  new current (`TransportOutS`), the output selected word of the transport is the input word of the travelling letters
  behind the carried slot of the current (`outSel_transportFoldS`);
* when every letter transport keeps the slot of its travelling letter (`TransportKeepsS`) and keeps the selected parts
  away from its new current, the transport keeps the selected parts away from the running current
  (`keepsSelSkip_transportFoldS`), the transport read keeps the selected parts (`keepsSel_transportReadS`), and its
  output is the slot of its reader at the new current, then the travelling letters (`outSel_transportReadS`,
  `outSel_transportFoldS_drop`);
* the transport through a concatenation has the value of its split (`value_transportFoldS_append'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr castTarget castSource Letter Word
  trW trW_append foldWord foldWord_cons foldWord_append length_foldWord transportLeafS transportFoldS transportReadS
  transportSplitS boundedRead)

section Fold

variable {n : ℕ} {S : CouponSignature n} (lo : ℕ → Letter → Fin n) (cl : ℕ → Fin n) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin S.coupons) (tin : ∀ x M, S.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo M x])

/-- The transported leaf is the coupon of the letter at the transported current, cast to its input.
-/
theorem transportLeafS_eq (x : Letter) (M : ℕ) :
    transportLeafS lo cl tr tp tin tout x M =
      castTarget (tout x M) (castSource (tin x M) (Expr.coupon (S := S) (tp x M))) := rfl

end Fold

/-! ## Over a record datum -/

section Datum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}

/-- A letter transport is forced when its coupon is natural. -/
theorem forced_transportLeafS {x : Letter} {M : ℕ} (hx : R.NaturalCoupon laws (tp x M)) :
    Forced R laws (transportLeafS lo cl tr tp tin tout x M) := by
  rw [transportLeafS_eq, SymPlGH.Record.Direct.forced_castTarget, SymPlGH.Record.Direct.forced_castSource]
  exact hx

/-- **The transport through a word is forced** (Lemma 14.34) when the letter transports at its letters are natural
coupons: the letters of the word satisfy `Q`, at which the letter transports are natural. -/
theorem forced_transportFoldS_of {Q : Letter → Prop} (natural : ∀ x, Q x → ∀ M, R.NaturalCoupon laws (tp x M)) :
    ∀ (X : Word) (M : ℕ), (∀ x ∈ X, Q x) → Forced R laws (transportFoldS lo cl tr tp tin tout X M)
  | [], _, _ => trivial
  | x :: X, M, hX => ⟨⟨trivial, forced_transportFoldS_of natural X M fun y hy => hX y (List.mem_cons_of_mem _ hy)⟩,
      ⟨forced_transportLeafS (natural x (hX x List.mem_cons_self) _), trivial⟩⟩

/-- A transported leaf is a line expression iff `lo N x`, `cl N` and `cl (tr x N)` are lines. -/
theorem lineExpr_transportLeafS {Mo : MoritaLines R laws} (x : Letter) (N : ℕ) :
    LineExpr Mo (transportLeafS lo cl tr tp tin tout x N) ↔
      Mo.isLine (lo N x) ∧ Mo.isLine (cl N) ∧ Mo.isLine (cl (tr x N)) := by
  rw [transportLeafS_eq, lineExpr_castTarget, lineExpr_castSource]
  change (∀ a ∈ R.signature.input (tp x N) ++ R.signature.output (tp x N), Mo.isLine a) ↔ _
  rw [tin, tout]
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  tauto

/-- **The parts of a transport through a concatenation are line expressions** when the whole is. -/
theorem lineExpr_transportFoldS_append {Mo : MoritaLines R laws} (X₂ : Word) (N : ℕ) :
    ∀ X₁ : Word, LineExpr Mo (transportFoldS lo cl tr tp tin tout (X₁ ++ X₂) N) →
      LineExpr Mo (transportFoldS lo cl tr tp tin tout X₂ N) ∧
        LineExpr Mo (transportFoldS lo cl tr tp tin tout X₁ (trW tr X₂ N))
  | [], h => by
      refine ⟨h, ?_⟩
      intro a ha
      rw [List.mem_singleton.mp ha]
      exact (LineExpr.letters h).2 _ List.mem_cons_self
  | x :: X₁, h => by
      obtain ⟨⟨hid, hrest⟩, ⟨hleaf, hid2⟩⟩ := h
      obtain ⟨h2, h1⟩ := lineExpr_transportFoldS_append X₂ N X₁ hrest
      have he : trW tr (X₁ ++ X₂) N = trW tr X₁ (trW tr X₂ N) := trW_append tr X₁ X₂ N
      refine ⟨h2, ⟨⟨?_, h1⟩, ⟨?_, ?_⟩⟩⟩
      · have := hid
        change LineExpr Mo (Expr.id [lo (trW tr (X₁ ++ X₂) N) x]) at this
        rw [he] at this
        exact this
      · have := hleaf
        change LineExpr Mo (transportLeafS lo cl tr tp tin tout x (trW tr (X₁ ++ X₂) N)) at this
        rw [he] at this
        exact this
      · intro a ha
        apply hid2 a
        change a ∈ foldWord lo tr (X₁ ++ X₂) N
        rw [foldWord_append]
        exact List.mem_append_left _ ha

end Datum

/-! ## The transport read at its new current -/

section Read

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

variable (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
  (couponOut k g su).letters = R.signature.output k)

variable (lo : ℕ → Letter → Fin R.letters) (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])

variable (couponOut) in
/-- **At a letter transport the travelling letter keeps its slot** (Lemma 14.24): on a selected word of its input
letters the output selected word is a selected letter at the new current, then the travelling letter at its slot. -/
def TransportKeepsS : Prop :=
  ∀ (x : Letter) (N : ℕ) (g : R.Perms) (s₀ s₁ : Σ a : Fin R.letters, Fin (R.readerCount a)),
    s₀.1 = lo N x → s₁.1 = cl N → ∃ t, couponOut (tp x N) g [s₀, s₁] = [t, s₀]

variable {lo cl tr tp tin tout}

/-- The positions of the second half-step of a transport off its new current: the travelling letter at its slot, then
the rest of the word. -/
theorem posOf_outSel_leafStepS (keeps : TransportKeepsS couponOut lo cl tp) (x : Letter) (X : Word) (N : ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.tensor (transportLeafS lo cl tr tp tin tout x (trW tr X N)) (Expr.id (foldWord lo tr X N))))
    (hc : R.ConsistentNode laws (Expr.tensor (transportLeafS lo cl tr tp tin tout x (trW tr X N))
      (Expr.id (foldWord lo tr X N))) ℓ)
    (su : SelWord R) (hsu : su.letters = lo (trW tr X N) x :: cl (trW tr X N) :: foldWord lo tr X N) (k : ℕ)
    (hk : k ≠ 0) :
    R.posOf (outSel couponOut (Expr.tensor (transportLeafS lo cl tr tp tin tout x (trW tr X N))
      (Expr.id (foldWord lo tr X N))) ℓ su) k = R.posOf su (if k = 1 then 0 else k) := by
  obtain ⟨s₀, s₁, rest, rfl⟩ : ∃ s₀ s₁ rest, su = s₀ :: s₁ :: rest := by
    match su, hsu with
    | [], h => simp [SelWord.letters] at h
    | [_], h => simp [SelWord.letters] at h
    | s₀ :: s₁ :: rest, _ => exact ⟨s₀, s₁, rest, rfl⟩
  simp only [SelWord.letters, List.map_cons, List.cons.injEq] at hsu
  obtain ⟨h₀, h₁, -⟩ := hsu
  obtain ⟨ℓ1, _, hout1, _, _⟩ := castTarget_labels (laws := laws) (couponOut := couponOut) (tout x (trW tr X N))
    (castSource (tin x (trW tr X N)) (Expr.coupon (S := R.signature) (tp x (trW tr X N)))) ℓ.2.1
  obtain ⟨g, _, hout2, _, _⟩ := castSource_labels (laws := laws) (couponOut := couponOut) (tin x (trW tr X N))
    (Expr.coupon (S := R.signature) (tp x (trW tr X N))) ℓ1
  have hid : ℓ.2.2 = 1 := hc.2.1
  obtain ⟨t, ht⟩ := keeps x (trW tr X N) g s₀ s₁ h₀ h₁
  have hleaf : outSel couponOut (transportLeafS lo cl tr tp tin tout x (trW tr X N)) ℓ.2.1 [s₀, s₁] = [t, s₀] :=
    (hout1 [s₀, s₁]).trans ((hout2 [s₀, s₁]).trans ht)
  have hsplit : outSel couponOut (Expr.tensor (transportLeafS lo cl tr tp tin tout x (trW tr X N))
      (Expr.id (foldWord lo tr X N))) ℓ (s₀ :: s₁ :: rest) = t :: s₀ :: rest := by
    change outSel couponOut (transportLeafS lo cl tr tp tin tout x (trW tr X N)) ℓ.2.1
        (SelWord.move (R.topLabel (Expr.id (S := R.signature) (foldWord lo tr X N)) ℓ.2.2) [s₀, s₁]) ++ rest = _
    change outSel couponOut (transportLeafS lo cl tr tp tin tout x (trW tr X N)) ℓ.2.1
        (SelWord.move ℓ.2.2 [s₀, s₁]) ++ rest = _
    rw [hid, SelWord.move_one, hleaf]
    rfl
  rw [hsplit]
  rcases k with _ | _ | k
  · exact absurd rfl hk
  · simp [RecordDatum.posOf]
  · simp [RecordDatum.posOf]

include couponLetters in
/-- **The transport keeps the selected parts away from the running current** (Lemmas 14.24 and 14.36): every
letter transport keeps the slot of its travelling letter and the selected parts away from its new current. -/
theorem keepsSelSkip_transportFoldS (keeps : TransportKeepsS couponOut lo cl tp)
    {bounded : Fin R.signature.coupons → Option ℕ} (skip : CouponSelSkip laws couponOut bounded)
    (hbound : ∀ x N, bounded (tp x N) = some 0) :
    ∀ (X : Word) (N : ℕ), KeepsSelSkip laws couponOut (transportFoldS lo cl tr tp tin tout X N) 0
  | [], N => keepsSelSkip_id_single (cl N)
  | x :: X, N => by
      have ih := keepsSelSkip_transportFoldS keeps skip hbound X N
      have hleaf : KeepsSelSkip laws couponOut (transportLeafS lo cl tr tp tin tout x (trW tr X N)) 0 := by
        rw [transportLeafS_eq, keepsSelSkip_castTarget, keepsSelSkip_castSource]
        exact keepsSelSkip_coupon skip (hbound x _)
      have hf : KeepsSelSkip laws couponOut
          (Expr.tensor (Expr.id [lo (trW tr X N) x]) (transportFoldS lo cl tr tp tin tout X N)) 1 :=
        keepsSelSkip_tensor_right couponLetters (j := 0) (by simp) (keepsSel_id [lo (trW tr X N) x]) ih
      have hg : KeepsSelSkip laws couponOut
          (Expr.tensor (transportLeafS lo cl tr tp tin tout x (trW tr X N)) (Expr.id (foldWord lo tr X N))) 0 :=
        keepsSelSkip_tensor_left couponLetters (by simp) hleaf (keepsSel_id _)
      refine keepsSelSkip_comp couponLetters (by simp) hf hg fun ℓ hc su su' hsu hsu' agree k hk => ?_
      calc _ = R.posOf su (if k = 1 then 0 else k) := posOf_outSel_leafStepS keeps x X N ℓ hc su hsu k hk
        _ = R.posOf su' (if k = 1 then 0 else k) := agree _ (by split_ifs with h1 <;> omega)
        _ = _ := (posOf_outSel_leafStepS keeps x X N ℓ hc su' hsu' k hk).symm

include couponLetters in
/-- **The transport read keeps the selected parts** (Lemmas 14.37 and 14.36): the transport keeps them away from
the running current, and the bounded read at the new current reads its position afresh. -/
theorem keepsSel_transportReadS (keeps : TransportKeepsS couponOut lo cl tp)
    {bounded : Fin R.signature.coupons → Option ℕ} (skip : CouponSelSkip laws couponOut bounded)
    (hbound : ∀ x N, bounded (tp x N) = some 0) (X : Word) (N : ℕ) :
    KeepsSel laws couponOut (transportReadS lo cl tr tp tin tout X N) := by
  refine keepsSel_comp_skip couponLetters (j := 0) (by simp)
    (keepsSelSkip_transportFoldS couponLetters keeps skip hbound X N)
    (keepsSel_tensor couponLetters (keepsSel_boundedRead couponLetters _) (keepsSel_id _))
    fun ℓ hc su su' hsu hsu' agree => ?_
  obtain ⟨s, rest, rfl⟩ : ∃ s rest, su = s :: rest := by
    match su, hsu with
    | [], h => simp [SelWord.letters] at h
    | s :: rest, _ => exact ⟨s, rest, rfl⟩
  obtain ⟨s', rest', rfl⟩ : ∃ s rest, su' = s :: rest := by
    match su', hsu' with
    | [], h => simp [SelWord.letters] at h
    | s :: rest, _ => exact ⟨s, rest, rfl⟩
  have hid : ℓ.2.2 = 1 := hc.2.1
  change R.posOf (outSel couponOut (boundedRead (S := R.signature) (cl (trW tr X N))) ℓ.2.1
      (SelWord.move ℓ.2.2 [s]) ++ rest) =
    R.posOf (outSel couponOut (boundedRead (S := R.signature) (cl (trW tr X N))) ℓ.2.1
      (SelWord.move ℓ.2.2 [s']) ++ rest')
  rw [outSel_boundedRead, outSel_boundedRead]
  funext k
  rcases k with _ | k
  · rfl
  · have := agree (k + 1) (by omega)
    simpa [RecordDatum.posOf] using this

/-- **The output of the transport read** (Lemma 14.37): the new current at the slot of its reader, then the output of
the transport after its current. -/
theorem outSel_transportReadS (X : Word) (N : ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount (transportReadS lo cl tr tp tin tout X N)) (su : SelWord R) :
    outSel couponOut (transportReadS lo cl tr tp tin tout X N) ℓ su =
      ⟨cl (trW tr X N), ℓ.2.2.2.1.2.2.2⟩ ::
        (outSel couponOut (transportFoldS lo cl tr tp tin tout X N) ℓ.2.1 su).drop 1 := by
  change outSel couponOut (boundedRead (S := R.signature) (cl (trW tr X N))) ℓ.2.2.2.1
      (SelWord.move (R.topLabel (Expr.id (S := R.signature) (foldWord lo tr X N)) ℓ.2.2.2.2)
        ((outSel couponOut (transportFoldS lo cl tr tp tin tout X N) ℓ.2.1 su).take 1)) ++
      (outSel couponOut (transportFoldS lo cl tr tp tin tout X N) ℓ.2.1 su).drop 1 = _
  rw [outSel_boundedRead]
  rfl

include couponLetters in
/-- **The forced transport outputs the travelling letters at their positions after its current** (Lemma 14.24), over the
words whose letters satisfy `Q`, through which the transport is forced. -/
theorem outSel_transportFoldS_drop_of {Q : Letter → Prop} (keeps : TransportKeepsS couponOut lo cl tp)
    (hF : ∀ (X : Word) (N : ℕ), (∀ x ∈ X, Q x) → Forced R laws (transportFoldS lo cl tr tp tin tout X N)) :
    ∀ (X : Word) (N : ℕ), (∀ x ∈ X, Q x) →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (transportFoldS lo cl tr tp tin tout X N)),
      R.ConsistentNode laws _ ℓ → ∀ (sx : SelWord R) (m : Σ a : Fin R.letters, Fin (R.readerCount a)),
      sx.letters = foldWord lo tr X N → m.1 = cl N →
      (outSel couponOut (transportFoldS lo cl tr tp tin tout X N) ℓ (sx ++ [m])).drop 1 = sx
  | [], N, _, ℓ, _, sx, m, hx, _ => by
      have : sx = [] := List.map_eq_nil_iff.mp hx
      subst this
      rfl
  | x :: X, N, hXP, ℓ, hc, sx, m, hx, hm => by
      have hXP' : ∀ y ∈ X, Q y := fun y hy => hXP y (List.mem_cons_of_mem _ hy)
      obtain ⟨s₀, sx', rfl⟩ : ∃ s₀ sx', sx = s₀ :: sx' := by
        cases sx with
        | nil => simp [SelWord.letters, foldWord_cons] at hx
        | cons s₀ sx' => exact ⟨s₀, sx', rfl⟩
      simp only [SelWord.letters, List.map_cons, foldWord_cons, List.cons.injEq] at hx
      obtain ⟨hs₀, hx'⟩ := hx
      have htop : R.topLabel (transportFoldS lo cl tr tp tin tout X N) ℓ.2.1.2.2 = 1 :=
        topLabel_forced _ _ (hF X N hXP') hc.1.2.1
      have IH := outSel_transportFoldS_drop_of keeps hF X N hXP' ℓ.2.1.2.2 hc.1.2.1 sx' m hx' hm
      have hlen : (outSel couponOut (transportFoldS lo cl tr tp tin tout X N) ℓ.2.1.2.2 (sx' ++ [m])).letters =
          cl (trW tr X N) :: foldWord lo tr X N := by
        refine letters_outSel couponLetters _ _ _ ?_
        rw [SelWord.letters, List.map_append, hx']
        simp [hm]
      obtain ⟨t', ht'⟩ : ∃ t', outSel couponOut (transportFoldS lo cl tr tp tin tout X N) ℓ.2.1.2.2 (sx' ++ [m]) =
          t' :: sx' ∧ t'.1 = cl (trW tr X N) := by
        match h : outSel couponOut (transportFoldS lo cl tr tp tin tout X N) ℓ.2.1.2.2 (sx' ++ [m]), hlen, IH with
        | [], hl, _ => simp [SelWord.letters] at hl
        | t' :: rest, hl, hI =>
          simp only [List.drop_succ_cons, List.drop_zero] at hI
          simp only [SelWord.letters, List.map_cons, List.cons.injEq] at hl
          exact ⟨t', by rw [hI], hl.1⟩
      obtain ⟨ht, ht1⟩ := ht'
      have hid : ℓ.2.2.2.2 = 1 := hc.2.1.2.1
      obtain ⟨ℓ1, _, hout1, _, _⟩ := castTarget_labels (laws := laws) (couponOut := couponOut) (tout x (trW tr X N))
        (castSource (tin x (trW tr X N)) (Expr.coupon (S := R.signature) (tp x (trW tr X N)))) ℓ.2.2.2.1
      obtain ⟨g, _, hout2, _, _⟩ := castSource_labels (laws := laws) (couponOut := couponOut) (tin x (trW tr X N))
        (Expr.coupon (S := R.signature) (tp x (trW tr X N))) ℓ1
      obtain ⟨t, hkeep⟩ := keeps x (trW tr X N) g s₀ t' hs₀ ht1
      have hleaf : outSel couponOut (transportLeafS lo cl tr tp tin tout x (trW tr X N)) ℓ.2.2.2.1 [s₀, t'] =
          [t, s₀] :=
        (hout1 [s₀, t']).trans ((hout2 [s₀, t']).trans hkeep)
      change (outSel couponOut _ ℓ.2.2 (outSel couponOut (Expr.id [lo (trW tr X N) x]) ℓ.2.1.2.1
          (SelWord.move (R.topLabel (transportFoldS lo cl tr tp tin tout X N) ℓ.2.1.2.2) [s₀]) ++
          outSel couponOut (transportFoldS lo cl tr tp tin tout X N) ℓ.2.1.2.2 (sx' ++ [m]))).drop 1 = _
      rw [htop, SelWord.move_one, ht]
      change (outSel couponOut (transportLeafS lo cl tr tp tin tout x (trW tr X N)) ℓ.2.2.2.1
          (SelWord.move ℓ.2.2.2.2 [s₀, t']) ++ sx').drop 1 = _
      rw [hid, SelWord.move_one, hleaf]
      rfl

end Read

end SymPlGH.Evaluation.Odd.Record
