module

public import SymPlGH.Even.Direct.Lifted.LiftedTableTyped
public import SymPlGH.Even.Direct.Table.TableFlowKinds
/-!
# The table rule at the lifts at a transport natural at the letters of its word

Lemmas 14.34 and 14.37, read at the lifts (Lemma 14.24).

As `flowAtL_liftTab_transport`, when the letter transports are natural only at the letters of the travelling word (the
letters of `Q`): the transport through the word is then forced (`forced_transportFoldS_of`), so the transport read
relative to its current reads one slot, a consistent labelling reads any slot of the new current
(`exists_transportReadS_labels_of`), and its output is the new current at that slot before the travelling letters at
their positions (`posOf_outSel_transportReadS_of`, from `outSel_transportFoldS_drop_of`). So a table whose entry has
such a typed image carries its input at a right lift at the turn tuple `[j]` (`flowAtL_liftTab_transport_of`).
Through any reading of the members, the travelling letters of a transport keep their positions when they are read
from the lift after the new current in the target and from the lift of the source, which agree when the old current
has permutation one (`posOf_den_transportSegs`, `lift_after_newCurrent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section ReadSQ

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)
  {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin R.signature.coupons}
  {tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {Q : Letter → Prop} (natural : ∀ x, Q x → ∀ M, R.NaturalCoupon laws (tp x M))
  (keeps : TransportKeepsS couponOut lo cl tp)

include natural in
/-- **The transport read relative to its current, natural at the letters of its word, has one reader slot.** -/
theorem length_readSlots_transportReadS_of (Y : Word) (N : ℕ) (hY : ∀ x ∈ Y, Q x) :
    (readSlots (transportReadS lo cl tr tp tin tout Y N)).length = 1 := by
  have hF := forced_transportFoldS_of (laws := laws) (lo := lo) (cl := cl) (tr := tr) (tin := tin) (tout := tout)
    natural Y N hY
  simp [transportReadS, boundedRead, readSlots, readSlots_forced _ hF]

omit natural in
/-- Expressions equal across equalities of their words have reader slots of one length. -/
theorem length_readSlots_of_heq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {e : OExpr R.signature u v} {e' : OExpr R.signature u' v'} (h : HEq e e') :
    (readSlots e).length = (readSlots e').length := by
  subst hu hv
  obtain rfl := eq_of_heq h
  rfl

include natural in
/-- **The value of a labelling of the transport read relative to its current at its reader slot**, natural at the
letters of its word, is the label of its bounded read. -/
theorem readVals_transportReadS_single_of (Y : Word) (N : ℕ) (hY : ∀ x ∈ Y, Q x)
    (ℓ : Expr.Labels R.Perms R.readerCount (transportReadS lo cl tr tp tin tout Y N)) :
    readVals (transportReadS lo cl tr tp tin tout Y N) ℓ = [ℓ.2.2.2.1.2.2.2.val] := by
  have hF := forced_transportFoldS_of (laws := laws) (lo := lo) (cl := cl) (tr := tr) (tin := tin) (tout := tout)
    natural Y N hY
  have e1 : readVals (transportReadS lo cl tr tp tin tout Y N) ℓ =
      readVals (transportFoldS lo cl tr tp tin tout Y N) ℓ.2.1 ++ [ℓ.2.2.2.1.2.2.2.val] := rfl
  rw [e1, readVals_forced _ hF ℓ.2.1, List.nil_append]

include natural in
/-- **A consistent labelling of the transport read relative to its current reads any slot of the new current**,
natural at the letters of its word. -/
theorem exists_transportReadS_labels_of (Y : Word) (N : ℕ) (hY : ∀ x ∈ Y, Q x)
    (i : Fin (R.readerCount (cl (trW tr Y N)))) :
    ∃ ℓ : Expr.Labels R.Perms R.readerCount (transportReadS lo cl tr tp tin tout Y N),
      R.ConsistentNode laws (transportReadS lo cl tr tp tin tout Y N) ℓ ∧ ℓ.2.2.2.1.2.2.2 = i := by
  have hF := forced_transportFoldS_of (laws := laws) (lo := lo) (cl := cl) (tr := tr) (tin := tin) (tout := tout)
    natural Y N hY
  obtain ⟨ℓf, hcf⟩ := exists_consistent_forced _ hF
  have htop : R.topLabel (transportFoldS lo cl tr tp tin tout Y N) ℓf = 1 := topLabel_forced _ ℓf hF hcf
  refine ⟨((1 : R.Perms), ℓf, ((1 : R.Perms), ((1 : R.Perms), (1 : R.Perms), ((1 : R.Perms), i)), (1 : R.Perms))),
    ⟨hcf, ⟨⟨rfl, rfl, (mul_one _).symm⟩, rfl, (mul_one _).symm⟩, ?_⟩, rfl⟩
  change (1 : R.Perms) = 1 * R.topLabel (transportFoldS lo cl tr tp tin tout Y N) ℓf
  rw [htop, mul_one]

include couponLetters natural keeps in
/-- **The positions at the output of the transport read relative to its current**, natural at the letters of its
word, at a consistent labelling reading `[j]`, on a selected word of its input letters: `j`, then the positions of the
travelling letters at the input. -/
theorem posOf_outSel_transportReadS_of (Y : Word) (N : ℕ) (hY : ∀ x ∈ Y, Q x) {d : ℕ} (j : Fin d)
    (ℓ : Expr.Labels R.Perms R.readerCount (transportReadS lo cl tr tp tin tout Y N))
    (hc : R.ConsistentNode laws (transportReadS lo cl tr tp tin tout Y N) ℓ)
    (hv : readVals (transportReadS lo cl tr tp tin tout Y N) ℓ = [j].map Fin.val) (z : SelWord R)
    (hz : z.letters = foldWord lo tr Y N ++ [cl N]) :
    R.posOf (outSel couponOut (transportReadS lo cl tr tp tin tout Y N) ℓ z) 0 = j.val ∧
      ∀ i < (foldWord lo tr Y N).length,
        R.posOf (outSel couponOut (transportReadS lo cl tr tp tin tout Y N) ℓ z) (i + 1) = R.posOf z i := by
  have hzl : z.length = (foldWord lo tr Y N).length + 1 := by
    have := congrArg List.length hz
    simpa [SelWord.letters] using this
  have hsplit : z = z.take (foldWord lo tr Y N).length ++ [z[(foldWord lo tr Y N).length]'(by omega)] := by
    conv_lhs => rw [← List.take_append_drop (foldWord lo tr Y N).length z]
    congr 1
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  have hsx : SelWord.letters (z.take (foldWord lo tr Y N).length) = foldWord lo tr Y N := by
    rw [SelWord.letters_take, hz, List.take_left' rfl]
  have hm : (z[(foldWord lo tr Y N).length]'(by omega)).1 = cl N := by
    have h1 := congrArg (fun w => w[(foldWord lo tr Y N).length]?) hz
    simp only [SelWord.letters, List.getElem?_map, List.getElem?_eq_getElem (show
      (foldWord lo tr Y N).length < z.length by omega), Option.map_some,
      List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h1
    exact h1
  have hd := outSel_transportFoldS_drop_of (Q := Q) couponLetters keeps
    (fun X' N' hX' => forced_transportFoldS_of (lo := lo) (cl := cl) (tr := tr) (tin := tin) (tout := tout)
      natural X' N' hX') Y N hY ℓ.2.1 hc.1 _ _ hsx hm
  rw [← hsplit] at hd
  rw [outSel_transportReadS, hd]
  have hj : (ℓ.2.2.2.1.2.2.2 : ℕ) = j.val := by
    rw [readVals_transportReadS_single_of natural Y N hY ℓ] at hv
    simpa using hv
  refine ⟨by simp [RecordDatum.posOf, hj], fun i hi => ?_⟩
  have e1 : R.posOf (⟨cl (trW tr Y N), ℓ.2.2.2.1.2.2.2⟩ :: z.take (foldWord lo tr Y N).length) (i + 1) =
      R.posOf (z.take (foldWord lo tr Y N).length) i := by
    simp [RecordDatum.posOf]
  rw [e1]
  simp [RecordDatum.posOf, hi]

end ReadSQ

section TableTransportQ

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (act : H → RT.Perms → RT.Perms) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (isStrip : ℕ → Bool)
  (couponOutT : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carriesT : Fin RT.signature.coupons → Bool)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R₀.signature.coupons → Bool) (inProgram outP : CExpr R₀.signature → H) (sm : Fin R₀.letters → Bool)
  (hco : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    couponOutT (I.coupon ρ k) g (T.selWord R₀.readerCount hreaders tu (leftLift T.σ (R₀.signature.input k) ρ)) =
      T.selWord R₀.readerCount hreaders (couponOutL ρ k g tu) (leftLift T.σ (R₀.signature.output k) ρ))
  (couponLettersL : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)
  (couponLettersT : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOutT k g su).letters = RT.signature.output k)
  {lo : ℕ → Letter → Fin RT.letters} {cl : ℕ → Fin RT.letters} {tr : Letter → ℕ → ℕ}
  {tp : Letter → ℕ → Fin RT.signature.coupons}
  {tin : ∀ x M, RT.signature.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), lo M x]}
  {Q : Letter → Prop} (natural : ∀ x, Q x → ∀ M, RT.NaturalCoupon laws (tp x M))
  (keeps : TransportKeepsS couponOutT lo cl tp) (hcarT : ∀ x M, carriesT (tp x M) = false)

include hco couponLettersL couponLettersT natural keeps hcarT in
/-- **A table whose entry has the transport read relative to its current as typed image carries its input at a right
lift** (Lemmas 14.24, 14.34 and 14.37), as `flowAtL_liftTab_transport`, its letter transports natural at
the letters of the travelling word. -/
theorem flowAtL_liftTab_transport_of (l : ℕ) (s t : ℕ × Bool) (hst : isStrip l = false)
    {e : OExpr R₀.signature ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf)}
    (he : X.table l (portWordAt ws s) (portWordAt ws t) = some e) (hU : Expr.Untwisted T.σ e) (ρ : H)
    (yt : List (Fin d)) (j : Fin d) (Aw Bw : SelWord RT) (Y : Word) (N : ℕ) (hY : Y ≠ []) (hYQ : ∀ x ∈ Y, Q x)
    (huT : T.word ((portWordAt ws s).map X.letterOf) (leftLift T.σ ((portWordAt ws s).map X.letterOf) ρ) =
      foldWord lo tr Y N ++ [cl N])
    (hvT : T.word ((portWordAt ws t).map X.letterOf) (leftLift T.σ ((portWordAt ws t).map X.letterOf) ρ) =
      cl (trW tr Y N) :: foldWord lo tr Y N)
    (hT : HEq (LiftedLetters.typedImage I ρ e hU) (transportReadS lo cl tr tp tin tout Y N))
    (hj : j.val < RT.readerCount (cl (trW tr Y N)))
    (w : List (Fin R₀.letters)) (c c' : Fin R₀.letters) (hu : (portWordAt ws s).map X.letterOf = w ++ [c])
    (hv : (portWordAt ws t).map X.letterOf = c' :: w)
    (hBl : Bw.length = (portWordAt ws t).length)
    (hB0 : sm c' = false → RT.posOf Bw 0 = j.val)
    (hBi : ∀ i a, w[i]? = some a → sm a = false → RT.posOf Bw (i + 1) = RT.posOf Aw i) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries
      (T.liftTabC I laws hreaders X ws isStrip couponOutT carriesT) (T.liftTabF I laws hreaders X ws couponOutL) sm ρ
      (.table l s t) yt [j] ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf) Aw Bw := by
  have key : ∀ {u' v' : List (Fin RT.letters)}, u' = foldWord lo tr Y N ++ [cl N] →
      v' = cl (trW tr Y N) :: foldWord lo tr Y N → ∀ e' : OExpr RT.signature u' v',
      HEq e' (transportReadS lo cl tr tp tin tout Y N) →
      (∃ ℓT, RT.ConsistentNode laws e' ℓT ∧ readVals e' ℓT = [j].map Fin.val) ∧
      (∀ ℓT (z : SelWord RT), ExprCompat laws couponOutT carriesT e' ℓT z) ∧
      ∀ ℓT, RT.ConsistentNode laws e' ℓT → readVals e' ℓT = [j].map Fin.val → ∀ z : SelWord RT, z.letters = u' →
        RT.posOf (outSel couponOutT e' ℓT z) 0 = j.val ∧
          ∀ i < (foldWord lo tr Y N).length, RT.posOf (outSel couponOutT e' ℓT z) (i + 1) = RT.posOf z i := by
    intro u' v' hu' hv' e' h'
    subst hu' hv'
    obtain rfl := eq_of_heq h'
    obtain ⟨ℓ, hc, hi⟩ := exists_transportReadS_labels_of (laws := laws) (lo := lo) (tin := tin) (tout := tout)
      natural Y N hYQ ⟨j.val, hj⟩
    exact ⟨⟨ℓ, hc, by rw [readVals_transportReadS_single_of natural Y N hYQ ℓ, hi]; rfl⟩,
      fun ℓT z => exprCompat_transportReadS carriesT hcarT Y N hY ℓT z,
      fun ℓT hc hv z hz => posOf_outSel_transportReadS_of couponLettersT natural keeps Y N hYQ j ℓT hc hv z hz⟩
  obtain ⟨hlab, hC, hP⟩ := key huT hvT _ hT
  have hwl : w.length = (foldWord lo tr Y N).length := by
    have h1 := congrArg List.length hvT
    have h2 := congrArg List.length hv
    simp only [LiftedLetters.length_word, List.length_map, List.length_cons] at h1 h2
    omega
  refine flowAtL_liftTab_of_typedOut T I laws hreaders act code X ws isStrip couponOutT carriesT couponOutL letterCup
    carries inProgram outP sm hco couponLettersL l s t hst he hU ρ yt [j] Aw Bw hlab (fun ℓT _ _ σ _ => hC ℓT _) hBl
    fun ℓT hc hv' σ hσ i a hi hs => ?_
  have hz := T.letters_selWord R₀.readerCount hreaders σ
    (leftLift T.σ ((portWordAt ws s).map X.letterOf) ρ) hσ.1
  obtain ⟨h0, hS⟩ := hP ℓT hc hv' _ hz
  rw [hv] at hi
  cases i with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [h0, hB0 hs]
  | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have hiw : i < w.length := (List.getElem?_eq_some_iff.mp hi).1
      rw [hS i (by omega), T.posOf_selWord R₀.readerCount hreaders, hBi i a hi hs]
      have hui : ((portWordAt ws s).map X.letterOf)[i]? = some a := by
        rw [hu, List.getElem?_append_left hiw]
        exact hi
      exact hσ.2.2 i a hui hs

end TableTransportQ

end SymPlGH.Record.Direct

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section TransportSegs

/-- **The lift after a new current is the lift of the source of its transport** when the old current has permutation
one: the target `a w` from its left lift, after the letter `a`, and the source `w b` from its left lift. -/
theorem lift_after_newCurrent {n : ℕ} {G : Type} [Group G] (σ : Fin n → G) (a b : Fin n) (w : List (Fin n))
    (hb : σ b = 1) (ρ : G) : wordPerm σ [a] * leftLift σ (a :: w) ρ = leftLift σ (w ++ [b]) ρ := by
  simp [leftLift, wordPerm_append, hb, mul_assoc]

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} (mr : MemberReading R₀ RT) (P : DecoProgram)
  (ev : AccTerm → mr.M)

/-- **The travelling letters of a transport keep their positions through a reading** (Lemma 14.34): the target segments
are the new current then the travelling segments, the source segments the travelling segments then the old current,
all of one letter; the travelling segments of the target are read from the lift after the new current, those of the
source from the lift of the source, which agree, and their members have the same values. -/
theorem posOf_den_transportSegs (ν μ : ℕ × Bool × Bool × ℕ) (Xs : List (ℕ × Bool × Bool × ℕ))
    (mem : ℕ × Bool × Bool × ℕ → AccTerm) (ms : List AccTerm)
    (hone : ∀ s ∈ ν :: (Xs ++ [μ]), P.len s.1 = 1)
    (hms : ms.map ev = ((Xs ++ [μ]).map mem).map ev) (lt ls : mr.Lift)
    (hl : mr.after lt (((decoWordAt P ν.1 ν.2.1).map Prod.fst).map mr.lo) = ls) :
    ∀ i < Xs.length, RT.posOf (mr.den P lt ((segSel (R := R₀) (ν :: Xs) ((ν :: Xs).map mem)).map ev)) (i + 1) =
      RT.posOf (mr.den P ls ((segSel (R := R₀) (Xs ++ [μ]) ms).map ev)) i := by
  intro i hi
  have hlen : ms.length = (Xs ++ [μ]).length := by
    have := congrArg List.length hms
    simpa using this
  have hoT : ∀ s ∈ ν :: Xs, P.len s.1 = 1 := fun s hs => hone s (by
    rcases List.mem_cons.mp hs with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have hoS : ∀ s ∈ Xs ++ [μ], P.len s.1 = 1 := fun s hs => hone s (List.mem_cons_of_mem _ hs)
  rw [mr.posOf_den_segSel_of_single P ev lt (ν :: Xs) _ hoT (by simp) (by simpa using hi),
    mr.posOf_den_segSel_of_single P ev ls (Xs ++ [μ]) ms hoS hlen.symm (by simp; omega)]
  have hev : ev (ms.getD i .one) = ev (((ν :: Xs).map mem).getD (i + 1) .one) := by
    have h := congrArg (fun w => w.getD i (ev .one)) hms
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at h
    rw [List.getElem?_eq_getElem (show i < ms.length by rw [hlen]; simp; omega),
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at h
    simp only [Option.map_some, Option.getD_some] at h
    rw [List.getD_eq_getElem _ _ (show i < ms.length by rw [hlen]; simp; omega), h]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hseg : (ν :: Xs).getD (i + 1) default = (Xs ++ [μ]).getD i default := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  have htake : segDecoWord P ((ν :: Xs).take (i + 1)) = decoWordAt P ν.1 ν.2.1 ++ segDecoWord P (Xs.take i) := by
    rw [List.take_succ_cons, segDecoWord_cons]
  have htake' : (Xs ++ [μ]).take i = Xs.take i := List.take_append_of_le_length hi.le
  rw [hev, hseg, htake, htake', List.map_append, List.map_append, mr.after_append, hl]

end TransportSegs

end SymPlGH.Record.Direct
