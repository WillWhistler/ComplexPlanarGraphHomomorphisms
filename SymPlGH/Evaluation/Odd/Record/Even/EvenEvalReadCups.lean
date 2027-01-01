module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadCupSplit
public import SymPlGH.Even.Direct.ReadCap
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalTransport
public import SymPlGH.Even.Direct.Compile.CompileCupNatural

/-!
# The genuine cups of words read at their output, node by node

Lemma 14.23 (Lemma 14.37: genuine cups and caps carry no positions; they are
read at their output), Lemma 14.37.

The read cup of a word `w` is its genuine cup followed by a layer of readers on `w wᵛ` (`readCup`). At a
concatenation `x y` it has the value at the unit of the read cup of `x` followed by the read cup of `y`
inserted between `x` and `xᵛ` (`readCupSplit`, `unitOf_readCup_append`), at the same slots: the slots of `x`
and of `xᵛ` are those of the outer layer, the slots of `y yᵛ` those of the inner one. Its full row is
therefore the composite step of the rows of the read cup of `x`, of the identities of `x` and `xᵛ` and of
the read cup of `y` (`readCupStep`, `readCupStep_rep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n)
  (letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)])

/-- **The read cup of a concatenation, split at the concatenation**: the read cup of `x`, then the read cup
of `y` inserted between `x` and `xᵛ`. -/
def readCupSplit (x y : Word) : OExpr S [] (((x ++ y) ++ WordNode.dualWord (x ++ y)).map lo) :=
  castTarget (wordCupSplit_target lo x y)
    (SymPlGH.Evaluation.Odd.Record.Expr.comp (readCup lo letterCup x)
      (castSource (wordCupSplit_source lo x)
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (x.map lo))
            (readCup lo letterCup y))
          (SymPlGH.Evaluation.Odd.Record.Expr.id ((WordNode.dualWord x).map lo)))))

end SymPlGH.Record.Direct

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced OExpr castTarget castSource Letter Word
  readsOn readsPos wordCup wordCupSplit wordCupSplit_target wordCupSplit_source readCup readCupSplit dualLetter
  cupRep)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Facts

variable (lo : Letter → Fin R.letters) (letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)])

/-- The genuine cup of a word is forced when those of its letters are. -/
theorem forced_wordCup_of (hF : ∀ a, Forced R laws (letterCup a)) :
    ∀ w : Word, Forced R laws (wordCup lo letterCup w)
  | [] => trivial
  | a :: w => by
    rw [SymPlGH.Record.Direct.wordCup, SymPlGH.Record.Direct.forced_castTarget]
    exact ⟨hF a, ⟨trivial, forced_wordCup_of hF w⟩, trivial⟩

/-- Line expressions are invariant under casting the target. -/
theorem lineExpr_castTarget' {u v v' : List (Fin R.letters)} (h : v = v') (e : OExpr R.signature u v) :
    LineExpr M (castTarget h e) ↔ LineExpr M e := by
  subst h; rfl

/-- Line expressions are invariant under casting the source. -/
theorem lineExpr_castSource' {u u' v : List (Fin R.letters)} (h : u = u') (e : OExpr R.signature u v) :
    LineExpr M (castSource h e) ↔ LineExpr M e := by
  subst h; rfl

/-- **The genuine cup of a word is a line expression** exactly when the cups of its letters are. -/
theorem lineExpr_wordCup : ∀ w : Word, LineExpr M (wordCup lo letterCup w) ↔ ∀ a ∈ w, LineExpr M (letterCup a)
  | [] => by simp [SymPlGH.Record.Direct.wordCup, LineExpr]
  | a :: w => by
    rw [SymPlGH.Record.Direct.wordCup, lineExpr_castTarget']
    change (LineExpr M (letterCup a) ∧ ((∀ b ∈ [lo a], M.isLine b) ∧ LineExpr M (wordCup lo letterCup w)) ∧
      ∀ b ∈ [lo (dualLetter a)], M.isLine b) ↔ _
    rw [lineExpr_wordCup w]
    constructor
    · rintro ⟨ha, ⟨_, hw⟩, _⟩ b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hw b hb
    · intro h
      have ha := h a List.mem_cons_self
      have hl := (LineExpr.letters ha).2
      refine ⟨ha, ⟨fun b hb => hl b (by simp at hb; simp [hb]), fun b hb => h b (List.mem_cons_of_mem _ hb)⟩,
        fun b hb => hl b (by simp at hb; simp [hb])⟩

/-- The readers on a word of lines form a line expression. -/
theorem lineExpr_readsOn :
    ∀ ls : List (Fin R.letters), LineExpr M (readsOn (S := R.signature) ls) ↔ ∀ a ∈ ls, M.isLine a
  | [] => by simp [readsOn, LineExpr]
  | a :: ls => by
    change (M.isLine a ∧ LineExpr M (readsOn (S := R.signature) ls)) ↔ _
    rw [lineExpr_readsOn ls]
    simp

/-- **The read cup of a word is a line expression** exactly when the cups of its letters are. -/
theorem lineExpr_readCup (w : Word) : LineExpr M (readCup lo letterCup w) ↔ ∀ a ∈ w, LineExpr M (letterCup a) := by
  change (LineExpr M (wordCup lo letterCup w) ∧ LineExpr M (readsOn (S := R.signature) _)) ↔ _
  rw [lineExpr_wordCup, lineExpr_readsOn]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun b hb => ?_⟩
    have hl := (LineExpr.letters (lineExpr_wordCup lo letterCup w |>.mpr h)).2
    exact hl b hb

variable (hF : ∀ a, Forced R laws (letterCup a))

/-- **The labels of a read cup at the slots of a selected word**: the forced labelling of the cup and the
reader labels at the slots. -/
def readCupLabels (w : Word) (s : SelWord R) (hs : SelWord.letters s = (w ++ WordNode.dualWord w).map lo) :
    Expr.Labels R.Perms R.readerCount (readCup lo letterCup w) :=
  ((1 : R.Perms), (exists_consistent_forced (laws := laws) _ (forced_wordCup_of lo letterCup hF w)).choose,
    RecordDatum.readsLabelsOf _ s hs)

/-- The read cup labels of a word are consistent. -/
theorem consistent_readCupLabels (w : Word) (s : SelWord R)
    (hs : SelWord.letters s = (w ++ WordNode.dualWord w).map lo) :
    R.ConsistentNode laws (readCup lo letterCup w) (readCupLabels lo letterCup hF w s hs) := by
  have hcup := (exists_consistent_forced (laws := laws) _ (forced_wordCup_of lo letterCup hF w)).choose_spec
  have hr := RecordDatum.consistent_readsLabelsOf (laws := laws) _ s hs
  refine ⟨hcup, hr, ?_⟩
  change (1 : R.Perms) = R.topLabel (readsOn (S := R.signature) _) (RecordDatum.readsLabelsOf _ s hs) *
    R.topLabel (wordCup lo letterCup w)
      (exists_consistent_forced (laws := laws) _ (forced_wordCup_of lo letterCup hF w)).choose
  rw [SymPlGH.Record.Direct.readsOn_topLabel _ _ hr, topLabel_forced _ _ (forced_wordCup_of lo letterCup hF w) hcup,
    one_mul]

include hF in
/-- A consistent read cup has top label `1`. -/
theorem topLabel_readCup (w : Word) (ℓ : Expr.Labels R.Perms R.readerCount (readCup lo letterCup w))
    (hc : R.ConsistentNode laws (readCup lo letterCup w) ℓ) : R.topLabel (readCup lo letterCup w) ℓ = 1 := by
  change ℓ.1 = 1
  rw [hc.2.2, SymPlGH.Record.Direct.readsOn_topLabel _ _ hc.2.1,
    topLabel_forced _ _ (forced_wordCup_of lo letterCup hF w) hc.1, one_mul]

variable {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- The output selection of the read cup labels. -/
theorem outSel_readCupLabels
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (w : Word) (s : SelWord R) (hs : SelWord.letters s = (w ++ WordNode.dualWord w).map lo) (su : SelWord R)
    (hsu : SelWord.letters su = []) :
    outSel couponOut (readCup lo letterCup w) (readCupLabels lo letterCup hF w s hs) su = s :=
  RecordDatum.outSel_readsLabelsOf couponOut _ s hs _
    (letters_outSel couponLetters (wordCup lo letterCup w) _ su hsu)

/-- **A read cup keeps the selected parts** (its reader layer absorbs its selection). -/
theorem keepsSel_readCup
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k) (w : Word) :
    KeepsSel laws couponOut (readCup lo letterCup w) :=
  keepsSel_comp_reads couponLetters _ _ (isReads_readsOn _)

end Facts

/-! ## The split step -/

/-- A three-part concatenation splits back into its parts. -/
theorem take_drop_split3 {α : Type} (A B C : List α) :
    ((A ++ B) ++ C).take A.length = A ∧ (((A ++ B) ++ C).drop A.length).take B.length = B ∧
      ((A ++ B) ++ C).drop (A.length + B.length) = C := by
  refine ⟨by simp, by simp, by simp [← List.drop_drop]⟩

/-- The position concatenation is associative. -/
theorem appendPos_reassoc (u v : List (Fin R.letters)) (p q r : ℕ → ℕ) :
    R.appendPos (u ++ v) (R.appendPos u p q) r =
      R.appendPos (u ++ v) (R.appendPos u (R.appendPos u p r) q) (fun k => R.appendPos u p r (k + u.length)) := by
  funext k
  simp only [RecordDatum.appendPos, List.length_append]
  by_cases h1 : k < u.length
  · simp [h1, show k < u.length + v.length by omega]
  · by_cases h2 : k < u.length + v.length
    · simp [h1, h2]
    · simp only [h2, ↓reduceIte, show ¬ (k - (u.length + v.length) + u.length < u.length) by omega]
      congr 1
      omega

/-- A letter of the image of the dual word of `x` is the image of the dual of a letter of `x`. -/
theorem mem_dualWord_map (lo : Letter → Fin R.letters) (x : Word) (b : Fin R.letters)
    (hb : b ∈ (WordNode.dualWord x).map lo) : ∃ a ∈ x, b = lo (dualLetter a) := by
  simp only [WordNode.dualWord, List.map_map, List.mem_map, List.mem_reverse] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact ⟨a, ha, rfl⟩

section Step

variable (lo : Letter → Fin R.letters) (letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)])
  (A : SelAlg R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)

/-- **An entry function represents the read cup of a word** at every consistent labelling, every twist and
every representation of the slots of its reader layer. -/
def ReadCupRep (F : R.Perms → A.Sel → Fin M.blocks → T.Entry) (W : WordLines M) (w : Word) : Prop :=
  LineExpr M (readCup lo letterCup w) → ∀ (ℓ : Expr.Labels R.Perms R.readerCount (readCup lo letterCup w))
    (h h' : R.Perms), R.ConsistentNode laws (readCup lo letterCup w) ℓ → h' = h → ∀ (τ : A.Sel),
    A.den τ = outSel couponOut (readCup lo letterCup w) ℓ [] → ∀ (su : SelWord R) (eu : su.letters = [])
    (sv : SelWord R) (ev : sv.letters = (w ++ WordNode.dualWord w).map lo) (col : Fin M.blocks),
    sv = outSel couponOut (readCup lo letterCup w) ℓ (SelWord.move h' su) →
    T.Represents (F h τ col) (W.fullRowOf hsize (readCup lo letterCup w) ℓ h' su sv eu ev col)

/-- The representation of a read cup is invariant under an equality of words. -/
theorem ReadCupRep.congr {F : R.Perms → A.Sel → Fin M.blocks → T.Entry} {W : WordLines M} {w w' : Word}
    (hw : w = w') (h : ReadCupRep (laws := laws) (hsize := hsize) lo letterCup A T couponOut F W w') :
    ReadCupRep (laws := laws) (hsize := hsize) lo letterCup A T couponOut F W w := by
  subst hw; exact h

/-- **The entry of the read cup of a concatenation** `x y` (`|x| = nx`, `|y| = ny`) at the slots `τ` of
`x y yᵛ xᵛ`: the composite step of the read cup of `x` at the slots of `x xᵛ`, and of the identities of
`x` and `xᵛ` beside the read cup of `y` at the slots of `y yᵛ`. -/
def readCupStep (nx ny : ℕ) (FX FY idx idxv : R.Perms → A.Sel → Fin M.blocks → T.Entry) (h : R.Perms) (τ : A.Sel)
    (col : Fin M.blocks) : T.Entry :=
  T.compE (FX h (A.cat (A.take nx τ) (A.drop (nx + (ny + ny)) τ)) col)
    (fun c' => T.tensE
      (fun c₁ => T.tensE (fun c₂ => idx 1 (A.take nx (A.cat (A.take nx τ) (A.drop (nx + (ny + ny)) τ))) c₂)
        (FY 1 (A.take (ny + ny) (A.drop nx τ)) c₁))
      (idxv 1 (A.drop nx (A.cat (A.take nx τ) (A.drop (nx + (ny + ny)) τ))) c'))

variable {lo letterCup A T couponOut}

/-- **The split step represents the read cup of a concatenation** (Section 14). -/
theorem readCupStep_rep (W : WordLines M)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (hF : ∀ a, Forced R laws (letterCup a))
    (cups : ∀ a, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (letterCup a) (cupRep 1))
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (x y : Word) {FX FY idx idxv : R.Perms → A.Sel → Fin M.blocks → T.Entry}
    (hFX : ReadCupRep (laws := laws) (hsize := hsize) lo letterCup A T couponOut FX W x)
    (hFY : ReadCupRep (laws := laws) (hsize := hsize) lo letterCup A T couponOut FY W y)
    (hidx : IdRep A T idx W (x.map lo)) (hidxv : IdRep A T idxv W ((WordNode.dualWord x).map lo)) :
    ReadCupRep (laws := laws) (hsize := hsize) lo letterCup A T couponOut
      (readCupStep A T x.length y.length FX FY idx idxv) W (x ++ y) := by
  intro hl ℓ h h' hc hh τ hτ su eu sv ev col hsv
  subst h'
  have hsu : su = [] := List.map_eq_nil_iff.mp eu
  subst hsu
  have hL := wordCupSplit_target lo x y
  -- the slot word and its three parts
  obtain ⟨s, hsdef⟩ : ∃ s, s = outSel couponOut (readCup lo letterCup (x ++ y)) ℓ [] := ⟨_, rfl⟩
  have hsl : SelWord.letters s = (x.map lo ++ (y ++ WordNode.dualWord y).map lo) ++ (WordNode.dualWord x).map lo := by
    rw [hsdef, letters_outSel couponLetters _ ℓ [] rfl, hL]
  have lx : (x.map lo).length = x.length := List.length_map _
  have ly : ((y ++ WordNode.dualWord y).map lo).length = y.length + y.length := by
    simp [SymPlGH.Record.Direct.length_dualWord]
  obtain ⟨t1, t2, t3⟩ := take_drop_split3 (x.map lo) ((y ++ WordNode.dualWord y).map lo) ((WordNode.dualWord x).map lo)
  rw [lx] at t1
  rw [lx, ly] at t2 t3
  have hsx : SelWord.letters (s.take x.length) = x.map lo := by rw [SelWord.letters_take, hsl, t1]
  have hsy : SelWord.letters ((s.drop x.length).take (y.length + y.length)) = (y ++ WordNode.dualWord y).map lo := by
    rw [SelWord.letters_take, SelWord.letters_drop, hsl, t2]
  have hsxv : SelWord.letters (s.drop (x.length + (y.length + y.length))) = (WordNode.dualWord x).map lo := by
    rw [SelWord.letters_drop, hsl, t3]
  have hsplit : s = (s.take x.length ++ (s.drop x.length).take (y.length + y.length)) ++
      s.drop (x.length + (y.length + y.length)) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hsxx : SelWord.letters (s.take x.length ++ s.drop (x.length + (y.length + y.length))) =
      (x ++ WordNode.dualWord x).map lo := by
    rw [SelWord.letters_append, hsx, hsxv, List.map_append]
  have lsx : (s.take x.length).length = x.length := by
    rw [← List.length_map (f := Sigma.fst), ← SelWord.letters, hsx, lx]
  -- the labels of the split
  have hlc := (lineExpr_readCup lo letterCup (x ++ y)).mp hl
  have hlx : LineExpr M (readCup lo letterCup x) :=
    (lineExpr_readCup lo letterCup x).mpr fun a ha => hlc a (List.mem_append_left _ ha)
  have hly : LineExpr M (readCup lo letterCup y) :=
    (lineExpr_readCup lo letterCup y).mpr fun a ha => hlc a (List.mem_append_right _ ha)
  have linx : ∀ b ∈ x.map lo, M.isLine b := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact (LineExpr.letters (hlc a (List.mem_append_left _ ha))).2 _ (by simp)
  have linxv : ∀ b ∈ (WordNode.dualWord x).map lo, M.isLine b := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_dualWord_map lo x b hb
    exact (LineExpr.letters (hlc a (List.mem_append_left _ ha))).2 _ (by simp)
  let ℓx := readCupLabels (laws := laws) lo letterCup hF x _ hsxx
  have hcx : R.ConsistentNode laws (readCup lo letterCup x) ℓx := consistent_readCupLabels lo letterCup hF x _ hsxx
  let ℓy := readCupLabels (laws := laws) lo letterCup hF y _ hsy
  have hcy : R.ConsistentNode laws (readCup lo letterCup y) ℓy := consistent_readCupLabels lo letterCup hF y _ hsy
  have topy : R.topLabel (readCup lo letterCup y) ℓy = 1 := topLabel_readCup lo letterCup hF y ℓy hcy
  have topx : R.topLabel (readCup lo letterCup x) ℓx = 1 := topLabel_readCup lo letterCup hF x ℓx hcx
  let ℓG : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) (x.map lo))
      (readCup lo letterCup y)) (Expr.id ((WordNode.dualWord x).map lo))) :=
    ((1 : R.Perms), ((1 : R.Perms), (1 : R.Perms), ℓy), (1 : R.Perms))
  have hcT1 : R.ConsistentNode laws (Expr.tensor (Expr.id (S := R.signature) (x.map lo)) (readCup lo letterCup y))
      ℓG.2.1 := ⟨rfl, hcy, by change (1 : R.Perms) = 1 * R.topLabel (readCup lo letterCup y) ℓy; rw [topy, one_mul]⟩
  have hcG : R.ConsistentNode laws (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) (x.map lo))
      (readCup lo letterCup y)) (Expr.id ((WordNode.dualWord x).map lo))) ℓG :=
    ⟨hcT1, rfl, by change (1 : R.Perms) = 1 * 1; rw [one_mul]⟩
  obtain ⟨ℓG', hqG, hcGi⟩ := castSource_labels_rev (laws := laws) (wordCupSplit_source lo x) _ ℓG
  obtain ⟨ℓG0, hqG0, houtG0, hcG0i, htopG0⟩ := castSource_labels (laws := laws) (couponOut := couponOut)
    (wordCupSplit_source lo x) _ ℓG'
  have eG0 : ℓG0 = ℓG := eq_of_heq (hqG0.symm.trans hqG)
  subst eG0
  let ℓB : Expr.Labels R.Perms R.readerCount (Expr.comp (readCup lo letterCup x) (castSource (wordCupSplit_source lo x)
      (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) (x.map lo)) (readCup lo letterCup y))
        (Expr.id ((WordNode.dualWord x).map lo))))) := ((1 : R.Perms), ℓx, ℓG')
  have hcB : R.ConsistentNode laws (Expr.comp (readCup lo letterCup x) (castSource (wordCupSplit_source lo x)
      (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) (x.map lo)) (readCup lo letterCup y))
        (Expr.id ((WordNode.dualWord x).map lo))))) ℓB := by
    refine ⟨hcx, hcGi.mpr hcG, ?_⟩
    change (1 : R.Perms) = R.topLabel _ ℓG' * R.topLabel (readCup lo letterCup x) ℓx
    rw [htopG0, topx, mul_one]
    rfl
  obtain ⟨ℓS, hqS, hcSi⟩ := castTarget_labels_rev (laws := laws) hL _ ℓB
  have hcS := hcSi.mpr hcB
  have hτs : A.den τ = s := hτ.trans hsdef.symm
  have hposL : readsPos _ ℓ.2.2 = R.posOf s := by
    rw [hsdef]
    exact RecordDatum.readsPos_eq_posOf couponOut _ ℓ.2.2 _ (letters_outSel couponLetters _ ℓ.2.1 [] rfl)
  have hposX : readsPos ((x ++ WordNode.dualWord x).map lo) ℓB.2.1.2.2 =
      R.posOf (s.take x.length ++ s.drop (x.length + (y.length + y.length))) :=
    (RecordDatum.readsPos_eq_posOf couponOut _ (RecordDatum.readsLabelsOf _ _ hsxx) _ hsxx).trans
      (by rw [RecordDatum.outSel_readsLabelsOf couponOut _ _ hsxx _ hsxx])
  have hU : R.unitOf laws (readCup lo letterCup (x ++ y)) ℓ = R.unitOf laws (readCupSplit lo letterCup x y) ℓS := by
    refine RecordDatum.unitOf_readSplit laws hL (wordCupSplit_source lo x) (wordCup lo letterCup (x ++ y))
      (wordCup lo letterCup x) (wordCup lo letterCup y) (forced_wordCup_of lo letterCup hF _)
      (forced_wordCup_of lo letterCup hF _) (forced_wordCup_of lo letterCup hF _)
      (SymPlGH.Record.Direct.value_wordCup_append cups x y) ℓ hc ℓS hcS
      (R.posOf ((s.drop x.length).take (y.length + y.length))) ?_
    intro ℓB' hq
    have e : ℓB' = ℓB := eq_of_heq (hq.symm.trans hqS)
    subst e
    refine ⟨fun ℓG2 hq2 => ?_, ?_⟩
    · have e2 : ℓG2 = ℓG := eq_of_heq (hq2.symm.trans hqG)
      subst e2
      exact (RecordDatum.readsPos_eq_posOf couponOut _ (RecordDatum.readsLabelsOf _ _ hsy) _ hsy).trans
        (by rw [RecordDatum.outSel_readsLabelsOf couponOut _ _ hsy _ hsy])
    · rw [hposL, hposX]
      intro k _
      have e3 := appendPos_reassoc (x.map lo) ((y ++ WordNode.dualWord y).map lo) (R.posOf (s.take x.length))
        (R.posOf ((s.drop x.length).take (y.length + y.length))) (R.posOf (s.drop (x.length + (y.length + y.length))))
      rw [posOf_append, hsx]
      rw [← e3, ← hsx, ← hsy, ← SelWord.letters_append, ← posOf_append, ← posOf_append, ← hsplit]
  rw [W.fullRowOf_congr hsize hU]
  rw [show W.fullRowOf hsize (readCupSplit lo letterCup x y) ℓS h [] sv eu ev col = _ from
    W.fullRowOf_cast_target hsize hL _ ℓB ℓS hqS h [] sv eu ev col]
  -- the output selected words
  have hsx0 : outSel couponOut (readCup lo letterCup x) ℓx [] =
      s.take x.length ++ s.drop (x.length + (y.length + y.length)) :=
    outSel_readCupLabels lo letterCup hF couponLetters x _ hsxx [] rfl
  have hsy0 : ∀ su : SelWord R, SelWord.letters su = [] →
      outSel couponOut (readCup lo letterCup y) ℓy su = (s.drop x.length).take (y.length + y.length) :=
    fun su hsu => outSel_readCupLabels lo letterCup hF couponLetters y _ hsy su hsu
  have hdrop : SelWord.letters
      (((s.take x.length ++ s.drop (x.length + (y.length + y.length))).take (x.map lo ++ []).length).drop
        (x.map lo).length) = [] := by
    simp [lsx]
  have houtB : outSel couponOut (Expr.comp (readCup lo letterCup x) (castSource (wordCupSplit_source lo x)
      (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) (x.map lo)) (readCup lo letterCup y))
        (Expr.id ((WordNode.dualWord x).map lo))))) ℓB (SelWord.move h []) = s := by
    change outSel couponOut _ ℓG' (outSel couponOut (readCup lo letterCup x) ℓx []) = s
    rw [houtG0, hsx0]
    change (outSel couponOut (Expr.id (S := R.signature) (x.map lo)) (1 : R.Perms)
        (SelWord.move (R.topLabel (readCup lo letterCup y) ℓy)
          ((SelWord.move (1 : R.Perms) ((s.take x.length ++ s.drop (x.length + (y.length + y.length))).take
            (x.map lo ++ []).length)).take (x.map lo).length)) ++
        outSel couponOut (readCup lo letterCup y) ℓy
          ((SelWord.move (1 : R.Perms) ((s.take x.length ++ s.drop (x.length + (y.length + y.length))).take
            (x.map lo ++ []).length)).drop (x.map lo).length)) ++
      (s.take x.length ++ s.drop (x.length + (y.length + y.length))).drop (x.map lo ++ []).length = s
    rw [topy, SelWord.move_one, SelWord.move_one, hsy0 _ hdrop]
    conv_rhs => rw [hsplit]
    simp [lsx, lx, outSel, List.take_take]
  rw [W.fullRowOf_sv_congr _ ℓB h [] (hsv.trans (hsdef.symm.trans houtB.symm)) eu _ col]
  -- the steps
  have ksx := keepsSel_readCup lo letterCup (couponOut := couponOut) (laws := laws) couponLetters x
  have ksT1 := keepsSel_tensor couponLetters (keepsSel_id (laws := laws) (couponOut := couponOut) (x.map lo))
    (keepsSel_readCup lo letterCup (couponOut := couponOut) (laws := laws) couponLetters y)
  have ksG := keepsSel_tensor couponLetters ksT1
    (keepsSel_id (laws := laws) (couponOut := couponOut) ((WordNode.dualWord x).map lo))
  have ksG' := (keepsSel_castSource (wordCupSplit_source lo x) _).mpr ksG
  have ksB := keepsSel_comp couponLetters ksx ksG'
  have hlT1 : LineExpr M (Expr.tensor (Expr.id (S := R.signature) (x.map lo)) (readCup lo letterCup y)) :=
    ⟨linx, hly⟩
  have hlG : LineExpr M (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) (x.map lo)) (readCup lo letterCup y))
      (Expr.id ((WordNode.dualWord x).map lo))) := ⟨hlT1, linxv⟩
  have hlB : LineExpr M (Expr.comp (readCup lo letterCup x) (castSource (wordCupSplit_source lo x)
      (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) (x.map lo)) (readCup lo letterCup y))
        (Expr.id ((WordNode.dualWord x).map lo))))) :=
    ⟨hlx, (lineExpr_castSource' _ _).mpr hlG⟩
  unfold readCupStep
  refine compE_rep W T couponLetters _ _ ℓB hcB ksx ksG' hlB h [] eu _ col
    (hbank _ ℓB h [] _ eu _ col hcB ksB hlB rfl) _ _ ?_ ?_
  · intro em
    exact hFX hlx ℓx h h hcx rfl _ (by rw [A.den_cat, A.den_take, A.den_drop, hτs, hsx0]) [] eu _ em col rfl
  · intro em c'
    erw [W.fullRowOf_cast_source hsize (wordCupSplit_source lo x) _ ℓG ℓG' hqG 1 _ _ em _ c']
    have hsvG : outSel couponOut (Expr.comp (readCup lo letterCup x) (castSource (wordCupSplit_source lo x)
        (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) (x.map lo)) (readCup lo letterCup y))
          (Expr.id ((WordNode.dualWord x).map lo))))) ℓB (SelWord.move h []) =
        outSel couponOut (Expr.tensor (Expr.tensor (Expr.id (S := R.signature) (x.map lo)) (readCup lo letterCup y))
          (Expr.id ((WordNode.dualWord x).map lo))) ℓG
          (SelWord.move 1 (outSel couponOut (readCup lo letterCup x) ℓx (SelWord.move h []))) := by
      rw [SelWord.move_one]
      exact houtG0 _
    rw [W.fullRowOf_sv_congr _ ℓG 1 _ hsvG _ _ c']
    have hsu0 : outSel couponOut (readCup lo letterCup x) ℓx (SelWord.move h []) =
        s.take x.length ++ s.drop (x.length + (y.length + y.length)) := hsx0
    refine tensE_rep W T couponLetters _ _ ℓG hcG ksT1 (keepsSel_id _) hlG 1 _ _ _ c'
      (hbank _ ℓG 1 _ _ _ _ c' hcG ksG hlG rfl) _ _ ?_ ?_
    · intro e₁ f₁ c₁
      refine tensE_rep W T couponLetters _ _ ℓG.2.1 hcT1 (keepsSel_id _)
        (keepsSel_readCup lo letterCup (couponOut := couponOut) (laws := laws) couponLetters y) hlT1 _ _ e₁ f₁ c₁
        (hbank _ ℓG.2.1 _ _ _ e₁ f₁ c₁ hcT1 ksT1 hlT1 rfl) _ _ ?_ ?_
      · intro e₁' f₁' c₂
        refine hidx linx ℓG.2.1.2.1 1 _ rfl ?_ _ _ ?_ e₁' _ f₁' c₂ rfl
        · change R.topLabel (readCup lo letterCup y) ℓy * ((1 : R.Perms) * 1) = 1
          rw [topy, one_mul, one_mul]
        · rw [A.den_take, A.den_cat, A.den_take, A.den_drop, hτs, hsu0]
          simp [lsx]
      · intro e₂ f₂
        refine hFY hly ℓy 1 _ hcy ?_ _ ?_ _ e₂ _ f₂ c₁ rfl
        · change (1 : R.Perms) * 1 = 1
          rw [one_mul]
        · rw [A.den_take, A.den_drop, hτs, hsy0 [] rfl]
    · intro e₂ f₂
      refine hidxv linxv ℓG.2.2 1 1 rfl rfl _ _ ?_ e₂ _ f₂ c' rfl
      rw [A.den_drop, A.den_cat, A.den_take, A.den_drop, hτs, hsu0]
      simp [lsx]

end Step

/-! ## The read cup handle by word node -/

section Handle

variable (lo : Letter → Fin R.letters) (letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)])
  (ws : WordProgram) (A : SelAlg R) (T : EvenTables M hsize Λ val)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (letterH : Letter → R.Perms → A.Sel → Fin M.blocks → T.Entry)

/-- The entry of the identity of a word as one leaf. -/
def idLeaf (u : List (Fin R.letters)) (h : R.Perms) (σ : A.Sel) (c : Fin M.blocks) : T.Entry :=
  leaf (Expr.id u) (1 : R.Perms) h (A.den σ) c

/-- The labels of the read cup of the empty word. -/
def nilCupLabels : Expr.Labels R.Perms R.readerCount (readCup lo letterCup []) :=
  ((1 : R.Perms), (1 : R.Perms), (1 : R.Perms))

/-- The entry of the read cup of the empty word: the evaluator on its expansion. -/
def nilCupH (h : R.Perms) (_τ : A.Sel) (c : Fin M.blocks) : T.Entry :=
  T.evalE couponOut carries leaf (readCup lo letterCup []) (nilCupLabels lo letterCup) h [] c

/-- **The entry of the read cup of a word, letter by letter**: the split step at the first letter. -/
def readCupL : Word → R.Perms → A.Sel → Fin M.blocks → T.Entry
  | [] => nilCupH lo letterCup A T couponOut carries leaf
  | a :: w => readCupStep A T 1 w.length (letterH a) (readCupL w) (idLeaf A T leaf ([a].map lo))
      (idLeaf A T leaf ((WordNode.dualWord [a]).map lo))

/-- **The entry of the read cup of the port word at an address and orientation**, node by node
(Section 14): at a concatenation the split step of the read cups and identities of the two parts (in the
reversed order when read dually), at a dual the child in the other orientation, otherwise letter by
letter. -/
def readCupR (i : ℕ) (b : Bool) (h : R.Perms) (τ : A.Sel) (col : Fin M.blocks) : T.Entry :=
  match ws.getD i .empty with
  | .cat l r =>
      if _hl : l < i then
        if _hr : r < i then
          if b then
            readCupStep A T (pw ws r true).length (pw ws l true).length
              (fun h' τ' c' => readCupR r true h' τ' c') (fun h' τ' c' => readCupR l true h' τ' c')
              (idH lo ws A T leaf r true) (idH lo ws A T leaf r false) h τ col
          else
            readCupStep A T (pw ws l false).length (pw ws r false).length
              (fun h' τ' c' => readCupR l false h' τ' c') (fun h' τ' c' => readCupR r false h' τ' c')
              (idH lo ws A T leaf l false) (idH lo ws A T leaf l true) h τ col
        else readCupL lo letterCup A T couponOut carries leaf letterH (pw ws i b) h τ col
      else readCupL lo letterCup A T couponOut carries leaf letterH (pw ws i b) h τ col
  | .dual j =>
      if _hj : j < i then readCupR j (!b) h τ col
      else readCupL lo letterCup A T couponOut carries leaf letterH (pw ws i b) h τ col
  | _ => readCupL lo letterCup A T couponOut carries leaf letterH (pw ws i b) h τ col
termination_by i
decreasing_by all_goals assumption

variable {lo letterCup ws A T couponOut carries leaf letterH}

/-- The identity of a word as one leaf represents its identities, when the leaves represent their full rows at their
output words on line letters. -/
theorem idRep_idLeaf_out (W : WordLines M)
    (hleaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) →
      T.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (u : List (Fin R.letters)) : IdRep A T (idLeaf A T leaf u) W u := by
  intro hlines g h h' hc hh σ su hσ eu sv ev c hsv
  subst hσ
  subst h'
  have hg : g = 1 := hc
  subst hg
  exact hleaf (Expr.id u) (1 : R.Perms) h _ sv eu ev c trivial hc hlines hsv

end Handle

section Specs

variable {lo : Letter → Fin R.letters} {letterCup : ∀ a : Letter, OExpr R.signature [] [lo a, lo (dualLetter a)]}
  {ws : WordProgram} {A : SelAlg R} {T : EvenTables M hsize Λ val}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {letterH : Letter → R.Perms → A.Sel → Fin M.blocks → T.Entry}

/-- **The read cup of the empty word is read by the evaluator on its expansion**, when the leaves represent their
full rows at their output words on line letters. -/
theorem nilCupH_rep_out (W : WordLines M)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (couponSel : CouponSelL laws couponOut carries M.isLine)
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) →
      T.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c)) :
    ReadCupRep (laws := laws) (hsize := hsize) lo letterCup A T couponOut
      (nilCupH lo letterCup A T couponOut carries leaf) W [] := by
  intro hl ℓ h h' hc hh τ _ su eu sv ev col hsv
  subst h'
  have hsu : su = [] := List.map_eq_nil_iff.mp eu
  subst hsu
  have e : ℓ = nilCupLabels lo letterCup := by
    have h1 : (show R.Perms from ℓ.2.1) = 1 := hc.1
    have h2 : (show R.Perms from ℓ.2.2) = 1 := hc.2.1
    have h0 : (show R.Perms from ℓ.1) = (show R.Perms from ℓ.2.2) * (show R.Perms from ℓ.2.1) := hc.2.2
    rw [h1, h2, one_mul] at h0
    exact Prod.ext h0 (Prod.ext h1 h2)
  subst e
  exact EvenTables.evalE_spec_out W couponLetters couponSel hbank hleaf (readCup lo letterCup [])
    (nilCupLabels lo letterCup) (Or.inr ⟨trivial, selNodes_of_isReads carries _ (isReads_readsOn _)⟩) hc hl h []
    eu sv hsv ev col

/-- **The letter-by-letter entry represents the read cup of every word** when the read cups of the letters
are represented and the leaves represent their full rows at their output words on line letters. -/
theorem readCupL_spec_out (W : WordLines M)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (couponSel : CouponSelL laws couponOut carries M.isLine)
    (hF : ∀ a, Forced R laws (letterCup a))
    (cups : ∀ a, SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (letterCup a) (cupRep 1))
    (hbank : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      R.ConsistentNode laws e ℓ → KeepsSel laws couponOut e → LineExpr M e →
      sv = outSel couponOut e ℓ (SelWord.move h su) → InLines T.rep (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hleaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v) (c : Fin M.blocks),
      e.IsLeaf carries → R.ConsistentNode laws e ℓ → LineExpr M e → sv = outSel couponOut e ℓ (SelWord.move h su) →
      T.Represents (leaf e ℓ h su c) (W.fullRowOf hsize e ℓ h su sv eu ev c))
    (hletter : ∀ a, ReadCupRep (laws := laws) (hsize := hsize) lo letterCup A T couponOut (letterH a) W [a]) :
    ∀ w : Word, ReadCupRep (laws := laws) (hsize := hsize) lo letterCup A T couponOut
      (readCupL lo letterCup A T couponOut carries leaf letterH w) W w
  | [] => nilCupH_rep_out W couponLetters couponSel hbank hleaf
  | a :: w => readCupStep_rep W couponLetters hF cups hbank [a] w (hletter a)
      (readCupL_spec_out W couponLetters couponSel hF cups hbank hleaf hletter w)
      (idRep_idLeaf_out W hleaf _) (idRep_idLeaf_out W hleaf _)

end Specs

/-! ## The read cup of a letter over the datum, as one leaf -/

section LetterLeaf

open SymPlGH.Record.Direct (datumCup letterCupOf CupsGenuine)

variable (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a))
  (A : SelAlg R) (T : EvenTables M hsize Λ val)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)

/-- The cup coupon of a datum letter read at its output. -/
def letterCupExpr (b : Fin R.letters) :
    OExpr R.signature (R.signature.input (datumCup R b)) (R.signature.output (datumCup R b)) :=
  Expr.comp (Expr.coupon (datumCup R b)) (readsOn _)

open Classical in
/-- **The entry of the read cup of a letter**: the leaf of the cup coupon of its datum letter read at its
output, at the slots of the selected word. -/
def letterCupH (a : Letter) (h : R.Perms) (τ : A.Sel) (col : Fin M.blocks) : T.Entry :=
  if hs : SelWord.letters (A.den τ) = R.signature.output (datumCup R (lo a)) then
    leaf (letterCupExpr (lo a))
      (show Expr.Labels R.Perms R.readerCount (letterCupExpr (R := R) (lo a)) from
        ((1 : R.Perms), (1 : R.Perms), RecordDatum.readsLabelsOf _ (A.den τ) hs)) h [] col
  else none

/-- The map representation of the cup of a letter, for genuine cups. -/
theorem mapRep_letterCupOf (cups : CupsGenuine R) (a : Letter) :
    SymPlGH.Record.Direct.MapRep R.letterDim R.signatureMat (letterCupOf lo hdual a) (cupRep 1) := by
  unfold letterCupOf
  rw [SymPlGH.Record.Direct.mapRep_castTarget, SymPlGH.Record.Direct.mapRep_castSource]
  exact SymPlGH.Record.Direct.mapRep_cupCoupon R cups (lo a)

variable {lo hdual A T leaf}

end LetterLeaf

end SymPlGH.Evaluation.Odd.Record
