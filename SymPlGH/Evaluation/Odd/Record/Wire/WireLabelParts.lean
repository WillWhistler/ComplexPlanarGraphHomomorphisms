module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermTokens
public import SymPlGH.Evaluation.Odd.Record.WembTestsDown
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomRealizes

/-!
# The parts of a top label read back along the wire letters

Lemma 15.17 (the wire letter `V` and its dual adjoined in front of the old letters),
Lemma 15.24 (the parts at one top label: the tree format correct and valid on the read inputs,
the gated tree program and the program of Lemma 15.24), Lemma 15.24.

The datum `R⁺ = R.adjoinWire W` has the letters of `R` through `wemb`, and the same coupons, labels, reference and
reading. The parts of Lemma 15.24 at a top label of `R⁺`, on a domain containing the images of the shaped inputs of
`R` in a domain, are parts at that label of `R` on that domain:

* `wembInput`: a shaped input of `R` as a shaped input of `R⁺`, the word, the tree state and the cap system along
  `wemb` with the labels of the images; it keeps the gate, the reading at every position and the top label of its
  tree (`gate_wembInput`, `isRead_wembInput`, `topLabel_wembInput`), and the entry (`recordOf_wembExpr`).
* `decode_wembExpr`, `tupleRecord_wembExpr`: the labels of an image are decoded as those of the expression, so the
  record on tuples of an image is that of the expression.
* `exists_wembInput_eq`: a shaped input of `R⁺` whose expression is the image of a record expression read at every
  letter is the image of a shaped input of `R` with that expression.
* `PhaseRecipe.alongWemb`, `TreeEncoding.alongWemb`, `labelPartsAtOn_of_adjoinWire`: the phase data and the tree
  format of `R⁺` read on the images of the inputs of a domain `D₀` of `R`, and the parts at a top label of `R⁺` on a
  domain containing these images as parts at that label of `R` on `D₀`; the gated tree
  program reads the token word of the image, and the program of Lemma 15.24 is the same program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Phase (PhysTreeInput physTreeInputBits PhysPhaseProgram)
open PlanarCounting.Statement (ExactFieldPresentation)
open Bend (castExpr)

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}

/-- The labels of a recast expression are decoded as those of the expression. -/
theorem decode_castExpr (code : G ↪ Fin d) {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : Expr S a b)
    (w : List (Fin d)) :
    decode (readers := readers) code (castExpr ha hb e) w =
      (decode (readers := readers) code e w).map fun q =>
        (cast (labels_castExpr G readers ha hb e).symm q.1, q.2) := by
  subst ha hb
  change decode (readers := readers) code e w = _
  cases decode (readers := readers) code e w <;> rfl

end Expr

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)

/-! ### The old letters under the letters of `R⁺` -/

omit W in
/-- **The old letter under a letter of `R⁺`**: `b` under `wemb b`, a fixed old letter `b₀` under the two wire
letters. -/
def wembBack (b₀ : Fin R.letters) : Fin (R.letters + 2) → Fin R.letters :=
  Fin.cases b₀ (Fin.cases b₀ id)

omit W in
/-- Pulling back an embedded letter recovers it. -/
@[simp] theorem wembBack_wemb (b₀ b : Fin R.letters) : wembBack b₀ (wemb b) = b := rfl

omit W in
/-- Pulling back the embedded word recovers it. -/
theorem map_wembBack_map_wemb (b₀ : Fin R.letters) (w : List (Fin R.letters)) :
    (w.map wemb).map (wembBack b₀) = w := by
  rw [List.map_map]
  exact List.map_id w

/-! ### The labels and the entries of the images -/

/-- **The labels of an image are decoded as those of the expression.** -/
theorem decode_wembExpr {d : ℕ} (code : R.Perms ↪ Fin d) : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (w : List (Fin d)),
    Expr.decode (readers := (R.adjoinWire W).readerCount) code (wembExpr W e) w =
      (Expr.decode (readers := R.readerCount) code e w).map fun q => (wembLabels W e q.1, q.2)
  | _, _, .coupon k, w => by
    refine (Expr.decode_castExpr code _ _ (Expr.coupon (wembCoupon W k)) w).trans ?_
    match w with
    | [] => rfl
    | c :: rest => rfl
  | _, _, .id _, w => by
    match w with
    | [] => rfl
    | c :: rest =>
      simp only [wembExpr, Expr.decode]
      cases Expr.decodePerm code c <;> rfl
  | _, _, .read a, w => by
    match w with
    | [] => rfl
    | [_] => rfl
    | c :: c' :: rest =>
      show ((Expr.decodePerm code c).bind fun g => if h : c'.val < R.readerCount a then
          some ((g, (⟨c'.val, h⟩ : Fin (R.readerCount a))), rest) else none) = _
      simp only [Expr.decode]
      cases Expr.decodePerm code c with
      | none => rfl
      | some g =>
        simp only [Option.bind_some]
        split_ifs <;> rfl
  | _, _, .comp f g, w => by
    match w with
    | [] => rfl
    | c :: rest =>
      show ((Expr.decodePerm code c).bind fun y =>
          (Expr.decode code (wembExpr W f) rest).bind fun p =>
            (Expr.decode code (wembExpr W g) p.2).map fun q => ((y, p.1, q.1), q.2)) = _
      simp only [Expr.decode, decode_wembExpr code f, decode_wembExpr code g]
      cases Expr.decodePerm code c with
      | none => rfl
      | some y =>
        simp only [Option.bind_some]
        cases Expr.decode (readers := R.readerCount) code f rest with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          cases Expr.decode (readers := R.readerCount) code g p.2 <;> rfl
  | _, _, .tensor f g, w => by
    refine (Expr.decode_castExpr code _ _ (Expr.tensor (wembExpr W f) (wembExpr W g)) w).trans ?_
    match w with
    | [] => rfl
    | c :: rest =>
      simp only [Expr.decode, decode_wembExpr code f, decode_wembExpr code g]
      cases Expr.decodePerm code c with
      | none => rfl
      | some y =>
        simp only [Option.bind_some]
        cases Expr.decode (readers := R.readerCount) code f rest with
        | none => rfl
        | some p =>
          simp only [Option.map_some, Option.bind_some]
          cases Expr.decode (readers := R.readerCount) code g p.2 <;> rfl

/-- **The entry of an image is the entry of the expression** (Lemma 15.17): the term of the image is the term of the
expression read in `R⁺`, and on the empty words the reading does not renumber. -/
theorem recordOf_wembExpr (laws : R.Laws) (hW : W.Laws) (e : Expr R.signature [] [])
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    (R.adjoinWire W).recordOf (adjoinWire_laws laws hW) (wembExpr W e) (wembLabels W e ℓ) = R.recordOf laws e ℓ := by
  have h := adjoinWire_map_termOf W laws hW e ℓ
  have h0 : adjoinWireMap W [] [] (Record.termOf R laws e ℓ) = Record.termOf R laws e ℓ := by
    rw [adjoinWire_map_eq_submatrix]
    ext p q
    rfl
  change Expr.readRoot R.comul R.root R.reading
      (Record.termOf (R.adjoinWire W) (adjoinWire_laws laws hW) (wembExpr W e) (wembLabels W e ℓ)) =
    Expr.readRoot R.comul R.root R.reading (Record.termOf R laws e ℓ)
  rw [← h, h0]
  rfl

/-- **The record on tuples of an image is that of the expression**, at a tuple with the same codes. -/
theorem tupleRecord_wembExpr (laws : R.Laws) (hW : W.Laws) {d : ℕ} (code : R.Perms ↪ Fin d)
    (e : Expr R.signature [] []) (z : Fin (Expr.arity e) → Fin d) (z' : Fin (Expr.arity (wembExpr W e)) → Fin d)
    (hz : List.ofFn z' = List.ofFn z) :
    Expr.tupleRecord code ((R.adjoinWire W).recordOf (adjoinWire_laws laws hW) (wembExpr W e)) z' =
      Expr.tupleRecord code (R.recordOf laws e) z := by
  unfold Expr.tupleRecord
  rw [hz, decode_wembExpr W code e (List.ofFn z)]
  rcases Expr.decode (readers := R.readerCount) code e (List.ofFn z) with _ | ⟨ℓ, _ | ⟨c, rest⟩⟩
  · rfl
  · exact recordOf_wembExpr W laws hW e ℓ
  · rfl

/-! ### The shaped inputs along `wemb` -/

/-- **A shaped input of `R` as a shaped input of `R⁺`** (Lemma 15.17): the word, the tree state and the cap system along
`wemb`, the same root label and the labels of the images. -/
def wembInput (x : ShapedInput R) : ShapedInput (R.adjoinWire W) where
  word := x.word.map wemb
  tree := wembExpr W x.tree
  caps := wembExpr W x.caps
  isTree := isFlatTreeState_wembExpr W x.isTree
  isCaps := isCapSystem_wembExpr W x.isCaps
  rootLabel := x.rootLabel
  treeLabels := wembLabels W x.tree x.treeLabels
  capLabels := wembLabels W x.caps x.capLabels

/-- **The gate is kept**: the root label and the top labels of the two parts are those of the input. -/
theorem gate_wembInput (x : ShapedInput R) : (wembInput W x).gate ↔ x.gate := by
  show (x.rootLabel = 1 ∧ (R.adjoinWire W).topLabel (wembExpr W x.caps) (wembLabels W x.caps x.capLabels) *
      (R.adjoinWire W).topLabel (wembExpr W x.tree) (wembLabels W x.tree x.treeLabels) = 1) ↔ x.gate
  rw [topLabel_wembExpr, topLabel_wembExpr]
  rfl

/-- **The top label of the tree is kept.** -/
theorem topLabel_wembInput (x : ShapedInput R) :
    (R.adjoinWire W).topLabel (wembInput W x).tree (wembInput W x).treeLabels = R.topLabel x.tree x.treeLabels :=
  topLabel_wembExpr W x.tree x.treeLabels

/-- **An input read at every position is carried to one read at every position.** -/
theorem isRead_wembInput {x : ShapedInput R} (hx : x.IsRead) : (wembInput W x).IsRead := by
  obtain ⟨t₀, ht₀, he⟩ := hx
  refine ⟨wembExpr W t₀, isFlatTreeState_wembExpr W ht₀, ?_⟩
  show wembExpr W x.tree = Bend.readAll (wembExpr W t₀)
  rw [he, wembExpr_readAll]

/-- **The expressions read at every letter are carried.** -/
theorem readRecordShape_wembExpr {e : Expr R.signature [] []} (he : Bend.ReadRecordShape e) :
    Bend.ReadRecordShape (wembExpr W e : Expr (R.adjoinWire W).signature [] []) := by
  obtain ⟨w, t, c, rfl, ht, hc⟩ := he
  refine ⟨w.map wemb, wembExpr W t, wembExpr W c, ?_, isFlatTreeState_wembExpr W ht, isCapSystem_wembExpr W hc⟩
  show Expr.comp (wembExpr W (Bend.readAll t)) (wembExpr W c) = _
  rw [wembExpr_readAll]

/-- **A shaped input of `R⁺` on the image of a record expression read at every letter is an image**: it is the image
of the shaped input of `R` with that expression, its root label and the labels read back. -/
theorem exists_wembInput_eq {e : Expr R.signature [] []} (he : Bend.ReadRecordShape e)
    (y : ShapedInput (R.adjoinWire W)) (hy : y.expr = wembExpr W e) :
    ∃ x : ShapedInput R, x.expr = e ∧ wembInput W x = y := by
  obtain ⟨w, t, c, rfl, ht, hc⟩ := he
  obtain ⟨word, tree, caps, isTree, isCaps, rootLabel, treeLabels, capLabels⟩ := y
  change Expr.comp tree caps = Expr.comp (wembExpr W (Bend.readAll t)) (wembExpr W c) at hy
  simp only [Expr.comp.injEq] at hy
  obtain ⟨rfl, h1, h2⟩ := hy
  obtain rfl := eq_of_heq h1
  obtain rfl := eq_of_heq h2
  refine ⟨⟨w, Bend.readAll t, c, Bend.readAll_flat ht, hc, rootLabel,
    (wembLabels W (Bend.readAll t)).symm treeLabels, (wembLabels W c).symm capLabels⟩, rfl, ?_⟩
  simp only [wembInput, Equiv.apply_symm_apply]

end RecordDatum

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)

/-! ### The phase data and the tree format along `wemb` -/

/-- **The phase data of `R⁺` read on the shaped inputs of `R`** (Lemmas 15.17 and 15.24): the same field, sites,
spinors and collection; the domain `D₀`; the pair of an input is that of its image, and the letter under a site is
read back through `wemb`, a site over a wire letter, which lies under no image, being put over `b₀`. The images of the
inputs of `D₀` lie in the domain of the phase data of `R⁺`. -/
def PhaseRecipe.alongWemb (laws : R.Laws) (b₀ : Fin R.letters) {laws' : (R.adjoinWire W).Laws}
    (P : PhaseRecipe (R.adjoinWire W) laws') {D₀ : ShapedInput R → Prop} (hdom : ∀ x, D₀ x → P.dom (wembInput W x)) :
    PhaseRecipe R laws where
  L' := P.L'
  ι := P.ι
  conj' := P.conj'
  sites := P.sites
  spinors := P.spinors
  collection := P.collection
  spinorsActual := P.spinorsActual
  overlapInput x := P.overlapInput (wembInput W x)
  overlapValid x := P.overlapValid (wembInput W x)
  siteLetter a := wembBack b₀ (P.siteLetter a)
  dom := D₀
  overlap_word x hx := by
    have h := congrArg (List.map (wembBack b₀)) (P.overlap_word (wembInput W x) (hdom x hx))
    rw [List.map_map] at h
    exact h.trans (map_wembBack_map_wemb b₀ x.word)

/-- **The tree format of `R⁺` read on the shaped inputs of `R`** (Lemmas 15.17 and 15.24). -/
def TreeEncoding.alongWemb (laws : R.Laws) (b₀ : Fin R.letters) {laws' : (R.adjoinWire W).Laws}
    {P : PhaseRecipe (R.adjoinWire W) laws'} {D₀ : ShapedInput R → Prop} (hdom : ∀ x, D₀ x → P.dom (wembInput W x))
    (E : TreeEncoding P) :
    TreeEncoding (P.alongWemb W laws b₀ hdom) where
  phys := E.phys
  rootLine := E.rootLine
  rootLine_dim := E.rootLine_dim
  letterOf b := E.letterOf (wemb b)
  letterOf_dim b := E.letterOf_dim (wemb b)
  base := E.base
  T := E.T
  raw x := E.raw (wembInput W x)
  raw_pair x := E.raw_pair (wembInput W x)
  reading := E.reading

namespace TreeEncoding

variable {W} {laws : R.Laws} {b₀ : Fin R.letters} {laws' : (R.adjoinWire W).Laws}
  {P : PhaseRecipe (R.adjoinWire W) laws'} {E : TreeEncoding P} {D : ShapedInput (R.adjoinWire W) → Prop}
  {D₀ : ShapedInput R → Prop} {hdom : ∀ x, D₀ x → P.dom (wembInput W x)}

/-- **The coefficient of the two trees is the entry at the read inputs of `D₀`** along `wemb`, from the read inputs of
a domain containing their images. -/
theorem correctRead_alongWemb (hW : W.Laws) (hD : ∀ x, D₀ x → D (wembInput W x)) (h : E.CorrectReadOn D) :
    (E.alongWemb W laws b₀ hdom).CorrectReadOn D₀ :=
  fun x hx₀ hx hr => (h (wembInput W x) (hD x hx₀) ((gate_wembInput W x).mpr hx) (isRead_wembInput W hr)).trans
    (congrArg P.ι (recordOf_wembExpr W laws hW x.expr x.labels))

/-- **The tree inputs of gated read inputs of `D₀` are well formed** along `wemb`. -/
theorem validRead_alongWemb (hD : ∀ x, D₀ x → D (wembInput W x)) (h : PhaseTreesValidReadOn E D) :
    PhaseTreesValidReadOn (E.alongWemb W laws b₀ hdom) D₀ :=
  fun x hx₀ hx hr => h (wembInput W x) (hD x hx₀) ((gate_wembInput W x).mpr hx) (isRead_wembInput W hr)

/-- **The gated tree program along `wemb` on `D₀`** (Section 15), from the gated tree program of `R⁺` on a
domain containing the images of the inputs of `D₀`. -/
theorem gatedRead_alongWemb (hW : W.Laws) (hD : ∀ x, D₀ x → D (wembInput W x)) {d : ℕ} {code : R.Perms ↪ Fin d}
    (h : PhaseTreesGatedReadOn P code E D) :
    PhaseTreesGatedReadOn (P.alongWemb W laws b₀ hdom) code (E.alongWemb W laws b₀ hdom) D₀ := by
  obtain ⟨program, hp⟩ := h
  refine ⟨program.comp ((wembTokensProgram (R := R)).mapFirst (listBitEncoding (finBitEncoding d))), ?_⟩
  intro e he hD₀ z
  let z' : Fin (Expr.arity (wembExpr W e)) → Fin d := fun i => z (Fin.cast (arity_wembExpr W e) i)
  have hz : List.ofFn z' = List.ofFn z := (List.ofFn_congr (arity_wembExpr W e).symm z).symm
  have hrun : (program.comp ((wembTokensProgram (R := R)).mapFirst (listBitEncoding (finBitEncoding d)))).run
      (e.tokens, List.ofFn z) = program.run ((wembExpr W e).tokens, List.ofFn z') := by
    change program.run ((wembTokensProgram (R := R)).run e.tokens, List.ofFn z) = _
    rw [wembTokensProgram_run, tokens_wembExpr, hz]
  have himg : ∀ y : ShapedInput (R.adjoinWire W), y.expr = wembExpr W e → D y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := exists_wembInput_eq W he y hy
    exact hD x (hD₀ x hx)
  obtain ⟨hnone, hsome⟩ := hp (wembExpr W e) (readRecordShape_wembExpr W he) himg z'
  refine ⟨fun h0 => ?_, fun raw hraw => ?_⟩
  · rw [← tupleRecord_wembExpr W laws hW code e z z' hz]
    exact hnone (hrun ▸ h0)
  · obtain ⟨y, -, hy, zy, heq, hdec, hraw'⟩ := hsome raw (hrun ▸ hraw)
    obtain ⟨htok, hzy⟩ := Prod.mk.inj heq
    obtain ⟨x, rfl, rfl⟩ := exists_wembInput_eq W he y (eq_of_tokens_eq htok).symm
    refine ⟨x, hD₀ x rfl, (gate_wembInput W x).mp hy, z, rfl, ?_, hraw'⟩
    have h1 : Expr.decode code (wembExpr W x.expr) (List.ofFn z) = some (wembLabels W x.expr x.labels, []) := by
      rw [← hz, hzy]
      exact hdec
    rw [decode_wembExpr] at h1
    obtain ⟨⟨ℓ, rest⟩, hℓ, hq⟩ := Option.map_eq_some_iff.mp h1
    obtain ⟨h2, rfl⟩ := Prod.mk.inj hq
    have h3 : ℓ = x.labels := (wembLabels W x.expr).injective h2
    rw [hℓ, h3]

/-- **The program of Lemma 15.24 along `wemb` on `D₀`**: the same program, its admissible inputs at
a top label being among
those of `R⁺` at that label in a domain containing the images of the inputs of `D₀`. -/
def physPhaseProgram_alongWemb (hD : ∀ x, D₀ x → D (wembInput W x)) {g : R.Perms}
    (h : PhysPhaseProgram (F := E.frame) E.T P.spinors P.conj' E.reading (E.AdmissibleReadAtOn D g)) :
    PhysPhaseProgram (F := (E.alongWemb W laws b₀ hdom).frame) (E.alongWemb W laws b₀ hdom).T
      (P.alongWemb W laws b₀ hdom).spinors (P.alongWemb W laws b₀ hdom).conj' (E.alongWemb W laws b₀ hdom).reading
      ((E.alongWemb W laws b₀ hdom).AdmissibleReadAtOn D₀ g) where
  program := h.program
  correct raw hv := fun ⟨x, hx₀, hx, hr, htop, hraw⟩ =>
    h.correct raw hv ⟨wembInput W x, hD x hx₀, (gate_wembInput W x).mpr hx, isRead_wembInput W hr,
      (topLabel_wembInput W x).trans htop, hraw⟩

end TreeEncoding

/-- **The parts at a top label of `R⁺` on a domain containing the images of the inputs of `D₀` are parts at that
label of `R` on `D₀`** (Lemmas 15.17 and 15.24): the phase data and the tree format of `R⁺` read on the images, with
the gated tree program on the token words of the images and the same program of Lemma 15.24. -/
theorem labelPartsAtOn_of_adjoinWire {laws : R.Laws} (hW : W.Laws) {laws' : (R.adjoinWire W).Laws}
    (b₀ : Fin R.letters) {d : ℕ} (code : R.Perms ↪ Fin d) (g : R.Perms) {D : ShapedInput (R.adjoinWire W) → Prop}
    {D₀ : ShapedInput R → Prop} (hD : ∀ x, D₀ x → D (wembInput W x))
    (h : LabelPartsAtOn (R.adjoinWire W) laws' D code g) : LabelPartsAtOn R laws D₀ code g := by
  obtain ⟨P, E, hPD, hc, hv, hg, ⟨ph⟩⟩ := h
  have hdom : ∀ x, D₀ x → P.dom (wembInput W x) := fun x hx => hPD _ (hD x hx)
  exact ⟨P.alongWemb W laws b₀ hdom, E.alongWemb W laws b₀ hdom, fun _ hx => hx,
    TreeEncoding.correctRead_alongWemb hW hD hc, TreeEncoding.validRead_alongWemb hD hv,
    TreeEncoding.gatedRead_alongWemb hW hD hg, ⟨TreeEncoding.physPhaseProgram_alongWemb hD ph⟩⟩

end SymPlGH.Evaluation.Odd.Record
