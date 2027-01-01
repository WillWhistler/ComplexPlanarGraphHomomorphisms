module

public import SymPlGH.Evaluation.Odd.Record.FrobRangesDiagrams
public import SymPlGH.Evaluation.Odd.Record.Member.MemberCross
public import SymPlGH.Evaluation.Odd.Codes.FrobMergedFrame
public import SymPlGH.Problem.Marked.MarkedOrderedCable
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The member frame of a Frobenius code family placed by ranges

Theorem 13.16 and Lemmas 13.19 and 13.28 (the full frame on the words of the codes, the code lines, one physical
boundary), Lemma 15.8 (supported actual maps), Lemma 15.16 and Section 14 (placed carriers).

Let a family of codes be placed by ranges (`CodeRanges`) with the identity of the range of every code a member
(`full`: `emb_t emb_tᴴ` is a member at the ambient chart, as for codes with `P = 1`). Then the coordinates of every word
in the codes are placed at the ambient chart of the word restricted to the range of its isometry
(`CodeRanges.wordChart`), whose identity is a member, and a member between two words (`CodeRanges.WordMem`) is a member
of the bank at these charts. With the letters of a record datum placed on words, the member frame of the merged frame
of a resolution of the regular frame is placed (`CodeRanges.framePlacement`): the lines of each sort at the range chart
of its code, the frame on the ambient word of the frame word at its chart.

At this placement the frame unit, the slotwise product and its adjoint, the passage of a line through the frame and
the passages of the codes through the charged letters are members (`CodeRanges.fullUnit_mem`, `fullMul_mem`,
`fullMul_adjoint_mem`, `lineCableMat_mem`, `chargedPass_mem`); the counits, products and crossings of the lines are
members by `CodeRanges.lineCounit_frob_mem`, `mulAcross_frob_mem` and `crossAcross_frob_mem`; the cable of a carrier
over a word is a member when its passages through the codes are (`CodeRanges.cable_mem`), in particular its passage
through the frame.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word CategoryTheory
open SymPlGH.Record.Direct (emptyChart)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp

namespace CodeRanges

section Charts

variable {a b : ℕ} {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] {u : Fin a → Bool}
  {v : Fin b → Bool} {p : Fin a → (Lp).PortCurrent} {p' : Fin b → (Lp).PortCurrent}
  {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ}

/-- A member at an output chart, followed by an isometry, is a member at the restricted output chart. -/
theorem bank_chartOut {E : Matrix J J' ℂ} {X : Matrix J' I ℂ}
    (h : E * X ∈ (Lp).currentCodeMapBank u v p p' A B) : X ∈ (Lp).currentCodeMapBank u v p p' A (B * E) := by
  obtain ⟨G, g, live, hG⟩ := h
  exact ⟨G, g, live, by rw [hG]; simp only [Matrix.mul_assoc]⟩

/-- A member at an input chart, preceded by the adjoint of an isometry, is a member at the restricted input chart. -/
theorem bank_chartIn {E : Matrix I I' ℂ} {X : Matrix J I' ℂ}
    (h : X * Eᴴ ∈ (Lp).currentCodeMapBank u v p p' A B) : X ∈ (Lp).currentCodeMapBank u v p p' (A * E) B := by
  obtain ⟨G, g, live, hG⟩ := h
  exact ⟨G, g, live, by rw [hG, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]⟩

end Charts

section Words

variable {τ : Type} [Fintype τ] [DecidableEq τ] {F : Codes.FrobCodeFamily τ} {V W : ℕ → F.Carrier (Fin q)}
  (Cr : CodeRanges D period F V W)

/-! ### The charts of the words in the codes -/

/-- **The chart of the coordinates of a word in the codes**: its ambient chart on the range of its isometry. -/
abbrev wordChart (w : List τ) : Matrix (Fin (len (Cr.wordAmb w)) → Fin q ⊕ Fin q) (F.word w) ℂ :=
  Cr.wordAmbChart w * Cr.wordEmb w

/-- The chart of a word is an isometry. -/
theorem wordChart_iso (w : List τ) : (Cr.wordChart w)ᴴ * Cr.wordChart w = 1 :=
  rangeChart_iso (Cr.wordAmbChart_iso w) (Cr.wordEmb_iso w)

/-- The chart of a word vanishes at pins whose shore sides differ from those of the ambient word. -/
theorem wordChart_typed (w : List τ) :
    ∀ z, ¬ (∀ j, shoreSide (z j) = shores (Cr.wordAmb w) j) → ∀ x, Cr.wordChart w z x = 0 :=
  rangeChart_typed (Cr.wordAmb w) (Cr.wordEmb w) (Cr.wordAmbChart_typed w)

/-- The chart of a word has algebraic entries. -/
theorem wordChart_algebraic (w : List τ) : ∀ z x, IsAlgebraic ℚ (Cr.wordChart w z x) :=
  rangeChart_algebraic (Cr.wordAmbChart_algebraic w) (Cr.wordEmb_algebraic w)

/-- **The chart of an appended word** is the ordered product of the charts of its two parts. -/
theorem wordChart_append (u v : List τ) :
    (orderedProductChart (Cr.wordChart u) (Cr.wordChart v)).submatrix
      (fun pins => pins ∘ Fin.cast (Cr.len_wordAmb_append u v).symm) (wordAppend (fun s => (F.code s).H) u v) =
      Cr.wordChart (u ++ v) := by
  show _ = Cr.wordAmbChart (u ++ v) * Cr.wordEmb (u ++ v)
  rw [← Cr.wordAmbChart_append u v, Cr.wordEmb_append u v, Matrix.submatrix_mul_equiv,
    orderedProductChart_mul_kronecker]

/-- The chart of a word with a letter in front is the ordered product of the chart of the letter and that of the
word. -/
theorem wordChart_cons (t : τ) (w : List τ) :
    Cr.wordChart (t :: w) = orderedProductChart (Cr.codeChart t) (Cr.wordChart w) := by
  show orderedProductChart (Cr.ambChart t) (Cr.wordAmbChart w) * (Cr.emb t ⊗ₖ Cr.wordEmb w) = _
  rw [orderedProductChart_mul_kronecker]

/-- The chart of a one-letter word is the chart of the code of the letter. -/
theorem wordChart_single (t : τ) (h : len (Cr.wordAmb [t]) = len (Cr.amb t)) :
    (Cr.codeChart t).submatrix (fun pins => pins ∘ Fin.cast h.symm) (wordOne (fun s => (F.code s).H) t) =
      Cr.wordChart [t] := by
  rw [wordChart, ← Cr.chart_single t h, Cr.wordEmb_single, Matrix.submatrix_mul_equiv]

/-- **A member between two words in the codes is a member of the bank at their charts.** -/
theorem WordMem.mem_wordChart {u u' : List τ} {M : Matrix (F.word u') (F.word u) ℂ} (h : Cr.WordMem M) :
    M ∈ (Lp).currentCodeMapBank (shores (Cr.wordAmb u)) (shores (Cr.wordAmb u')) (currents (Cr.wordAmb u))
      (currents (Cr.wordAmb u')) (Cr.wordChart u) (Cr.wordChart u') := by
  unfold WordMem at h
  exact bank_chartIn (bank_chartOut (by simpa only [Matrix.mul_assoc] using h))

/-- The shores (or the currents) of the ambient word of an appended word, split into the two parts. -/
theorem pins_wordAmb_split {T : Type} (g : ∀ X : Word (Letter (Lp)), Fin (len X) → T)
    (hg : ∀ X Y, g (.tensor X Y) = Fin.append (g X) (g Y)) (u v : List τ) :
    g (Cr.wordAmb (u ++ v)) ∘ Fin.cast (Cr.len_wordAmb_append u v).symm =
      Fin.append (g (Cr.wordAmb u)) (g (Cr.wordAmb v)) := by
  rw [← Cr.pins_wordAmb_append g hg u v]
  all_goals rfl

/-- The chart of a concatenation, reindexed along the splitting of the pins and the points, is the ordered product of
the charts of the two words. -/
theorem wordChart_split (u v : List τ) :
    (Cr.wordChart (u ++ v)).submatrix (fun pins => pins ∘ Fin.cast (Cr.len_wordAmb_append u v).symm.symm)
      (wordAppend (fun s => (F.code s).H) u v).symm = orderedProductChart (Cr.wordChart u) (Cr.wordChart v) := by
  rw [← Cr.wordChart_append u v, Matrix.submatrix_submatrix]
  ext pins x
  simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.apply_symm_apply]
  rfl

/-- **A member out of an appended word is a member out of its two parts side by side.** -/
theorem bank_split_in {b : ℕ} {J : Type} [Fintype J] {v' : Fin b → Bool} {q' : Fin b → (Lp).PortCurrent}
    {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ} (u v : List τ) {M : Matrix J (F.word (u ++ v)) ℂ}
    (h : M ∈ (Lp).currentCodeMapBank (shores (Cr.wordAmb (u ++ v))) v' (currents (Cr.wordAmb (u ++ v))) q'
      (Cr.wordChart (u ++ v)) B) :
    M.submatrix id (wordAppend (fun s => (F.code s).H) u v).symm ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (Cr.wordAmb u)) (shores (Cr.wordAmb v))) v'
      (Fin.append (currents (Cr.wordAmb u)) (currents (Cr.wordAmb v))) q'
      (orderedProductChart (Cr.wordChart u) (Cr.wordChart v)) B :=
  (Lp).currentCodeMapBank_recastCuts h (Cr.len_wordAmb_append u v).symm rfl
    (Cr.pins_wordAmb_split shores shores_tensor u v) rfl (Cr.pins_wordAmb_split currents currents_tensor u v) rfl
    (wordAppend (fun s => (F.code s).H) u v).symm (Equiv.refl J) (Cr.wordChart_split u v) rfl

/-- **A member into an appended word is a member into its two parts side by side.** -/
theorem bank_split_out {a : ℕ} {I : Type} [Fintype I] {u' : Fin a → Bool} {p' : Fin a → (Lp).PortCurrent}
    {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ} (u v : List τ) {M : Matrix (F.word (u ++ v)) I ℂ}
    (h : M ∈ (Lp).currentCodeMapBank u' (shores (Cr.wordAmb (u ++ v))) p' (currents (Cr.wordAmb (u ++ v)))
      A (Cr.wordChart (u ++ v))) :
    M.submatrix (wordAppend (fun s => (F.code s).H) u v).symm id ∈ (Lp).currentCodeMapBank u'
      (Fin.append (shores (Cr.wordAmb u)) (shores (Cr.wordAmb v))) p'
      (Fin.append (currents (Cr.wordAmb u)) (currents (Cr.wordAmb v)))
      A (orderedProductChart (Cr.wordChart u) (Cr.wordChart v)) :=
  (Lp).currentCodeMapBank_recastCuts h rfl (Cr.len_wordAmb_append u v).symm rfl
    (Cr.pins_wordAmb_split shores shores_tensor u v) rfl (Cr.pins_wordAmb_split currents currents_tensor u v)
    (Equiv.refl I) (wordAppend (fun s => (F.code s).H) u v).symm rfl (Cr.wordChart_split u v)

/-- **A member out of a one-letter word is a member out of the ambient word of the code of the letter.** -/
theorem bank_single_in {b : ℕ} {J : Type} [Fintype J] {v' : Fin b → Bool} {q' : Fin b → (Lp).PortCurrent}
    {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ} (t : τ) {M : Matrix J (F.word [t]) ℂ}
    (h : M ∈ (Lp).currentCodeMapBank (shores (Cr.wordAmb [t])) v' (currents (Cr.wordAmb [t])) q' (Cr.wordChart [t])
      B) :
    M.submatrix id (wordOne (fun s => (F.code s).H) t).symm ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) v'
      (currents (Cr.amb t)) q' (Cr.codeChart t) B := by
  refine (Lp).currentCodeMapBank_recastCuts h rfl rfl ?_ rfl ?_ rfl (wordOne (fun s => (F.code s).H) t).symm
    (Equiv.refl J) ?_ rfl
  · exact (Cr.pins_single shores shores_tensor t rfl).symm
  · exact (Cr.pins_single currents currents_tensor t rfl).symm
  · rw [← Cr.wordChart_single t rfl, Matrix.submatrix_submatrix]
    ext pins x
    simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.apply_symm_apply]
    rfl

/-! ### The identities of the ranges -/

variable (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
  (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))

include full in
/-- **The range projection of every word in the codes is a member**, when those of the codes are. -/
theorem wordEmb_mul_conj_mem (ew : EmptyWire D period) : ∀ w : List τ,
    Cr.wordEmb w * (Cr.wordEmb w)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.wordAmb w)) (shores (Cr.wordAmb w))
      (currents (Cr.wordAmb w)) (currents (Cr.wordAmb w)) (Cr.wordAmbChart w) (Cr.wordAmbChart w)
  | [] => by
    have e : Cr.wordEmb [] * (Cr.wordEmb [])ᴴ = (1 : Matrix (wordOf Cr.I []) (wordOf Cr.I []) ℂ) := by
      rw [Cr.mul_conj_wordEmb_nil]
      ext ⟨⟩ ⟨⟩
      rfl
    rw [e]
    exact ew
  | t :: w => by
    have pair := (Lp).currentCodeMapBank_parallel (full t) (wordEmb_mul_conj_mem ew w)
    rw [Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker] at pair
    have h := (Lp).currentCodeMapBank_recastCuts (u' := shores (Cr.wordAmb (t :: w)))
      (v' := shores (Cr.wordAmb (t :: w))) (p' := currents (Cr.wordAmb (t :: w)))
      (q' := currents (Cr.wordAmb (t :: w))) (A' := Cr.wordAmbChart (t :: w)) (B' := Cr.wordAmbChart (t :: w))
      pair rfl rfl (shores_tensor _ _).symm (shores_tensor _ _).symm (currents_tensor _ _).symm
      (currents_tensor _ _).symm (Equiv.refl (Cr.I t × wordOf Cr.I w)) (Equiv.refl (Cr.I t × wordOf Cr.I w)) rfl rfl
    exact h

include full in
/-- The identity of a code is in the bank of current code maps at its chart. -/
theorem codeChart_wire (t : τ) :
    (1 : Matrix (F.code t).H (F.code t).H ℂ) ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
      (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.codeChart t) (Cr.codeChart t) :=
  (Lp).currentCodeMapBank_rangeWire (full t)

include full in
/-- The identity of a word is in the bank of current code maps at its chart. -/
theorem wordChart_wire (ew : EmptyWire D period) (w : List τ) :
    (1 : Matrix (F.word w) (F.word w) ℂ) ∈ (Lp).currentCodeMapBank (shores (Cr.wordAmb w)) (shores (Cr.wordAmb w))
      (currents (Cr.wordAmb w)) (currents (Cr.wordAmb w)) (Cr.wordChart w) (Cr.wordChart w) :=
  (Lp).currentCodeMapBank_rangeWire (Cr.wordEmb_mul_conj_mem full ew w)

/-! ### The structure maps of the codes at the code charts -/

include full in
/-- **The unit of a code is a member at its chart.** -/
theorem codeUnit_mem (t : τ) : (F.code t).η ∈ (Lp).currentCodeMapBank (shores (.empty : Word (Letter (Lp))))
    (shores (Cr.amb t)) (currents (.empty : Word (Letter (Lp)))) (currents (Cr.amb t)) (emptyChart q)
    (Cr.codeChart t) := by
  have h := (Lp).currentCodeMapBank_rangeOut (Cr.ambIso t) (Cr.unitMem t) (full t)
  rwa [Cr.unitEq t] at h

include full in
/-- **The product of a code is a member at its chart.** -/
theorem codeMul_mem (t : τ) : (F.code t).m ∈ (Lp).currentCodeMapBank
    (Fin.append (shores (Cr.amb t)) (shores (Cr.amb t))) (shores (Cr.amb t))
    (Fin.append (currents (Cr.amb t)) (currents (Cr.amb t))) (currents (Cr.amb t))
    (orderedProductChart (Cr.codeChart t) (Cr.codeChart t)) (Cr.codeChart t) := by
  have h := (Lp).currentCodeMapBank_compress (orderedProductChart_isometry _ _ (Cr.ambIso t) (Cr.ambIso t))
    (Cr.ambIso t) ((Lp).currentCodeMapBank_rangeProj_parallel (full t) (full t)) (Cr.mulMem t) (full t)
  rwa [Cr.mulEq t, orderedProductChart_mul_kronecker] at h

include full in
/-- **The crossing of two codes is a member at their charts.** -/
theorem codeCross_mem (s t : τ) : F.T s t ∈ (Lp).currentCodeMapBank
    (Fin.append (shores (Cr.amb s)) (shores (Cr.amb t))) (Fin.append (shores (Cr.amb t)) (shores (Cr.amb s)))
    (Fin.append (currents (Cr.amb s)) (currents (Cr.amb t))) (Fin.append (currents (Cr.amb t)) (currents (Cr.amb s)))
    (orderedProductChart (Cr.codeChart s) (Cr.codeChart t))
    (orderedProductChart (Cr.codeChart t) (Cr.codeChart s)) := by
  have h := (Lp).currentCodeMapBank_compress (orderedProductChart_isometry _ _ (Cr.ambIso s) (Cr.ambIso t))
    (orderedProductChart_isometry _ _ (Cr.ambIso t) (Cr.ambIso s))
    ((Lp).currentCodeMapBank_rangeProj_parallel (full s) (full t)) (Cr.crossMem s t)
    ((Lp).currentCodeMapBank_rangeProj_parallel (full t) (full s))
  rwa [Cr.crossEq s t, orderedProductChart_mul_kronecker, orderedProductChart_mul_kronecker] at h

include full in
/-- **The half-passage of a code through a letter of charge `±1` is a member** at the chart of the code and the pin
chart of the letter. -/
theorem chargedPass_mem (Cp : FramedCyclicPresentation D period) (positive : 0 < q)
    (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) (t : τ) :
    (chargedSel period V W (Charged.chargeOf period a)).pass t ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (Cr.amb t)) (shores (chargedLetterWord D period a)))
      (Fin.append (shores (chargedLetterWord D period a)) (shores (Cr.amb t)))
      (Fin.append (currents (Cr.amb t)) (currents (chargedLetterWord D period a)))
      (Fin.append (currents (chargedLetterWord D period a)) (currents (Cr.amb t)))
      (orderedProductChart (Cr.codeChart t) (wordPinChart (chargedLetterWord D period a)))
      (orderedProductChart (wordPinChart (chargedLetterWord D period a)) (Cr.codeChart t)) := by
  have h := (Lp).currentCodeMapBank_compress (orderedProductChart_isometry _ _ (Cr.ambIso t) (letter_iso a))
    (orderedProductChart_isometry _ _ (letter_iso a) (Cr.ambIso t))
    ((Lp).currentCodeMapBank_rangeProj_oneRight (full t) (letter_wire Cp positive a)) (Cr.passMem a ha t)
    ((Lp).currentCodeMapBank_rangeProj_oneLeft (letter_wire Cp positive a) (full t))
  rw [Cr.passEq a ha t, orderedProductChart_mul_kronecker, orderedProductChart_mul_kronecker, Matrix.mul_one] at h
  exact h

/-! ### The cable of a carrier over a word -/

/-- The chart of the empty word is `1`. -/
theorem wordChart_nil_apply (z : Fin (len (Cr.wordAmb [])) → Fin q ⊕ Fin q) (x : F.word []) :
    Cr.wordChart [] z x = 1 := by
  have : Unique (wordOf Cr.I []) := ⟨⟨()⟩, fun _ => rfl⟩
  show (Cr.wordAmbChart [] * Cr.wordEmb []) z x = 1
  rw [Matrix.mul_apply, Fintype.sum_unique]
  simp only [wordEmb_nil_apply, mul_one]
  rfl

/-- The ordered product with the chart of the empty word on the left is the ordered product with the empty chart. -/
theorem orderedProductChart_wordChart_nil_left {n : ℕ} {Y : Type} (H : Matrix (Fin n → Fin q ⊕ Fin q) Y ℂ) :
    orderedProductChart (Cr.wordChart []) H = (orderedProductChart (emptyChart q) H : Matrix _ (Unit × Y) ℂ) := by
  ext pins x
  simp only [orderedProductChart, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, wordChart_nil_apply, id]
  rfl

/-- The ordered product with the chart of the empty word on the right is the ordered product with the empty chart. -/
theorem orderedProductChart_wordChart_nil_right {n : ℕ} {Y : Type} (H : Matrix (Fin n → Fin q ⊕ Fin q) Y ℂ) :
    orderedProductChart H (Cr.wordChart []) = (orderedProductChart H (emptyChart q) : Matrix _ (Y × Unit) ℂ) := by
  ext pins x
  simp only [orderedProductChart, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, wordChart_nil_apply, id]
  rfl

include full in
/-- **The cable of a carrier over a word is a member** (Lemma 13.19: the carrier passes the letters of the word one by
one) at the chart of the word and the chart of the carrier, when the passages of the carrier through the codes are
members at their charts. -/
theorem cable_mem (ew : EmptyWire D period) {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] {x : Fin n → Bool}
    {pc : Fin n → (Lp).PortCurrent} {H : Matrix (Fin n → Fin q ⊕ Fin q) Y ℂ} (isoH : Hᴴ * H = 1)
    (wireH : (1 : Matrix Y Y ℂ) ∈ (Lp).currentCodeMapBank x x pc pc H H) (V' : F.Carrier Y)
    (hpass : ∀ t, V'.pass t ∈ (Lp).currentCodeMapBank (Fin.append (shores (Cr.amb t)) x)
      (Fin.append x (shores (Cr.amb t))) (Fin.append (currents (Cr.amb t)) pc) (Fin.append pc (currents (Cr.amb t)))
      (orderedProductChart (Cr.codeChart t) H) (orderedProductChart H (Cr.codeChart t))) :
    ∀ w : List τ, V'.cable w ∈ (Lp).currentCodeMapBank (Fin.append (shores (Cr.wordAmb w)) x)
      (Fin.append x (shores (Cr.wordAmb w))) (Fin.append (currents (Cr.wordAmb w)) pc)
      (Fin.append pc (currents (Cr.wordAmb w))) (orderedProductChart (Cr.wordChart w) H)
      (orderedProductChart H (Cr.wordChart w))
  | [] => by
    let src : F.word [] × Y ≃ Y :=
      @Equiv.mk (F.word [] × Y) Y Prod.snd (fun y => ((), y)) (fun _ => rfl) (fun _ => rfl)
    let tgt : Y × F.word [] ≃ Y :=
      @Equiv.mk (Y × F.word []) Y Prod.fst (fun y => (y, ())) (fun _ => rfl) (fun _ => rfl)
    have h := (Lp).currentCodeMapBank_recastCuts wireH (Nat.zero_add n) rfl
      (Fine.append_emptyLeft (shores (.empty : Word (Letter (Lp)))) x)
      (Fine.append_emptyRight (shores (.empty : Word (Letter (Lp)))) x)
      (Fine.append_emptyLeft (currents (.empty : Word (Letter (Lp)))) pc)
      (Fine.append_emptyRight (currents (.empty : Word (Letter (Lp)))) pc) src tgt
      ((Fine.chart_emptyLeft H).trans (Cr.orderedProductChart_wordChart_nil_left H).symm)
      ((Fine.chart_emptyRight H).trans (Cr.orderedProductChart_wordChart_nil_right H).symm)
    exact h
  | t :: w => by
    have h := (Lp).currentCodeMapBank_orderedCable (rangeChart_iso (Cr.ambIso t) (Cr.embIso t))
      (Cr.wordChart_iso w) isoH (V'.pass t) (V'.cable w) (Cr.codeChart_wire full t) (Cr.wordChart_wire full ew w)
      (hpass t) (cable_mem ew isoH wireH V' hpass w)
    have r := (Lp).currentCodeMapBank_recastCuts (u' := Fin.append (shores (Cr.wordAmb (t :: w))) x)
      (v' := Fin.append x (shores (Cr.wordAmb (t :: w)))) (p' := Fin.append (currents (Cr.wordAmb (t :: w))) pc)
      (q' := Fin.append pc (currents (Cr.wordAmb (t :: w))))
      (A' := orderedProductChart (Cr.wordChart (t :: w)) H) (B' := orderedProductChart H (Cr.wordChart (t :: w)))
      h rfl rfl (congrArg (fun z => Fin.append z x) (shores_tensor _ _).symm)
      (congrArg (Fin.append x) (shores_tensor _ _).symm)
      (congrArg (fun z => Fin.append z pc) (currents_tensor _ _).symm)
      (congrArg (Fin.append pc) (currents_tensor _ _).symm)
      (Equiv.refl _) (Equiv.refl _) (by rw [Cr.wordChart_cons]; rfl) (by rw [Cr.wordChart_cons]; rfl)
    exact r

/-! ### The frame of a family in coordinates -/

/-- **The unit of the full frame is a member** (Theorem 13.16 and Lemma 13.19): the units of the letters of the frame
word. -/
theorem fullUnit_mem (ew : EmptyWire D period) (C : F.Coords) :
    vecCol (fun t => C.fullUnit t ()) ∈ (Lp).currentCodeMapBank (shores (.empty : Word (Letter (Lp))))
      (shores (Cr.wordAmb C.frameWord)) (currents (.empty : Word (Letter (Lp)))) (currents (Cr.wordAmb C.frameWord))
      (emptyChart q) (Cr.wordChart C.frameWord) := by
  have h := Cr.diagMem_wordUnit ew C.frameWord
  unfold DiagMem WordMem at h
  rw [Cr.mul_conj_wordEmb_nil] at h
  exact bank_chartOut (E := Cr.wordEmb C.frameWord) (X := vecCol fun t => C.fullUnit t ()) h

/-- **The slotwise product of the full frame is a member** (Theorem 13.16 and Lemma 13.19). -/
theorem fullMul_mem (ew : EmptyWire D period) (C : F.Coords) : C.fullMul ∈ (Lp).currentCodeMapBank
    (Fin.append (shores (Cr.wordAmb C.frameWord)) (shores (Cr.wordAmb C.frameWord))) (shores (Cr.wordAmb C.frameWord))
    (Fin.append (currents (Cr.wordAmb C.frameWord)) (currents (Cr.wordAmb C.frameWord)))
    (currents (Cr.wordAmb C.frameWord)) (orderedProductChart (Cr.wordChart C.frameWord) (Cr.wordChart C.frameWord))
    (Cr.wordChart C.frameWord) :=
  Cr.bank_split_in C.frameWord C.frameWord (WordMem.mem_wordChart Cr (Cr.diagMem_wordMul ew C.frameWord))

/-- **The adjoint of the slotwise product of the full frame is a member**, on a palette closed under adjoints. -/
theorem fullMul_adjoint_mem (ew : EmptyWire D period) (adj : (Lp).AdjointClosed) (C : F.Coords) :
    C.fullMulᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.wordAmb C.frameWord))
      (Fin.append (shores (Cr.wordAmb C.frameWord)) (shores (Cr.wordAmb C.frameWord)))
      (currents (Cr.wordAmb C.frameWord))
      (Fin.append (currents (Cr.wordAmb C.frameWord)) (currents (Cr.wordAmb C.frameWord)))
      (Cr.wordChart C.frameWord) (orderedProductChart (Cr.wordChart C.frameWord) (Cr.wordChart C.frameWord)) :=
  adj (Cr.fullMul_mem ew C)

/-- **The passage of a code line through the full frame is a member** (Lemma 13.19): the cable of the line over the
frame word. -/
theorem lineCableMat_mem (ew : EmptyWire D period) (C : F.Coords) (s : τ) : C.lineCableMat s ∈ (Lp).currentCodeMapBank
    (Fin.append (shores (Cr.amb s)) (shores (Cr.wordAmb C.frameWord)))
    (Fin.append (shores (Cr.wordAmb C.frameWord)) (shores (Cr.amb s)))
    (Fin.append (currents (Cr.amb s)) (currents (Cr.wordAmb C.frameWord)))
    (Fin.append (currents (Cr.wordAmb C.frameWord)) (currents (Cr.amb s)))
    (orderedProductChart (Cr.codeChart s) (Cr.wordChart C.frameWord))
    (orderedProductChart (Cr.wordChart C.frameWord) (Cr.codeChart s)) := by
  have h := Cr.bank_split_out C.frameWord [s] (WordMem.mem_wordChart Cr (Cr.diagMem_crossOver ew s C.frameWord))
  have r := (Lp).currentCodeMapBank_recastCuts
    (u' := Fin.append (shores (Cr.amb s)) (shores (Cr.wordAmb C.frameWord)))
    (v' := Fin.append (shores (Cr.wordAmb C.frameWord)) (shores (Cr.amb s)))
    (p' := Fin.append (currents (Cr.amb s)) (currents (Cr.wordAmb C.frameWord)))
    (q' := Fin.append (currents (Cr.wordAmb C.frameWord)) (currents (Cr.amb s)))
    (A' := orderedProductChart (Cr.codeChart s) (Cr.wordChart C.frameWord))
    (B' := orderedProductChart (Cr.wordChart C.frameWord) (Cr.codeChart s))
    h rfl rfl (shores_tensor _ _)
    (congrArg (Fin.append (shores (Cr.wordAmb C.frameWord))) (pins_tensor_empty shores shores_tensor (Cr.amb s)))
    (currents_tensor _ _)
    (congrArg (Fin.append (currents (Cr.wordAmb C.frameWord))) (pins_tensor_empty currents currents_tensor (Cr.amb s)))
    (wordCons (fun t => (F.code t).H) s C.frameWord).symm
    ((Equiv.refl _).prodCongr (wordOne (fun t => (F.code t).H) s).symm) ?_ ?_
  · exact r
  · rw [Cr.wordChart_cons]
    rfl
  · rw [← Cr.wordChart_single s rfl]
    ext pins x
    simp only [orderedProductChart, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id, Equiv.prodCongr_apply,
      Prod.map, Equiv.refl_apply, Equiv.apply_symm_apply]
    rfl

end Words

/-! ## The member frame at a record datum -/

section Placement

variable {L : ExactFieldPresentation} (E : RecordDatum L)

/-- **The line coordinates of the code lines of a family** (Lemma 13.19): the coordinates of the code of each sort. -/
def frobLineCoords (F : Codes.FrobCodeFamily E.sorts) : LineCoords E (Sigma.fst : F.LineP → E.sorts) where
  LineX s := (F.code s).H
  lineEquiv s := Equiv.sigmaSubtype s

variable {F : Codes.FrobCodeFamily E.sorts}

/-- The counit of the lines of a sort is the adjoint of the unit of its code. -/
theorem lineCounit_frob (s : E.sorts) : (frobLineCoords E F).lineCounit F.lineUnit s = (F.code s).ηᴴ := by
  ext u y
  rfl

/-- The product of the lines of a sort is the product of its code. -/
theorem mulAcross_frob (s : E.sorts) : (frobLineCoords E F).mulAcross F.lineMul s s = (F.code s).m := by
  ext z ⟨x, y⟩
  exact F.lineMul_mk s z x y

/-- The crossing of the lines of two sorts is the crossing of their codes. -/
theorem crossAcross_frob (s t : E.sorts) : (frobLineCoords E F).crossAcross F.lineCross s t t s = F.T s t := by
  ext ⟨g, g'⟩ ⟨h, h'⟩
  exact F.lineCross_mk s t h h' g g'

/-- The passage of a line through the frame, on the line coordinates of its sort, is the cable of the line. -/
theorem linePass_frob (C : F.Coords) (s : E.sorts) (a : C.frameCode.H × (F.code s).H)
    (c : (F.code s).H × C.frameCode.H) :
    C.linePass ((frobLineCoords E F).linePt a.2) a.1 ((frobLineCoords E F).linePt c.1) c.2 = C.lineCableMat s a c :=
  C.linePass_mk s a.2 a.1 c.1 c.2

variable {V W : ℕ → F.Carrier (Fin q)} (Cr : CodeRanges D period F V W)
  (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
    (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))
  (ew : EmptyWire D period) (C : F.Coords)
  (letterWord : Fin E.letters → Word (Letter (Lp)))
  (letterChart : ∀ a, Matrix (Fin (len (letterWord a)) → Fin q ⊕ Fin q) (Fin (E.letterDim a)) ℂ)
  (letterIso : ∀ a, (letterChart a)ᴴ * letterChart a = 1)
  (letterTyped : ∀ a z, ¬ (∀ j, shoreSide (z j) = shores (letterWord a) j) → ∀ x, letterChart a z x = 0)
  (letterWire : ∀ a, (1 : Matrix (Fin (E.letterDim a)) (Fin (E.letterDim a)) ℂ) ∈ (Lp).currentCodeMapBank
    (shores (letterWord a)) (shores (letterWord a)) (currents (letterWord a)) (currents (letterWord a))
    (letterChart a) (letterChart a))

/-- **The member frame of a family placed by ranges, at a record datum** (Theorem 13.16, Lemmas 13.19 and 13.28 and
Section 14): the lines of each sort at the range chart of its code, the letters of the datum on their words, and the
full frame on the ambient word of the frame word at its chart. -/
def framePlacement : LinePlacement E (Sigma.fst : F.LineP → E.sorts) C.frameCode.H (Rp := Lp) where
  toLineCoords := frobLineCoords E F
  lineWord := Cr.amb
  lineChart := Cr.codeChart
  lineIso t := rangeChart_iso (Cr.ambIso t) (Cr.embIso t)
  lineTyped t := rangeChart_typed (Cr.amb t) (Cr.emb t) (Cr.ambTyped t)
  lineWire := Cr.codeChart_wire full
  letterWord := letterWord
  letterChart := letterChart
  letterIso := letterIso
  letterTyped := letterTyped
  letterWire := letterWire
  emptyWire := ew
  frameWord := Cr.wordAmb C.frameWord
  frameChart := Cr.wordChart C.frameWord
  frame_iso := Cr.wordChart_iso C.frameWord
  frameTyped := Cr.wordChart_typed C.frameWord
  frame_wire := Cr.wordChart_wire full ew C.frameWord

end Placement

end CodeRanges

end SymPlGH.Evaluation.Odd.Record
