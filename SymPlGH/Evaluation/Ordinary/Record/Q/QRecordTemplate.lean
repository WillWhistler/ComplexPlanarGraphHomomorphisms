module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QSkelProgram
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledPassProgram

/-!
# The Q template of the compiled expression

See Lemma 17.27. The Q template entries of coded layers are printed by one indexed map
(`qEntriesProgram`, `qCodedEntries`). The coded layers of a closed expression with labelled references are read off its
labelled template with one marker entry per atom (`templateL_single`): every entry then carries the slot and the atom
of its layer. For the compiled expression the M program printing its labelled template from the group codes, run with
the marker entries, prints its coded layers (`compiledLayerCodesProgram_run`); with them `qCompiledTemplateProgram`
prints its Q template, the flagged labelled entries of its atoms with the occurrence numbers and its printed bit data
(`qCompiledTemplateProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record LabelProp Strand

/-! ## The Q entries of coded layers -/

section Coded

variable {Oc E : Type} (shiftE : ℕ → E → E) (atomQC : Oc → List (E × Bool))

/-- **The Q template entries of coded layers**: the flagged local entries of the code of every layer, shifted by its
slot, with the number of the layer, counted from `base`. -/
def qCodedEntries : List (ℕ × Oc) → ℕ → List (E × (Bool × ℕ))
  | [], _ => []
  | l :: Ls, base => (atomQC l.2).map (fun tb => (shiftE l.1 tb.1, (tb.2, base))) ++ qCodedEntries Ls (base + 1)

/-- The layer entries of a coded expression are its coded entries. -/
theorem qLayerEntries_coded {A : Type} (ocOf : A → Oc) : ∀ (L : List (ℕ × ℕ × A)) (base : ℕ),
    qLayerEntries shiftE (fun a => atomQC (ocOf a)) L base =
      qCodedEntries shiftE atomQC (L.map fun l => (l.1, ocOf l.2.2)) base
  | [], _ => rfl
  | l :: L, base => by rw [qLayerEntries, List.map_cons, qCodedEntries, qLayerEntries_coded ocOf L]

/-- The coded entries are the flattened entries of the codes. -/
theorem qCodedEntries_eq_flatten : ∀ (Ls : List (ℕ × Oc)) (base : ℕ),
    qCodedEntries shiftE atomQC Ls base =
      (Ls.mapIdx fun i l => (atomQC l.2).map fun tb => (shiftE l.1 tb.1, (tb.2, base + i))).flatten
  | [], _ => rfl
  | l :: Ls, base => by
    rw [qCodedEntries, qCodedEntries_eq_flatten Ls (base + 1), List.mapIdx_cons, List.flatten_cons]
    have h : ∀ i, base + 1 + i = base + (i + 1) := fun i => by omega
    simp only [Nat.add_zero, h]

variable {ob : BitEncoding Oc} {eb : BitEncoding E}
  (shiftP : Program (ℕ × E) E (prodBitEncoding natBitEncoding eb) eb)
  (atomQP : Program Oc (List (E × Bool)) ob (listBitEncoding (prodBitEncoding eb boolBitEncoding)))

/-- **The Q template entries of coded layers, costed.** -/
def qEntriesProgram : Program (List (ℕ × Oc)) (List (E × (Bool × ℕ)))
    (listBitEncoding (prodBitEncoding natBitEncoding ob))
    (listBitEncoding (prodBitEncoding eb (prodBitEncoding boolBitEncoding natBitEncoding))) := by
  let N := natBitEncoding
  let B := boolBitEncoding
  let LE := prodBitEncoding N (prodBitEncoding N ob)
  let tbClient : Program ((ℕ × ℕ) × (E × Bool)) (E × (Bool × ℕ)) (prodBitEncoding (prodBitEncoding N N)
      (prodBitEncoding eb B)) (prodBitEncoding eb (prodBitEncoding B N)) :=
    (shiftP.comp (((projectFirst N N).comp (projectFirst (prodBitEncoding N N) (prodBitEncoding eb B))).fanout
      ((projectFirst eb B).comp (projectSecond (prodBitEncoding N N) (prodBitEncoding eb B))))).fanout
      (((projectSecond eb B).comp (projectSecond (prodBitEncoding N N) (prodBitEncoding eb B))).fanout
        ((projectSecond N N).comp (projectFirst (prodBitEncoding N N) (prodBitEncoding eb B))))
  let layerClient : Program (ℕ × (ℕ × Oc)) (List (E × (Bool × ℕ))) LE
      (listBitEncoding (prodBitEncoding eb (prodBitEncoding B N))) :=
    (retainedWordRow tbClient).comp
      ((((projectFirst N ob).comp (projectSecond N (prodBitEncoding N ob))).fanout
        (projectFirst N (prodBitEncoding N ob))).fanout
        (atomQP.comp ((projectSecond N ob).comp (projectSecond N (prodBitEncoding N ob)))))
  exact (flattenFramedList _).comp ((mapFramedList layerClient).comp (enumerateFramedList (prodBitEncoding N ob)))

/-- The entries program computes the coded entries. -/
theorem qEntriesProgram_run (Ls : List (ℕ × Oc)) :
    (qEntriesProgram shiftP atomQP).run Ls = qCodedEntries (fun k x => shiftP.run (k, x)) atomQP.run Ls 0 := by
  rw [qCodedEntries_eq_flatten]
  simp only [qEntriesProgram, Program.comp_run, mapFramedList_run, enumerateFramedList_run, flattenFramedList_run]
  rw [map_mapIdx']
  congr 1
  refine congrArg (List.mapIdx · Ls) (funext fun i => funext fun l => ?_)
  simp [retainedWordRow_run]

end Coded

/-! ## The coded layers of an expression with labelled references -/

section Single

variable {n : ℕ} (s : Fin n → ℕ) {S : CouponSignature n} {nC m R : ℕ} (mk : LocalEntry m R)

private theorem shiftRefL_shiftRefL {nA : ℕ} (a b : ℕ) (e : RefEntryL m R nA nC) :
    shiftRefL a (shiftRefL b e) = shiftRefL (a + b) e := by
  simp [shiftRefL, Nat.add_assoc]

/-- **The labelled template with one marker entry per atom** lists the layers: every entry carries the slot and the
atom of its layer. -/
theorem templateL_single : ∀ {u v : List (Fin n)} (E : RefExprL S nC u v),
    RefExprL.template s (fun _ => [mk]) E = (PExpr.layers s E).map fun l => shiftRefL l.1 (placeEntryL l.2.2 mk)
  | _, _, .atom a => by simp [RefExprL.template, PExpr.layers, shiftRefL, placeEntryL]
  | _, _, .id _ => rfl
  | _, _, .comp f g => by
    simp only [RefExprL.template, PExpr.layers, List.map_append, templateL_single f, templateL_single g]
  | _, _, .tensor f g => by
    simp only [RefExprL.template, PExpr.layers, List.map_append, templateL_single f, templateL_single g,
      List.map_map]
    congr 1
    exact List.map_congr_left fun l _ => by simp only [Function.comp, shiftRefL_shiftRefL]

/-- The coupons with readers of a constant family form the same constant family. -/
theorem couponsWithReaders_const {α : Type} (x : α) :
    couponsWithReaders (S := S) (fun _ => x) (fun _ => x) = fun _ => x := by
  funext i
  refine Fin.addCases (fun c => ?_) (fun a => ?_) i
  · exact Fin.addCases_left c
  · exact Fin.addCases_right a

end Single

/-! ## The compiled expression -/

section Compiled

open Ribbon

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  (s : Fin T.letters → ℕ)

/-- The marker entry. -/
def markEntry : LocalEntry 1 1 := ((0, 0, 0, 0), (false, 0))

/-- Bits of a labelled atom. -/
abbrev refAtomLBits (nA nC : ℕ) : BitEncoding (Fin nA × TagRefsL nC) :=
  prodBitEncoding (finBitEncoding nA) (tagRefsLBits nC)

/-- The slot and the atom of a marker entry. -/
def layerCodeOfEntry {nA nC : ℕ} : Program (RefEntryL 1 1 nA nC) (ℕ × (Fin nA × TagRefsL nC))
    (refEntryLBits 1 1 nA nC) (prodBitEncoding natBitEncoding (refAtomLBits nA nC)) := by
  let B2 := prodBitEncoding boolBitEncoding (prodBitEncoding (refAtomLBits nA nC) (finBitEncoding 1))
  let mc := projectFirst (moveCodeBits 1) B2
  let rest := projectSecond (moveCodeBits 1) B2
  let slot := (projectFirst natBitEncoding _).comp ((projectSecond (finBitEncoding 4) _).comp mc)
  let atom := (projectFirst (refAtomLBits nA nC) (finBitEncoding 1)).comp ((projectSecond boolBitEncoding _).comp rest)
  exact slot.fanout atom

/-- The layer code program reads the code of an entry. -/
theorem layerCodeOfEntry_run {nA nC : ℕ} (e : RefEntryL 1 1 nA nC) :
    layerCodeOfEntry.run e = (e.1.2.1, e.2.2.1) := by
  simp [layerCodeOfEntry]

/-- **The coded layers of the compiled expression**, from the group codes: its labelled template with marker entries,
read entry by entry. -/
def compiledLayerCodesProgram : Program (List (GroupCode M))
    (List (ℕ × (Fin (withReaders T.signature).coupons × TagRefsL (1 + 2 * N))))
    (listBitEncoding (groupCodeBits M))
    (listBitEncoding (prodBitEncoding natBitEncoding (refAtomLBits (withReaders T.signature).coupons (1 + 2 * N)))) :=
  (mapFramedList layerCodeOfEntry).comp
    (compiledTemplateSLProgram ρ roleCode s (m := 1) (R := 1) (fun _ => [markEntry]) (fun _ => [markEntry]))

end Compiled

/-! ## The Q template of the compiled expression -/

section CompiledQ

open Ribbon

/-- The per-strand lists have bounded length and bounded entries. -/
theorem mem_perStrand {n : ℕ} (nb : Fin n → ℕ) (s : Fin n → ℕ) : ∀ (u : List (Fin n)) (f : WordBit nb u → ℕ),
    ∀ l ∈ perStrand nb s u f, l.length ≤ LabelProp.wordBits nb u ∧ ∀ y ∈ l, ∃ b, y = f b
  | [], _, l, hl => by simp [perStrand] at hl
  | x :: w, f, l, hl => by
    simp only [perStrand, List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate] at hl
    rcases hl with rfl | ⟨-, rfl⟩ | hl
    · refine ⟨by simp only [List.length_map, List.length_finRange, LabelProp.wordBits, List.map_cons, List.sum_cons]
                 omega, fun y hy => ?_⟩
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨_, rfl⟩
    · exact ⟨Nat.zero_le _, fun y hy => absurd hy List.not_mem_nil⟩
    · obtain ⟨h1, h2⟩ := mem_perStrand nb s w _ l hl
      refine ⟨by simp only [LabelProp.wordBits, List.map_cons, List.sum_cons] at h1 ⊢; omega, fun y hy => ?_⟩
      obtain ⟨b, rfl⟩ := h2 y hy
      exact ⟨_, rfl⟩

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  (s : Fin T.letters → ℕ) (nb : Fin T.letters → ℕ) {m R : ℕ}
  (couponLQ : Fin (withReaders T.signature).coupons → List (LocalEntry m R × Bool))

/-- The number of input strands of a coupon. -/
def couponInW (c : Fin (withReaders T.signature).coupons) : ℕ := strandLen s ((withReaders T.signature).input c)

/-- The offsets of the output bits of a coupon on its output strands. -/
def couponOffs (c : Fin (withReaders T.signature).coupons) : List (List ℕ) :=
  perStrand nb s ((withReaders T.signature).output c) (bitIdx nb ((withReaders T.signature).output c))

/-- The number of output bits of a coupon. -/
def couponBits (c : Fin (withReaders T.signature).coupons) : ℕ :=
  LabelProp.wordBits nb ((withReaders T.signature).output c)

/-- The common bound of the tables of the coupons. -/
def couponBound : ℕ :=
  Finset.univ.sup fun c : Fin (withReaders T.signature).coupons =>
    couponInW s c + couponBits nb c + (couponOffs s nb c).length

/-- Bits of a local entry. -/
abbrev qLocalEntryBits (m R : ℕ) : BitEncoding (LocalEntry m R) :=
  prodBitEncoding (moveCodeBits m) (prodBitEncoding boolBitEncoding (finBitEncoding R))

end CompiledQ

end SymPlGH.Evaluation.Ordinary.TypedRecord
