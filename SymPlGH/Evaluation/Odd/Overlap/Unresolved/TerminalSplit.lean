module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SplitProgram
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.EvaluationStatements

/-!
# The split of the terminal computation

See Lemma 10.8 and Theorem 15.22.

For a spinor list in terminal form, a block of a zero spinor makes the overlap zero
(`overlapValue_eq_zero_of_block`). Otherwise every block is a pair block on paired sites or a block
on labelled sites (`classFit_of_nonzero`), and the overlap is the sign of the two reorderings times
the overlap on the labelled positions times the overlap on the paired positions
(`overlapValue_split`). The two parts satisfy the predicates of `LabelledEvaluation` and
`PairEvaluation`. The parity table of the spinors comes from their homogeneity
(`exists_parityTable`). Hence `terminalSplit : TerminalSplit`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open Doubling (blockBits)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- Valid assignments have valid letters. -/
theorem validLetters_of_mem : ∀ (ts : List (Fin S.types)) (ℓ : List ℕ),
    ℓ ∈ Factor.validLists ts → Doubling.ValidLetters ts ℓ
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, h => by
    have := (Factor.mem_validLists [] _).mp h
    simp at this
  | _ :: _, [], h => by
    have := (Factor.mem_validLists _ []).mp h
    simp at this
  | t :: ts, a :: rest, h => by
    have hm := (Factor.mem_validLists (t :: ts) (a :: rest)).mp h
    have h0 := hm.2 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    refine List.Forall₂.cons h0 ?_
    apply validLetters_of_mem ts rest
    refine (Factor.mem_validLists ts rest).mpr ⟨by simpa using hm.1, fun j hj ht => ?_⟩
    have := hm.2 (j + 1) (by simpa using hj) (by simpa using ht)
    simpa using this

/-- **A parity table of homogeneous spinors.** -/
theorem exists_parityTable {spinors : SpinorList L S} (h : Doubling.Homogeneous spinors) :
    ∃ par, ParityTable spinors par := by
  classical
  refine ⟨fun k => if hk : ∃ ℓ ∈ Factor.validLists (spinors.sites k), spinors.coeff k ℓ ≠ 0 then
    (letterParities S (spinors.sites k) hk.choose).sum else 0, ?_⟩
  intro k ℓ hℓ hne
  have hk : ∃ ℓ ∈ Factor.validLists (spinors.sites k), spinors.coeff k ℓ ≠ 0 := ⟨ℓ, hℓ, hne⟩
  simp only [hk, ↓reduceDIte]
  exact h k ℓ _ (validLetters_of_mem _ _ hℓ) (validLetters_of_mem _ _ hk.choose_spec.1) hne
    hk.choose_spec.2

/-- **A block of a zero spinor makes the overlap zero.** -/
theorem overlapValue_eq_zero_of_block (spinors : SpinorList L S) (conj : L.K →+* L.K)
    {raw : RawProductPair S spinors.size} {β : Block spinors.size} (hβ : β ∈ raw.2.1 ++ raw.2.2)
    (hz : ∀ ℓ, spinors.coeff β.1 ℓ = 0) : overlapValue spinors conj raw = 0 := by
  unfold overlapValue
  apply Finset.sum_eq_zero
  intro x _
  have key : ∀ bl : List (Block spinors.size), β ∈ bl → productValue spinors bl x = 0 := by
    intro bl hb
    unfold productValue
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨β, hb, hz _⟩), mul_zero]
  rcases List.mem_append.mp hβ with h | h
  · rw [key _ h, mul_zero]
  · rw [key _ h, map_zero, zero_mul]

section Terminal

variable {spinors : SpinorList L S} (nf : TerminalForm spinors)

/-- The spinors that vanish identically. -/
def zeroSpinor (spinors : SpinorList L S) (k : Fin spinors.size) : Bool := by
  classical exact decide (∀ ℓ, spinors.coeff k ℓ = 0)

/-- The spinors on labelled sites. -/
def labelledSpinor (k : Fin spinors.size) : Bool := by
  classical exact decide (∀ f ∈ spinors.sites k, nf.paired f = false)

/-- The labelled site types. -/
def labelledType (f : Fin S.types) : Bool := !nf.paired f

/-- Every site of a labelled spinor is unpaired. -/
theorem labelledSpinor_true {k : Fin spinors.size} (h : labelledSpinor nf k = true) :
    ∀ f ∈ spinors.sites k, nf.paired f = false := by
  classical
  unfold labelledSpinor at h
  exact of_decide_eq_true (by convert h)

/-- A spinor that is not zero is a pair spinor on paired sites or lies on labelled sites. -/
theorem shape_of_nonzero {k : Fin spinors.size} (hz : zeroSpinor spinors k = false) :
    (labelledSpinor nf k = false ∧ ∃ f f', spinors.sites k = [f, f'] ∧ nf.paired f = true ∧
      nf.paired f' = true) ∨ (labelledSpinor nf k = true) := by
  classical
  have hz' : ¬ ∀ ℓ, spinors.coeff k ℓ = 0 := by
    unfold zeroSpinor at hz; exact of_decide_eq_false (by convert hz)
  rcases nf.shape k with h | h | h
  · exact absurd h hz'
  · left
    obtain ⟨f, f', hs, hf, hf'⟩ := h
    refine ⟨?_, f, f', hs, hf, hf'⟩
    unfold labelledSpinor
    apply decide_eq_false
    intro hall
    have := hall f (by rw [hs]; simp)
    rw [hf] at this
    exact absurd this (by simp)
  · right
    unfold labelledSpinor
    exact decide_eq_true h.1

/-- A block list with no zero spinors fits the labelled classes. -/
theorem classFit_of_nonzero {bl : List (Block spinors.size)}
    (hz : ∀ β ∈ bl, zeroSpinor spinors β.1 = false) :
    ClassFit (labelledType nf) spinors (labelledSpinor nf) bl := by
  intro β hβ f hf
  rcases shape_of_nonzero nf (hz β hβ) with ⟨hl, g, g', hs, hg, hg'⟩ | hl
  · rw [hl]
    rw [hs] at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    unfold labelledType
    rcases hf with rfl | rfl <;> simp [*]
  · rw [hl]
    unfold labelledType
    simp [labelledSpinor_true nf hl f hf]

/-- Every relabelled block comes from a block of the original list with the same spinor. -/
theorem mem_relabelBlocks {m : ℕ} {order : List ℕ} {bl : List (Block m)} {β : Block m}
    (h : β ∈ relabelBlocks order bl) : ∃ α ∈ bl, α.1 = β.1 := by
  obtain ⟨α, hα, rfl⟩ := List.mem_map.mp h
  exact ⟨α, hα, rfl⟩

/-- The `Q` part of the split of a raw product pair consists of labelled blocks. -/
theorem labelledBlocks_splitRawQ (raw : RawProductPair S spinors.size) :
    LabelledBlocks nf (splitRawQ (labelledType nf) (labelledSpinor nf) raw) := by
  intro β hβ f hf
  have hc : labelledSpinor nf β.1 = true := by
    rcases List.mem_append.mp hβ with h | h <;> exact (List.mem_filter.mp h).2
  exact labelledSpinor_true nf hc f hf

/-- If no block has a zero spinor, the `P` part of the split of a raw product pair consists of pair
    blocks. -/
theorem pairBlocks_splitRawP (raw : RawProductPair S spinors.size)
    (hz : ∀ β ∈ raw.2.1 ++ raw.2.2, zeroSpinor spinors β.1 = false) :
    PairBlocks spinors (splitRawP (labelledType nf) (labelledSpinor nf) raw) := by
  intro β hβ
  have one : ∀ X : List (Block spinors.size), (∀ α ∈ X, zeroSpinor spinors α.1 = false) →
      β ∈ splitBlocksP (labelledType nf) (labelledSpinor nf) raw.1 X →
      (spinors.sites β.1).length = 2 := by
    intro X hX h
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp h
    have hγ' := List.mem_filter.mp hγ
    obtain ⟨α, hα, he⟩ := mem_relabelBlocks hγ'.1
    have hcls : labelledSpinor nf γ.1 = false := by simpa using hγ'.2
    rw [← he] at hcls ⊢
    rcases shape_of_nonzero nf (hX α hα) with ⟨_, f, f', hs, _, _⟩ | hl
    · simp [hs]
    · rw [hl] at hcls; exact absurd hcls (by simp)
  rcases List.mem_append.mp hβ with h | h
  · exact one raw.2.1 (fun α hα => hz α (List.mem_append_left _ hα)) h
  · exact one raw.2.2 (fun α hα => hz α (List.mem_append_right _ hα)) h

end Terminal

/-- The empty product pair is a valid overlap instance. -/
theorem overlapValid_nil (spinors : SpinorList L S) : OverlapValid spinors ([], [], []) :=
  ⟨⟨⟨by simp [positions], by simp⟩, by simp [positions]⟩, ⟨⟨by simp [positions], by simp⟩,
    by simp [positions]⟩⟩

section Program

variable {spinors : SpinorList L S} (conj : L.K →+* L.K)

abbrev UnresolvedTerminalSplit.RB (S : SiteAlphabet) (m : ℕ) := rawProductPairBits S m
open UnresolvedTerminalSplit

/-- The input of one of the two parts: the part when no block is of a zero spinor, the empty pair
otherwise. -/
def partRawProgram (z : Fin spinors.size → Bool)
    (part : Program (RawProductPair S spinors.size) (RawProductPair S spinors.size)
      (RB S spinors.size) (RB S spinors.size)) :
    Program (RawProductPair S spinors.size) (RawProductPair S spinors.size)
      (RB S spinors.size) (RB S spinors.size) :=
  (selectByBool (RB S spinors.size)).comp ((anyBlockProgram z).fanout
    ((constant (RB S spinors.size) (RB S spinors.size) ([], [], [])).fanout part))

/-- The guarded part program returns the empty pair when some block is zero and runs the part
    program otherwise. -/
theorem partRawProgram_run (z : Fin spinors.size → Bool)
    (part : Program (RawProductPair S spinors.size) (RawProductPair S spinors.size)
      (RB S spinors.size) (RB S spinors.size)) (raw : RawProductPair S spinors.size) :
    (partRawProgram z part).run raw =
      if (anyBlockProgram z).run raw then ([], [], []) else part.run raw := rfl

variable {P Q : RawProductPair S spinors.size → Prop}

/-- The input of one part as an input of its overlap program. -/
def partInProgram (z : Fin spinors.size → Bool)
    (part : Program (RawProductPair S spinors.size) (RawProductPair S spinors.size)
      (RB S spinors.size) (RB S spinors.size))
    (hpart : ∀ raw, OverlapValid spinors raw → (anyBlockProgram z).run raw = false →
      OverlapValid spinors (part.run raw) ∧ Q (part.run raw)) (hQ0 : Q ([], [], [])) :
    Program (OverlapInstance spinors) {raw // OverlapValid spinors raw ∧ Q raw}
      (overlapInstanceBits spinors)
      ((rawProductPairBits S spinors.size).restrict fun raw => OverlapValid spinors raw ∧ Q raw) :=
  ((partRawProgram z part).restrictInput (predicate := OverlapValid spinors)).certifyOutput
    (predicate := fun raw => OverlapValid spinors raw ∧ Q raw) (fun inst => by
      change OverlapValid spinors ((partRawProgram z part).run inst.val) ∧
        Q ((partRawProgram z part).run inst.val)
      rw [partRawProgram_run]
      cases h : (anyBlockProgram z).run inst.val
      · exact hpart inst.val inst.property h
      · exact ⟨overlapValid_nil spinors, hQ0⟩)

/-- The guarded part program on instances returns the empty pair when some block is zero and runs
    the part program otherwise. -/
theorem partInProgram_val (z : Fin spinors.size → Bool)
    (part : Program (RawProductPair S spinors.size) (RawProductPair S spinors.size)
      (RB S spinors.size) (RB S spinors.size)) hpart (hQ0 : Q ([], [], []))
    (inst : OverlapInstance spinors) :
    ((partInProgram z part hpart hQ0).run inst).val =
      if (anyBlockProgram z).run inst.val then ([], [], []) else part.run inst.val := rfl

/-- The sign of the two reorderings. -/
def splitSignProgram (lab : Fin S.types → Bool) (cls : Fin spinors.size → Bool)
    (par : Fin spinors.size → ZMod 2) :
    Program (RawProductPair S spinors.size) L.K (RB S spinors.size)
      L.toValueCodecPresentation.bitEncoding :=
  let KB := listBitEncoding (blockBits spinors.size)
  let lists := relabelledListsProgram lab (m := spinors.size) (S := S)
  L.toValueCodecPresentation.multiplicationProgram.comp
    (((inversionSignProgram L).comp ((splitLettersProgram cls par).comp
      ((projectFirst KB KB).comp lists))).fanout
    ((inversionSignProgram L).comp ((splitLettersProgram cls par).comp
      ((projectSecond KB KB).comp lists))))

set_option backward.isDefEq.respectTransparency false in
/-- The split sign program computes the sign of the split exponents of the two relabelled block
    lists. -/
theorem splitSignProgram_run (lab : Fin S.types → Bool) (cls : Fin spinors.size → Bool)
    (par : Fin spinors.size → ZMod 2) (raw : RawProductPair S spinors.size) :
    (splitSignProgram lab cls par).run raw =
      signOf L (splitExponent cls par (relabelBlocks (splitOrder lab raw.1) raw.2.1) +
        splitExponent cls par (relabelBlocks (splitOrder lab raw.1) raw.2.2)) := by
  simp only [splitSignProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    relabelledListsProgram_run, splitLettersProgram_run, inversionSignProgram_kz, Doubling.signOf_add]
  rfl

/-- **The overlap program of a spinor list split into two classes.** Given overlap programs on the
inputs of the two parts, the overlap of every valid input. -/
def splitOverlapProgram (lab : Fin S.types → Bool) (cls : Fin spinors.size → Bool)
    (par : Fin spinors.size → ZMod 2) (z : Fin spinors.size → Bool)
    (hQ : ∀ raw, OverlapValid spinors raw → (anyBlockProgram z).run raw = false →
      OverlapValid spinors ((splitRawQProgram lab cls).run raw) ∧ Q ((splitRawQProgram lab cls).run raw))
    (hP : ∀ raw, OverlapValid spinors raw → (anyBlockProgram z).run raw = false →
      OverlapValid spinors ((splitRawPProgram lab cls).run raw) ∧ P ((splitRawPProgram lab cls).run raw))
    (hQ0 : Q ([], [], [])) (hP0 : P ([], [], []))
    (PQ : OverlapProgramOn spinors conj Q) (PP : OverlapProgramOn spinors conj P) :
    Program (OverlapInstance spinors) L.K (overlapInstanceBits spinors)
      L.toValueCodecPresentation.bitEncoding :=
  let V := L.toValueCodecPresentation.bitEncoding
  let mul := L.toValueCodecPresentation.multiplicationProgram
  let value := mul.comp ((splitSignProgram lab cls par).restrictInput.fanout
    (mul.comp ((PQ.program.comp (partInProgram z _ hQ hQ0)).fanout
      (PP.program.comp (partInProgram z _ hP hP0)))))
  (selectByBool V).comp ((anyBlockProgram z).restrictInput.fanout
    ((constant (overlapInstanceBits spinors) V 0).fanout value))

set_option backward.isDefEq.respectTransparency false in
/-- The split overlap program computes the split sign times the overlap values of the `Q` and `P`
    parts. -/
theorem splitOverlapProgram_run (lab : Fin S.types → Bool) (cls : Fin spinors.size → Bool)
    (par : Fin spinors.size → ZMod 2) (z : Fin spinors.size → Bool) hQ hP
    (hQ0 : Q ([], [], [])) (hP0 : P ([], [], []))
    (PQ : OverlapProgramOn spinors conj Q) (PP : OverlapProgramOn spinors conj P)
    (inst : OverlapInstance spinors) :
    (splitOverlapProgram conj lab cls par z hQ hP hQ0 hP0 PQ PP).run inst =
      if (anyBlockProgram z).run inst.val then 0 else
        signOf L (splitExponent cls par (relabelBlocks (splitOrder lab inst.val.1) inst.val.2.1) +
          splitExponent cls par (relabelBlocks (splitOrder lab inst.val.1) inst.val.2.2)) *
        (overlapValue spinors conj (splitRawQ lab cls inst.val) *
          overlapValue spinors conj (splitRawP lab cls inst.val)) := by
  have e1 := PQ.correct ((partInProgram z _ hQ hQ0).run inst)
  have e2 := PP.correct ((partInProgram z _ hP hP0).run inst)
  rw [partInProgram_val] at e1 e2
  simp only [splitOverlapProgram, Program.comp_run, Program.fanout_run, selectByBool_run, constant_run,
    Program.restrictInput_run, splitSignProgram_run]
  cases h : (anyBlockProgram z).run inst.val
  · rw [h] at e1 e2
    simp only [Bool.false_eq_true, ↓reduceIte] at e1 e2 ⊢
    rw [e1, e2, splitRawQProgram_run, splitRawPProgram_run]
    rfl
  · rfl

end Program

/-- **The split of the terminal computation** (for Theorem 15.22). -/
theorem terminalSplit : TerminalSplit := by
  intro hpair hlab L' S' conj' spinors' hconj nf
  obtain ⟨par, hpar⟩ := exists_parityTable nf.homogeneous
  obtain ⟨PP⟩ := hpair conj' spinors' par hpar
  obtain ⟨PQ⟩ := hlab conj' spinors' hconj nf
  have hz : ∀ raw : RawProductPair S' spinors'.size,
      (anyBlockProgram (zeroSpinor spinors')).run raw = false →
        ∀ β ∈ raw.2.1 ++ raw.2.2, zeroSpinor spinors' β.1 = false := by
    intro raw h β hβ
    cases hb : zeroSpinor spinors' β.1
    · rfl
    · have := (anyBlockProgram_run (zeroSpinor spinors') raw).mpr ⟨β, hβ, hb⟩
      rw [h] at this; exact absurd this (by simp)
  have hsplit : ∀ raw, OverlapValid spinors' raw →
      (anyBlockProgram (zeroSpinor spinors')).run raw = false →
      OverlapValid spinors' (splitRawQ (labelledType nf) (labelledSpinor nf) raw) ∧
      OverlapValid spinors' (splitRawP (labelledType nf) (labelledSpinor nf) raw) ∧
      overlapValue spinors' conj' raw =
        signOf L' (splitExponent (labelledSpinor nf) par
            (relabelBlocks (splitOrder (labelledType nf) raw.1) raw.2.1) +
          splitExponent (labelledSpinor nf) par
            (relabelBlocks (splitOrder (labelledType nf) raw.1) raw.2.2)) *
        (overlapValue spinors' conj' (splitRawQ (labelledType nf) (labelledSpinor nf) raw) *
          overlapValue spinors' conj' (splitRawP (labelledType nf) (labelledSpinor nf) raw)) := by
    intro raw hv h
    have hz' := hz raw h
    exact overlapValue_split conj' hpar hv
      (classFit_of_nonzero nf fun β hβ => hz' β (List.mem_append_left _ hβ))
      (classFit_of_nonzero nf fun β hβ => hz' β (List.mem_append_right _ hβ))
  refine ⟨⟨splitOverlapProgram conj' (labelledType nf) (labelledSpinor nf) par (zeroSpinor spinors')
    (Q := LabelledBlocks nf) (P := PairBlocks spinors')
    (fun raw hv h => by
      rw [splitRawQProgram_run]; exact ⟨(hsplit raw hv h).1, labelledBlocks_splitRawQ nf raw⟩)
    (fun raw hv h => by
      rw [splitRawPProgram_run]; exact ⟨(hsplit raw hv h).2.1, pairBlocks_splitRawP nf raw (hz raw h)⟩)
    (fun β hβ => by simp at hβ) (fun β hβ => by simp at hβ) PQ PP, fun inst => ?_⟩⟩
  refine (splitOverlapProgram_run conj' _ _ _ _ _ _ _ _ PQ PP inst).trans ?_
  cases h : (anyBlockProgram (zeroSpinor spinors')).run inst.val
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ((hsplit inst.val inst.property h).2.2).symm
  · simp only [↓reduceIte]
    obtain ⟨β, hβ, hb⟩ := (anyBlockProgram_run _ _).mp h
    have hz0 : ∀ ℓ, spinors'.coeff β.1 ℓ = 0 := by
      classical
      unfold zeroSpinor at hb
      exact of_decide_eq_true (by convert hb)
    exact (overlapValue_eq_zero_of_block spinors' conj' hβ hz0).symm

end SymPlGH.Evaluation.Odd.Overlap
