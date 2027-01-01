module

public import SymPlGH.Evaluation.Odd.Record.LabelSegments
public import SymPlGH.Evaluation.Odd.Record.Row.RowFold
public import SymPlGH.Evaluation.Odd.Record.WordTabDefs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoBits
public import SymPlGH.Evaluation.Odd.Record.GlobalSlotTwist
public import SymPlGH.Evaluation.Summation.ClassUnion

/-!
# The root definition of the support fold and the labels of the root

Lemma 12.9 (the support of `F` is the support of the root row at the column of the root
pair), with the list of the root `1` in `Z_*` (Lemmas 12.7 and 15.23) and the quotient lemma
(Lemma 12.4).

The support is cut out of the support of the root row at the column of the root pair by the condition that the list of
the root fixes every global slot. That condition is read on labels: the label `i` of the root is the label of the image
of the global slot `i` under the slot permutation of the top label of the root (`rootLabels`), and the list of the root
is `1` exactly when every label of the root is the label of its own slot (`rootLabels_fixed_iff`). The labels of the
root form a segment (`rootSegment`) whose readings take the label of the slot as their only value (`rootReadings`); a
segment is placed after another one by `LabelSegment.append`.

The root definition (`rootDefs`, as a program `rootDefsProgram`) is the union of one piece: the support of the root row at the
column `c₀` of the block of the root and the fibres of the readings of the root labels, which follow one another
(`fibreIdx_rootSegment`). It denotes the support of the root row at `c₀` with every label of the root at the label of
its slot (`denotesAt_rootDefs_labels`), a relation preserved by every Mal'tsev operation preserving the domain and the
support of the row under which the labels of the root are label congruences (`rootRel_preserved`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FoldDefs FramePiece DenotesAt FoldRel foldDefsBits preserves_fibre)
open SymPlGH.Record.Direct.CompileProg (NB ifProgram ifProgram_run)
open EvenProg (ltP ltP_run addP addP_run subP subP_run appP appP_run singleProgram singleProgram_run consP consP_run getDP
  getDP_run permsBits)

/-! ## Two segments one after the other -/

section Append

variable {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ}
  (S₁ S₂ : LabelSegment bits q r arity)

/-- **The labels of two segments one after the other**: a label of the first segment, or of the second after the labels
of the first. -/
def LabelSegment.appendLab (x : Context) (ℓ : ℕ) (a : Fin (arity x) → Fin q) : Fin r :=
  if ℓ < S₁.lenP.run x then S₁.lab x ℓ a else S₂.lab x (ℓ - S₁.lenP.run x) a

/-- **The query program of two segments one after the other**: the query of the segment of the label. -/
def LabelSegment.appendQueryProgram : Program ((Context × ℕ) × List (Fin q)) (Fin r) (labelQueryBits bits q)
    (finBitEncoding r) :=
  let I := labelQueryBits bits q
  let x : Program _ Context I bits := (projectFirst _ _).comp (projectFirst _ _)
  let ℓ : Program _ ℕ I NB := (projectSecond _ _).comp (projectFirst _ _)
  let a : Program _ (List (Fin q)) I (listBitEncoding (finBitEncoding q)) := projectSecond _ _
  ifProgram (ltP ℓ (S₁.lenP.comp x)) S₁.queryP (S₂.queryP.comp ((x.fanout (subP ℓ (S₁.lenP.comp x))).fanout a))

/-- Running the appended query program evaluates the label of the appended segment. -/
theorem LabelSegment.appendQueryProgram_run (x : Context) (ℓ : ℕ) (a : Fin (arity x) → Fin q) :
    (S₁.appendQueryProgram S₂).run ((x, ℓ), List.ofFn a) = S₁.appendLab S₂ x ℓ a := by
  simp only [LabelSegment.appendQueryProgram, ifProgram_run, ltP_run, subP_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run]
  by_cases h : ℓ < S₁.lenP.run x
  · simp only [h, decide_true, ↓reduceIte, LabelSegment.appendLab]
    exact S₁.read x ℓ a
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, LabelSegment.appendLab]
    exact S₂.read x _ a

/-- **Two segments one after the other**: the labels and the readings of the second after those of the first. -/
def LabelSegment.append : LabelSegment bits q r arity where
  lenP := addP S₁.lenP S₂.lenP
  rdsProgram := appP S₁.rdsProgram (shiftReadingsProgram S₁.lenP S₂.rdsProgram)
  lab := S₁.appendLab S₂
  queryP := S₁.appendQueryProgram S₂
  read := S₁.appendQueryProgram_run S₂
  rds_lt x lv hlv := by
    rw [appP_run, shiftReadingsProgram_run] at hlv
    rw [addP_run]
    rcases List.mem_append.mp hlv with h | h
    · have := S₁.rds_lt x lv h
      omega
    · obtain ⟨lv', hlv', rfl⟩ := List.mem_map.mp h
      have := S₂.rds_lt x lv' hlv'
      show lv'.1 + S₁.lenP.run x < _
      omega

/-- The length of an appended segment is the sum of the lengths. -/
theorem LabelSegment.append_lenP_run (x : Context) :
    (S₁.append S₂).lenP.run x = S₁.lenP.run x + S₂.lenP.run x :=
  addP_run _ _ x

/-- The readings of an appended segment are those of the first segment followed by the shifted
readings of the second. -/
theorem LabelSegment.append_rdsP_run (x : Context) :
    (S₁.append S₂).rdsProgram.run x = S₁.rdsProgram.run x ++ shiftReadings (S₁.lenP.run x) (S₂.rdsProgram.run x) := by
  show (appP S₁.rdsProgram (shiftReadingsProgram S₁.lenP S₂.rdsProgram)).run x = _
  rw [appP_run, shiftReadingsProgram_run]

/-- Below the length of the first segment, the appended label is the label of the first segment. -/
theorem LabelSegment.append_lab_first (x : Context) {ℓ : ℕ} (h : ℓ < S₁.lenP.run x) (a : Fin (arity x) → Fin q) :
    (S₁.append S₂).lab x ℓ a = S₁.lab x ℓ a := by
  show S₁.appendLab S₂ x ℓ a = _
  simp only [LabelSegment.appendLab, h, ↓reduceIte]

/-- Past the length of the first segment, the appended label is the label of the second segment. -/
theorem LabelSegment.append_lab_second (x : Context) (ℓ : ℕ) (a : Fin (arity x) → Fin q) :
    (S₁.append S₂).lab x (S₁.lenP.run x + ℓ) a = S₂.lab x ℓ a := by
  show S₁.appendLab S₂ x _ a = _
  simp only [LabelSegment.appendLab, show ¬ S₁.lenP.run x + ℓ < S₁.lenP.run x by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

/-- **The labels of the readings of two congruent segments one after the other are label congruences.** -/
theorem LabelSegment.Congruent.append {op : Fin q → Fin q → Fin q → Fin q}
    {D : (x : Context) → (Fin (arity x) → Fin q) → Prop} {S₁ S₂ : LabelSegment bits q r arity}
    (h₁ : S₁.Congruent op D) (h₂ : S₂.Congruent op D) : (S₁.append S₂).Congruent op D := by
  intro x lv hlv
  rw [LabelSegment.append_rdsP_run] at hlv
  rcases List.mem_append.mp hlv with h | h
  · have e : (S₁.append S₂).lab x lv.1 = S₁.lab x lv.1 :=
      funext fun a => LabelSegment.append_lab_first S₁ S₂ x (S₁.rds_lt x lv h) a
    rw [e]
    exact h₁ x lv h
  · obtain ⟨lv', hlv', rfl⟩ := List.mem_map.mp h
    have e : (S₁.append S₂).lab x (lv'.1 + S₁.lenP.run x) = S₂.lab x lv'.1 := funext fun a => by
      rw [Nat.add_comm]
      exact LabelSegment.append_lab_second S₁ S₂ x lv'.1 a
    rw [e]
    exact h₂ x lv' hlv'

end Append

/-! ## The labels of the root -/

section RootLabels

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q r : ℕ} (hq : R.slotWidth ≤ q) (hqr : q ≤ r)

/-- **The label of a global slot**: its global number among `q`, then among `r`. -/
def slotLabel (y : Σ s, Fin (R.slots s)) : Fin r := Fin.castLE hqr (Fin.castLE hq (R.globalSlot y))

/-- The slot label map is injective. -/
theorem slotLabel_injective : Function.Injective (slotLabel (R := R) hq hqr) :=
  fun _ _ h => R.globalSlot_injective (Fin.castLE_injective hq (Fin.castLE_injective hqr h))

variable (R) in
/-- The global slot numbered `i`. -/
def slotOf (i : Fin R.slotWidth) : Σ s, Fin (R.slots s) := (Fintype.equivFin _).symm i

/-- **The labels of the root at a slot permutation**: the labels of the images of the global slots, in order. -/
def rootLabels (g : R.Perms) : List (Fin r) :=
  List.ofFn fun i : Fin R.slotWidth => slotLabel hq hqr (R.slotSigma g (slotOf R i))

/-- **The readings of the labels of the root**: the label `i` with the label of the global slot `i` as its only
value. -/
def rootReadings : List (ℕ × List (Fin r)) :=
  List.ofFn fun i : Fin R.slotWidth => ((i : ℕ), [slotLabel (R := R) hq hqr (slotOf R i)])

/-- There is one root reading per slot. -/
theorem length_rootReadings : (rootReadings (R := R) hq hqr).length = R.slotWidth := List.length_ofFn

/-- The first `i` root readings read `i` values. -/
theorem valueCount_take_rootReadings (i : ℕ) (h : i ≤ R.slotWidth) :
    valueCount ((rootReadings (R := R) hq hqr).take i) = i := by
  have e : (rootReadings (R := R) hq hqr).map (fun lv => lv.2.length) = List.replicate R.slotWidth 1 := by
    simp [rootReadings, List.map_ofFn, Function.comp_def]
  unfold valueCount
  rw [List.map_take, e, List.take_replicate, List.sum_replicate_nat, Nat.mul_one, Nat.min_eq_left h]

/-- The root readings read one value per slot. -/
theorem valueCount_rootReadings : valueCount (rootReadings (R := R) hq hqr) = R.slotWidth := by
  have h := valueCount_take_rootReadings hq hqr R.slotWidth le_rfl
  rwa [List.take_of_length_le (by rw [length_rootReadings])] at h

/-- The root labels of `g` at `i` are the labels of the permuted slot. -/
theorem getD_rootLabels (g : R.Perms) (i : Fin R.slotWidth) (dflt : Fin r) :
    (rootLabels hq hqr g).getD i dflt = slotLabel hq hqr (R.slotSigma g (slotOf R i)) := by
  rw [List.getD_eq_getElem _ _ (by simp [rootLabels])]
  simp [rootLabels]

/-- **The list of the root is `1` exactly when every label of the root is the label of its own slot.** -/
theorem rootLabels_fixed_iff (g : R.Perms) (dflt : Fin r) :
    (∀ i : Fin R.slotWidth, (rootLabels hq hqr g).getD i dflt = slotLabel hq hqr (slotOf R i)) ↔
      ∀ y, R.slotSigma g y = y := by
  simp only [getD_rootLabels]
  constructor
  · intro h y
    have e : slotOf R (Fintype.equivFin _ y) = y := by
      unfold slotOf
      exact (Fintype.equivFin _).symm_apply_apply y
    have := h (Fintype.equivFin _ y)
    rw [e] at this
    exact slotLabel_injective hq hqr this
  · intro h i
    rw [h]

variable {Context : Type} {bits : BitEncoding Context} {arity : Context → ℕ}
  (topP : Program (Context × List (Fin q)) R.Perms (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
    permsBits)
  (top : (x : Context) → (Fin (arity x) → Fin q) → R.Perms)
  (htop : ∀ x (a : Fin (arity x) → Fin q), topP.run (x, List.ofFn a) = top x a) (dflt : Fin r)

/-- **The segment of the labels of the root** (Section 12): its labels are the labels of the images of the global slots
under the slot permutation of the top label `top` of the root, read by the program `topP` of the top label; its readings
take the labels of the slots. -/
def rootSegment : LabelSegment bits q r arity where
  lenP := constant _ NB R.slotWidth
  rdsProgram := constant _ (readingsBits r) (rootReadings hq hqr)
  lab x ℓ a := (rootLabels hq hqr (top x a)).getD ℓ dflt
  queryP := getDP ((projectSecond _ _).comp (projectFirst _ _))
    ((ofFiniteDomain permsBits (listBitEncoding (finBitEncoding r)) (rootLabels hq hqr)).comp
      (topP.comp (((projectFirst _ _).comp (projectFirst _ _)).fanout (projectSecond _ _)))) dflt
  read x ℓ a := by
    simp only [getDP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      ofFiniteDomain_run, htop]
  rds_lt x lv hlv := by
    rw [constant_run] at hlv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hlv
    rw [constant_run]
    exact i.isLt

/-- The readings of the root segment are the root readings. -/
theorem rootSegment_rdsP_run (x : Context) :
    (rootSegment hq hqr topP top htop dflt).rdsProgram.run x = rootReadings hq hqr := constant_run _ _ _ _

end RootLabels

/-! ## The root definition -/

section RootDefs

variable {r : ℕ}

/-- **The root definition** (Section 12): the union of one piece, the definition `B - w + c₀` (the column `c₀` of the
block of width `w` ending at `B`) and the definitions `f₀, …, f₀ + n - 1`. -/
def rootDefs (w c₀ f₀ n B : ℕ) : FoldDefs r := [([([], (B - w + c₀) :: (List.range n).map (· + f₀))], none)]

/-- The root definitions consist of one definition. -/
theorem length_rootDefs (w c₀ f₀ n B : ℕ) : (rootDefs (r := r) w c₀ f₀ n B).length = 1 := rfl

/-- The root definitions are unions: none of them is a fibre definition. -/
theorem rootDefs_unions (w c₀ f₀ n B : ℕ) : ∀ df ∈ rootDefs (r := r) w c₀ f₀ n B, df.2 = none := by
  intro df hdf
  rw [rootDefs, List.mem_singleton] at hdf
  rw [hdf]

variable {E : Type} {eE : BitEncoding E}

/-- **The root definition as a program**: at an environment and the index `B` after the blocks of the nodes, with the
first fibre `f₀P` read off the environment. -/
def rootDefsProgram (w c₀ n : ℕ) (f₀P : Program E ℕ eE NB) :
    Program (E × ℕ) (FoldDefs r) (prodBitEncoding eE NB) (foldDefsBits r) :=
  let col : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB :=
    addP (subP (projectSecond _ _) (constant _ NB w)) (constant _ NB c₀)
  let fib : Program (E × ℕ) (List ℕ) (prodBitEncoding eE NB) (listBitEncoding NB) :=
    (mapFramedList (addP (projectFirst NB NB) (projectSecond NB NB))).comp
      ((attachRetainedToFramedList NB NB).comp ((constant _ (listBitEncoding NB) (List.range n)).fanout
        (f₀P.comp (projectFirst _ _))))
  singleProgram ((singleProgram ((constant _ (listBitEncoding NB) []).fanout (consP col fib))).fanout
    (constant _ (optionBitEncoding (SymPlGH.Evaluation.Summation.fibreRefBits r)) none))

/-- Running `rootDefsProgram` computes the root definitions. -/
theorem rootDefsProgram_run (w c₀ n : ℕ) (f₀P : Program E ℕ eE NB) (e : E) (B : ℕ) :
    (rootDefsProgram (r := r) w c₀ n f₀P).run (e, B) = rootDefs w c₀ (f₀P.run e) n B := by
  simp only [rootDefsProgram, rootDefs, singleProgram_run, Program.fanout_run, constant_run, consP_run, addP_run, subP_run,
    projectFirst_run, projectSecond_run, Program.comp_run, attachRetainedToFramedList_run, mapFramedList_run,
    List.map_map]
  rfl

variable {n d : ℕ} {dom : (Fin n → Fin d) → Prop} {lab : ℕ → (Fin n → Fin d) → Fin r}

/-- **A union of one piece of earlier definitions denotes its relation** when that relation is the domain where every
definition of the piece holds. -/
theorem denotesAt_single {B : ℕ} (js : List ℕ) {rel : ℕ → (Fin n → Fin d) → Prop} (hjs : ∀ j ∈ js, j < B)
    (hrel : ∀ z, rel B z ↔ dom z ∧ ∀ j ∈ js, rel j z) :
    DenotesAt dom lab B [([([], js)], none)] rel := by
  refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_, fun i h _ z => ?_, fun i h ref href => ?_⟩
  · obtain rfl : i = 0 := by simpa using h
    simp only [List.getElem_cons_zero, List.mem_singleton] at hpc
    subst hpc
    exact ⟨rfl, fun j hj => by simpa using hjs j hj⟩
  · obtain rfl : i = 0 := by simpa using h
    simp at href
  · obtain rfl : i = 0 := by simpa using h
    simp only [Nat.add_zero, List.getElem_cons_zero, List.mem_singleton, exists_eq_left]
    exact hrel z
  · obtain rfl : i = 0 := by simpa using h
    simp at href

/-- **The relation of the root is preserved** by a Mal'tsev operation preserving the domain and the support of the row,
when the labels of the root are label congruences on the domain: it is the support of the row with every label of the
root at its value, an intersection of fibres of label congruences (Lemma 12.4). -/
theorem rootRel_preserved {q m : ℕ} {op : Fin q → Fin q → Fin q → Fin q} (malTsev : IsMalTsev op)
    {N : ℕ} {dom sv : (Fin N → Fin q) → Prop} (hdom : PreservesRelation op dom) (hsv : PreservesRelation op sv)
    (labs : Fin m → (Fin N → Fin q) → Fin r) (vals : Fin m → Fin r)
    (hcong : ∀ i, LabelCongruence op dom (labs i)) :
    PreservesRelation op (fun z => dom z ∧ sv z ∧ ∀ i, labs i z = vals i) := by
  intro a b c ha hb hc
  refine ⟨hdom a b c ha.1 hb.1 hc.1, hsv a b c ha.2.1 hb.2.1 hc.2.1, fun i => ?_⟩
  exact (preserves_fibre malTsev hdom (hcong i) (vals i) a b c ⟨ha.1, ha.2.2 i⟩ ⟨hb.1, hb.2.2 i⟩
    ⟨hc.1, hc.2.2 i⟩).2

end RootDefs

/-! ## The labels of the root after other labels -/

section Placed

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q r : ℕ} (hq : R.slotWidth ≤ q) (hqr : q ≤ r)
  {Context : Type} {bits : BitEncoding Context} {arity : Context → ℕ}
  (topP : Program (Context × List (Fin q)) R.Perms (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
    permsBits)
  (top : (x : Context) → (Fin (arity x) → Fin q) → R.Perms)
  (htop : ∀ x (a : Fin (arity x) → Fin q), topP.run (x, List.ofFn a) = top x a) (dflt : Fin r)
  (W K FL : LabelSegment bits q r arity)

/-- The third segment: other labels, then the labels of the root. -/
local notation "𝔉" => FL.append (rootSegment hq hqr topP top htop dflt)

/-- **The first fibre of the readings of the labels of the root**: after the fibres of the readings of the first two
segments and of the other labels of the third. -/
def rootFibreBaseProgram : Program Context ℕ bits NB := addP (thirdFibreBaseProgram W K) (valueCountProgram FL.rdsProgram)

/-- **The label `i` of the root** among the labels of the three segments. -/
theorem labelsLab_root (x : Context) (i : ℕ) (a : Fin (arity x) → Fin q) :
    labelsLab W K 𝔉 x (W.lenP.run x + K.lenP.run x + (FL.lenP.run x + i)) a =
      (rootLabels hq hqr (top x a)).getD i dflt :=
  (labelsLab_third W K 𝔉 x _ a).trans (LabelSegment.append_lab_second FL _ x i a)

/-- **The fibre of the reading of the label `i` of the root**: the readings of the root follow the other readings, one
value each. -/
theorem fibreIdx_rootSegment (x : Context) (i : ℕ) (hi : i ≤ R.slotWidth) :
    fibreIdx (labelsRds W K 𝔉 x) ((W.rdsProgram.run x).length + (K.rdsProgram.run x).length + ((FL.rdsProgram.run x).length + i)) 0 =
      (rootFibreBaseProgram W K FL).run x + i := by
  rw [fibreIdx_third, LabelSegment.append_rdsP_run, rootSegment_rdsP_run, List.take_append, List.take_of_length_le
    (by omega), Nat.add_sub_cancel_left, valueCount_append, valueCount_take_shiftReadings,
    valueCount_take_rootReadings hq hqr i hi, rootFibreBaseProgram, addP_run, valueCountProgram_run]
  omega

/-- **The reading of the label `i` of the root** among the readings of the three segments. -/
theorem getElem?_labelsRds_root (x : Context) (i : Fin R.slotWidth) :
    (labelsRds W K 𝔉 x)[(W.rdsProgram.run x).length + (K.rdsProgram.run x).length + ((FL.rdsProgram.run x).length + i)]? =
      some (W.lenP.run x + K.lenP.run x + (FL.lenP.run x + i), [slotLabel (R := R) hq hqr (slotOf R i)]) := by
  have hA : (W.rdsProgram.run x ++ shiftReadings (W.lenP.run x) (K.rdsProgram.run x)).length =
      (W.rdsProgram.run x).length + (K.rdsProgram.run x).length := by
    rw [List.length_append, length_shiftReadings]
  have hF : (𝔉).rdsProgram.run x = FL.rdsProgram.run x ++ shiftReadings (FL.lenP.run x) (rootReadings hq hqr) := by
    rw [LabelSegment.append_rdsP_run, rootSegment_rdsP_run]
  unfold labelsRds
  rw [List.getElem?_append_right (by rw [hA]; omega), hA, Nat.add_sub_cancel_left, hF, shiftReadings,
    List.getElem?_map, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, shiftReadings, List.getElem?_map,
    rootReadings, List.getElem?_ofFn]
  simp only [i.isLt, ↓reduceDIte, Option.map_some, Option.some.injEq, Prod.mk.injEq, Fin.eta, and_true]
  omega

/-- The readings of the third segment have the values of the other readings and one value for every label of the
root. -/
theorem valueCount_rootSegment (x : Context) :
    valueCount ((𝔉).rdsProgram.run x) = valueCount (FL.rdsProgram.run x) + R.slotWidth := by
  rw [LabelSegment.append_rdsP_run, rootSegment_rdsP_run, valueCount_append, valueCount_shiftReadings,
    valueCount_rootReadings]

/-- **The fibres of the readings of the root are fibres of the readings of the three segments.** -/
theorem rootFibre_lt (x : Context) (i : Fin R.slotWidth) :
    (rootFibreBaseProgram W K FL).run x + i < (fibreDefs id (labelsRds W K 𝔉 x)).length := by
  rw [length_fibreDefs_labels, labelsFibreLenProgram, addP_run, valueCountProgram_run, valueCount_rootSegment, rootFibreBaseProgram,
    addP_run, valueCountProgram_run]
  have := i.isLt
  omega

/-- **The relation of the fibre of the label `i` of the root**: on the domain, the label `i` of the root is the label of
the global slot `i`. -/
theorem foldRel_rootFibre (x : Context) (dom : (Fin (arity x) → Fin q) → Prop) (rest : FoldDefs r)
    (i : Fin R.slotWidth) (z : Fin (arity x) → Fin q) :
    FoldRel dom (fun _ _ => False) (labelsLab W K 𝔉 x) (fibreDefs id (labelsRds W K 𝔉 x) ++ rest)
        ((rootFibreBaseProgram W K FL).run x + i) z ↔
      dom z ∧ (rootLabels hq hqr (top x z)).getD i dflt = slotLabel hq hqr (slotOf R i) := by
  obtain ⟨hlen, hget⟩ := List.getElem?_eq_some_iff.mp (getElem?_labelsRds_root hq hqr topP top htop dflt W K FL x i)
  have hj : 0 < ((labelsRds W K 𝔉 x)[(W.rdsProgram.run x).length + (K.rdsProgram.run x).length +
      ((FL.rdsProgram.run x).length + i)]'hlen).2.length := by
    rw [hget]
    simp
  have h := foldRel_fibreDefs id dom (fun _ _ => False) (labelsLab W K 𝔉 x) (labelsRds W K 𝔉 x) hlen hj z
  rw [fibreIdx_rootSegment hq hqr topP top htop dflt W K FL x i (le_of_lt i.isLt)] at h
  simp only [hget, labelsLab_root, id, List.getElem_cons_zero] at h
  rw [foldRel_append_of_lt dom _ _ _ rest (rootFibre_lt hq hqr topP top htop dflt W K FL x i), h]

variable {nb nC : ℕ}

/-- **The root definition denotes the support of the root row at a column with the list of the root `1`**
(Section 12): in a fold whose definitions start with the fibres of the readings of the three segments, the root
definition after the block of the root (`rootDefs` at the column `c₀` and the fibres of the readings of the root)
denotes, at its index `B`, the domain where the support of the root row at `c₀` holds and every label of the root is
the label of its slot. -/
theorem denotesAt_rootDefs_labels (x : Context) (dom : (Fin (arity x) → Fin q) → Prop) (rest : FoldDefs r)
    {B : ℕ} {rel : ℕ → (Fin (arity x) → Fin q) → Prop} {sv : Fin nb → (Fin (arity x) → Fin q) → Prop}
    {ov : Fin nb → Fin nC → (Fin (arity x) → Fin q) → Prop} (c₀ : Fin nb)
    (hrel : ∀ j < (fibreDefs id (labelsRds W K 𝔉 x) ++ rest).length,
      rel j = FoldRel dom (fun _ _ => False) (labelsLab W K 𝔉 x) (fibreDefs id (labelsRds W K 𝔉 x) ++ rest) j)
    (hB : (fibreDefs id (labelsRds W K 𝔉 x) ++ rest).length + rowWidth nb nC ≤ B)
    (hblk : BlockRel nb nC (rel := rel) (B - rowWidth nb nC) sv ov)
    (hroot : ∀ z, rel B z ↔ dom z ∧ sv c₀ z ∧
      ∀ i : Fin R.slotWidth, (rootLabels hq hqr (top x z)).getD i dflt = slotLabel hq hqr (slotOf R i)) :
    DenotesAt dom (labelsLab W K 𝔉 x) B
      (rootDefs (rowWidth nb nC) c₀ ((rootFibreBaseProgram W K FL).run x) R.slotWidth B) rel := by
  have hpre : (fibreDefs id (labelsRds W K 𝔉 x)).length ≤ (fibreDefs id (labelsRds W K 𝔉 x) ++ rest).length := by
    rw [List.length_append]
    omega
  have hfib : ∀ i : Fin R.slotWidth, ∀ z, rel ((rootFibreBaseProgram W K FL).run x + i) z ↔
      dom z ∧ (rootLabels hq hqr (top x z)).getD i dflt = slotLabel hq hqr (slotOf R i) := by
    intro i z
    rw [hrel _ (lt_of_lt_of_le (rootFibre_lt hq hqr topP top htop dflt W K FL x i) hpre)]
    exact foldRel_rootFibre hq hqr topP top htop dflt W K FL x dom rest i z
  have hc₀ : (c₀ : ℕ) < rowWidth nb nC := by
    have := c₀.isLt
    unfold rowWidth
    omega
  refine denotesAt_single _ (fun j hj => ?_) fun z => ?_
  · rcases List.mem_cons.mp hj with rfl | hj
    · omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      have := rootFibre_lt hq hqr topP top htop dflt W K FL x ⟨i, List.mem_range.mp hi⟩
      simp only at this
      omega
  · rw [hroot z, List.forall_mem_cons, ← hblk.1 c₀, List.forall_mem_map]
    constructor
    · rintro ⟨hz, hs, hl⟩
      refine ⟨hz, hs, fun i hi => ?_⟩
      rw [Nat.add_comm, hfib ⟨i, List.mem_range.mp hi⟩ z]
      exact ⟨hz, hl ⟨i, List.mem_range.mp hi⟩⟩
    · rintro ⟨hz, hs, hl⟩
      refine ⟨hz, hs, fun i => ?_⟩
      have := hl i (List.mem_range.mpr i.isLt)
      rw [Nat.add_comm, hfib i z] at this
      exact this.2

end Placed

end SymPlGH.Evaluation.Odd.Record
