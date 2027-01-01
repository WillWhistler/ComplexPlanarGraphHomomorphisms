module

public import SymPlGH.Even.Record.ActionReaderRight
public import SymPlGH.Even.Record.EvenOldUnit
public import SymPlGH.Even.Direct.Compile.CompileDatum
public import SymPlGH.Evaluation.Odd.Record.ComplexDatumLift
public import SymPlGH.Evaluation.Odd.Record.DatumEntriesAlgebraic
public import SymPlGH.Evaluation.Odd.Record.ComplexMinimalIdempotentAlgebraic
public import SymPlGH.Evaluation.Odd.Record.FrameDatumAlgebraic
public import SymPlGH.Evaluation.Frames.SlotResolutionPositive
public import SymPlGH.Even.Direct.CupLaw
public import SymPlGH.Evaluation.Odd.Record.AvailableRootDatum
public import SymPlGH.Evaluation.Odd.Record.FrameRoot

/-!
# The even record datum of the route

Section 14 (the carriers of the program are the old letters, their
duals and the rails, passed by the code family `D_R, Q_L, Q_R` of Lemma 14.24), Lemma 14.24 (the passages
of the codes through every letter), Lemma 13.23 (the readers of the letters), Lemmas 14.34 and 14.37 (the coupons
of the expression: occurrences, coupons of list `1`, rail passages), Theorem 14.1 (the genuine mates and
the genuine cups and caps), with Theorem 13.16 and Lemmas 13.19, 13.25, 13.27 and 13.28.

The letters of the datum are the oriented names of a list `names` (the old letters of the replay table
and the two rails): the name `names[i]` read in the orientation `o` is the datum letter `2 i + o`
(`nameLetter`), and its dual is the other orientation. Each oriented name carries a carrier of the code
family (`EvenDatumCore.carrier`) whose dual orientation carries the genuine mates
(`EvenDatumCore.mate`), and a natural action of the code of its sort (`EvenDatumCore.reader`). The
readers of the datum are the opened readers of these actions, the cups and caps are the genuine ones,
the root is a minimal nonzero projection of the regular range available for the actual elements and the reading is
the character of a minimal central idempotent under it, both chosen at the regular reference, independently of the
letters (`exists_availableRoot`, `FrameRootAt`, Section 15). The coupons are given by their
letter words and their entries on index lists in a field `K'` embedded in `ℂ` by `e` (the field of the
table, where its scales live). The record field `L` is any exact field with a section `f` of its complex
embedding on the entries of the complex datum; when `φ : K' → L` is compatible with the embeddings, the
coupon entries of the datum are the images by `φ` of those of the table (`coupon_entry`).

* `EvenDatumCore`: the inputs.
* `EvenDatumCore.complexData`: the datum in complex coordinates, `EvenDatumCore.complexData_laws`.
* `EvenDatumCore.datum`: the datum in `L` through a section `f` of the complex embedding on its
  entries, with its laws `EvenDatumCore.datum_laws`.
* `EvenDatumCore.lo`, `EvenDatumCore.lo_dual`, `EvenDatumCore.letterDim_lo`, `EvenDatumCore.fits`:
  the datum letter of a letter of the replay.
* `EvenDatumCore.cupsGenuine`, `EvenDatumCore.capsGenuine`: the cups and caps of the datum are the
  identity pairings.
* `EvenDatumCore.coupon_entry`: the coupon entries are those of the table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

section Letters

variable {m : ℕ}

/-- The datum letter of the name `i` in the orientation `o`. -/
def nameLetter (i : Fin m) (o : Bool) : Fin (2 * m) :=
  ⟨2 * i.val + (if o then 1 else 0), by have := i.2; split <;> omega⟩

/-- The name of a datum letter. -/
def nameOf (j : Fin (2 * m)) : Fin m := ⟨j.val / 2, by have := j.2; omega⟩

/-- The orientation of a datum letter. -/
def orientOf (j : Fin (2 * m)) : Bool := decide (j.val % 2 = 1)

/-- The dual datum letter: the other orientation of the same name. -/
def dualAt (j : Fin (2 * m)) : Fin (2 * m) := nameLetter (nameOf j) (!orientOf j)

/-- The name of a named letter is its name. -/
@[simp] theorem nameOf_nameLetter (i : Fin m) (o : Bool) : nameOf (nameLetter i o) = i := by
  ext; simp only [nameOf, nameLetter]; split <;> omega

/-- The orientation of a named letter is its orientation. -/
@[simp] theorem orientOf_nameLetter (i : Fin m) (o : Bool) : orientOf (nameLetter i o) = o := by
  cases o <;> simp [orientOf, nameLetter]

/-- A letter is the named letter of its name and orientation. -/
theorem nameLetter_nameOf (j : Fin (2 * m)) : nameLetter (nameOf j) (orientOf j) = j := by
  ext
  simp only [nameLetter, nameOf, orientOf]
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h <;> simp [h] <;> omega

/-- The dual of a named letter flips the orientation. -/
@[simp] theorem dualAt_nameLetter (i : Fin m) (o : Bool) : dualAt (nameLetter i o) = nameLetter i (!o) := by
  simp [dualAt]

/-- A letter and its dual have the same name. -/
@[simp] theorem nameOf_dualAt (j : Fin (2 * m)) : nameOf (dualAt j) = nameOf j := by
  simp [dualAt]

end Letters

/-- **The actual elements of a regular range** (Lemma 14.24, of the regular frame, whose projection is imposed once at
the exterior as in Lemma 13.28; Section 15): the compressions of the actual frame states. The compressed
unit is actual, products of actual elements are actual or zero, nonzero multiples of actual elements are actual, they
lie on finitely many rays and each is a nonzero multiple of an algebraic one. -/
structure RangeActuals {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
    {k : ℕ} (R : F.SlotResolution sort k) where
  act : (Fin k → ℂ) → Prop
  act_unit : act (R.ιᴴ *ᵥ F.frameUnit sort)
  act_prod : ∀ z z', act z → act z' → compProd (R := R) z z' = 0 ∨ act (compProd (R := R) z z')
  act_smul : ∀ (c : ℂ) z, c ≠ 0 → act z → act (c • z)
  act_finite : (projectiveRay ℂ '' {z : Fin k → ℂ | act z}).Finite
  act_algebraic : ∀ z, act z → ∃ c : ℂ, c ≠ 0 ∧ ∀ i, IsAlgebraic ℚ (c * z i)

/-- **The inputs of the even record datum of the route** (Lemmas 14.24, 14.34, 14.32 and 14.37):
a code family with a slot resolution of its frame on a nonzero regular range; for every oriented name a
carrier of the family, the dual orientation carrying the genuine mates; a natural action of the code
of its sort on every oriented name; the coupons by their letter words and their entries on index
lists. -/
structure EvenDatumCore (K' : Type) [Field K'] (e : K' →+* ℂ) (names : List ℕ) (dimOf : ℕ → ℕ) where
  names_pos : 0 < names.length
  sorts : Type
  [sortsFintype : Fintype sorts]
  [sortsDecEq : DecidableEq sorts]
  /-- The code family of the record frame (Lemma 14.24). -/
  family : CodeFamily sorts
  frameSize : ℕ
  /-- The sorts of the slots of the frame. -/
  sort : Fin (frameSize + 2) → sorts
  /-- The dimension of the regular range. -/
  rank : ℕ
  resolution : family.SlotResolution sort rank
  full : ∀ s, family.slotCount sort s = Fintype.card (family.X s)
  /-- The crossings of the codes and the coordinates of the regular range are algebraic (Section 15). -/
  cross_algebraic : ∀ s t x y, IsAlgebraic ℚ (family.cross s t x y)
  ι_algebraic : ∀ x i, IsAlgebraic ℚ (resolution.ι x i)
  /-- The passages of the codes through every oriented name (Lemma 14.24). -/
  carrier : (i : Fin names.length) → Bool → family.Carrier (Fin (dimOf names[i]))
  /-- The dual orientation carries the genuine mates (Theorem 14.1): blocks transposed, input and
  output exchanged. -/
  mate : ∀ i s j l, passageBlock ((carrier i true).pass s) j l = (passageBlock ((carrier i false).pass s) l j)ᵀ
  /-- The code read on every oriented name (Lemma 13.23). -/
  letterSort : Fin names.length → Bool → sorts
  /-- Its natural action (Lemma 13.23). -/
  reader : ∀ i o, family.Reader (carrier i o) (letterSort i o)
  /-- The two orientations of a name are read by the same code (Lemma 13.23). -/
  sortMate : ∀ i, letterSort i true = letterSort i false
  /-- **The cup law of the two orientations** (Lemmas 13.23 and 14.23): the readers of the two orientations
  make the genuine cups diagonal. -/
  cupLaw : ∀ i o, SymPlGH.CopyPartition.CupLawRaw (reader i o).proj
    (passageBlock ((carrier i o).pass (letterSort i o)))
    (fun y => (reader i (!o)).proj
      (cast (congrArg family.X (SymPlGH.CopyPartition.sortFlip_eq (letterSort i) (sortMate i) o)) y))
  /-- The passages and the actions are algebraic (Section 15). -/
  carrier_algebraic : ∀ i o s u v, IsAlgebraic ℚ ((carrier i o).pass s u v)
  reader_algebraic : ∀ i o x u v, IsAlgebraic ℚ ((reader i o).proj x u v)
  /-- The coupons of the expression (Lemmas 14.34 and 14.37) with their letter words. -/
  coupons : ℕ
  couponWords : Fin coupons → Word × Word
  /-- The entries of each coupon at its output and input index lists. -/
  couponTable : Fin coupons → List ℕ → List ℕ → K'
  /-- The table is read in `ℂ` by algebraic numbers (Lemma 14.37). -/
  table_algebraic : ∀ x, IsAlgebraic ℚ (e x)
  /-- The actual elements of the regular range (Lemma 14.24 and Section 15). -/
  actuals : RangeActuals resolution


namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e names dimOf)
  {L : ExactFieldPresentation}

attribute [instance] EvenDatumCore.sortsFintype EvenDatumCore.sortsDecEq

/-- The dimension of a datum letter: that of its name. -/
def dim (_C : EvenDatumCore K' e names dimOf) (j : Fin (2 * names.length)) : ℕ := dimOf names[nameOf j]

/-- The carrier of a datum letter. -/
def letterCarrier (j : Fin (2 * names.length)) : C.family.Carrier (Fin (C.dim j)) :=
  C.carrier (nameOf j) (orientOf j)

/-- A letter and its dual have the same dimension. -/
theorem dim_dual (j : Fin (2 * names.length)) : C.dim (dualAt j) = C.dim j := by
  simp [dim]

/-- The name of a letter of the replay among `names` (the first occurrence; `0` when absent). -/
def nameIdx (n : ℕ) : Fin names.length :=
  if h : names.idxOf n < names.length then ⟨_, h⟩ else ⟨0, C.names_pos⟩

/-- **The datum letter of a letter of the replay** (Lemma 14.34): its name in its orientation. -/
def lo (a : Letter) : Fin (2 * names.length) := nameLetter (C.nameIdx a.1) a.2

/-- The letter of a dual is the dual of the letter. -/
theorem lo_dual (a : Letter) : C.lo (dualLetter a) = dualAt (C.lo a) := by
  simp [lo]

/-- The dimension of the letter of a named letter is the dimension of the name. -/
theorem dim_lo {a : Letter} (ha : a.1 ∈ names) : C.dim (C.lo a) = dimOf a.1 := by
  have h : names.idxOf a.1 < names.length := List.idxOf_lt_length_iff.mpr ha
  have hi : C.nameIdx a.1 = ⟨_, h⟩ := by simp [nameIdx, h]
  simp only [dim, lo, nameOf_nameLetter, hi]
  exact congrArg dimOf (List.getElem_idxOf h)

/-- The mate relation of the carriers of the datum letters, for any two names equal to each other. -/
theorem mate_general (i i' : Fin names.length) (hi : i' = i) (o o' : Bool) (ho : o' = !o)
    (h : dimOf names[i'] = dimOf names[i]) (s : C.sorts) (j l : C.family.X s) :
    passageBlock ((C.carrier i' o').pass s) j l =
      ((passageBlock ((C.carrier i o).pass s) l j)ᵀ).submatrix (finCongr h) (finCongr h) := by
  subst hi ho
  have hf : finCongr h = Equiv.refl _ := by ext; rfl
  rw [hf]
  cases o
  · exact C.mate i' s j l
  · rw [C.mate i' s l j]
    rfl

/-- The letter carriers are mates of their duals. -/
theorem mate_carriers :
    MateCarriers (2 * names.length) (C.dim) C.letterCarrier dualAt C.dim_dual :=
  fun a s j l => C.mate_general (nameOf a) (nameOf (dualAt a)) (nameOf_dualAt a) (orientOf a)
    (orientOf (dualAt a)) (by simp [dualAt]) _ s j l

/-- The letter family of the datum. -/
abbrev letterFamily : EvenLetterFamily C.family :=
  EvenLetterFamily.ofOld (2 * names.length) (C.dim) C.letterCarrier dualAt

/-- The genuine cup of a datum letter. -/
def genuineCup (j : Fin (2 * names.length)) :
    Matrix (WordIdx (C.dim) [j, dualAt j]) (WordIdx (C.dim) []) ℂ :=
  fun p _ => if finCongr (C.dim_dual j) p.2.1 = p.1 then 1 else 0

/-- The genuine cap of a datum letter. -/
def genuineCap (j : Fin (2 * names.length)) :
    Matrix (WordIdx (C.dim) []) (WordIdx (C.dim) [dualAt j, j]) ℂ :=
  fun _ p => if finCongr (C.dim_dual j) p.1 = p.2.1 then 1 else 0

/-- **The inputs of the complex datum**: the coupons read in `ℂ` through `e`,
the genuine cups and caps; slots, slot action, readers, root and reading are set by
`exists_evenLaws_old_natural`. -/
def inputs : EvenRecordInputs C.family C.letterFamily C.rank where
  slots := C.family.slotCount C.sort
  slotAction := C.resolution.α
  letterSort j := C.letterSort (nameOf j) (orientOf j)
  reader _ _ := 0
  coupons := C.coupons
  couponIn k := (C.couponWords k).1.map C.lo
  couponOut k := (C.couponWords k).2.map C.lo
  coupon k := fun o i => e (C.couponTable k (idxList (C.dim) _ o)
    (idxList (C.dim) _ i))
  cup := C.genuineCup
  cap := C.genuineCap
  root _ := 0
  reading _ := 0

/-- The readers of the datum letters: the natural actions of the names. -/
def letterReader (j : Fin (2 * names.length)) : C.family.Reader (C.letterCarrier j) (C.inputs.letterSort j) :=
  C.reader (nameOf j) (orientOf j)

/-- The datum on the old letters rooted at `h` and read at `e`. -/
abbrev rootedAt (h e : Fin C.rank → ℂ) : ComplexRecordData :=
  oldFrameDatumAt C.resolution (2 * names.length) (C.dim) C.letterCarrier dualAt C.inputs C.letterReader h e

/-- The multiplication constants of the composition are algebraic. -/
theorem compMul_algebraic : ∀ i ab, IsAlgebraic ℚ (C.family.compMulOf C.sort C.resolution.ι i ab) :=
  compMulOf_algebraic C.resolution C.cross_algebraic C.ι_algebraic

/-- The unit constants of the composition are algebraic. -/
theorem compUnit_algebraic : ∀ i, IsAlgebraic ℚ ((C.resolution.ιᴴ *ᵥ C.family.frameUnit C.sort) i) :=
  compressedUnit_algebraic C.resolution C.ι_algebraic

/-- **The root at the regular reference** (Lemma 14.24 and Section 15: at the final regular reference a minimal nonzero
available projection `h` and a simple matrix block under it are chosen): a minimal nonzero projection `h` of the
compressed frame algebra available for the actual elements and a minimal central idempotent `e` under it, both
algebraic. The pair depends on the resolution and the actual elements only, not on the letters (Lemma 14.37). -/
theorem exists_availableRoot : ∃ h e : Fin C.rank → ℂ, FrameRootAt C.resolution C.actuals.act h e :=
  exists_frameRootAt C.resolution C.full C.compMul_algebraic C.compUnit_algebraic C.actuals.act C.actuals.act_unit
    C.actuals.act_algebraic

/-- **The root of the datum**: a minimal nonzero projection available for the actual elements (Section 15). -/
def root : Fin C.rank → ℂ := C.exists_availableRoot.choose

/-- **The reading idempotent of the datum**: a minimal central idempotent under the root (Section 15). -/
def rootReading : Fin C.rank → ℂ := C.exists_availableRoot.choose_spec.choose

/-- The root and the reading idempotent are a root of the regular reference. -/
theorem root_frameRootAt : FrameRootAt C.resolution C.actuals.act C.root C.rootReading :=
  C.exists_availableRoot.choose_spec.choose_spec

/-- **The even record datum of the route in complex coordinates.** -/
def complexData : ComplexRecordData := C.rootedAt C.root C.rootReading

/-- The root is a minimal available projection. -/
theorem root_available : ComplexRecordData.MinimalAvailableProj (C := C.complexData) C.actuals.act C.root :=
  C.root_frameRootAt.minimal_available_proj _ _ _ _ _ _

/-- The entries of the root are algebraic. -/
theorem root_algebraic : ∀ i, IsAlgebraic ℚ (C.root i) := C.root_frameRootAt.algebraic

/-- The entries of the root reading are algebraic. -/
theorem rootReading_algebraic : ∀ i, IsAlgebraic ℚ (C.rootReading i) := C.root_frameRootAt.reading_algebraic

/-- The complex data satisfy the laws. -/
theorem complexData_laws : C.complexData.Laws :=
  C.root_frameRootAt.laws (2 * names.length) (C.dim) C.letterCarrier dualAt C.dim_dual C.inputs C.letterReader C.full
    C.mate_carriers (fun _ _ _ => rfl) (fun _ _ _ => rfl) (actionReadersRight_of_natural _ _ _ _ _ _ _)

/-- **Every entry of the complex datum is algebraic** (Lemma 14.37 and Section 15). -/
theorem entries_algebraic : ∀ z ∈ C.complexData.entries, IsAlgebraic ℚ z :=
  oldFrameDatumAt_entries_algebraic C.resolution (2 * names.length) (C.dim) C.letterCarrier dualAt C.inputs
    C.letterReader C.cross_algebraic C.ι_algebraic (fun _ => C.carrier_algebraic _ _)
    (fun _ => C.reader_algebraic _ _) (fun _ _ _ => C.table_algebraic _)
    (fun _ _ _ => SymPlGH.AlgEntries.ite _ isAlgebraic_one isAlgebraic_zero)
    (fun _ _ _ => SymPlGH.AlgEntries.ite _ isAlgebraic_one isAlgebraic_zero)
    C.root C.rootReading C.root_algebraic C.rootReading_algebraic

/-- **The even record datum of the route** in the record field `L`, through a section `f` of the
complex embedding on the entries and a conjugation `conj` of `L`. -/
def datum (f : ℂ → L.K) (conj : L.K →+* L.K) : RecordDatum L := C.complexData.lift L f conj

variable {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- **The laws of the even record datum of the route** Theorem 13.16, Lemmas 13.19, 13.25, 13.27 and 13.28 and Section
14. -/
theorem datum_laws (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x)) :
    (C.datum f conj).Laws :=
  C.complexData.lift_laws L f conj hf hc C.complexData_laws

/-- The letter dimensions of the datum are the dimensions of the letters. -/
theorem datum_letterDim (j : Fin (2 * names.length)) : (C.datum f conj).letterDim j = C.dim j :=
  rfl

/-- The dual of the datum is the letter dual. -/
theorem datum_dual (j : Fin (2 * names.length)) : (C.datum f conj).dual j = dualAt j := rfl

/-- **The datum letter of a dual letter is the dual datum letter** (Lemma 14.34). -/
theorem lo_dual_datum (a : Letter) : C.lo (dualLetter a) = (C.datum f conj).dual (C.lo a) :=
  C.lo_dual a

/-- **The datum letters of the names have their dimensions**. -/
theorem letterDim_lo {a : Letter} (ha : a.1 ∈ names) : (C.datum f conj).letterDim (C.lo a) = dimOf a.1 :=
  C.dim_lo ha

/-- **Every word of names fits the datum**. -/
theorem fits {W : Word} (hW : ∀ a ∈ W, a.1 ∈ names) :
    Fits (C.datum f conj).letterDim C.lo dimOf W :=
  fun a ha => C.letterDim_lo (hW a ha)

/-- A cast equals `x` exactly when the values agree. -/
theorem finCongr_eq_iff {n n' : ℕ} (e : n' = n) (y : Fin n') (x : Fin n) :
    (finCongr e y = x) ↔ x.val = y.val := by
  rw [Fin.ext_iff, finCongr_apply, Fin.val_cast, eq_comm]

/-- A cast of `x` equals `y` exactly when the values agree. -/
theorem finCongr_eq_iff' {n n' : ℕ} (e : n = n') (x : Fin n) (y : Fin n') :
    (finCongr e x = y) ↔ x.val = y.val := by
  rw [Fin.ext_iff, finCongr_apply, Fin.val_cast]

/-- An entry of the complex datum is read back by the section. -/
theorem section_eq (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) {z : ℂ}
    (hz : z ∈ C.complexData.entries) (x : L.K) (hx : L.complexEmbedding x = z) : f z = x :=
  L.complexEmbedding.injective (by rw [hf z hz, hx])

/-- **The cups of the datum are the identity pairings** (Theorem 14.1). -/
theorem cupsGenuine (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) :
    CupsGenuine (C.datum f conj) := by
  intro b x y
  refine C.section_eq hf (C.complexData.cup_mem b (x, (y, ())) ()) _ ?_
  change L.complexEmbedding _ = C.genuineCup b (x, (y, ())) ()
  unfold genuineCup
  dsimp only
  by_cases h : x.val = y.val
  · have h' : finCongr (C.dim_dual b) y = x := (finCongr_eq_iff _ _ _).mpr h
    simp [h, h']
    rfl
  · have h' : ¬finCongr (C.dim_dual b) y = x := fun e => h ((finCongr_eq_iff _ _ _).mp e)
    simp [h, h']

/-- **The caps of the datum are the identity pairings** (Theorem 14.1). -/
theorem capsGenuine (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) :
    CapsGenuine (C.datum f conj) := by
  intro b x y
  refine C.section_eq hf (C.complexData.cap_mem b () (x, (y, ()))) _ ?_
  change L.complexEmbedding _ = C.genuineCap b () (x, (y, ()))
  unfold genuineCap
  dsimp only
  by_cases h : x.val = y.val
  · have h' : finCongr (C.dim_dual b) x = y := (finCongr_eq_iff' _ _ _).mpr h
    simp [h, h']
    rfl
  · have h' : ¬finCongr (C.dim_dual b) x = y := fun e => h ((finCongr_eq_iff' _ _ _).mp e)
    simp [h, h']

/-- The inputs of a datum coupon are its input letters. -/
theorem datum_couponIn (k : Fin C.coupons) : (C.datum f conj).couponIn k = (C.couponWords k).1.map C.lo := rfl

/-- The outputs of a datum coupon are its output letters. -/
theorem datum_couponOut (k : Fin C.coupons) : (C.datum f conj).couponOut k = (C.couponWords k).2.map C.lo := rfl

/-- **The coupon entries of the datum are those of the table** (Lemmas 14.34 and 14.37), read in `L` by a map
`φ` of the table field compatible with the complex embeddings. -/
theorem coupon_entry (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (k : Fin C.coupons)
    (o : WordIdx (C.datum f conj).letterDim ((C.couponWords k).2.map C.lo))
    (i : WordIdx (C.datum f conj).letterDim ((C.couponWords k).1.map C.lo)) :
    (C.datum f conj).coupon k o i =
      φ (C.couponTable k (idxList (C.datum f conj).letterDim _ o) (idxList (C.datum f conj).letterDim _ i)) :=
  C.section_eq hf (C.complexData.coupon_mem k o i) _ (hφ _)

end EvenDatumCore

end SymPlGH.Record.Direct
