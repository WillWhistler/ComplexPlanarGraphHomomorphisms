module

public import SymPlGH.Paper.Witnesses.PinnedPrimaryPalette
public import SymPlGH.Paper.Witnesses.PinnedPrimaryEasy

/-!
# The two-primary lift of the pinned completed palette

Section 11 with terminals. The fields of the pinned completed
presentation are the normalized degree moments and the pin fields. The moment
laws of `E5-fields` give the mark lift for the moments; a pin field is
supported at one class, so its support is a rectangle and its odd part is
trivially constant. The lift of the unpinned palette gives the quadratic coset
property of every word of moments, since two factorizations of one word differ
by a nonzero scalar; the odd weight of a word with a pin is supported at one
odd label.

* `momentMark`: the moment fields of the unpinned palette inside the pinned
  one.
* `mark_cases`: every field is a moment or is supported at one class.
* `exists_pinnedLift`: the two-primary lift, the original block, the
  whole-word odd fields and the quadratic coset property of every word, for
  the pinned completed palette.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.TwoSorted.TwoPrimaryMarkLift
open SymPlGH.Core
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

local notation "P" => D.normalizedCompletedPresentation
local notation "R" => D.normalizedCompletedPalette
local notation "PP" => pinnedPresentation D
local notation "RR" => pinnedPalette D

/-! ### Moment marks and pinned marks -/

/-- A moment field of the unpinned palette as a field of the pinned palette:
pin code `0`, same residue. -/
def momentMark : (side : Bool) → ShoreMark P side → ShoreMark PP side
  | false, mark => leftMark D 0 (Fin.cast D.normalizedCompleted_leftFields_length mark)
  | true, mark => rightMark D 0 (Fin.cast D.normalizedCompleted_rightFields_length mark)

theorem normalized_left_get (mark : Fin (P).leftFields.length) :
    (P).leftFields.get mark = D.normalizedLeftMoment
        (Fin.cast D.normalizedCompleted_leftFields_length mark) :=
  List.get_ofFn _ _

theorem normalized_right_get (mark : Fin (P).rightFields.length) :
    (P).rightFields.get mark =
      D.normalizedRightMoment (Fin.cast D.normalizedCompleted_rightFields_length mark) :=
  List.get_ofFn _ _

theorem momentMark_left_table (mark : Fin (P).leftFields.length) :
    (PP).leftFields.get (leftMark D 0 (Fin.cast D.normalizedCompleted_leftFields_length mark)) =
      (P).leftFields.get mark := by
  rw [pinned_leftFields_get, leftCode_leftMark, normalized_left_get]
  rfl

theorem momentMark_right_table (mark : Fin (P).rightFields.length) :
    (PP).rightFields.get (rightMark D 0 (Fin.cast D.normalizedCompleted_rightFields_length mark)) =
      (P).rightFields.get mark := by
  rw [pinned_rightFields_get, rightCode_rightMark, normalized_right_get]
  rfl

theorem momentMark_table (side : Bool) (mark : ShoreMark P side) :
    numberedMarkTable PP side (momentMark D side mark) = numberedMarkTable P side mark := by
  cases side
  · exact momentMark_left_table D mark
  · exact momentMark_right_table D mark

theorem momentMark_grade (side : Bool) (mark : ShoreMark P side) :
    ResiduePalette.shoreGrade RR side (momentMark D side mark) =
        ResiduePalette.shoreGrade R side mark := by
  cases side
  · change (leftCode D (leftMark D _ _)).2.val % D.gradeOrder = mark.val % D.gradeOrder
    rw [leftCode_leftMark]
    rfl
  · change (rightCode D (rightMark D _ _)).2.val % D.gradeOrder = mark.val % D.gradeOrder
    rw [rightCode_rightMark]
    rfl

theorem pinTable_ne_zero {n : ℕ} (classOf : Fin n → Fin q) (phase : Fin n → F.K) (x : Fin n) (j : ℕ)
    (i : Fin q) (h : pinPhaseTable classOf phase x j i ≠ 0) : i = classOf x := by
  unfold pinPhaseTable at h
  by_contra hi
  simp [Ne.symm hi] at h

theorem pinTable_root {n h : ℕ} (classOf : Fin n → Fin q) (phase : Fin n → F.K)
    (hphase : ∀ a, phase a ^ h = 1) (x : Fin n) (j : ℕ) (i : Fin q) (N : ℕ) (hN : h ∣ N) :
    pinPhaseTable classOf phase x j i = 0 ∨ pinPhaseTable classOf phase x j i ^ N = 1 := by
  unfold pinPhaseTable
  split_ifs
  · right
    obtain ⟨k, rfl⟩ := hN
    rw [← pow_mul, mul_comm j, pow_mul, pow_mul, hphase, one_pow, one_pow]
  · left; rfl

/-- Every field of the pinned palette is a moment field, or is supported at one
class; a field of the second kind is a root of unity or zero at every period
multiple. -/
theorem mark_cases (side : Bool) (mark : ShoreMark PP side) :
    (∃ m : ShoreMark P side, mark = momentMark D side m) ∨
      ((∃ i₀, ∀ i, numberedMarkTable PP side mark i ≠ 0 → i = i₀) ∧
        ∀ N, D.period ∣ N → ∀ i, numberedMarkTable PP side mark i = 0 ∨
          numberedMarkTable PP side mark i ^ N = 1) := by
  cases side
  · have back := leftMark_leftCode D mark
    have read : numberedMarkTable PP false mark = _ := pinned_leftFields_get D mark
    revert back read
    generalize leftCode D mark = code
    intro back read
    obtain ⟨c, j⟩ := code
    cases c using Fin.cases with
    | zero =>
      left
      refine ⟨Fin.cast D.normalizedCompleted_leftFields_length.symm j, ?_⟩
      rw [← back]
      rfl
    | succ x =>
      right
      have read' : numberedMarkTable PP false mark =
          pinPhaseTable D.leftClass D.leftPhase x j.val := read.trans rfl
      rw [read']
      exact ⟨⟨D.leftClass x, pinTable_ne_zero _ _ x _⟩,
        fun N hN i => pinTable_root _ _ D.leftPhase_pow x _ i N hN⟩
  · have back := rightMark_rightCode D mark
    have read : numberedMarkTable PP true mark = _ := pinned_rightFields_get D mark
    revert back read
    generalize rightCode D mark = code
    intro back read
    obtain ⟨c, j⟩ := code
    cases c using Fin.cases with
    | zero =>
      left
      refine ⟨Fin.cast D.normalizedCompleted_rightFields_length.symm j, ?_⟩
      rw [← back]
      rfl
    | succ y =>
      right
      have read' : numberedMarkTable PP true mark =
          pinPhaseTable D.rightClass D.rightPhase y j.val := read.trans rfl
      rw [read']
      exact ⟨⟨D.rightClass y, pinTable_ne_zero _ _ y _⟩,
        fun N hN i => pinTable_root _ _ D.rightPhase_pow y _ i N hN⟩

/-- The residue of a moment field, as a degree. -/
def momentDegree : (side : Bool) → ShoreMark P side → ℕ
  | false, mark => (mark : Fin (P).leftFields.length).val
  | true, mark => (mark : Fin (P).rightFields.length).val

theorem normalized_left_atDegree (mark : Fin (P).leftFields.length) (i : Fin q) :
    (P).leftFields.get mark i = D.normalizedMomentAt false mark.val i := by
  change _ = D.normalizedLeftMoment (D.degreeResidue mark.val) i
  rw [normalized_left_get]
  congr 1
  exact Fin.ext ((Nat.mod_eq_of_lt (Fin.cast D.normalizedCompleted_leftFields_length
      mark).isLt).symm)

theorem normalized_right_atDegree (mark : Fin (P).rightFields.length) (i : Fin q) :
    (P).rightFields.get mark i = D.normalizedMomentAt true mark.val i := by
  change _ = D.normalizedRightMoment (D.degreeResidue mark.val) i
  rw [normalized_right_get]
  congr 1
  exact Fin.ext ((Nat.mod_eq_of_lt (Fin.cast D.normalizedCompleted_rightFields_length
      mark).isLt).symm)

/-- A moment table is the normalized moment at its residue. -/
theorem numberedMarkTable_atDegree (side : Bool) (mark : ShoreMark P side) (i : Fin q) :
    numberedMarkTable P side mark i = D.normalizedMomentAt side (momentDegree D side mark) i := by
  cases side
  · exact normalized_left_atDegree D mark i
  · exact normalized_right_atDegree D mark i

/-! ### Point-supported tables -/

theorem cartesian_of_point {m n K : Type*} [Zero K] (e : Fin q ≃ m × n) (f : Fin q → K) (i₀ : Fin q)
    (point : ∀ i, f i ≠ 0 → i = i₀) (a : m) (x : n) :
    f (e.symm (a, x)) ≠ 0 ↔ (∃ y, f (e.symm (a, y)) ≠ 0) ∧ (∃ b, f (e.symm (b, x)) ≠ 0) := by
  constructor
  · intro h
    exact ⟨⟨x, h⟩, ⟨a, h⟩⟩
  · rintro ⟨⟨y, hy⟩, ⟨b, hb⟩⟩
    have h1 := congrArg e (point _ hy)
    have h2 := congrArg e (point _ hb)
    rw [Equiv.apply_symm_apply] at h1 h2
    have ha : a = (e i₀).1 := congrArg Prod.fst h1
    have hx : x = (e i₀).2 := congrArg Prod.snd h2
    have : e.symm (a, x) = i₀ := by
      rw [ha, hx]
      exact e.symm_apply_apply i₀
    rw [this, ← point _ hy]
    exact hy

/-! ### Comparing whole-word odd weights -/

section Compare

variable {m n : ℕ} (row column : Fin q ≃ Fin m × Fin n)

/-- The odd weight of a whole word does not depend on the degree. -/
theorem weight_degree_eq {P' : SymPlGH.TwoSorted.Presentation q q} {R' : ResiduePalette P'}
    {L : TwoPrimaryMarkLift (m := m) (n := n) P' R'} {O : TwoPrimaryOriginalBlock L}
    (W : WholeWordOddFields O) (oddMark : (side : Bool) → ShoreMark P' side → Fin m → P'.field.K)
    (wordRead : ∀ side word degree a, W.localWeight side word degree a =
      (word.map (fun mark => oddMark side mark a)).prod)
    (side : Bool) (word : List (ShoreMark P' side)) (d d' : ℕ) (a : Fin m) :
    W.weight side word d a = W.weight side word d' a := by
  simp only [WholeWordOddFields.weight, wordRead]

/-- The factor law of a whole word at its own grade, with trivial gauge, at the
colour of the labels `(a, x)`. -/
theorem source_eq_weight_mul {P' : SymPlGH.TwoSorted.Presentation q q} {R' : ResiduePalette P'}
    {L : TwoPrimaryMarkLift (m := m) (n := n) P' R'} {O : TwoPrimaryOriginalBlock L}
    (W : WholeWordOddFields O) (gauge : ∀ side i, O.gauge side i = 1)
    (discarded : ∀ side i, L.discarded side i = ((if side then column else row) i).1)
    (retained : ∀ side i, L.retained side i = ((if side then column else row) i).2)
    (side : Bool) (word : List (ShoreMark P' side)) (a : Fin m) (x : Fin n) :
    sourceWordValue P' side word ((if side then column else row).symm (a, x)) =
      W.weight side word (EffectiveProduct.markGrade R' side word) a *
        (L.projectedWordValue side word x *
          L.phase side x ^ EffectiveProduct.markGrade R' side word) := by
  have h := W.datum_eq side word (EffectiveProduct.markGrade R' side word)
    ((if side then column else row).symm (a, x)) (Nat.ModEq.refl _)
  rw [discarded, retained, Equiv.apply_symm_apply] at h
  unfold fullDatum at h
  rw [gauge, one_pow, mul_one] at h
  exact h

/-- A word containing a field supported at one class has its source value
supported at that class. -/
theorem sourceWordValue_eq_zero_of_point {P' : SymPlGH.TwoSorted.Presentation q q} (side : Bool)
    (word : List (ShoreMark P' side)) (mark : ShoreMark P' side) (hmark : mark ∈ word) (i₀ : Fin q)
    (point : ∀ i, numberedMarkTable P' side mark i ≠ 0 → i = i₀) (i : Fin q) (hi : i ≠ i₀) :
    sourceWordValue P' side word i = 0 := by
  unfold sourceWordValue
  apply List.prod_eq_zero
  rw [List.mem_map]
  exact ⟨mark, hmark, by by_contra h; exact hi (point i h)⟩

/-- The odd weight of a word containing a field supported at one class is
supported at one odd label. -/
theorem weight_point {P' : SymPlGH.TwoSorted.Presentation q q} {R' : ResiduePalette P'}
    {L : TwoPrimaryMarkLift (m := m) (n := n) P' R'} {O : TwoPrimaryOriginalBlock L}
    (W : WholeWordOddFields O) (gauge : ∀ side i, O.gauge side i = 1)
    (discarded : ∀ side i, L.discarded side i = ((if side then column else row) i).1)
    (retained : ∀ side i, L.retained side i = ((if side then column else row) i).2)
    (side : Bool) (word : List (ShoreMark P' side)) (mark : ShoreMark P' side) (hmark : mark ∈ word)
    (i₀ : Fin q) (point : ∀ i, numberedMarkTable P' side mark i ≠ 0 → i = i₀) (a : Fin m)
    (ha : a ≠ ((if side then column else row) i₀).1) :
    W.weight side word (EffectiveProduct.markGrade R' side word) a = 0 := by
  set e := if side then column else row
  set d := EffectiveProduct.markGrade R' side word
  by_cases dead : ∀ i, sourceWordValue P' side word i = 0
  · exact W.weight_zero side word d dead a
  push Not at dead
  obtain ⟨i, live⟩ := dead
  have hi : i = i₀ := by
    by_contra h
    exact live (sourceWordValue_eq_zero_of_point side word mark hmark i₀ point i h)
  subst hi
  have at₀ := source_eq_weight_mul row column W gauge discarded retained side word (e i).1 (e i).2
  rw [Prod.mk.eta, Equiv.symm_apply_apply] at at₀
  have hg : L.projectedWordValue side word (e i).2 * L.phase side (e i).2 ^ d ≠ 0 := by
    intro h
    apply live
    rw [at₀, h, mul_zero]
  have off := source_eq_weight_mul row column W gauge discarded retained side word a (e i).2
  have hoff : e.symm (a, (e i).2) ≠ i := by
    intro h
    apply ha
    rw [← h, Equiv.apply_symm_apply]
  rw [sourceWordValue_eq_zero_of_point side word mark hmark i point _ hoff] at off
  exact (mul_eq_zero.mp off.symm).resolve_right hg

end Compare

theorem exists_map_of_forall_mem {α β : Type*} (f : β → α) (word : List α)
    (h : ∀ x ∈ word, ∃ y, x = f y) : ∃ w : List β, word = w.map f := by
  induction word with
  | nil => exact ⟨[], rfl⟩
  | cons x word ih =>
    obtain ⟨y, rfl⟩ := h x (by simp)
    obtain ⟨w, rfl⟩ := ih fun z hz => h z (by simp [hz])
    exact ⟨y :: w, rfl⟩

theorem momentWord_source (side : Bool) (w : List (ShoreMark P side)) (i : Fin q) :
    sourceWordValue PP side (w.map (momentMark D side)) i = sourceWordValue P side w i := by
  unfold sourceWordValue
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun mark _ => ?_
  change numberedMarkTable PP side (momentMark D side mark) i = _
  rw [momentMark_table]

theorem momentWord_grade (side : Bool) (w : List (ShoreMark P side)) :
    EffectiveProduct.markGrade RR side (w.map (momentMark D side)) =
        EffectiveProduct.markGrade R side w := by
  unfold EffectiveProduct.markGrade
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun mark _ => ?_
  exact momentMark_grade D side mark

/-- The odd weight of a word of moments in the pinned palette is a nonzero
scalar times its odd weight in the unpinned palette. -/
theorem exists_weight_ratio {m n : ℕ} (row column : Fin q ≃ Fin m × Fin n)
    {L' : TwoPrimaryMarkLift (m := m) (n := n) PP RR} {O' : TwoPrimaryOriginalBlock L'}
    (W' : WholeWordOddFields O') {L : TwoPrimaryMarkLift (m := m) (n := n) P R}
        {O : TwoPrimaryOriginalBlock L}
    (W : WholeWordOddFields O)
    (gauge' : ∀ side i, O'.gauge side i = 1) (gauge : ∀ side i, O.gauge side i = 1)
    (discarded' : ∀ side i, L'.discarded side i = ((if side then column else row) i).1)
    (retained' : ∀ side i, L'.retained side i = ((if side then column else row) i).2)
    (discarded : ∀ side i, L.discarded side i = ((if side then column else row) i).1)
    (retained : ∀ side i, L.retained side i = ((if side then column else row) i).2)
    (side : Bool) (w : List (ShoreMark P side)) :
    ∃ c : (P).field.K, c ≠ 0 ∧ ∀ a,
      W'.weight side (w.map (momentMark D side))
          (EffectiveProduct.markGrade RR side (w.map (momentMark D side))) a =
        (c * W.weight side w (EffectiveProduct.markGrade R side w) a : (P).field.K) := by
  by_cases dead : ∀ i, sourceWordValue P side w i = 0
  · refine ⟨1, one_ne_zero, fun a => ?_⟩
    rw [W'.weight_zero side _ _ (fun i => by rw [momentWord_source]; exact dead i),
      W.weight_zero side w _ dead, mul_zero]
    rfl
  push Not at dead
  obtain ⟨i, live⟩ := dead
  set e := if side then column else row
  refine exists_ratio_of_factorizations _ _
    (fun x => L'.projectedWordValue side (w.map (momentMark D side)) x *
      L'.phase side x ^ EffectiveProduct.markGrade RR side (w.map (momentMark D side)))
    (fun x => L.projectedWordValue side w x * L.phase side x ^ EffectiveProduct.markGrade R side w)
    (fun a x => ?_) (e i).1 (e i).2 ?_
  · exact (source_eq_weight_mul row column W' gauge' discarded' retained' side _ a x).symm.trans
      ((momentWord_source D side w _).trans (source_eq_weight_mul row column W gauge discarded
          retained side w a x))
  · have h := source_eq_weight_mul row column W gauge discarded retained side w (e i).1 (e i).2
    rw [Prod.mk.eta, Equiv.symm_apply_apply] at h
    intro hz
    apply live
    rw [h]
    exact hz

/-! ### The lift of the pinned palette -/

section Lift

variable {m n : ℕ} (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
  (row column : Fin q ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]

set_option backward.isDefEq.respectTransparency false in
/-- **The two-primary lift of the pinned completed palette** (Section 11 with terminals). Under the
conclusions of Theorem 11.1 for the
unpinned palette, the pinned completed palette has a mark lift with the same
split `K = χ ⊗ C`, the same charts and trivial gauge, whole-word odd fields
which are products of fixed odd tables, and every word has an odd weight that
is zero or one scalar times a quadratic phase on one coset, on both shores. -/
theorem exists_pinnedLift
    (positive : 0 < q) (oddPeriod : ℕ) (oddPeriodOdd : Odd oddPeriod) (t : ℕ)
    (tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (outerRoots : ∀ i j, A i j ^ oddPeriod = 1)
    (innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
    (hadC : (C.map F.complexEmbedding).IsHadamard)
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    (odd : Odd (Nat.card G))
    (read : ∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ))
    (parentPeriod : D.period ∣ oddPeriod * 2 ^ t)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t)
    (wide : 1 < oddPeriod)
    (finite : ∀ (side : Bool), (ResidueBoundaryGadget.unmarkedRays R
        (fun _ : Fin 2 => side)).Finite) :
    ∃ (lift : TwoPrimaryMarkLift (m := m) (n := n) PP RR) (original : TwoPrimaryOriginalBlock lift)
      (fields : WholeWordOddFields original)
      (oddMark : (side : Bool) → ShoreMark PP side → Fin m → F.K),
      lift.period.twoExponent = t ∧ lift.period.oddPart = oddPeriod ∧
      lift.projectedBlock = C ∧ original.oddBlock = A ∧
      (∀ side i, lift.discarded side i = ((if side then column else row) i).1) ∧
      (∀ side i, lift.retained side i = ((if side then column else row) i).2) ∧
      (∀ side i, original.gauge side i = 1) ∧
      (∀ side, ShoreMarkRoots PP side lift.period.fullPeriod) ∧
      (∀ side mark a, oddMark side mark a = 0 ∨ oddMark side mark a ^ oddPeriod = 1) ∧
      (∀ side word degree a, fields.localWeight side word degree a =
        (word.map (fun mark => oddMark side mark a)).prod) ∧
      (∀ (word : List (Fin (PP).leftFields.length)) degree,
        GroupCopyEasyMark (fun a : Additive G => F.complexEmbedding
            (fields.weight false word degree (oddRows.symm a.toMul)))) ∧
      ∀ (word : List (Fin (PP).rightFields.length)) degree,
        GroupCopyEasyMark (fun a : Additive (G →* ℂˣ) =>
            F.complexEmbedding (fields.weight true word degree (oddColumns.symm a.toMul))) := by
  obtain ⟨L, O, W, marks, powTwo, powOdd, _, _, discarded, retained, gauge, fullRoots, _, wordRead,
      leftEasy, rightEasy⟩ :=
    D.exists_twoPrimaryOddWordCertificates_of_momentLaws A C row column positive oddPeriod
        oddPeriodOdd t
      tensor outerRoots innerRoots hadC oddRows oddColumns odd read parentPeriod roots laws wide
          finite
  have commonL : L.period.fullPeriod = oddPeriod * 2 ^ t := by
    change 2 ^ L.period.twoExponent * L.period.oddPart = _
    rw [powTwo, powOdd, Nat.mul_comm]
  obtain ⟨projection, evenOrder, oddOrder⟩ :=
    TwoPrimaryProjectionPeriod.exists_period t oddPeriod oddPeriodOdd
  have common : projection.fullPeriod = oddPeriod * 2 ^ t := by
    change 2 ^ projection.twoExponent * projection.oddPart = _
    rw [evenOrder, oddOrder, Nat.mul_comm]
  have entryLe : t ≤ projection.twoExponent := evenOrder.symm.le
  have divides (side : Bool) : ResiduePalette.shoreOrder RR side ∣ projection.fullPeriod := by
    rw [common]
    cases side <;> exact D.gradeOrder_dvd_period.trans parentPeriod
  obtain ⟨k, hk⟩ : oddPeriod ∣ projection.power := oddOrder ▸ projection.odd_dvd_power
  obtain ⟨lift, original, periodRead, coreRead, oddRead, rowsRead, columnsRead, gaugeRead⟩ :=
    @TwoPrimaryMarkLift.exists_of_dephasedSupportedPowers q m n PP RR row column positive projection
      t entryLe A C tensor (fun a b => by rw [oddOrder]; exact outerRoots a b) innerRoots hadC
          divides (by
        intro side mark a x
        rcases mark_cases D side mark with ⟨mk, rfl⟩ | ⟨⟨i₀, point⟩, _⟩
        · have key := laws.rectangle side (momentDegree D side mk) a x
          simp only [← numberedMarkTable_atDegree, ← momentMark_table] at key
          exact key
        · exact cartesian_of_point _ _ i₀ point a x) (by
        intro side mark a b x liveA liveB
        rcases mark_cases D side mark with ⟨mk, rfl⟩ | ⟨⟨i₀, point⟩, _⟩
        · have key := laws.twoPart side (momentDegree D side mk) x a b
          simp only [← numberedMarkTable_atDegree, ← momentMark_table] at key
          show numberedMarkTable PP side (momentMark D side mk)
              ((if side then column else row).symm (a, x)) ^
              projection.power =
            numberedMarkTable PP side (momentMark D side mk)
                ((if side then column else row).symm (b, x)) ^
              projection.power
          rw [hk, pow_mul, pow_mul, key liveA liveB]
        · have ha := point _ liveA
          have hb := point _ liveB
          show numberedMarkTable PP side mark ((if side then column else row).symm (a, x)) ^ _ =
            numberedMarkTable PP side mark ((if side then column else row).symm (b, x)) ^ _
          rw [ha, hb])
  have discarded' (side : Bool) (i : Fin q) : lift.discarded side i =
      ((if side then column else row) i).1 :=
    rowsRead side i
  have retained' (side : Bool) (i : Fin q) : lift.retained side i =
      ((if side then column else row) i).2 :=
    columnsRead side i
  have fullRoots' (side : Bool) : ShoreMarkRoots PP side lift.period.fullPeriod := by
    rw [periodRead, common]
    have each (mark : ShoreMark PP side) (i : Fin q) :
        numberedMarkTable PP side mark i = 0 ∨ numberedMarkTable PP side mark i ^
            (oddPeriod * 2 ^ t) = 1 := by
      rcases mark_cases D side mark with ⟨mk, rfl⟩ | ⟨_, rootsPin⟩
      · rw [momentMark_table, numberedMarkTable_atDegree]
        exact roots side _ i
      · exact rootsPin _ parentPeriod i
    cases side
    · exact shoreMarkRoots_left (fun mark i => each mark i)
    · exact shoreMarkRoots_right (fun mark i => each mark i)
  have power : lift.period.twoPeriod = 2 ^ t := by
    rw [periodRead]
    exact congrArg (fun e : ℕ => 2 ^ e) evenOrder
  have constant (side : Bool) (mark : ShoreMark PP side) (i j : Fin q)
      (same : lift.discarded side i = lift.discarded side j)
      (liveI : numberedMarkTable PP side mark i ≠ 0)
          (liveJ : numberedMarkTable PP side mark j ≠ 0) :
      numberedMarkTable PP side mark i ^ lift.period.twoPeriod =
        numberedMarkTable PP side mark j ^ lift.period.twoPeriod := by
    rcases mark_cases D side mark with ⟨mk, rfl⟩ | ⟨⟨i₀, point⟩, _⟩
    · let e := if side then column else row
      have first : (e i).1 = (e j).1 := (discarded' side i).symm.trans
          (same.trans (discarded' side j))
      have atI : e.symm ((e i).1, (e i).2) = i := e.symm_apply_apply i
      have atJ : e.symm ((e i).1, (e j).2) = j := by
        rw [first]
        exact e.symm_apply_apply j
      have phase := laws.oddPart side (momentDegree D side mk)
        (e i).1 (e i).2 (e j).2
      rw [atI, atJ, ← numberedMarkTable_atDegree, ← numberedMarkTable_atDegree] at phase
      rw [momentMark_table] at liveI liveJ ⊢
      rw [power]
      exact phase liveI liveJ
    · rw [point i liveI, point j liveJ]
  obtain ⟨fields, oddMark, markRoots, wordRead'⟩ :=
    TwoPrimaryMarkLift.exists_wholeWordOddFields_of_dephasedMarkPowers original fullRoots' gaugeRead
        constant
  rw [periodRead, oddOrder] at markRoots
  have pointOrRatio (side : Bool) (word : List (ShoreMark PP side)) :
      (∃ a₀, ∀ degree a, a ≠ a₀ → fields.weight side word degree a = 0) ∨
        ∃ w : List (ShoreMark P side), ∃ c : (P).field.K, c ≠ 0 ∧ ∀ degree a,
          fields.weight side word degree a = (c * W.weight side w degree a : (P).field.K) := by
    by_cases pin : ∃ mark ∈ word, ¬ ∃ mk : ShoreMark P side, mark = momentMark D side mk
    · obtain ⟨mark, hmark, notMoment⟩ := pin
      rcases mark_cases D side mark with moment | ⟨⟨i₀, point⟩, _⟩
      · exact absurd moment notMoment
      left
      refine ⟨((if side then column else row) i₀).1, fun degree a ha => ?_⟩
      rw [weight_degree_eq fields oddMark wordRead' side word degree
        (EffectiveProduct.markGrade RR side word) a]
      exact weight_point row column fields gaugeRead discarded' retained' side word mark hmark i₀
          point a ha
    · push Not at pin
      obtain ⟨w, rfl⟩ := exists_map_of_forall_mem (momentMark D side) word pin
      right
      obtain ⟨c, hc, ratio⟩ := exists_weight_ratio D row column fields W gaugeRead gauge discarded'
        retained' discarded retained side w
      refine ⟨w, c, hc, fun degree a => ?_⟩
      rw [weight_degree_eq fields oddMark wordRead' side _ degree _ a, ratio a,
        weight_degree_eq W marks wordRead side w (EffectiveProduct.markGrade R side w) degree a]
  refine ⟨lift, original, fields, oddMark, periodRead.symm ▸ evenOrder, periodRead.symm ▸ oddOrder,
    coreRead, oddRead, discarded', retained', gaugeRead, fullRoots', markRoots, wordRead', ?_, ?_⟩
  · intro word degree
    rcases pointOrRatio false word with ⟨a₀, point⟩ | ⟨w, c, hc, ratio⟩
    · refine groupCopyEasyMark_of_point _ (Additive.ofMul (oddRows a₀)) fun a ha => ?_
      rw [point degree _ fun h => ha (by rw [← h]; simp), map_zero]
    · have h := GroupCopyEasyMark.const_mul (leftEasy w degree)
          ((map_ne_zero F.complexEmbedding).mpr hc)
      simpa only [ratio, map_mul] using h
  · intro word degree
    rcases pointOrRatio true word with ⟨a₀, point⟩ | ⟨w, c, hc, ratio⟩
    · refine groupCopyEasyMark_of_point _ (Additive.ofMul (oddColumns a₀)) fun a ha => ?_
      rw [point degree _ fun h => ha (by rw [← h]; simp), map_zero]
    · have h := GroupCopyEasyMark.const_mul (rightEasy w degree)
          ((map_ne_zero F.complexEmbedding).mpr hc)
      simpa only [ratio, map_mul] using h

end Lift

end SymPlGH.Paper.Witnesses
