module

public import SymPlGH.Problem.NormalizedTwoPrimaryPaidEntrance

/-!
# The primary entrance from the moment laws of Fields

Section 11, with the necessity statements
of Theorem 10.1.

The entrance `exists_normalizedTwoPrimaryPaidCyclicEntrance`
obtains the moment facts of Theorem 10.1 from nonhardness and a two-primary
hardness theorem. Here they are hypotheses, `MomentLaws`, exactly as
Section 10 states them at the dephased split `K = χ ⊗ C` of
Theorem 10.1:

* `rectangle`: the support of every normalized moment is a rectangle in
  the odd and two-power labels (Section 10);
* `twoPart`: on the support the two-power part depends only on the
  two-power label (Section 10);
* `oddPart`: on the support the odd part depends only on the odd label
  (Section 10);
* `leftCoset`, `rightCoset`: the odd support is a coset of the row group,
  respectively of its dual (Section 10).

The quadratic condition of Lemma 10.10 is
`easyMark_of_dephasedWholeOddWord`, which needs only finite rays. No
step here assumes that a moment has full support.

* `exists_paidCyclicEntrance_of_momentLaws`: from the split, the laws, an
  odd period greater than one and finite unmarked rays of the normalized
  palette, a two-power cyclic presentation with finite raw type, a query
  from the public block, and the odd/even alternative.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement (ghFieldAnswerToPublic ghPublicAnswerReader
  ghFieldAnswerToPublic_run ghPublicAnswerReader_run)
open SymPlGH.TwoSorted.DerivativeCube.Tied SymPlGH.Core SymPlGH.TwoSorted.TwoPrimaryMarkLift
open SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical Matrix

/-- The support of a table on `Fin m`, read in a group through `e`, is empty or
one coset (Lemma 10.2 and Theorem 11.1). -/
def CosetSupport {m : ℕ} {J K : Type*} [CommGroup J] [Zero K] (e : Fin m ≃ J)
    (f : Fin m → K) : Prop :=
  (∀ a, f a = 0) ∨ ∃ a₀ : J, ∃ H : Subgroup J, ∀ a, f a ≠ 0 ↔ a₀⁻¹ * e a ∈ H

/-- The constant one has coset support. -/
theorem cosetSupport_one {m : ℕ} {J K : Type*} [CommGroup J] [Field K] (e : Fin m ≃ J) :
    CosetSupport e (fun _ => (1 : K)) :=
  .inr ⟨1, ⊤, fun _ => by simp⟩

/-- A pointwise product of two tables with coset support has coset support:
two cosets meet in a coset of the intersection or not at all. -/
theorem CosetSupport.mul {m : ℕ} {J K : Type*} [CommGroup J] [Field K] {e : Fin m ≃ J}
    {f g : Fin m → K} (hf : CosetSupport e f) (hg : CosetSupport e g) :
    CosetSupport e (fun a => f a * g a) := by
  rcases hf with zf | ⟨a₀, H, hH⟩
  · exact .inl fun a => by simp [zf a]
  rcases hg with zg | ⟨b₀, H', hH'⟩
  · exact .inl fun a => by simp [zg a]
  by_cases meet : ∃ c, f c ≠ 0 ∧ g c ≠ 0
  · obtain ⟨c, fc, gc⟩ := meet
    refine .inr ⟨e c, H ⊓ H', fun a => ?_⟩
    have ca := (hH c).mp fc
    have cb := (hH' c).mp gc
    rw [mul_ne_zero_iff, hH a, hH' a, Subgroup.mem_inf]
    have split (x y : J) : x⁻¹ * e a = (x⁻¹ * e c) * ((e c)⁻¹ * e a) := by group
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨?_, ?_⟩
      · have := H.mul_mem (H.inv_mem ca) ha
        rwa [show (a₀⁻¹ * e c)⁻¹ * (a₀⁻¹ * e a) = (e c)⁻¹ * e a by group] at this
      · have := H'.mul_mem (H'.inv_mem cb) hb
        rwa [show (b₀⁻¹ * e c)⁻¹ * (b₀⁻¹ * e a) = (e c)⁻¹ * e a by group] at this
    · rintro ⟨ha, hb⟩
      exact ⟨by rw [split a₀ a₀]; exact H.mul_mem ca ha,
        by rw [split b₀ b₀]; exact H'.mul_mem cb hb⟩
  · push Not at meet
    exact .inl fun a => by
      by_cases fa : f a = 0
      · simp [fa]
      · simp [meet a fa]

/-- Products of functions with coset support have coset support. -/
theorem cosetSupport_listProd {m : ℕ} {J K : Type*} [CommGroup J] [Field K] {e : Fin m ≃ J}
    (fs : List (Fin m → K)) (each : ∀ f ∈ fs, CosetSupport e f) :
    CosetSupport e (fun a => (fs.map (fun f => f a)).prod) := by
  induction fs with
  | nil => simpa using cosetSupport_one (K := K) e
  | cons f tail ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (each f (by simp)).mul (ih fun g hg => each g (by simp [hg]))

/-- Coset support survives a ring embedding and the change to the group
variable. -/
theorem CosetSupport.embed {m : ℕ} {J K L : Type*} [CommGroup J] [Field K] [Field L]
    {e : Fin m ≃ J} {f : Fin m → K} (hf : CosetSupport e f) (ι : K →+* L) :
    (∀ z, ι (f (e.symm z)) = 0) ∨ ∃ a : J, ∃ H : Subgroup J, ∀ z, ι (f (e.symm z)) ≠ 0 ↔ a⁻¹ * z ∈ H := by
  rcases hf with zero | ⟨a₀, H, hH⟩
  · exact .inl fun z => by simp [zero]
  · refine .inr ⟨a₀, H, fun z => ?_⟩
    rw [map_ne_zero, hH, Equiv.apply_symm_apply]

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
  (row column : Fin q ≃ Fin m × Fin n)
  {G : Type} [CommGroup G] [Fintype G]

local notation "P" => D.normalizedCompletedPresentation
local notation "R" => D.normalizedCompletedPalette

/-- The moment laws of Theorem 10.1 at the dephased split of
Theorem 10.1, for the normalized degree moments of both shores. The row
group `G` indexes the odd row labels through `oddRows`, its dual the odd
column labels through `oddColumns`. -/
structure MomentLaws (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    (oddPeriod t : ℕ) : Prop where
  /-- Theorem 10.1: the support is a rectangle `U × V`. -/
  rectangle : ∀ (side : Bool) (d : ℕ) (a : Fin m) (b : Fin n),
    D.normalizedMomentAt side d ((if side then column else row).symm (a, b)) ≠ 0 ↔
      (∃ y, D.normalizedMomentAt side d ((if side then column else row).symm (a, y)) ≠ 0) ∧
      (∃ x, D.normalizedMomentAt side d ((if side then column else row).symm (x, b)) ≠ 0)
  /-- Theorem 10.1: the two-power part depends only on the two-power label. -/
  twoPart : ∀ (side : Bool) (d : ℕ) (b : Fin n) (a a' : Fin m),
    D.normalizedMomentAt side d ((if side then column else row).symm (a, b)) ≠ 0 →
    D.normalizedMomentAt side d ((if side then column else row).symm (a', b)) ≠ 0 →
    D.normalizedMomentAt side d ((if side then column else row).symm (a, b)) ^ oddPeriod =
      D.normalizedMomentAt side d ((if side then column else row).symm (a', b)) ^ oddPeriod
  /-- Theorem 10.1: the odd part depends only on the odd label, also when
  an odd prime divides the two-power order `n`. -/
  oddPart : ∀ (side : Bool) (d : ℕ) (a : Fin m) (b b' : Fin n),
    D.normalizedMomentAt side d ((if side then column else row).symm (a, b)) ≠ 0 →
    D.normalizedMomentAt side d ((if side then column else row).symm (a, b')) ≠ 0 →
    D.normalizedMomentAt side d ((if side then column else row).symm (a, b)) ^ (2 ^ t : ℕ) =
      D.normalizedMomentAt side d ((if side then column else row).symm (a, b')) ^ (2 ^ t : ℕ)
  /-- Theorem 10.1: the odd support of a row moment is a coset of `G`. -/
  leftCoset : ∀ (d : ℕ) (b : Fin n),
    CosetSupport oddRows (fun a => D.normalizedMomentAt false d (row.symm (a, b)))
  /-- Theorem 10.1 transposed: the odd support of a column moment is a coset of the dual. -/
  rightCoset : ∀ (d : ℕ) (b : Fin n),
    CosetSupport oddColumns (fun a => D.normalizedMomentAt true d (column.symm (a, b)))

omit [Fintype G] in
/-- The laws at an odd period persist at any multiple of it. -/
theorem MomentLaws.mul {oddRows : Fin m ≃ G} {oddColumns : Fin m ≃ (G →* ℂˣ)} {oddPeriod t : ℕ}
    (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t) (k : ℕ) :
    D.MomentLaws row column oddRows oddColumns (oddPeriod * k) t where
  rectangle := laws.rectangle
  twoPart side d b a a' live live' := by
    rw [pow_mul, pow_mul, laws.twoPart side d b a a' live live']
  oddPart := laws.oddPart
  leftCoset := laws.leftCoset
  rightCoset := laws.rightCoset

private abbrev markDegree (side : Bool) (mark : ShoreMark P side) : ℕ :=
  match side, mark with
  | false, m => m.val
  | true, m => m.val

set_option backward.isDefEq.respectTransparency false in
private theorem markTable_atDegree (side : Bool) (mark : ShoreMark P side) (i : Fin q) :
    numberedMarkTable P side mark i = D.normalizedMomentAt side (D.markDegree side mark) i := by
  cases side
  · let d := Fin.cast D.normalizedCompleted_leftFields_length mark
    change (List.ofFn D.normalizedLeftMoment).get (Fin.cast List.length_ofFn.symm d) i =
      D.normalizedLeftMoment (D.degreeResidue d.val) i
    rw [List.get_ofFn]
    congr 1
    exact Fin.ext ((Nat.mod_eq_of_lt d.isLt).symm)
  · let d := Fin.cast D.normalizedCompleted_rightFields_length mark
    change (List.ofFn D.normalizedRightMoment).get (Fin.cast List.length_ofFn.symm d) i =
      D.normalizedRightMoment (D.degreeResidue d.val) i
    rw [List.get_ofFn]
    congr 1
    exact Fin.ext ((Nat.mod_eq_of_lt d.isLt).symm)

omit [Fintype G] in
set_option backward.isDefEq.respectTransparency false in
/-- The mark lift of Theorem 11.1 from the moment laws, with no
hardness hypothesis. -/
theorem exists_twoPrimaryMarkLift_of_momentLaws
    (positive : 0 < q)
    (oddPeriod : ℕ) (oddPeriodOdd : Odd oddPeriod) (t : ℕ)
    (tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (outerRoots : ∀ i j, A i j ^ oddPeriod = 1)
    (innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
    (hadC : (C.map F.complexEmbedding).IsHadamard)
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    (parentPeriod : D.period ∣ oddPeriod * 2 ^ t)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t) :
    ∃ (lift : TwoPrimaryMarkLift (m := m) (n := n) P R) (original : TwoPrimaryOriginalBlock lift),
      lift.period.twoExponent = t ∧ lift.period.oddPart = oddPeriod ∧
      lift.projectedBlock = C ∧ original.oddBlock = A ∧
      (∀ side i, lift.discarded side i = ((if side then column else row) i).1) ∧
      (∀ side i, lift.retained side i = ((if side then column else row) i).2) ∧
      (∀ side i, original.gauge side i = 1) ∧
      ∀ side, ShoreMarkRoots P side lift.period.fullPeriod := by
  obtain ⟨projection,evenOrder,oddOrder⟩ := TwoPrimaryProjectionPeriod.exists_period t oddPeriod oddPeriodOdd
  have common : projection.fullPeriod = oddPeriod * 2 ^ t := by
    change 2 ^ projection.twoExponent * projection.oddPart = _
    rw [evenOrder,oddOrder,Nat.mul_comm]
  have entryLe : t ≤ projection.twoExponent := evenOrder.symm.le
  have divides (side : Bool) : ResiduePalette.shoreOrder R side ∣ projection.fullPeriod := by
    rw [common]
    cases side <;> exact D.gradeOrder_dvd_period.trans parentPeriod
  have kill : oddPeriod ∣ projection.power := oddOrder ▸ projection.odd_dvd_power
  obtain ⟨k, hk⟩ := kill
  obtain ⟨lift,original,periodRead,coreRead,oddRead,rowsRead,columnsRead,gaugeRead⟩ :=
    @TwoPrimaryMarkLift.exists_of_dephasedSupportedPowers q m n P R row column positive projection
      t entryLe A C tensor (fun a b => by rw [oddOrder]; exact outerRoots a b) innerRoots hadC divides (by
        intro side mark a x
        simp only [D.markTable_atDegree]
        exact laws.rectangle side (D.markDegree side mark) a x) (by
        intro side mark a b x liveA liveB
        simp only [D.markTable_atDegree] at liveA liveB ⊢
        rw [hk, pow_mul, pow_mul, laws.twoPart side (D.markDegree side mark) x a b liveA liveB])
  refine ⟨lift,original,periodRead.symm ▸ evenOrder,periodRead.symm ▸ oddOrder,
    coreRead,oddRead,rowsRead,columnsRead,gaugeRead,?_⟩
  rw [periodRead,common]
  let tables := D.normalizedMomentAtProductRoots _ (Nat.mul_pos oddPeriodOdd.pos (by positivity)) roots
  intro side
  cases side
  · exact shoreMarkRoots_left tables.leftRootOrZero
  · exact shoreMarkRoots_right tables.rightRootOrZero

omit [Fintype G] in
set_option backward.isDefEq.respectTransparency false in
/-- The odd mark factors of all whole words (for Lemma 10.10) from the
moment laws. -/
theorem exists_twoPrimaryWordFactors_of_momentLaws
    (positive : 0 < q)
    (oddPeriod : ℕ) (oddPeriodOdd : Odd oddPeriod) (t : ℕ)
    (tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (outerRoots : ∀ i j, A i j ^ oddPeriod = 1)
    (innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
    (hadC : (C.map F.complexEmbedding).IsHadamard)
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    (parentPeriod : D.period ∣ oddPeriod * 2 ^ t)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t) :
    ∃ (lift : TwoPrimaryMarkLift (m := m) (n := n) P R) (original : TwoPrimaryOriginalBlock lift)
      (oddFields : TwoPrimaryMarkLift.WholeWordOddFields original)
      (oddMark : (side : Bool) → ShoreMark P side → Fin m → F.K),
      lift.period.twoExponent = t ∧ lift.period.oddPart = oddPeriod ∧
      lift.projectedBlock = C ∧ original.oddBlock = A ∧
      (∀ side i, lift.discarded side i = ((if side then column else row) i).1) ∧
      (∀ side i, lift.retained side i = ((if side then column else row) i).2) ∧
      (∀ side i, original.gauge side i = 1) ∧
      (∀ side, ShoreMarkRoots P side lift.period.fullPeriod) ∧
      (∀ side mark a, oddMark side mark a = 0 ∨ oddMark side mark a ^ oddPeriod = 1) ∧
      ∀ side word degree a, oddFields.localWeight side word degree a =
        (word.map (fun mark => oddMark side mark a)).prod := by
  obtain ⟨lift,original,two,oddMod,inner,outer,discarded,retained,gauge,fullRoots⟩ :=
    D.exists_twoPrimaryMarkLift_of_momentLaws A C row column positive oddPeriod
      oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws
  have power : lift.period.twoPeriod = 2 ^ t := congrArg (fun e : ℕ => 2 ^ e) two
  have constant (side : Bool) (mark : ShoreMark P side) (i j : Fin q)
      (same : lift.discarded side i = lift.discarded side j)
      (liveI : numberedMarkTable P side mark i ≠ 0) (liveJ : numberedMarkTable P side mark j ≠ 0) :
      numberedMarkTable P side mark i ^ lift.period.twoPeriod =
        numberedMarkTable P side mark j ^ lift.period.twoPeriod := by
    let e := if side then column else row
    have first : (e i).1 = (e j).1 := (discarded side i).symm.trans (same.trans (discarded side j))
    have atI : e.symm ((e i).1,(e i).2) = i := e.symm_apply_apply i
    have atJ : e.symm ((e i).1,(e j).2) = j := by
      rw [first]
      exact e.symm_apply_apply j
    let k := D.markDegree side mark
    have phase := laws.oddPart side k (e i).1 (e i).2 (e j).2
    change D.normalizedMomentAt side k (e.symm ((e i).1,(e i).2)) ≠ 0 →
      D.normalizedMomentAt side k (e.symm ((e i).1,(e j).2)) ≠ 0 →
      D.normalizedMomentAt side k (e.symm ((e i).1,(e i).2)) ^ (2 ^ t : ℕ) =
        D.normalizedMomentAt side k (e.symm ((e i).1,(e j).2)) ^ (2 ^ t : ℕ) at phase
    rw [atI,atJ,← D.markTable_atDegree side mark i,← D.markTable_atDegree side mark j] at phase
    rw [power]
    exact phase liveI liveJ
  obtain ⟨fields,oddMark,markRoots,wordRead⟩ :=
    TwoPrimaryMarkLift.exists_wholeWordOddFields_of_dephasedMarkPowers original fullRoots gauge constant
  rw [oddMod] at markRoots
  exact ⟨lift,original,fields,oddMark,two,oddMod,inner,outer,discarded,retained,gauge,fullRoots,markRoots,wordRead⟩

private def additiveLabels' (J : Type*) : J ≃ Additive J :=
  ⟨Additive.ofMul,Additive.toMul,fun _ => rfl,fun _ => rfl⟩

private theorem additive_coset_support' {J : Type*} [CommGroup J] (f : J → ℂ)
    (support : (∀ z, f z = 0) ∨ ∃ a : J, ∃ H : Subgroup J, ∀ z, f z ≠ 0 ↔ a⁻¹ * z ∈ H) :
    (∀ z : Additive J, f z.toMul = 0) ∨ ∃ a : Additive J, ∃ H : AddSubgroup (Additive J),
      ∀ z, f z.toMul ≠ 0 ↔ z-a ∈ H := by
  rcases support with zero | ⟨a,H,read⟩
  · exact Or.inl (fun z => zero z.toMul)
  · refine Or.inr ⟨Additive.ofMul a,H.toAddSubgroup,fun z => ?_⟩
    rw [Additive.mem_toAddSubgroup,toMul_sub,div_eq_mul_inv,mul_comm]
    exact read z.toMul

omit [Fintype G] in
/-- Whole words of row marks have coset support on every two-power section. -/
theorem leftWord_cosetSupport (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    {oddPeriod t : ℕ} (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t)
    (word : List (Fin (P).leftFields.length)) (b : Fin n) :
    CosetSupport oddRows (fun a => gradedProductTable (P).leftFields word (row.symm (a, b))) := by
  have each : ∀ f ∈ word.map (fun mark => fun a => (P).leftFields.get mark (row.symm (a, b))),
      CosetSupport oddRows f := by
    intro f hf
    obtain ⟨mark, _, rfl⟩ := List.mem_map.mp hf
    have read (a : Fin m) : (P).leftFields.get mark (row.symm (a, b)) =
        D.normalizedMomentAt false (D.markDegree false mark) (row.symm (a, b)) :=
      D.markTable_atDegree false mark _
    simp only [read]
    exact laws.leftCoset _ b
  have := cosetSupport_listProd _ each
  simpa only [List.map_map, Function.comp_def, gradedProductTable_apply] using this

omit [Fintype G] in
/-- Whole words of column marks have coset support on every two-power section. -/
theorem rightWord_cosetSupport (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    {oddPeriod t : ℕ} (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t)
    (word : List (Fin (P).rightFields.length)) (b : Fin n) :
    CosetSupport oddColumns (fun a => gradedProductTable (P).rightFields word (column.symm (a, b))) := by
  have each : ∀ f ∈ word.map (fun mark => fun a => (P).rightFields.get mark (column.symm (a, b))),
      CosetSupport oddColumns f := by
    intro f hf
    obtain ⟨mark, _, rfl⟩ := List.mem_map.mp hf
    have read (a : Fin m) : (P).rightFields.get mark (column.symm (a, b)) =
        D.normalizedMomentAt true (D.markDegree true mark) (column.symm (a, b)) :=
      D.markTable_atDegree true mark _
    simp only [read]
    exact laws.rightCoset _ b
  have := cosetSupport_listProd _ each
  simpa only [List.map_map, Function.comp_def, gradedProductTable_apply] using this

set_option backward.isDefEq.respectTransparency false in
/-- Both whole-word odd fields are quadratic on a coset (Lemma 10.10), from the moment laws and finite rays. -/
theorem exists_twoPrimaryOddWordCertificates_of_momentLaws
    (positive : 0 < q)
    (oddPeriod : ℕ) (oddPeriodOdd : Odd oddPeriod) (t : ℕ)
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
    (finite : ∀ (side : Bool), (ResidueBoundaryGadget.unmarkedRays R (fun _ : Fin 2 => side)).Finite) :
    ∃ (lift : TwoPrimaryMarkLift (m := m) (n := n) P R) (original : TwoPrimaryOriginalBlock lift)
      (fields : WholeWordOddFields original)
      (oddMark : (side : Bool) → ShoreMark P side → Fin m → F.K),
      lift.period.twoExponent = t ∧ lift.period.oddPart = oddPeriod ∧
      lift.projectedBlock = C ∧ original.oddBlock = A ∧
      (∀ side i, lift.discarded side i = ((if side then column else row) i).1) ∧
      (∀ side i, lift.retained side i = ((if side then column else row) i).2) ∧
      (∀ side i, original.gauge side i = 1) ∧
      (∀ side, ShoreMarkRoots P side lift.period.fullPeriod) ∧
      (∀ side mark a, oddMark side mark a = 0 ∨ oddMark side mark a ^ oddPeriod = 1) ∧
      (∀ side word degree a, fields.localWeight side word degree a = (word.map (fun mark => oddMark side mark a)).prod)
          ∧
      (∀ (word : List (Fin (P).leftFields.length)) degree,
        GroupCopyEasyMark (fun a : Additive G => F.complexEmbedding
            (fields.weight false word degree (oddRows.symm a.toMul)))) ∧
      ∀ (word : List (Fin (P).rightFields.length)) degree,
        GroupCopyEasyMark (fun a : Additive (G →* ℂˣ) =>
            F.complexEmbedding (fields.weight true word degree (oddColumns.symm a.toMul))) := by
  obtain ⟨L,O,W,marks,powTwo,powOdd,inner,outer,discarded,retained,gauge,fullRoots,markRoots,wordRead⟩ :=
    D.exists_twoPrimaryWordFactors_of_momentLaws A C row column positive
      oddPeriod oddPeriodOdd t tensor outerRoots innerRoots hadC oddRows oddColumns parentPeriod roots laws
  let Dual := G →* ℂˣ
  let : Fintype Dual := Fintype.ofEquiv (Fin m) oddColumns
  have common : L.period.fullPeriod = oddPeriod * 2 ^ t := by
    change 2 ^ L.period.twoExponent * L.period.oddPart = _
    rw [powTwo,powOdd,mul_comm]
  have rootsAtEdge (i j : Fin q) : (P).block i j ^ L.period.fullPeriod = 1 := by
    change D.core i j ^ L.period.fullPeriod = 1
    rw [common,tensor,mul_pow,pow_mul,outerRoots,one_pow,Nat.mul_comm oddPeriod (2 ^ t),
      pow_mul,innerRoots,one_pow,mul_one]
  have oddEntries (i j : Fin m) : O.oddBlock i j ^ L.period.oddPart = 1 := by
    rw [outer,powOdd]
    exact outerRoots i j
  have readOriginal (a b : Fin m) : F.complexEmbedding (O.oddBlock a b) =
      (oddColumns b (oddRows a) : ℂ) := by
    rw [outer]
    exact read a b
  obtain ⟨left,right,entryRight,entryLeft⟩ := O.exists_oddPowerCharacterCharts F.complexEmbedding
    oddRows oddColumns odd readOriginal gauge
  have groupPrimes := O.oddPower_cardPrimes F.complexEmbedding oddRows oddColumns readOriginal oddEntries
  have dualCard : Nat.card (Additive Dual) = Nat.card G := by
    exact (Nat.card_congr (oddColumns.trans (additiveLabels' Dual))).symm.trans (Nat.card_congr oddRows)
  have leftPrimes : ∀ p, p.Prime → p ∣ Nat.card (Additive G) → p ∣ L.period.oddPart := by
    intro p prime divides
    exact groupPrimes p prime ((Nat.card_congr (additiveLabels' G)).symm ▸ divides)
  have rightPrimes : ∀ p, p.Prime → p ∣ Nat.card (Additive Dual) → p ∣ L.period.oddPart := by
    intro p prime divides
    exact groupPrimes p prime (dualCard ▸ divides)
  have oddWide : 1 < L.period.oddPart := powOdd.symm ▸ wide
  have orderOdd : Odd L.period.oddPart := powOdd.symm ▸ oddPeriodOdd
  have allMarked (side : Bool) : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => side)).Finite :=
    ResidueBoundaryGadget.finite_rays_of_unmarked_of_rootOrder L.period.fullPeriod L.period.fullPeriod_pos
      (fun mark i => fullRoots false mark ⟨.inl i,rfl⟩)
      (fun mark j => fullRoots true mark ⟨.inr j,rfl⟩) (finite side)
  have rowRead : (L.powered.onShore false).rowNumber = row :=
    Equiv.ext fun i => Prod.ext (discarded false i) (retained false i)
  have colRead : (L.powered.onShore true).rowNumber = column :=
    Equiv.ext fun i => Prod.ext (discarded true i) (retained true i)
  have weightRoot (side : Bool) (word : List (ShoreMark P side)) (degree : ℕ) (a : Fin m) :
      W.weight side word degree a = 0 ∨ W.weight side word degree a ^ L.period.oddPart = 1 := by
    by_cases empty : ∀ i, sourceWordValue P side word i = 0
    · exact Or.inl (W.weight_zero side word degree empty a)
    · first | rw [WholeWordOddFields.weight,ite_eq_right empty,wordRead,powOdd] | (rw [WholeWordOddFields.weight]; dsimp only; rw [ite_eq_right empty, wordRead, powOdd])
      clear empty
      induction word with
      | nil => exact Or.inr (one_pow _)
      | cons mark tail ih =>
        exact rootOrZeroValues_mul _ (markRoots side mark a) ih
  have degreeIndependent (side : Bool) (word : List (ShoreMark P side)) (a : Fin m) (first second : ℕ) :
      W.weight side word first a = W.weight side word second a := by
    simp only [WholeWordOddFields.weight,wordRead]
  refine ⟨L,O,W,marks,powTwo,powOdd,inner,outer,discarded,retained,gauge,fullRoots,markRoots,wordRead,?_,?_⟩
  · intro word degree
    let chart := oddRows.trans (additiveLabels' G)
    have coset (b : Fin n) :
        let f (a : Additive G) := F.complexEmbedding
          (gradedProductTable (P).leftFields word ((L.powered.onShore false).rowNumber.symm (chart.symm a,b)))
        (∀ a, f a = 0) ∨ ∃ a : Additive G, ∃ H : AddSubgroup (Additive G), ∀ z, f z ≠ 0 ↔ z-a ∈ H := by
      rw [rowRead]
      exact additive_coset_support'
        (fun a => F.complexEmbedding (gradedProductTable (P).leftFields word (row.symm (oddRows.symm a,b))))
        ((D.leftWord_cosetSupport row column oddRows oddColumns laws word b).embed F.complexEmbedding)
    have phase := easyMark_of_leftDephasedWholeOddWord W F.complexEmbedding oddWide orderOdd
      leftPrimes rootsAtEdge fullRoots gauge right chart entryLeft word (weightRoot false word) coset (allMarked false)
    convert phase using 2
    exact congrArg F.complexEmbedding (degreeIndependent false word _ _ _)
  · intro word degree
    let chart := oddColumns.trans (additiveLabels' Dual)
    have coset (b : Fin n) :
        let f (a : Additive Dual) := F.complexEmbedding
          (gradedProductTable (P).rightFields word ((L.powered.onShore true).rowNumber.symm (chart.symm a,b)))
        (∀ a, f a = 0) ∨ ∃ a : Additive Dual, ∃ H : AddSubgroup (Additive Dual), ∀ z, f z ≠ 0 ↔ z-a ∈ H := by
      rw [colRead]
      exact additive_coset_support'
        (fun a => F.complexEmbedding (gradedProductTable (P).rightFields word (column.symm (oddColumns.symm a,b))))
        ((D.rightWord_cosetSupport row column oddRows oddColumns laws word b).embed F.complexEmbedding)
    have phase := easyMark_of_dephasedWholeOddWord W F.complexEmbedding oddWide orderOdd
      rightPrimes rootsAtEdge fullRoots gauge left chart entryRight word (weightRoot true word) coset (allMarked true)
    convert phase using 2
    exact congrArg F.complexEmbedding (degreeIndependent true word _ _ _)

private abbrev V (K : ExactFieldPresentation) := valueBitEncoding K.toValueCodecPresentation

end SymPlGH.TwoSorted.TwinPhaseCompletionData
