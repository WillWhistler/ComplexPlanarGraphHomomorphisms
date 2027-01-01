module

public import SymPlGH.Evaluation.Odd.Record.ChargedFrame
public import SymPlGH.Evaluation.Odd.Record.ComplexMinimalIdempotentAlgebraic
public import SymPlGH.Evaluation.Odd.Record.DatumEntriesAlgebraic
public import SymPlGH.Even.Record.ActionReaderRight
public import SymPlGH.Even.Record.EvenOldUnit
public import SymPlGH.Evaluation.Frames.SlotResolutionPositive
public import SymPlGH.Evaluation.Odd.Record.FrameDatumAlgebraic

/-!
# The charged datum at a minimal central root

See Section 44.

On a resolved frame `Fr` with passages `Lt` through the charged letters:

* `exists_resolvedRoot`: a nonzero frame with algebraic entries has a minimal central idempotent `r` with algebraic
  entries (of the reference of any datum on the frame). It does not depend on the letters or the coupons.
* `chargedResolvedData_laws_at`: the charged datum rooted at a central idempotent `h` and read at a minimal central
  idempotent `e` under `h` has all its laws, when the duals of the letters are the mates and the readers are the opened
  readers of the points of the codes of the letter sorts (`pointReaders`), right linear (`PointReadersRight`).
* `chargedResolvedData_entries_subset`: the entries of the charged datum lie in the entries of the charged datum on any
  other presentation (the frame, the passages, the readers, the cups, caps, root and reading do not depend on the
  presentation) together with `0`, `1`, the field values, the edge values `invRoot · block` and the seeds with their
  conjugates (`chargedCouponMat_mem`).
* `chargedResolvedData_entries_algebraic`, `pointReaders_algebraic`: every entry is algebraic when the frame, the
  passages, the readers (the images of the points and the projections) and the coupon values are.

On a slot resolution `R` of a code family these are `exists_chargedRoot`, `chargedFrameDatum_laws`,
`chargedFrameDatum_entries_subset` and `chargedFrameDatum_entries_algebraic`, at the resolved frame of `R`, its old
letters, the points of the codes (`SlotResolution.sortPoints`) and the readers of the natural actions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open SymPlGH.CopyPartition SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons ChargedFrame
open SymPlGH.FieldEntries (algebraicSubfield mem_algebraicSubfield)
open scoped Kronecker

variable (N : ℕ) [NeZero N]
variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {q : ℕ} (V W : ℕ → F.Carrier (Fin q))
  (letterSort : Fin (2 * N) → σ)

section Coupons

variable {N}

/-- **The values of a coupon of the charged datum.** -/
theorem chargedCouponMat_mem {Pr : Presentation q q} {Res : ResiduePalette Pr}
    (fields : ∀ s, Fin (shoreFields Pr s).length → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
    (invRoot : ℂ) (seed : Bool → Fin q → ℂ) (S : Set ℂ) (h0 : (0 : ℂ) ∈ S) (h1 : (1 : ℂ) ∈ S)
    (hfield : ∀ s i x, fields s i x ∈ S) (hedge : ∀ s x y, invRoot * block s x y ∈ S)
    (hseed : ∀ s y, seed s y ∈ S) (hseed' : ∀ s y, star (seed s y) ∈ S)
    (hfield' : ∀ s i x, star (fields s i x) ∈ S) (hedge' : ∀ s x y, star (invRoot * block s x y) ∈ S) :
    ∀ (c : ChargedCoupon N Pr) p p', couponMat N Pr Res fields block invRoot seed c p p' ∈ S := by
  rintro ⟨s, (f | g | ab | ab | i | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | i | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩)⟩ p p'
  · exact h1
  · exact h1
  · change (if _ then (1 : ℂ) else 0) ∈ S
    split_ifs
    · exact h1
    · exact h0
  · change (if _ then (1 : ℂ) else 0) ∈ S
    split_ifs
    · exact h1
    · exact h0
  · exact hfield s i _
  · exact hedge s _ _
  · exact hedge s _ _
  · change seed s _ * (if _ then (1 : ℂ) else 0) ∈ S
    split_ifs
    · rw [mul_one]; exact hseed s _
    · rw [mul_zero]; exact h0
  · change star (seed s _ * (if _ then (1 : ℂ) else 0)) ∈ S
    split_ifs
    · rw [mul_one]; exact hseed' s _
    · rw [mul_zero, star_zero]; exact h0
  · exact hfield' s i _
  · change star invRoot * star (block s _ _) ∈ S
    rw [← star_mul']
    exact hedge' s _ _
  · exact hedge' s _ _
  · change star (seed s _) * (if _ then (1 : ℂ) else 0) ∈ S
    split_ifs
    · rw [mul_one]; exact hseed' s _
    · rw [mul_zero]; exact h0
  · change seed s _ * (if _ then (1 : ℂ) else 0) ∈ S
    split_ifs
    · rw [mul_one]; exact hseed s _
    · rw [mul_zero]; exact h0

end Coupons

section Resolved

variable {slots : σ → ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}

/-- **A minimal central root of a resolved frame** (Section 15), with algebraic entries: a nonzero frame whose product
and unit have algebraic entries has a minimal central idempotent `r` with algebraic entries. It is stated at the
reference of a datum on the frame, whose product and unit are those of the frame. -/
theorem exists_resolvedRoot {letters : ℕ} {dim : Fin letters → ℕ} {dual : Fin letters → Fin letters} (hk : 0 < k)
    (hmul : ∀ i p, IsAlgebraic ℚ (Fr.mul i p)) (hunit : ∀ i, IsAlgebraic ℚ (Fr.unit i))
    (Lt : ResolvedLetters Fr letters dim) (I : ResolvedRecordInputs slots k letters dim dual) :
    ∃ r : Fin k → ℂ, (∀ i, IsAlgebraic ℚ (r i)) ∧ (resolvedData Fr Lt I).IsCentral r ∧
      (resolvedData Fr Lt I).prod r r = r ∧ r ≠ 0 ∧
      ∀ z, (resolvedData Fr Lt I).IsCentral z → ∃ c : ℂ, (resolvedData Fr Lt I).prod z r = c • r := by
  obtain ⟨r, hc, hi, h0, hmin, hra⟩ := ComplexRecordData.exists_minimal_central_idem_algebraic
    (resolvedReferenceLaws Fr Lt I) (Fr.unit_ne_zero hk) hmul hunit
  exact ⟨r, hra, hc, hi, h0, hmin⟩

/-- **The opened readers of algebraic points are algebraic** (Section 15): for a frame with algebraic entries, images of
the points with algebraic entries and readers with algebraic projections. -/
theorem pointReaders_algebraic {letters : ℕ} {dim : Fin letters → ℕ} {lsort : Fin letters → σ} (hFr : Fr.Algebraic)
    (pts : ∀ a, SortPoints Fr (lsort a)) (rd : ∀ a, ResolvedReader (pts a) (Fin (dim a)))
    (hpts : ∀ a, (pts a).Algebraic) (hrd : ∀ a x u v, IsAlgebraic ℚ ((rd a).proj x u v)) :
    ∀ a i p p', IsAlgebraic ℚ (pointReaders Fr pts rd a i p p') := fun a i p p' =>
  mem_algebraicSubfield.mp (actionReader_mem algebraicSubfield _ _ _
    (fun t xz => mem_algebraicSubfield.mpr (hFr.mul t xz)) (fun x t => mem_algebraicSubfield.mpr (hpts a i x t))
    (fun x u v => mem_algebraicSubfield.mpr (hrd a x u v)) p p')

variable (Lt : ResolvedLetters Fr (2 * N) (fun _ => q)) (pts : ∀ a, SortPoints Fr (letterSort a))
  (rd : ∀ a, ResolvedReader (pts a) (Fin q))

/-- **The laws of the charged datum on a resolved frame rooted at `h` and read at `e`** (Theorems 15.1 and 14.1,
Lemmas 13.19, 13.23, 13.25, 13.27 and 17.24): `h` a central idempotent over the minimal central
idempotent `e`, the readers the opened readers of
the points of the codes of the letter sorts, right linear, the duals of the letters the mates, on any presentation. -/
theorem chargedResolvedData_laws_at (mates : Lt.Mates (Charged.dual N) (fun _ => rfl))
    (right : PointReadersRight Lt pts rd) (Pr : Presentation q q) (Res : ResiduePalette Pr)
    (fields : ∀ s, Fin (shoreFields Pr s).length → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
    (invRoot : ℂ) (seed : Bool → Fin q → ℂ) (h e : Fin k → ℂ)
    (hhc : (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt (pointReaders Fr pts rd) h
      e).IsCentral h)
    (hhi : (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt (pointReaders Fr pts rd) h
      e).prod h h = h)
    (hhe : (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt (pointReaders Fr pts rd) h
      e).prod h e = e)
    (hc : (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt (pointReaders Fr pts rd) h
      e).IsCentral e)
    (hi : (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt (pointReaders Fr pts rd) h
      e).prod e e = e) (h0 : e ≠ 0)
    (hmin : ∀ z, (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt (pointReaders Fr pts rd) h
      e).IsCentral z → ∃ c : ℂ, (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt
        (pointReaders Fr pts rd) h e).prod z e = c • e) :
    (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt (pointReaders Fr pts rd) h e).Laws := by
  set I := (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
    (pointReaders Fr pts rd)).withRootReading Fr h e with hI
  set Ld := Lt.pullback (Charged.chargeOf N)
  have rr := ComplexRecordData.rootReadingLaws_at (resolvedReferenceLaws Fr Ld I) hhc hhi hhe hc hi h0 hmin rfl rfl
  have cups := chargedResolvedInputs_cups N Pr Res fields block invRoot seed letterSort (pointReaders Fr pts rd)
  have caps := chargedResolvedInputs_caps N Pr Res fields block invRoot seed letterSort (pointReaders Fr pts rd)
  have mates' : Ld.Mates (Charged.ddual N) (fun _ => rfl) := mates.pullback _ (Charged.chargeOf_ddual N)
  refine resolvedData_laws Fr Ld I (resolvedReader_laws Ld I (fun a => pts (Charged.chargeOf N a))
      (fun a => rd (Charged.chargeOf N a)) fun a i => right (Charged.chargeOf N a) i)
    { cup_natural := ?_
      cap_natural := ?_
      root_central := rr.1
      root_idem := rr.2.1
      reading_mul := rr.2.2.1
      reading_unit := rr.2.2.2.1
      reading_star := rr.2.2.2.2.1
      reading_root := rr.2.2.2.2.2 }
  · rintro a ⟨u, ⟨⟩⟩ ⟨⟨y₁, ⟨y₂, ⟨⟩⟩⟩, v⟩
    have hc' := Ld.cup_natural_apply mates' I.cup cups a u y₁ y₂ v
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
    exact hc'
  · rintro a ⟨u, ⟨z', ⟨z, ⟨⟩⟩⟩⟩ ⟨⟨⟩, v⟩
    have hc' := Ld.cap_natural_apply mates' I.cap caps a u z' z v
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
    exact hc'

variable {N}

/-- **The entries of the charged datum on a resolved frame on two presentations differ only in the coupon
values.** -/
theorem chargedResolvedData_entries_subset {Pr Pr' : Presentation q q} {Res : ResiduePalette Pr}
    {Res' : ResiduePalette Pr'}
    (reader : (a : Fin (2 * N)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ)
    (fields : ∀ s, Fin (shoreFields Pr s).length → Fin q → ℂ)
    (fields' : ∀ s, Fin (shoreFields Pr' s).length → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
    (invRoot : ℂ) (seed : Bool → Fin q → ℂ) (h e : Fin k → ℂ) (S : Finset ℂ) (h0 : (0 : ℂ) ∈ S)
    (h1 : (1 : ℂ) ∈ S) (hfield : ∀ s i x, fields s i x ∈ S) (hedge : ∀ s x y, invRoot * block s x y ∈ S)
    (hseed : ∀ s y, seed s y ∈ S) (hseed' : ∀ s y, star (seed s y) ∈ S)
    (hfield' : ∀ s i x, star (fields s i x) ∈ S) (hedge' : ∀ s x y, star (invRoot * block s x y) ∈ S) :
    ∀ z ∈ (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).entries,
      z ∈ (chargedResolvedData N Pr' Res' fields' block invRoot seed letterSort Fr Lt reader h e).entries ∪ S := by
  set C := chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e
  set C' := chargedResolvedData N Pr' Res' fields' block invRoot seed letterSort Fr Lt reader h e
  intro z hz
  unfold ComplexRecordData.entries at hz
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz
  rcases hz with ((((((((⟨p, rfl⟩ | ⟨i, rfl⟩) | ⟨p, rfl⟩) | ⟨a, p, rfl⟩) | ⟨a, i, p, rfl⟩) | ⟨c, p, rfl⟩) |
    ⟨a, p, rfl⟩) | ⟨a, p, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact Finset.mem_union_left _ (C'.mul_mem p.1 p.2)
  · exact Finset.mem_union_left _ (C'.unit_mem i)
  · exact Finset.mem_union_left _ (C'.slotAction_mem p.1 p.2.1 p.2.2)
  · exact Finset.mem_union_left _ (C'.passage_mem a p.1 p.2)
  · exact Finset.mem_union_left _ (C'.reader_mem a i p.1 p.2)
  · exact Finset.mem_union_right _ (chargedCouponMat_mem fields block invRoot seed (S : Set ℂ) h0 h1 hfield
      hedge hseed hseed' hfield' hedge' ((chargedCouponEquiv N Pr).symm c) p.1 p.2)
  · exact Finset.mem_union_left _ (C'.cup_mem a p.1 p.2)
  · exact Finset.mem_union_left _ (C'.cap_mem a p.1 p.2)
  · exact Finset.mem_union_left _ (C'.root_mem i)
  · exact Finset.mem_union_left _ (C'.reading_mem i)

/-- **Every entry of the charged datum on a resolved frame is algebraic** (Section 15) when the frame, the passages, the
readers and the coupon values are, and the root and the idempotent of the reading. -/
theorem chargedResolvedData_entries_algebraic {Pr : Presentation q q} {Res : ResiduePalette Pr}
    (reader : (a : Fin (2 * N)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ)
    (fields : ∀ s, Fin (shoreFields Pr s).length → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
    (invRoot : ℂ) (seed : Bool → Fin q → ℂ) (hFr : Fr.Algebraic) (hLt : Lt.Algebraic)
    (hreader : ∀ a i p p', IsAlgebraic ℚ (reader a i p p'))
    (hfield : ∀ s i x, IsAlgebraic ℚ (fields s i x)) (hedge : ∀ s x y, IsAlgebraic ℚ (invRoot * block s x y))
    (hseed : ∀ s y, IsAlgebraic ℚ (seed s y))
    (h e : Fin k → ℂ) (hh : ∀ i, IsAlgebraic ℚ (h i)) (he : ∀ i, IsAlgebraic ℚ (e i)) :
    ∀ z ∈ (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).entries,
      IsAlgebraic ℚ z := by
  have hc : ∀ (c : ChargedCoupon N Pr) p p', couponMat N Pr Res fields block invRoot seed c p p' ∈
      {z : ℂ | IsAlgebraic ℚ z} :=
    chargedCouponMat_mem fields block invRoot seed _ isAlgebraic_zero isAlgebraic_one hfield hedge hseed
      (fun s y => SymPlGH.AlgEntries.star (hseed s y)) (fun s i x => SymPlGH.AlgEntries.star (hfield s i x))
      (fun s x y => SymPlGH.AlgEntries.star (hedge s x y))
  exact resolvedData_entries_algebraic Fr (Lt.pullback (Charged.chargeOf N))
    (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort reader) hFr
    (fun a => hLt (Charged.chargeOf N a)) (fun a => hreader (Charged.chargeOf N a))
    (fun c p p' => hc _ p p')
    (fun _ _ _ => by
      dsimp only [chargedResolvedInputs, Matrix.of_apply]
      split_ifs
      exacts [isAlgebraic_one, isAlgebraic_zero])
    (fun _ _ _ => by
      dsimp only [chargedResolvedInputs, Matrix.of_apply]
      split_ifs
      exacts [isAlgebraic_one, isAlgebraic_zero]) h e hh he

end Resolved

variable (rd : ∀ a, F.Reader (chargedCarrier N V W a) (letterSort a))

/-- **The opened readers of natural readers of the charged letters are right linear** (Lemma 13.23): the right
linearity of the opened reader of a natural action (`openedActionReader_right`) at every charged letter. -/
theorem chargedReadersRight (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    PointReadersRight ((chargedCLetters N V W).resolvedLetters R) (fun a => R.sortPoints full (letterSort a))
      (fun a => (rd a).resolved R full) := fun a i => by
  have h := openedActionReader_right R (rd a) i
  rw [← letterCompress_one (F.compPass (chargedCarrier N V W a) sort R.ι)] at h
  exact h

variable {N}

end SymPlGH.Evaluation.Odd.Record
