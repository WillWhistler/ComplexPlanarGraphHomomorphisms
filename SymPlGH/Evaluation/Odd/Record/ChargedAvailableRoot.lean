module

public import SymPlGH.Evaluation.Odd.Record.ChargedInputsOver
public import SymPlGH.Evaluation.Odd.Record.AvailableRootDatum
public import SymPlGH.Evaluation.Odd.Record.AvailableRootLe

@[expose] public section

attribute [local simp] Function.swap

/-!
# The data of the odd record on the charged letters rooted at a minimal nonzero available projection

See Section 15.

For an actuality predicate on the reference with the unit actual and every actual element a nonzero multiple of one
with algebraic entries:

* `frameAvailable`: an available projection of a resolved frame, stated on the product of the frame (central,
  idempotent, zero or actual); availability at a datum on the frame is `frameAvailable`
  (`availableProj_resolvedData_iff`), since it depends only on the product; the unit is available when it is actual
  (`frameAvailable_unit`);
* `exists_availableResolvedRoot_le`: below a nonzero available projection `e₀` of a resolved frame with algebraic
  entries there are a minimal nonzero available projection `h` and a minimal central idempotent `e` under it, both with
  algebraic entries; `exists_availableResolvedRoot`: the same below the unit;
* `exists_resolvedChargedData_available_le`: the data of the odd record on the charged letters of a resolved frame
  exist rooted at a minimal nonzero available projection below a nonzero available projection `e₀` and read at a
  minimal central idempotent under it, with the given seeds and root, over a field containing a given finite set of
  algebraic numbers; `exists_resolvedChargedData_available`: the same below the unit.

On a slot resolution `R` of a code family these are `exists_availableOldRoot`, `exists_availableChargedRoot`,
`chargedFrameDatum_laws_at` (the laws of the charged datum rooted at `h` and read at `e`, on any presentation),
`chargedInputDataOfFieldAt` and `exists_chargedInputData_available`, at the resolved frame of `R`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.CopyPartition

section Resolved

open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}

/-- **An available projection of a resolved frame** (Section 15): a central idempotent of the frame algebra which is
zero or actual, stated on the product `m` of the frame. -/
def frameAvailable {k : ℕ} (m : Matrix (Fin k) (Fin k × Fin k) ℂ) (Act : (Fin k → ℂ) → Prop) (e : Fin k → ℂ) :
    Prop :=
  leftMulM m e = rightMulM m e ∧ (fun i => ∑ a, ∑ b, m i (a, b) * e a * e b) = e ∧ (e = 0 ∨ Act e)

/-- **Availability at a datum on a resolved frame depends only on the product of the frame.** -/
theorem availableProj_resolvedData_iff {letters : ℕ} {dim : Fin letters → ℕ} {dual : Fin letters → Fin letters}
    (Lt : ResolvedLetters Fr letters dim) (I : ResolvedRecordInputs slots k letters dim dual)
    (Act : (Fin k → ℂ) → Prop) (e : Fin k → ℂ) :
    ComplexRecordData.AvailableProj (C := resolvedData Fr Lt I) Act e ↔ frameAvailable Fr.mul Act e :=
  Iff.rfl

/-- **The unit of a resolved frame is available when it is actual**: its left and right multiplications are the
identity and it is idempotent. -/
theorem frameAvailable_unit {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] {k : ℕ} (Fr : ResolvedFrame Γ k)
    {Act : (Fin k → ℂ) → Prop} (act_unit : Act Fr.unit) : frameAvailable Fr.mul Act Fr.unit := by
  have hl : leftMulM Fr.mul Fr.unit = 1 := by
    ext i b
    simp only [leftMulM, Matrix.of_apply, Matrix.one_apply]
    rw [← Fr.unit_mul i b]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hr : rightMulM Fr.mul Fr.unit = 1 := by
    ext i a
    simp only [rightMulM, Matrix.of_apply, Matrix.one_apply]
    rw [← Fr.mul_unit i a]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  refine ⟨hl.trans hr.symm, ?_, Or.inr act_unit⟩
  funext i
  have e : ∑ a, ∑ b, Fr.mul i (a, b) * Fr.unit a * Fr.unit b = ∑ b, (∑ a, Fr.unit a * Fr.mul i (a, b)) * Fr.unit b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [e]
  simp only [Fr.unit_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Below a nonzero available projection `e₀` of a resolved frame there are a minimal nonzero available projection
`h` and a minimal central idempotent `e` under it** (Section 15), both with algebraic entries, for a frame
whose product and unit have algebraic entries and an actuality predicate with every actual element a nonzero multiple
of one with algebraic entries. Among the nonzero available projections below `e₀` take one of least rank; an available
projection below it is below `e₀`, so it is minimal among all the available projections. Centrality, products and
availability are stated at the reference of a datum on the frame. -/
theorem exists_availableResolvedRoot_le {letters : ℕ} {dim : Fin letters → ℕ} {dual : Fin letters → Fin letters}
    (hmul : ∀ i p, IsAlgebraic ℚ (Fr.mul i p)) (hunit : ∀ i, IsAlgebraic ℚ (Fr.unit i))
    (Lt : ResolvedLetters Fr letters dim) (I : ResolvedRecordInputs slots k letters dim dual)
    (Act : (Fin k → ℂ) → Prop)
    (act_algebraic : ∀ z, Act z → ∃ c : ℂ, c ≠ 0 ∧ ∀ i, IsAlgebraic ℚ (c * z i))
    {e₀ : Fin k → ℂ} (he₀ : frameAvailable Fr.mul Act e₀) (he₀0 : e₀ ≠ 0) :
    ∃ h e : Fin k → ℂ, (∀ i, IsAlgebraic ℚ (h i)) ∧ (∀ i, IsAlgebraic ℚ (e i)) ∧
      (resolvedData Fr Lt I).IsCentral h ∧ (resolvedData Fr Lt I).prod h h = h ∧
      (resolvedData Fr Lt I).prod h e = e ∧ (resolvedData Fr Lt I).IsCentral e ∧
      (resolvedData Fr Lt I).prod e e = e ∧ e ≠ 0 ∧
      (∀ z, (resolvedData Fr Lt I).IsCentral z → ∃ c : ℂ, (resolvedData Fr Lt I).prod z e = c • e) ∧
      ComplexRecordData.MinimalAvailableProj (C := resolvedData Fr Lt I) Act h ∧
      (resolvedData Fr Lt I).prod h e₀ = h := by
  have ref := resolvedReferenceLaws Fr Lt I
  obtain ⟨h, hh, hhe₀⟩ := ComplexRecordData.exists_minimalAvailableProj_le ref
    ((availableProj_resolvedData_iff Lt I Act e₀).2 he₀) he₀0
  have hhAct : Act h := hh.1.2.2.resolve_left hh.2.1
  obtain ⟨c, hc, hca⟩ := act_algebraic h hhAct
  have hha : ∀ i, IsAlgebraic ℚ (h i) :=
    (resolvedData Fr Lt I).algebraic_of_smul_idem hmul hh.1.2.1 hh.2.1 hc hca
  obtain ⟨e, hce, hie, he0, hmine, hea, hhe⟩ :=
    ComplexRecordData.exists_minimal_central_idem_algebraic_under ref hmul hunit hh.1.1 hh.1.2.1 hh.2.1 hha
  exact ⟨h, e, hha, hea, hh.1.1, hh.1.2.1, hhe, hce, hie, he0, hmine, hh, hhe₀⟩

end Resolved

section Old

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k) (letters : ℕ) (oldDim : Fin letters → ℕ) (carrier : ∀ x, F.Carrier (Fin (oldDim x)))
  (dual : Fin letters → Fin letters)
  (I : EvenRecordInputs F (EvenLetterFamily.ofOld letters oldDim carrier dual) k)
  (rd : ∀ a, F.Reader (carrier a) (I.letterSort a))

end Old

section Root

variable (N : ℕ) [NeZero N] {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k) {q : ℕ} (V W : ℕ → F.Carrier (Fin q))
  (letterSort : Fin (2 * N) → σ) (rd : ∀ a, F.Reader (chargedCarrier N V W a) (letterSort a))

end Root

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P}
  (D : FramedProductData P Rp) (period : ℕ) [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]

section ResolvedData

variable {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  (Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)) (letterSort : Fin (2 * period) → σ)
  (pts : ∀ a, SortPoints Fr (letterSort a)) (rd : ∀ a, ResolvedReader (pts a) (Fin qP))

/-- **The data of the odd record on the charged letters of a resolved frame rooted at a minimal nonzero available
projection below a given one** (Section 15), with given seeds and root, over a field containing a
given finite set of algebraic numbers, for an actuality predicate with every actual element a nonzero multiple of one
with algebraic entries: for a frame, passages, images of the points and readers with algebraic entries, the duals of
the letters the mates and the opened readers right linear at the letters of charge `±1`, the root is chosen below a
nonzero available projection `e₀` of the frame (`exists_availableResolvedRoot_le`). When the readers are right linear
at every letter, the charged datum has all its laws. -/
theorem exists_resolvedChargedData_available_le (hFr : Fr.Algebraic) (hLt : Lt.Algebraic)
    (hpts : ∀ a, (pts a).Algebraic) (hrd : ∀ a x u v, IsAlgebraic ℚ ((rd a).proj x u v))
    (mates : Lt.Mates (Charged.dual period) (fun _ => rfl))
    (right : PointReadersRightOn Lt pts rd (Charged.IsKept period))
    (rootC : ℂ) (root_ne : rootC ≠ 0) (root_algebraic : IsAlgebraic ℚ rootC)
    (seed : Bool → Fin qP → ℂ) (norm : ∀ s, ∑ y, starRingEnd ℂ (seed s y) * seed s y = 1)
    (seed_algebraic : ∀ s y, IsAlgebraic ℚ (seed s y))
    (T : Finset ℂ) (T_algebraic : ∀ z ∈ T, IsAlgebraic ℚ z)
    (Act : (Fin k → ℂ) → Prop)
    (act_algebraic : ∀ z, Act z → ∃ c : ℂ, c ≠ 0 ∧ ∀ i, IsAlgebraic ℚ (c * z i))
    {e₀ : Fin k → ℂ} (he₀ : frameAvailable Fr.mul Act e₀) (he₀0 : e₀ ≠ 0) :
    ∃ X : ResolvedChargedData D period Fr Lt letterSort (pointReaders Fr pts rd), X.seed = seed ∧
      X.L.complexEmbedding X.root = rootC ∧ X.fields = recordFields D X.ι ∧ X.block = recordBlock D ∧
      X.invRoot = rootC⁻¹ ∧ (∀ z ∈ T, z ∈ X.L.complexEmbedding.range) ∧
      ComplexRecordData.MinimalAvailableProj (C := X.complexData) Act X.h ∧
      X.complexData.prod X.h e₀ = X.h ∧ (PointReadersRight Lt pts rd → X.complexData.Laws) := by
  obtain ⟨h, e, hha, hea, hhc, hhi, hhe, hc, hi, h0, hmin, hav, hhe₀⟩ := exists_availableResolvedRoot_le
    hFr.mul hFr.unit (Lt.pullback (Charged.chargeOf period))
    (chargedResolvedInputs period D.presentation (FramedCyclicPresentation.localPalette D period) (recordFields₀ D)
      (recordBlock D) rootC⁻¹ seed letterSort (pointReaders Fr pts rd)) Act act_algebraic he₀ he₀0
  have alg : ∀ z ∈ (chargedResolvedDatumAt₀ D period letterSort Lt (pointReaders Fr pts rd) rootC seed h e).entries ∪
      (chargedValueSet D rootC seed ∪ T), IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact chargedResolvedData_entries_algebraic letterSort Lt (pointReaders Fr pts rd) (recordFields₀ D)
        (recordBlock D) rootC⁻¹ seed hFr hLt (pointReaders_algebraic hFr pts rd hpts hrd)
        (fun _ _ _ => isAlgebraic_complexEmbedding_record _ _)
        (fun _ _ _ => root_algebraic.inv.mul (isAlgebraic_complexEmbedding_record _ _)) seed_algebraic h e hha hea z hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · exact chargedValueSet_algebraic D rootC seed root_algebraic seed_algebraic z hz
      · exact T_algebraic z hz
  obtain ⟨L, ι, f, conj, hι, hf, hconj⟩ :=
    (chargedResolvedDatumAt₀ D period letterSort Lt (pointReaders Fr pts rd) rootC seed h e).exists_lift_covering
      D.presentation.field _ alg
  have hf' : ∀ z ∈ (chargedResolvedDatumAt₀ D period letterSort Lt (pointReaders Fr pts rd) rootC seed h e).entries ∪
      chargedValueSet D rootC seed, L.complexEmbedding (f z) = z := by
    intro z hz
    refine hf z ?_
    rcases Finset.mem_union.mp hz with hz | hz
    · exact Finset.mem_union_left _ hz
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hz)
  exact ⟨resolvedChargedDataOfFieldAt D period letterSort Lt pts rd mates right rootC root_ne seed norm h e hhc hhi hhe
    hc hi h0 hmin L ι f conj hι hf' hconj, rfl,
    hf' rootC (Finset.mem_union_right _ (root_mem_chargedValueSet D rootC seed)), rfl, rfl, rfl,
    fun z hz => ⟨f z, hf z (Finset.mem_union_right _ (Finset.mem_union_right _ hz))⟩, hav, hhe₀,
    fun hR => chargedResolvedData_laws_at period letterSort Lt pts rd mates hR (recordPresentation D ι)
      (recordPalette D period ι) (recordFields D ι) (recordBlock D) rootC⁻¹ seed h e hhc hhi hhe hc hi h0 hmin⟩

/-- **The data of the odd record on the charged letters of a resolved frame rooted at a minimal nonzero available
projection** (Section 15), with given seeds and root, over a field containing a given finite set of
algebraic numbers, for an actuality predicate with the unit actual and every actual element a nonzero multiple of one
with algebraic entries: `exists_resolvedChargedData_available_le` below the unit of the nonzero frame. -/
theorem exists_resolvedChargedData_available (hk : 0 < k) (hFr : Fr.Algebraic) (hLt : Lt.Algebraic)
    (hpts : ∀ a, (pts a).Algebraic) (hrd : ∀ a x u v, IsAlgebraic ℚ ((rd a).proj x u v))
    (mates : Lt.Mates (Charged.dual period) (fun _ => rfl))
    (right : PointReadersRightOn Lt pts rd (Charged.IsKept period))
    (rootC : ℂ) (root_ne : rootC ≠ 0) (root_algebraic : IsAlgebraic ℚ rootC)
    (seed : Bool → Fin qP → ℂ) (norm : ∀ s, ∑ y, starRingEnd ℂ (seed s y) * seed s y = 1)
    (seed_algebraic : ∀ s y, IsAlgebraic ℚ (seed s y))
    (T : Finset ℂ) (T_algebraic : ∀ z ∈ T, IsAlgebraic ℚ z)
    (Act : (Fin k → ℂ) → Prop) (act_unit : Act Fr.unit)
    (act_algebraic : ∀ z, Act z → ∃ c : ℂ, c ≠ 0 ∧ ∀ i, IsAlgebraic ℚ (c * z i)) :
    ∃ X : ResolvedChargedData D period Fr Lt letterSort (pointReaders Fr pts rd), X.seed = seed ∧
      X.L.complexEmbedding X.root = rootC ∧ X.fields = recordFields D X.ι ∧ X.block = recordBlock D ∧
      X.invRoot = rootC⁻¹ ∧ (∀ z ∈ T, z ∈ X.L.complexEmbedding.range) ∧
      ComplexRecordData.MinimalAvailableProj (C := X.complexData) Act X.h ∧
      (PointReadersRight Lt pts rd → X.complexData.Laws) := by
  obtain ⟨X, h1, h2, h3, h4, h5, h6, h7, -, h9⟩ := exists_resolvedChargedData_available_le D period Lt letterSort pts
    rd hFr hLt hpts hrd mates right rootC root_ne root_algebraic seed norm seed_algebraic T T_algebraic Act
    act_algebraic (frameAvailable_unit Fr act_unit) (Fr.unit_ne_zero hk)
  exact ⟨X, h1, h2, h3, h4, h5, h6, h7, h9⟩

end ResolvedData

variable {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
  (V W : ℕ → F.Carrier (Fin qP)) (letterSort : Fin (2 * period) → σ)
  (rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a))

/-- **The data of the odd record on the charged letters rooted at a minimal nonzero available
projection** (Section 15), with given seeds and root, over a field containing a given finite set of
algebraic numbers, for an
actuality predicate with the compressed unit actual and every actual element a nonzero multiple of one with algebraic
entries: the data on the resolved frame of `R` (`exists_resolvedChargedData_available`). -/
theorem exists_chargedInputData_available (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y))
    (ι_algebraic : ∀ x i, IsAlgebraic ℚ (R.ι x i))
    (mateV : ∀ n m, (n + m) % period = 0 → ∀ (s : σ) (j l : F.X s), passageBlock ((V m).pass s) j l =
      ((passageBlock ((V n).pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _))
    (mateW : ∀ n m, (n + m) % period = 0 → ∀ (s : σ) (j l : F.X s), passageBlock ((W m).pass s) j l =
      ((passageBlock ((W n).pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _))
    (carrier_algebraic : ∀ a s u v, IsAlgebraic ℚ (((chargedCarrier period V W a).pass s) u v))
    (reader_algebraic : ∀ a x u v, IsAlgebraic ℚ ((rd a).proj x u v))
    (rootC : ℂ) (root_ne : rootC ≠ 0) (root_algebraic : IsAlgebraic ℚ rootC)
    (seed : Bool → Fin qP → ℂ) (norm : ∀ s, ∑ y, starRingEnd ℂ (seed s y) * seed s y = 1)
    (seed_algebraic : ∀ s y, IsAlgebraic ℚ (seed s y))
    (T : Finset ℂ) (T_algebraic : ∀ z ∈ T, IsAlgebraic ℚ z)
    (Act : (Fin k → ℂ) → Prop) (act_unit : Act (R.ιᴴ *ᵥ F.frameUnit sort))
    (act_algebraic : ∀ z, Act z → ∃ c : ℂ, c ≠ 0 ∧ ∀ i, IsAlgebraic ℚ (c * z i)) :
    ∃ X : ChargedInputData D period R V W letterSort rd, X.seed = seed ∧ X.L.complexEmbedding X.root = rootC ∧
      X.fields = recordFields D X.ι ∧ X.block = recordBlock D ∧ X.invRoot = rootC⁻¹ ∧
      (∀ z ∈ T, z ∈ X.L.complexEmbedding.range) ∧
      ComplexRecordData.MinimalAvailableProj (C := X.complexData) Act X.h := by
  obtain ⟨X, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_resolvedChargedData_available D period
    ((chargedCLetters period V W).resolvedLetters R) letterSort (fun a => R.sortPoints full (letterSort a))
    (fun a => (rd a).resolved R full) (CodeFamily.SlotResolution.pos _ R full)
    (R.resolvedFrame_algebraic cross_algebraic ι_algebraic)
    (ofOld_resolvedLetters_algebraic R (2 * period) (fun _ => qP) (chargedCarrier period V W) (Charged.dual period)
      ι_algebraic carrier_algebraic)
    (fun a => R.sortPoints_algebraic full cross_algebraic ι_algebraic (letterSort a)) reader_algebraic
    (ofOld_resolvedLetters_mates R (2 * period) (fun _ => qP) (chargedCarrier period V W) (Charged.dual period)
      (fun _ => rfl) (chargedMates period V W mateV mateW))
    ((chargedReadersRight period R V W letterSort rd full).on _)
    rootC root_ne root_algebraic seed norm seed_algebraic T T_algebraic Act act_unit act_algebraic
  exact ⟨ChargedInputData.ofResolved X (h8 (chargedReadersRight period R V W letterSort rd full)), h1, h2, h3, h4, h5,
    h6, h7⟩

end SymPlGH.Evaluation.Odd.Record
