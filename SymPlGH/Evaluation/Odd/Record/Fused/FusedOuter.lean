module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPlacement
public import SymPlGH.Evaluation.Odd.Record.ExtendedCodes
public import SymPlGH.Evaluation.Odd.Record.FrameStateAct
public import SymPlGH.Evaluation.Odd.Record.ChargedAvailableRoot

/-!
# The frame parts of Lemma 15.19 and the scalar at the root at the fused datum of the outer codes

Lemma 15.19 (the outer codes, their charts and the
charged passages), Lemma 15.17 and Section 13.

At a placement of the codes with algebraic charts, the actual elements of the codes (`frameStateAct`) have the
compressed unit actual and every actual element a nonzero multiple of one with algebraic entries
(Record/FrameStateAct), so the data of the odd record on the charged letters exist rooted at a minimal nonzero
available projection for them (`ChargedCodePlacement.exists_chargedInputData_available`).

At a support pair of a cyclic datum with finite raw type and conjugation roots, the outer codes with the charged
carriers of the charged inputs (`ChargedSupportInputs`) are placed on the local palette (`outerCodePlacement`): one pin
of their shore at their class charts, with their identities, units, COPY products and crossings as members
(Record/OuterCodeLocal) and their passages through the charged letters as members (`chargedPass_mem`). The coupons of
the fused datum are zero or read on the flat words by palette maps (`couponsFlat`, from `LegsX.flatRead_sig`). The
charged inputs exist with the root a minimal nonzero available projection for the actual elements of the outer codes
(`exists_availableRoot`, the input `AvailableRoot`, Lemma 15.17 and Theorem 15.1). With the readers
of the fused letters actual
(`ReadersActual`, Lemma 15.17), the frame parts of Lemma 15.19 (`fusedInputs_frameParts`) and the scalar assertion at
the root (`fusedInputs_rootScalarAt`) hold at the fused inputs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

section Codes

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k) {V W : ℕ → F.Carrier (Fin q)} {letterSort : Fin (2 * period) → σ}
  (rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a))

/-- **The data of the odd record on the charged letters rooted at a minimal nonzero available projection for the
actual elements of the codes** at a placement of the codes (Section 15), with given seeds and root, over a
field containing a given finite set of algebraic numbers. -/
theorem ChargedCodePlacement.exists_chargedInputData_available (Pc : ChargedCodePlacement D period F V W)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ (F.cross s t x y))
    (ι_algebraic : ∀ x i, IsAlgebraic ℚ (R.ι x i))
    (mateV : ∀ n m, (n + m) % period = 0 → ∀ (s : σ) (j l : F.X s), passageBlock ((V m).pass s) j l =
      ((passageBlock ((V n).pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _))
    (mateW : ∀ n m, (n + m) % period = 0 → ∀ (s : σ) (j l : F.X s), passageBlock ((W m).pass s) j l =
      ((passageBlock ((W n).pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _))
    (carrier_algebraic : ∀ a s u v, IsAlgebraic ℚ (((chargedCarrier period V W a).pass s) u v))
    (reader_algebraic : ∀ a x u v, IsAlgebraic ℚ ((rd a).proj x u v))
    (rootC : ℂ) (root_ne : rootC ≠ 0) (root_algebraic : IsAlgebraic ℚ rootC)
    (seed : Bool → Fin q → ℂ) (norm : ∀ s, ∑ y, starRingEnd ℂ (seed s y) * seed s y = 1)
    (seed_algebraic : ∀ s y, IsAlgebraic ℚ (seed s y))
    (T : Finset ℂ) (T_algebraic : ∀ z ∈ T, IsAlgebraic ℚ z) :
    ∃ X : ChargedInputData D period R V W letterSort rd, X.seed = seed ∧ X.L.complexEmbedding X.root = rootC ∧
      X.fields = recordFields D X.ι ∧ X.block = recordBlock D ∧ X.invRoot = rootC⁻¹ ∧
      (∀ z ∈ T, z ∈ X.L.complexEmbedding.range) ∧ X.AvailableRoot Pc.codeWord Pc.codeChart :=
  SymPlGH.Evaluation.Odd.Record.exists_chargedInputData_available D period R V W letterSort rd full cross_algebraic
    ι_algebraic mateV mateW carrier_algebraic reader_algebraic rootC root_ne root_algebraic seed norm seed_algebraic T
    T_algebraic (frameStateAct sort R Pc.codeWord Pc.codeChart)
    (frameStateAct_unit sort R Pc.codeWord Pc.codeChart Pc.unit)
    (frameStateAct_algebraic sort R Pc.codeWord Pc.codeChart Pc.codeIso Pc.codeAlgebraic ι_algebraic)

end Codes

variable {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

namespace ChargedSupportInputs

variable (S : ChargedSupportInputs D period pair) (E : S.X.ExtendedReaders)

/-- **The root of the charged inputs is a minimal nonzero available projection** (Lemma 15.17), for the actual
elements of the frame of the outer codes at their class charts. -/
abbrev AvailableRoot : Prop :=
  S.X.AvailableRoot (outerCodeWord D period) (outerCodeChart S.charts)

/-- **The readers of the fused letters are actual** (Lemma 15.17) at the outer codes on their class charts. -/
abbrev ReadersActual : Prop :=
  S.X.ReadersActual E (outerCodeWord D period) (outerCodeChart S.charts)

/-- **The class charts of the outer codes have algebraic entries**: pins and class inclusions. -/
theorem outerCodeChart_algebraic : ∀ s z x, IsAlgebraic ℚ (outerCodeChart S.charts s z x)
  | false => SymPlGH.AlgEntries.mul (fun _ _ => by
      unfold physicalPinChart
      rw [Matrix.of_apply]
      exact SymPlGH.AlgEntries.indicator _) (classInclusion_algebraic S.charts.left)
  | true => SymPlGH.AlgEntries.mul (fun _ _ => by
      unfold physicalPinChart
      rw [Matrix.of_apply]
      exact SymPlGH.AlgEntries.indicator _) (classInclusion_algebraic S.charts.right)

section Placement

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

/-- **The placement of the outer codes with the charged carriers** (for Lemma 15.17): one pin of the shore at the class
chart, with the identities, units, COPY products, crossings and passages through the charged letters as members. -/
def outerCodePlacement : ChargedCodePlacement D period S.outer S.V S.W where
  pts := outerCopiedPoint S.charts
  codeWord := outerCodeWord D period
  codeChart := outerCodeChart S.charts
  codeIso := outerCodeChart_iso S.charts
  codeTyped := outerCodeChart_typed S.charts
  codeAlgebraic := S.outerCodeChart_algebraic
  codeWire := outerCode_wire xfer S.charts
  unit := outerCode_unit xfer S.charts roots
  mul := outerCode_mul xfer S.charts roots
  cross := outerCode_cross xfer S.charts S.hL S.hR
  pass := chargedPass_mem xfer S

end Placement

/-- **The charged inputs at a support pair exist rooted at a minimal nonzero available projection for the actual
elements of the outer codes** (Section 15), at a cyclic datum with finite raw type and conjugation roots: the
input `AvailableRoot`. The charts, carriers and readers are those of any charged inputs; the slot resolution and the
record field are chosen again, the root first. -/
theorem exists_availableRoot (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (roots : D.ConjugationRoots) (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) :
    ∃ S : ChargedSupportInputs D period pair, S.AvailableRoot := by
  obtain ⟨S₀⟩ := nonempty_chargedSupportInputs D period C finite roots pair
  obtain ⟨⟨conj, keep⟩, sqrts⟩ := roots.lower
  obtain ⟨Y, hl, hr, xfer⟩ := exists_fineBank_exact C finite pair conj keep sqrts
  have cardR : 1 ≤ Fintype.card (S₀.outer.X true) :=
    Fintype.card_pos_iff.mpr ⟨outerCopiedPoint S₀.charts true⟩
  have cardL : 1 ≤ Fintype.card (S₀.outer.X false) :=
    Fintype.card_pos_iff.mpr ⟨outerCopiedPoint S₀.charts false⟩
  obtain ⟨n, sort, sortR, sortL⟩ := exists_bool_fullSort _ _ cardR cardL
  have full : ∀ s, Frames.slotCount sort s = Fintype.card (S₀.outer.X s) := by
    intro s
    cases s
    · exact sortL
    · exact sortR
  obtain ⟨k, Rs, ιAlg⟩ := S₀.outer.slotResolution_exists_algebraic sort full (outer_cross_algebraic S₀)
  obtain ⟨hV, hW⟩ := old_mates S₀ C finite
  obtain ⟨X, hseed, -, hfields, hblock, hinv, -, hav⟩ :=
    (S₀.outerCodePlacement xfer sqrts).exists_chargedInputData_available Rs S₀.rd full (outer_cross_algebraic S₀)
      ιAlg hV hW (old_carrier_algebraic S₀) (fun a x u v => by
        rw [S₀.reader a x]
        exact old_carrier_algebraic S₀ a _ _ _) 1 one_ne_zero isAlgebraic_one (supportSeed D period pair)
      (supportSeed_norm D period pair) (supportSeed_algebraic D period pair) ∅
      (fun _ h => absurd h (Finset.notMem_empty _))
  exact ⟨⟨S₀.charts, S₀.hL, S₀.hR, S₀.V, S₀.W, n, sort, k, Rs, S₀.rd, S₀.passV, S₀.passW, S₀.reader, X, hseed,
    hfields, hblock, hinv⟩, hav⟩

end ChargedSupportInputs

end SymPlGH.Evaluation.Odd.Record
