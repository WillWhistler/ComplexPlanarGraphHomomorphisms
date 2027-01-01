module

public import SymPlGH.Evaluation.Odd.Record.ChargedInputsExist
public import SymPlGH.Evaluation.Odd.Structure.OuterReaders
public import SymPlGH.Evaluation.Odd.Structure.OuterCarrierMates
public import SymPlGH.Evaluation.Odd.Structure.GradeMates
public import SymPlGH.Evaluation.Frames.SlotResolutionAlgebraic

/-!
# The odd record inputs at a support pair

Theorem 15.11 (the charged carriers passed by `O_L`, `O_R`; the reader `ρ := (I ⊗ p_0^*) c_0`),
Lemmas 13.27 and 13.28 (the slot resolution), Theorem 15.1.

At a support pair of a cyclic datum, on the outer code family of the two class self-passages:

* the carriers `V n` (right) and `W n` (left) at every grade are those of `outerCarriers_of_cyclic`: `O_R` passes
  `V n` by `P_R^n` and `O_L` by `Q_R^((N−1)n)`, and `W n` by `P_L^n` and `Q_L^((N−1)n)`;
* carriers at grades of sum `≡ 0` modulo the period are mates (`passageBlock_mate_of_add` for the four charged
  passages);
* every letter is read by the outer code of its sort at the copied point of that code, `ρ_j = passageBlock (pass s) p j`
  (Theorem 15.11, `Carrier.pointReader`, the points being transparent through their self-passages);
* the slot sorts list every class of both codes (`exists_bool_fullSort`), with a slot resolution of algebraic
  coordinates;

and the data of the odd record on the charged letters exist (`OddSupportPair.exists_outerChargedInputData`), given
that the crossings of the two codes and the entries of the four charged passages are algebraic.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
open scoped Classical Matrix

/-- **Slot sorts listing `a` slots of one code and `b` of the other.** -/
theorem exists_bool_fullSort (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ (n : ℕ) (sort : Fin (n + 2) → Bool),
      (Finset.univ.filter fun i => sort i = true).card = a ∧
        (Finset.univ.filter fun i => sort i = false).card = b := by
  obtain ⟨n, hn⟩ : ∃ n, n + 2 = a + b := ⟨a + b - 2, by omega⟩
  refine ⟨n, fun i => decide ((i : ℕ) < a), ?_, ?_⟩
  · simp only [decide_eq_true_eq]
    rw [Fin.card_filter_val_lt]
    omega
  · have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 2))))
      (fun i : Fin (n + 2) => (i : ℕ) < a)
    rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at htot
    simp only [decide_eq_false_iff_not]
    omega

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}

/-- The class self-passage of `O_R`. -/
abbrev outerVR {S T : Finset (Fin q)} (charts : DoubleHadamardCharts D.presentation S T) :=
  restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion charts.right.neutralPassage

/-- The class self-passage of `O_L`. -/
abbrev outerVL {S T : Finset (Fin q)} (charts : DoubleHadamardCharts D.presentation S T) :=
  restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion charts.left.neutralPassage

/-- The charged passage `P_R` of `O_R`. -/
abbrev outerPR {S T : Finset (Fin q)} (charts : DoubleHadamardCharts D.presentation S T) :=
  charts.right.chargedPassage

/-- Its transport `P_L` through the normalized source. -/
abbrev outerPL {S T : Finset (Fin q)} (charts : DoubleHadamardCharts D.presentation S T) :=
  transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) charts.right.chargedPassage

/-- The charged passage `Q_L` of `O_L`. -/
abbrev outerQL {S T : Finset (Fin q)} (charts : DoubleHadamardCharts D.presentation S T) :=
  charts.left.chargedPassage

/-- Its transport `Q_R` through the normalized source of the transpose. -/
abbrev outerQR {S T : Finset (Fin q)} (charts : DoubleHadamardCharts D.presentation S T) :=
  transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ) charts.left.chargedPassage

/-- The copied points of the two outer codes: the reference classes. -/
def outerCopiedPoint {S T : Finset (Fin q)} (charts : DoubleHadamardCharts D.presentation S T) :
    (s : Bool) → outerClasses (Fin (Fintype.card (Fin q) / T.card)) (Fin (Fintype.card (Fin q) / S.card)) s
  | false => charts.left.referenceClass
  | true => charts.right.referenceClass

variable {period : ℕ} [NeZero period]

/-- **The data of the odd record on the charged letters at a support pair** (Theorems 15.1 and 15.11). -/
theorem OddSupportPair.exists_outerChargedInputData
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ (outerCross (outerVL charts) (outerVR charts) s t x y))
    (algPR : ∀ m u v, IsAlgebraic ℚ (carrierPowerPassage (outerPR charts) m u v))
    (algPL : ∀ m u v, IsAlgebraic ℚ (carrierPowerPassage (outerPL charts) m u v))
    (algQL : ∀ m u v, IsAlgebraic ℚ (carrierPowerPassage (outerQL charts) m u v))
    (algQR : ∀ m u v, IsAlgebraic ℚ (carrierPowerPassage (outerQR charts) m u v))
    (letterSort : Fin (2 * period) → Bool)
    (rootC : ℂ) (root_ne : rootC ≠ 0) (root_algebraic : IsAlgebraic ℚ rootC)
    (seed : Bool → Fin q → ℂ) (norm : ∀ s, ∑ y, starRingEnd ℂ (seed s y) * seed s y = 1)
    (seed_algebraic : ∀ s y, IsAlgebraic ℚ (seed s y)) :
    ∃ (hL : SelfPassageLaws (outerVL charts)) (hR : SelfPassageLaws (outerVR charts))
      (V W : ℕ → (outerCodeFamily (outerVL charts) (outerVR charts) hL hR).Carrier (Fin q))
      (n : ℕ) (sort : Fin (n + 2) → Bool) (k : ℕ)
      (Rs : (outerCodeFamily (outerVL charts) (outerVR charts) hL hR).SlotResolution sort k)
      (rd : ∀ a, (outerCodeFamily (outerVL charts) (outerVR charts) hL hR).Reader
        (chargedCarrier period V W a) (letterSort a)),
      (∀ m, (V m).pass true = carrierPowerPassage (outerPR charts) m ∧
        (V m).pass false = carrierPowerPassage (outerQR charts) ((period - 1) * m)) ∧
      (∀ m, (W m).pass true = carrierPowerPassage (outerPL charts) m ∧
        (W m).pass false = carrierPowerPassage (outerQL charts) ((period - 1) * m)) ∧
      (∀ a j, (rd a).proj j =
        passageBlock ((chargedCarrier period V W a).pass (letterSort a)) (outerCopiedPoint charts (letterSort a)) j) ∧
      ∃ X : ChargedInputData D period Rs V W letterSort rd,
        X.seed = seed ∧ X.L.complexEmbedding X.root = rootC ∧
        X.fields = recordFields D X.ι ∧ X.block = recordBlock D ∧ X.invRoot = rootC⁻¹ := by
  obtain ⟨hR, hL⟩ := pair.outerSelfLaws_of_cyclic C finite charts conj keep roots
  let Fm := outerCodeFamily (outerVL charts) (outerVR charts) hL hR
  have hc : ∀ m : ℕ, (∃ right : Fm.Carrier (Fin q),
      right.pass true = carrierPowerPassage (outerPR charts) m ∧
        right.pass false = carrierPowerPassage (outerQR charts) ((period - 1) * m)) ∧
      ∃ left : Fm.Carrier (Fin q),
        left.pass true = carrierPowerPassage (outerPL charts) m ∧
          left.pass false = carrierPowerPassage (outerQL charts) ((period - 1) * m) := fun m => by
    obtain ⟨_, _, h1, h2⟩ := pair.outerCarriers_of_cyclic C finite charts conj keep roots m
    exact ⟨h1, h2⟩
  choose hV hW using hc
  choose V hV using hV
  choose W hW using hW
  obtain ⟨X₀, _⟩ := pair.exists_supportFinePalette_of_cyclic C finite conj keep roots
  obtain ⟨tR, tL⟩ := X₀.outerPoints_transparent charts.right charts.rightForm charts.left charts.leftForm
  have flips : ∀ s, Fm.PointFlips s (outerCopiedPoint charts s) := by
    intro s
    cases s
    · exact outerCodeFamily_pointFlips_left hL hR _ tL
    · exact outerCodeFamily_pointFlips_right hL hR _ tR
  let rd : ∀ a, Fm.Reader (chargedCarrier period V W a) (letterSort a) := fun a =>
    (chargedCarrier period V W a).pointReader (letterSort a) (outerCopiedPoint charts (letterSort a)) (flips _)
  -- the slot sorts
  have cardR : 1 ≤ Fintype.card (Fm.X true) :=
    Fintype.card_pos_iff.mpr ⟨outerCopiedPoint charts true⟩
  have cardL : 1 ≤ Fintype.card (Fm.X false) :=
    Fintype.card_pos_iff.mpr ⟨outerCopiedPoint charts false⟩
  obtain ⟨n, sort, sortR, sortL⟩ := exists_bool_fullSort _ _ cardR cardL
  have full : ∀ s, Fm.slotCount sort s = Fintype.card (Fm.X s) := by
    intro s
    cases s
    · exact sortL
    · exact sortR
  have crossAlg : ∀ s t x y, IsAlgebraic ℚ (Fm.cross s t x y) := cross_algebraic
  obtain ⟨k, Rs, ιAlg⟩ := Fm.slotResolution_exists_algebraic sort full crossAlg
  -- the mates
  have hN : 1 ≤ period := Nat.one_le_iff_ne_zero.mpr (NeZero.ne period)
  obtain ⟨lawsPR, lawsQL, lawsPL, lawsQR⟩ := pair.outerChargedPassage_dualLaws C finite charts
  have sumMul : ∀ n m : ℕ, (n + m) % period = 0 → ((period - 1) * n + (period - 1) * m) % period = 0 := by
    intro n m h
    rw [← Nat.mul_add, Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]
  have mateV : ∀ n m, (n + m) % period = 0 → ∀ (s : Bool) (j l : Fm.X s), passageBlock ((V m).pass s) j l =
      ((passageBlock ((V n).pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _) := by
    intro n m h s j l
    cases s
    · rw [(hV m).2, (hV n).2]
      ext u w
      exact congrFun (congrFun (passageBlock_mate_of_add hN lawsQR (sumMul n m h) j l) u) w
    · rw [(hV m).1, (hV n).1]
      ext u w
      exact congrFun (congrFun (passageBlock_mate_of_add hN lawsPR h j l) u) w
  have mateW : ∀ n m, (n + m) % period = 0 → ∀ (s : Bool) (j l : Fm.X s), passageBlock ((W m).pass s) j l =
      ((passageBlock ((W n).pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _) := by
    intro n m h s j l
    cases s
    · rw [(hW m).2, (hW n).2]
      ext u w
      exact congrFun (congrFun (passageBlock_mate_of_add hN lawsQL (sumMul n m h) j l) u) w
    · rw [(hW m).1, (hW n).1]
      ext u w
      exact congrFun (congrFun (passageBlock_mate_of_add hN lawsPL h j l) u) w
  -- algebraic entries
  have carrierAlg : ∀ a s u v, IsAlgebraic ℚ (((chargedCarrier period V W a).pass s) u v) := by
    intro a s u v
    unfold chargedCarrier
    split
    · cases s
      · rw [(hV _).2]
        exact algQR _ u v
      · rw [(hV _).1]
        exact algPR _ u v
    · cases s
      · rw [(hW _).2]
        exact algQL _ u v
      · rw [(hW _).1]
        exact algPL _ u v
  have readerAlg : ∀ a x u v, IsAlgebraic ℚ ((rd a).proj x u v) := fun a x u v =>
    carrierAlg a (letterSort a) _ _
  obtain ⟨X, hX⟩ := exists_chargedInputData D period Rs V W letterSort rd full crossAlg ιAlg mateV mateW
    carrierAlg readerAlg rootC root_ne root_algebraic seed norm seed_algebraic
  exact ⟨hL, hR, V, W, n, sort, k, Rs, rd, hV, hW, fun _ _ => rfl, X, hX⟩

end SymPlGH.Evaluation.Odd
