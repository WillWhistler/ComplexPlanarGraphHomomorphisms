module

public import SymPlGH.Evaluation.Odd.Record.ChargedInputsOver
public import SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs
public import SymPlGH.Evaluation.Odd.Record.ComplexAtomsAlgebraic
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomSplit
public import SymPlGH.Evaluation.Frames.CodeFamilySum
public import SymPlGH.Evaluation.Frames.FrameChain
public import SymPlGH.Evaluation.Frames.SlotResolutionAlgebraic
public import SymPlGH.Evaluation.Odd.Structure.OuterOpening

@[expose] public section

attribute [local simp] Function.swap

/-!
# The extended code family of the verification component and the fused record over it
(Lemmas 15.16 and 15.17)

Lemma 15.16 (the bundles have realisable half-passages through `V` and `Vᵛ`, with the source identification, and
realisable mutual symmetries, also with the old codes, passing the old slot action; these codes with the old codes form
an even family with one regular restriction at the exterior), Lemma 15.17 (the code `Z`; the old codes, the grade code,
`Z` and `J` form an even family of codes and open together by one regular algebra `R`, with the full powers and one
regular restriction at the exterior).

At a support pair with the outer codes `F_old` (`ChargedSupportInputs.outer`), the new codes of the verification
component (`NewCodes`): a family `G` (the grade code, `Z` and `J`, Lemma 15.17), the passages of the old codes
through them (Lemma 15.16: the crossings with the old codes are the old passage and its inverse), the half-passages
of the new codes through the right and left carriers of every grade with their half-braids with the old passages,
the naturality of the readers of the charged letters for the new passages, the mates of the new passages at dual
grades, and algebraic entries.

* `NewCodes.family`: the old and the new codes as one family on `Bool ⊕ τ`, with
  `family_restrict : N.family.restrictSorts Sum.inl = F_old` (definitional);
* `NewCodes.V'`, `NewCodes.W'`, `NewCodes.rd'`: the carriers and readers of the charged letters over it;
* `slotCount_extSort`: the slot counts of a frame with further slots;
* `exists_outerOpening_algebraic_of_sort`: a joint opening `O` of the old codes on any full frame, with the given slot
  sorts, whose slot resolution `O.res` has algebraic coordinates; `exists_outerOpening_algebraic` (the slots of sort
  `true` first) and `exists_outerOpening_algebraic_cellLast` (the last two slots a cell: the slot `n` of sort `false`,
  the last slot of sort `true`, from `exists_bool_fullSort_cellLast`) are instances;
* `NewCodes.exists_fusedRecord`: at such an opening `O`, the extended full resolution `R'` (the new slots, one for
  each point of each new code, placed first) and the data of the odd record over `R'` on the charged letters, whose
  field contains the entries of the coordinates `ι` of `O.res` and of `R'` and of the algebraic minimal central
  idempotents of the compressed frame algebra of `R'` summing to its unit, so that it splits the centre: every central
  element is a scalar of the field on every atom of the central idempotents. The opening of the old codes is an input,
  so that the record is built over the opening of the chain side.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
open SymPlGH.Evaluation.Frames.CodeFamily
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The slot counts of a frame with further slots** placed first. -/
theorem slotCount_extSort {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} (w : Fin (n + 2) → σ) :
    ∀ (M : ℕ) (new : Fin M → σ) (a : σ),
      Frames.slotCount (extSort w M new) a = Frames.slotCount w a + Frames.slotCount new a
  | 0, new, a => by
    rw [extSort_zero]
    simp [Frames.slotCount]
  | M + 1, new, a => by
    rw [extSort_succ, slotCount_cons, slotCount_extSort w M (Fin.tail new) a]
    have h := slotCount_cons (new 0) (Fin.tail new) a
    rw [Fin.cons_self_tail] at h
    rw [h]
    omega

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

/-- The outer codes of the support pair (Section 15). -/
abbrev ChargedSupportInputs.outer : CodeFamily Bool :=
  outerCodeFamily (outerVL S.charts) (outerVR S.charts) S.hL S.hR

/-- **The new codes of the verification component** (Lemma 15.17). -/
structure NewCodes where
  τ : Type
  [fintype : Fintype τ]
  [decEq : DecidableEq τ]
  /-- The new codes with their crossings (Lemma 15.16: an even braided-commutative special dagger Frobenius
  algebra with the symmetry of its crossings). -/
  G : CodeFamily τ
  /-- The passages of the old codes through the new codes (Lemma 15.16: the crossings with the old codes are the
  old passage and its inverse, the mixed half-braid with an old code being the old naturality). -/
  mixed : MixedCrossing S.outer G
  /-- The half-passages of the new codes through the right and the left carriers of every grade (Lemma 15.16:
  realisable half-passages through `V` and `Vᵛ`, with the source identification). -/
  passV : ℕ → G.Carrier (Fin q)
  passW : ℕ → G.Carrier (Fin q)
  /-- The half-braids of an old and a new code through the carriers (Lemma 15.17). -/
  braidV_on : ∀ m s t, ProbeHalfBraid (mixed.mix s t) ((S.V m).pass s) ((passV m).pass t)
  braidV_no : ∀ m s t, ProbeHalfBraid (mixed.mix s t)ᴴ ((passV m).pass t) ((S.V m).pass s)
  braidW_on : ∀ m s t, ProbeHalfBraid (mixed.mix s t) ((S.W m).pass s) ((passW m).pass t)
  braidW_no : ∀ m s t, ProbeHalfBraid (mixed.mix s t)ᴴ ((passW m).pass t) ((S.W m).pass s)
  /-- The readers of the charged letters are natural for the passages of the new codes (Lemma 15.16: the crossings
  pass the old slot action; Lemma 13.19, opened points). -/
  readerNew : ∀ (a : Fin (2 * period)) (t : τ) (b d : G.X t) (x : S.outer.X (chargedShore period a)),
    passageBlock ((chargedCarrier period passV passW a).pass t) b d * (S.rd a).proj x =
      ∑ b', ∑ x', passageBlock (mixed.mix (chargedShore period a) t)ᴴ b' d x' x •
        ((S.rd a).proj x' * passageBlock ((chargedCarrier period passV passW a).pass t) b b')
  /-- The new passages at grades of sum `≡ 0` are mates (the duality of the charged letters, Section 15). -/
  mateV : ∀ n m, (n + m) % period = 0 → ∀ (t : τ) (j l : G.X t), passageBlock ((passV m).pass t) j l =
    ((passageBlock ((passV n).pass t) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _)
  mateW : ∀ n m, (n + m) % period = 0 → ∀ (t : τ) (j l : G.X t), passageBlock ((passW m).pass t) j l =
    ((passageBlock ((passW n).pass t) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _)
  /-- Algebraic entries (Theorem 15.20: the entries of the datum lie in a number field). -/
  cross_algebraic : ∀ s t x y, IsAlgebraic ℚ (G.cross s t x y)
  mix_algebraic : ∀ s t x y, IsAlgebraic ℚ (mixed.mix s t x y)
  passV_algebraic : ∀ m t u v, IsAlgebraic ℚ ((passV m).pass t u v)
  passW_algebraic : ∀ m t u v, IsAlgebraic ℚ ((passW m).pass t u v)

attribute [instance] NewCodes.fintype NewCodes.decEq

namespace NewCodes

variable {S} (N : NewCodes S)

/-- **The old and the new codes as one family** (Lemma 15.17). -/
abbrev family : CodeFamily (Bool ⊕ N.τ) := S.outer.sum N.G N.mixed

/-- The right carrier of a grade over the extended family. -/
abbrev V' (m : ℕ) : N.family.Carrier (Fin q) :=
  Carrier.sum N.mixed (S.V m) (N.passV m) (N.braidV_on m) (N.braidV_no m)

/-- The left carrier of a grade over the extended family. -/
abbrev W' (m : ℕ) : N.family.Carrier (Fin q) :=
  Carrier.sum N.mixed (S.W m) (N.passW m) (N.braidW_on m) (N.braidW_no m)

/-- The charged carrier over the extended family passes the old sorts as the charged carrier of the old family. -/
theorem chargedCarrier_pass_inl (a : Fin (2 * period)) (s : Bool) :
    (chargedCarrier period N.V' N.W' a).pass (Sum.inl s) = (chargedCarrier period S.V S.W a).pass s := by
  unfold chargedCarrier
  split <;> rfl

/-- The charged carrier over the extended family passes the new sorts as the charged carrier of the new passages. -/
theorem chargedCarrier_pass_inr (a : Fin (2 * period)) (t : N.τ) :
    (chargedCarrier period N.V' N.W' a).pass (Sum.inr t) = (chargedCarrier period N.passV N.passW a).pass t := by
  unfold chargedCarrier
  split <;> rfl

/-- **The readers of the charged letters over the extended family.** -/
def rd' (a : Fin (2 * period)) :
    N.family.Reader (chargedCarrier period N.V' N.W' a) (Sum.inl (chargedShore period a)) where
  proj := (S.rd a).proj
  herm := (S.rd a).herm
  orth := (S.rd a).orth
  sum := (S.rd a).sum
  natural t := match t with
    | Sum.inl t => by
      intro b d x
      rw [chargedCarrier_pass_inl]
      exact (S.rd a).natural t b d x
    | Sum.inr t => by
      intro b d x
      rw [chargedCarrier_pass_inr]
      exact N.readerNew a t b d x

/-- The readers over the extended family have the projections of the old readers. -/
theorem rd'_proj (a : Fin (2 * period)) : (N.rd' a).proj = (S.rd a).proj := rfl

/-- The sorts of the new slots: every point of every new code once. -/
def newSort : Fin (Fintype.card (Σ t, N.G.X t)) → Bool ⊕ N.τ :=
  fun i => Sum.inr ((Fintype.equivFin (Σ t, N.G.X t)).symm i).1

/-- No new slot has an old sort. -/
theorem slotCount_newSort_inl (s : Bool) : Frames.slotCount N.newSort (Sum.inl s) = 0 := by
  simp [Frames.slotCount, newSort]

/-- The new slots of sort `t` are one per point of the code of `t`. -/
theorem slotCount_newSort_inr (t : N.τ) : Frames.slotCount N.newSort (Sum.inr t) = Fintype.card (N.G.X t) := by
  unfold Frames.slotCount newSort
  simp only [Sum.inr.injEq]
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr ?_
  exact ((Fintype.equivFin (Σ t, N.G.X t)).symm.subtypeEquiv (p := fun i => ((Fintype.equivFin (Σ t, N.G.X t)).symm i).1 = t)
    (q := fun p : Σ t, N.G.X t => p.1 = t) (fun _ => Iff.rfl)).trans
    { toFun := fun p => cast (congrArg N.G.X p.2) p.1.2
      invFun := fun x => ⟨⟨t, x⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨t', x⟩, h⟩
        subst h
        rfl
      right_inv := fun _ => rfl }

end NewCodes

/-- The outer crossings have algebraic entries. -/
theorem outer_cross_algebraic : ∀ s t x y, IsAlgebraic ℚ (S.outer.cross s t x y) :=
  outerCross_algebraic S.charts

/-- **An algebraic joint opening of the old codes on given slot sorts** (Theorems 13.16 and 15.11
and Lemmas 13.19, 13.28 and 15.16): for slot sorts of a full frame (as many slots of each sort as
the code has points), the old codes on
these sorts with a slot resolution of algebraic coordinates; every property `P` of the slot sorts holds of those of the
opening. -/
theorem exists_outerOpening_algebraic_of_sort {n : ℕ} (sort : Fin (n + 2) → Bool)
    (full : ∀ s, Frames.slotCount sort s = Fintype.card (S.outer.X s))
    (P : ∀ m : ℕ, (Fin (m + 2) → Bool) → Prop) (hP : P n sort) :
    ∃ O : OuterOpening S.outer, (∀ x i, IsAlgebraic ℚ (O.res.ι x i)) ∧ P O.n O.sort := by
  obtain ⟨k, R, ιAlg⟩ := S.outer.slotResolution_exists_algebraic sort full (outer_cross_algebraic S)
  exact ⟨⟨n, sort, full, k, R⟩, ιAlg, hP⟩

/-- The two codes have points. -/
theorem outer_card_pos (s : Bool) : 1 ≤ Fintype.card (S.outer.X s) :=
  Fintype.card_pos_iff.mpr ⟨outerCopiedPoint S.charts s⟩

/-- Slot sorts with the right counts of both sorts are full. -/
theorem outer_full_of_counts {n : ℕ} {sort : Fin (n + 2) → Bool}
    (hR : (Finset.univ.filter fun i => sort i = true).card = Fintype.card (S.outer.X true))
    (hL : (Finset.univ.filter fun i => sort i = false).card = Fintype.card (S.outer.X false)) :
    ∀ s, Frames.slotCount sort s = Fintype.card (S.outer.X s) := by
  intro s
  cases s
  · exact hL
  · exact hR

/-- **Slot sorts listing `a` slots of sort `true` and `b` of sort `false`, ending with a slot of each sort**: the
slot `n` has sort `false` and the last slot sort `true`. -/
theorem exists_bool_fullSort_cellLast (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ (n : ℕ) (sort : Fin (n + 2) → Bool),
      (Finset.univ.filter fun i => sort i = true).card = a ∧
        (Finset.univ.filter fun i => sort i = false).card = b ∧
          sort (Fin.castSucc (Fin.last n)) = false ∧ sort (Fin.last (n + 1)) = true := by
  obtain ⟨n, hn⟩ : ∃ n, n + 2 = a + b := ⟨a + b - 2, by omega⟩
  let e : Fin (n + 2) ≃ Fin (n + 2) := Equiv.swap ⟨a - 1, by omega⟩ (Fin.last (n + 1))
  have hcount : ∀ s : Bool, (Finset.univ.filter fun i => decide ((e i : ℕ) < a) = s).card =
      (Finset.univ.filter fun i : Fin (n + 2) => decide ((i : ℕ) < a) = s).card := by
    intro s
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))
  refine ⟨n, fun i => decide ((e i : ℕ) < a), ?_, ?_, ?_, ?_⟩
  · rw [hcount true]
    simp only [decide_eq_true_eq]
    rw [Fin.card_filter_val_lt]
    omega
  · rw [hcount false]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 2))))
      (fun i : Fin (n + 2) => (i : ℕ) < a)
    rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at htot
    simp only [decide_eq_false_iff_not]
    omega
  · simp only [decide_eq_false_iff_not, not_lt]
    by_cases hb1 : b = 1
    · have he : e (Fin.castSucc (Fin.last n)) = Fin.last (n + 1) := by
        have hfin : Fin.castSucc (Fin.last n) = (⟨a - 1, by omega⟩ : Fin (n + 2)) := by
          ext
          simp only [Fin.val_castSucc, Fin.val_last]
          omega
        rw [hfin]
        exact Equiv.swap_apply_left _ _
      rw [he, Fin.val_last]
      omega
    · have he : e (Fin.castSucc (Fin.last n)) = Fin.castSucc (Fin.last n) := by
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
        · intro h
          have := congrArg Fin.val h
          simp only [Fin.val_castSucc, Fin.val_last] at this
          omega
        · intro h
          have := congrArg Fin.val h
          simp only [Fin.val_castSucc, Fin.val_last] at this
          omega
      rw [he, Fin.val_castSucc, Fin.val_last]
      omega
  · have he : e (Fin.last (n + 1)) = ⟨a - 1, by omega⟩ := Equiv.swap_apply_right _ _
    simp only [he, decide_eq_true_eq]
    omega

/-- **An algebraic joint opening of the old codes with a cell on the last two slots** (Theorems 13.16 and 15.11 and
Lemmas 13.19, 13.28 and 15.16): the old codes on their full frame with a slot resolution of algebraic coordinates, the
slot `n` of sort `false` and the last slot of sort `true`. -/
theorem exists_outerOpening_algebraic_cellLast :
    ∃ O : OuterOpening S.outer, (∀ x i, IsAlgebraic ℚ (O.res.ι x i)) ∧
      (O.sort (Fin.castSucc (Fin.last O.n)) = false ∧ O.sort (Fin.last (O.n + 1)) = true) := by
  obtain ⟨n, sort, sortR, sortL, hcell⟩ :=
    exists_bool_fullSort_cellLast _ _ (outer_card_pos S true) (outer_card_pos S false)
  exact exists_outerOpening_algebraic_of_sort S sort (outer_full_of_counts S sortR sortL)
    (fun m s => s (Fin.castSucc (Fin.last m)) = false ∧ s (Fin.last (m + 1)) = true) hcell

include S in
/-- The old passages at grades of sum `≡ 0` are mates (for Lemma 15.17). -/
theorem old_mates (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType) :
    (∀ n m, (n + m) % period = 0 → ∀ (s : Bool) (j l : S.outer.X s), passageBlock ((S.V m).pass s) j l =
      ((passageBlock ((S.V n).pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _)) ∧
    (∀ n m, (n + m) % period = 0 → ∀ (s : Bool) (j l : S.outer.X s), passageBlock ((S.W m).pass s) j l =
      ((passageBlock ((S.W n).pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _)) := by
  have hN : 1 ≤ period := Nat.one_le_iff_ne_zero.mpr (NeZero.ne period)
  obtain ⟨lawsPR, lawsQL, lawsPL, lawsQR⟩ := pair.outerChargedPassage_dualLaws C finite S.charts
  have sumMul : ∀ n m : ℕ, (n + m) % period = 0 → ((period - 1) * n + (period - 1) * m) % period = 0 := by
    intro n m h
    rw [← Nat.mul_add, Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]
  refine ⟨fun n m h s j l => ?_, fun n m h s j l => ?_⟩
  · cases s
    · rw [(S.passV m).2, (S.passV n).2]
      ext u w
      exact congrFun (congrFun (passageBlock_mate_of_add hN lawsQR (sumMul n m h) j l) u) w
    · rw [(S.passV m).1, (S.passV n).1]
      ext u w
      exact congrFun (congrFun (passageBlock_mate_of_add hN lawsPR h j l) u) w
  · cases s
    · rw [(S.passW m).2, (S.passW n).2]
      ext u w
      exact congrFun (congrFun (passageBlock_mate_of_add hN lawsQL (sumMul n m h) j l) u) w
    · rw [(S.passW m).1, (S.passW n).1]
      ext u w
      exact congrFun (congrFun (passageBlock_mate_of_add hN lawsPL h j l) u) w

/-- The old charged carriers have algebraic entries. -/
theorem old_carrier_algebraic (a : Fin (2 * period)) (s : Bool) (u v) :
    IsAlgebraic ℚ (((chargedCarrier period S.V S.W a).pass s) u v) := by
  unfold chargedCarrier
  split
  · cases s
    · rw [(S.passV _).2]; exact outerQR_algebraic S.charts _ u v
    · rw [(S.passV _).1]; exact outerPR_algebraic S.charts _ u v
  · cases s
    · rw [(S.passW _).2]; exact outerQL_algebraic S.charts _ u v
    · rw [(S.passW _).1]; exact outerPL_algebraic S.charts _ u v

namespace NewCodes

variable {S} (N : NewCodes S)

/-- The cross maps of the extended family have algebraic entries. -/
theorem family_cross_algebraic : ∀ x y u v, IsAlgebraic ℚ (N.family.cross x y u v)
  | Sum.inl s, Sum.inl t, u, v => outer_cross_algebraic S s t u v
  | Sum.inl s, Sum.inr t, u, v => N.mix_algebraic s t u v
  | Sum.inr t, Sum.inl s, u, v => SymPlGH.AlgEntries.star (N.mix_algebraic s t v u)
  | Sum.inr s, Sum.inr t, u, v => N.cross_algebraic s t u v

/-- The charged carriers over the extended family have algebraic entries. -/
theorem carrier_algebraic (a : Fin (2 * period)) : ∀ x u v,
    IsAlgebraic ℚ (((chargedCarrier period N.V' N.W' a).pass x) u v)
  | Sum.inl s, u, v => by rw [chargedCarrier_pass_inl]; exact old_carrier_algebraic S a s u v
  | Sum.inr t, u, v => by
    rw [chargedCarrier_pass_inr]
    unfold chargedCarrier
    split
    · exact N.passV_algebraic _ t u v
    · exact N.passW_algebraic _ t u v

/-- The projections of the readers over the extended family have algebraic entries. -/
theorem reader_algebraic (a : Fin (2 * period)) (x) (u v : Fin q) : IsAlgebraic ℚ ((N.rd' a).proj x u v) := by
  rw [rd'_proj, S.reader a x]
  exact old_carrier_algebraic S a _ _ _

/-- The passages of the carriers of grades `n` and `m` with `n + m` divisible by the period are mates: each block of
one is the transpose of the swapped block of the other, for both carriers. -/
theorem mates (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType) :
    (∀ n m, (n + m) % period = 0 → ∀ (x : Bool ⊕ N.τ) (j l : N.family.X x), passageBlock ((N.V' m).pass x) j l =
      ((passageBlock ((N.V' n).pass x) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _)) ∧
    (∀ n m, (n + m) % period = 0 → ∀ (x : Bool ⊕ N.τ) (j l : N.family.X x), passageBlock ((N.W' m).pass x) j l =
      ((passageBlock ((N.W' n).pass x) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _)) := by
  obtain ⟨hV, hW⟩ := old_mates S C finite
  refine ⟨fun n m h x => ?_, fun n m h x => ?_⟩
  · cases x with
    | inl s => exact hV n m h s
    | inr t => exact N.mateV n m h t
  · cases x with
    | inl s => exact hW n m h s
    | inr t => exact N.mateW n m h t
/-- The old sorts listed in the extended frame. -/
theorem slotCount_extSort_family {n : ℕ} (sort : Fin (n + 2) → Bool)
    (full : ∀ s, Frames.slotCount sort s = Fintype.card (S.outer.X s)) :
    ∀ x, N.family.slotCount (extSort (Sum.inl ∘ sort) (Fintype.card (Σ t, N.G.X t)) N.newSort) x =
      Fintype.card (N.family.X x) := by
  intro x
  change Frames.slotCount _ x = _
  rw [slotCount_extSort]
  cases x with
  | inl s =>
    have h : Frames.slotCount (Sum.inl ∘ sort : Fin (n + 2) → Bool ⊕ N.τ) (Sum.inl s) = Frames.slotCount sort s := by
      simp [Frames.slotCount]
    rw [slotCount_newSort_inl, Nat.add_zero, h, full s]
    rfl
  | inr t =>
    rw [slotCount_newSort_inr]
    simp [Frames.slotCount]
    rfl


/-- **The fused record over the extended family at an opening of the old codes** (Section 15):
at a joint opening `O` of the old codes with algebraic coordinates, the full extended resolution `R'` with the new
slots placed first, and the data of the odd record on the charged letters over `R'`, with the seeds of the pair and the
root `1`, whose field contains the entries of the coordinates of `O.res` and of `R'` and splits the centre of the datum
(Section 15): every central element is a scalar of the field on every atom of the central idempotents. -/
theorem exists_fusedRecord (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (O : OuterOpening S.outer) (hO : ∀ x i, IsAlgebraic ℚ (O.res.ι x i)) :
    ∃ (k' : ℕ) (R' : N.family.SlotResolution (extSort (Sum.inl ∘ O.sort) (Fintype.card (Σ t, N.G.X t)) N.newSort) k')
      (X : ChargedInputData D period R' N.V' N.W' (fun a => Sum.inl (chargedShore period a)) N.rd'),
      (∀ x, N.family.slotCount (extSort (Sum.inl ∘ O.sort) (Fintype.card (Σ t, N.G.X t)) N.newSort) x =
        Fintype.card (N.family.X x)) ∧
      (∀ x i, R'.ι x i ∈ X.L.complexEmbedding.range) ∧ (∀ x i, O.res.ι x i ∈ X.L.complexEmbedding.range) ∧
      X.seed = supportSeed D period pair ∧ X.L.complexEmbedding X.root = 1 ∧ X.fields = recordFields D X.ι ∧
      X.block = recordBlock D ∧ X.invRoot = (1 : ℂ)⁻¹ ∧
      (∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a) ∧ X.base.CentralIdemsFromField X.base_laws := by
  have fullExt := N.slotCount_extSort_family O.sort O.full
  obtain ⟨k', R', ιAlg'⟩ := N.family.slotResolution_exists_algebraic _ fullExt N.family_cross_algebraic
  obtain ⟨hV, hW⟩ := N.mates C finite
  obtain ⟨m, e, he, hsum⟩ := exists_compAtomFamily R' (Charged.dLetters period) (fun _ => q)
    (chargedDCarrier period N.V' N.W') (Charged.ddual period) N.family_cross_algebraic ιAlg'
    (chargedInputs period D.presentation (FramedCyclicPresentation.localPalette D period) R' N.V' N.W'
      (recordFields₀ D) (recordBlock D) (1 : ℂ)⁻¹ (supportSeed D period pair)
      (fun a => Sum.inl (chargedShore period a)))
  let T : Finset ℂ := (Finset.univ.image (fun p : N.family.Tup (extSort (Sum.inl ∘ O.sort) _ N.newSort) × Fin k' =>
      R'.ι p.1 p.2) ∪ Finset.univ.image (fun p : S.outer.Tup O.sort × Fin O.k => O.res.ι p.1 p.2)) ∪
    Finset.univ.image (fun p : Fin m × Fin k' => e p.1 p.2)
  have hT : ∀ z ∈ T, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact ιAlg' p.1 p.2
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact hO p.1 p.2
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact (he p.1).1 p.2
  obtain ⟨X, h1, h2, h3, h4, h5, h6⟩ := exists_chargedInputData_over D period R' N.V' N.W'
    (fun a => Sum.inl (chargedShore period a)) N.rd' fullExt N.family_cross_algebraic ιAlg' hV hW
    N.carrier_algebraic N.reader_algebraic 1 one_ne_zero isAlgebraic_one (supportSeed D period pair)
    (supportSeed_norm D period pair) (supportSeed_algebraic D period pair) T hT
  have hrange : ∀ j i, e j i ∈ X.L.complexEmbedding.range := fun j i =>
    h6 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩))
  refine ⟨k', R', X, fullExt, fun x i => h6 _ ?_, fun x i => h6 _ ?_, h1, h2, h3, h4, h5,
    X.minimalCentral_of_atoms e (fun j => (he j).2) hsum hrange,
    X.centralIdemsFromField_of_atoms e (fun j => (he j).2) hsum hrange⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, i), Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, i), Finset.mem_univ _, rfl⟩))

end NewCodes

end SymPlGH.Evaluation.Odd.Record
