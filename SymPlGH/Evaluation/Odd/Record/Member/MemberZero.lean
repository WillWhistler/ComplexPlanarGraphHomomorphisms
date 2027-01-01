module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootState

/-!
# Members that are zero or bank members

Lemma 13.28 (any number of occurrences gives one actual tensor at the boundary of the frame and the remaining
free legs, followed by a fixed linear reading), Theorem 15.22, Section 15.

The signature of a datum may contain coupons whose matrix is zero (the rotation of a coupon with more than one
input). Zero is not a nonzero multiple of a bank member, but a diagram containing a zero generator reads zero. So
the diagrams of a member frame whose members are zero or bank members up to a nonzero factor lie on finitely many
rays as soon as the typed actual class of the palette has finite type (`MemberFrame.finite_of_bank_or_zero`): the
reading of each diagram is zero or the reading of a diagram whose generators are all nonzero
(`MemberFrame.read_zero_or_nonzero`).

* `mergedCoupon_zero`, `coupon_zero`: the opened coupon of a zero coupon matrix is zero;
* `mergedMemberFrame_frameParts_of_state_zero`: the frame parts of Lemma 15.19 at the member frame of a merged frame
  with the members zero or bank members; `resMemberFrame_frameParts_of_state_zero` at the resolution member frame is
  an instance.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace MemberFrame

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} (MF : MemberFrame R q)

/-- The member frame with the nonzero members only. -/
abbrev nonzero : MemberFrame R q :=
  { MF with Mem := fun X Y T => MF.Mem X Y T ∧ T ≠ 0 }

/-- **The reading of a diagram is zero or the reading of a diagram of nonzero members.** -/
theorem read_zero_or_nonzero : ∀ {X Y : Word (BlockLetter MF.LegSort R.letters)} (D : Diagram MF.alphabet.Gen X Y),
    MF.alphabet.read' D = 0 ∨ ∃ D' : Diagram MF.nonzero.alphabet.Gen X Y,
      MF.nonzero.alphabet.read' D' = MF.alphabet.read' D
  | _, _, .gen g => by
    by_cases h : g.1 = 0
    · exact Or.inl h
    · exact Or.inr ⟨.gen ⟨g.1, g.2, h⟩, rfl⟩
  | _, _, .id X => Or.inr ⟨.id X, rfl⟩
  | _, _, .assoc X Y Z => Or.inr ⟨.assoc X Y Z, rfl⟩
  | _, _, .unitL X => Or.inr ⟨.unitL X, rfl⟩
  | _, _, .unitR X => Or.inr ⟨.unitR X, rfl⟩
  | _, _, .comp g h => by
    rcases read_zero_or_nonzero g with hg | ⟨g', hg'⟩
    · left
      change MF.alphabet.read' h * MF.alphabet.read' g = 0
      rw [hg, Matrix.mul_zero]
    rcases read_zero_or_nonzero h with hh | ⟨h', hh'⟩
    · left
      change MF.alphabet.read' h * MF.alphabet.read' g = 0
      rw [hh, Matrix.zero_mul]
    · right
      refine ⟨.comp g' h', ?_⟩
      change MF.nonzero.alphabet.read' h' * MF.nonzero.alphabet.read' g' = _
      rw [hg', hh']
      rfl
  | _, _, .tensor g h => by
    rcases read_zero_or_nonzero g with hg | ⟨g', hg'⟩
    · left
      change MF.alphabet.read' g ⊗ₖ MF.alphabet.read' h = 0
      rw [hg, Matrix.zero_kronecker]
    rcases read_zero_or_nonzero h with hh | ⟨h', hh'⟩
    · left
      change MF.alphabet.read' g ⊗ₖ MF.alphabet.read' h = 0
      rw [hh, Matrix.kronecker_zero]
    · right
      refine ⟨.tensor g' h', ?_⟩
      change MF.nonzero.alphabet.read' g' ⊗ₖ MF.nonzero.alphabet.read' h' = _
      rw [hg', hh']
      rfl
  | _, _, .adjoint g => by
    rcases read_zero_or_nonzero g with hg | ⟨g', hg'⟩
    · left
      change (MF.alphabet.read' g)ᴴ = 0
      rw [hg, Matrix.conjTranspose_zero]
    · right
      refine ⟨.adjoint g', ?_⟩
      change (MF.nonzero.alphabet.read' g')ᴴ = _
      rw [hg']
      rfl

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P}

/-- The placement of the nonzero members. -/
def nonzeroPlacement (pl : BankLetters MF.alphabet Rp) : BankLetters MF.nonzero.alphabet Rp where
  word := pl.word
  chart := pl.chart
  typed := pl.typed
  iso := pl.iso
  wire := pl.wire

/-- The nonzero placement of a bank placement realises every word as the bank placement does. -/
theorem nonzeroPlacement_realize (pl : BankLetters MF.alphabet Rp) :
    ∀ X : Word (BlockLetter MF.LegSort R.letters),
      (MF.nonzeroPlacement pl).realization.realize X = pl.realization.realize X
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by
    change Word.tensor _ _ = Word.tensor _ _
    rw [nonzeroPlacement_realize pl X, nonzeroPlacement_realize pl Y]

/-- The tuple charts of the nonzero placement agree with those of the bank placement. -/
theorem nonzeroPlacement_tupleChart (pl : BankLetters MF.alphabet Rp) :
    ∀ X : Word (BlockLetter MF.LegSort R.letters),
      HEq ((MF.nonzeroPlacement pl).tupleChart X) (pl.tupleChart X)
  | .empty => HEq.rfl
  | .letter _ => HEq.rfl
  | .tensor X Y => orderedProductChart_heq (congrArg len (MF.nonzeroPlacement_realize pl X))
      (congrArg len (MF.nonzeroPlacement_realize pl Y)) (nonzeroPlacement_tupleChart pl X)
      (nonzeroPlacement_tupleChart pl Y)

/-- **Finite type of a member frame whose members are zero or bank members** (Lemma 13.28 and Theorem 15.22), between
any two words. -/
theorem finite_of_bank_or_zero_words (pl : BankLetters MF.alphabet Rp)
    (mem : ∀ {X Y : Word (BlockLetter MF.LegSort R.letters)} (T : Mat MF.dim X Y), MF.Mem X Y T →
      T = 0 ∨ ∃ c : ℂ, c ≠ 0 ∧ c • T ∈ Rp.currentCodeMapBank (shores (pl.realization.realize X))
        (shores (pl.realization.realize Y)) (currents (pl.realization.realize X))
        (currents (pl.realization.realize Y)) (pl.tupleChart X) (pl.tupleChart Y))
    (typedFT : ∀ X Y : Word (Letter Rp), (actualRays P.field.complexEmbedding X Y).Finite)
    (X Y : Word (BlockLetter MF.LegSort R.letters)) :
    (projectiveRay ℂ '' Set.range (MF.alphabet.read' : Diagram MF.alphabet.Gen X Y → _)).Finite := by
  have fin' : (projectiveRay ℂ '' Set.range
      (MF.nonzero.alphabet.read' : Diagram MF.nonzero.alphabet.Gen X Y → _)).Finite :=
    (MF.nonzeroPlacement pl).realization.rays_finite
      (MF.nonzero.realizes_of_bank_smul (MF.nonzeroPlacement pl) (fun {X Y} T hT => by
        rcases mem T hT.1 with h0 | ⟨c, hc, h⟩
        · exact absurd h0 hT.2
        · exact ⟨c, hc, bank_congr_words (MF.nonzeroPlacement_realize pl X).symm
            (MF.nonzeroPlacement_realize pl Y).symm (MF.nonzeroPlacement_tupleChart pl X).symm
            (MF.nonzeroPlacement_tupleChart pl Y).symm h⟩)) (typedFT _ _)
  refine (fin'.insert ⊥).subset ?_
  rintro _ ⟨_, ⟨D, rfl⟩, rfl⟩
  rcases MF.read_zero_or_nonzero D with h0 | ⟨D', hD'⟩
  · rw [h0, projectiveRay_zero]
    exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨_, ⟨D', rfl⟩, by rw [hD']⟩

/-- **Finite type of a member frame whose members are zero or bank members**, at the physical words. -/
theorem finite_of_bank_or_zero (pl : BankLetters MF.alphabet Rp)
    (mem : ∀ {X Y : Word (BlockLetter MF.LegSort R.letters)} (T : Mat MF.dim X Y), MF.Mem X Y T →
      T = 0 ∨ ∃ c : ℂ, c ≠ 0 ∧ c • T ∈ Rp.currentCodeMapBank (shores (pl.realization.realize X))
        (shores (pl.realization.realize Y)) (currents (pl.realization.realize X))
        (currents (pl.realization.realize Y)) (pl.tupleChart X) (pl.tupleChart Y))
    (typedFT : ∀ X Y : Word (Letter Rp), (actualRays P.field.complexEmbedding X Y).Finite)
    (s t : Shape R.letters) (a : MF.toPhysical.Attach s) (b : MF.toPhysical.Attach t) :
    (projectiveRay ℂ '' Set.range (MF.toPhysical.B.read' :
      Diagram MF.toPhysical.B.Gen (MF.toPhysical.physWord s a) (MF.toPhysical.physWord t b) → _)).Finite :=
  MF.finite_of_bank_or_zero_words pl mem typedFT _ _

end MemberFrame

/-! ## Zero coupons and the frame parts -/

/-- Adding spectator legs to the zero map gives zero. -/
theorem withSpectators_zero {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} (PF : PhysicalFrame R q)
    {s t : Shape R.letters} {P k k' : ℕ} {σ : Fin k → PF.LegSort} {σ' : Fin k' → PF.LegSort}
    (e : Fin k' ≃ Fin (P + k)) :
    PF.withSpectators (s := s) (t := t) (σ := σ) (σ' := σ') e (fun _ => 0) = 0 := by
  ext y x
  simp only [withSpectators, Matrix.of_apply, Matrix.zero_apply, ite_self]

variable {L : ExactFieldPresentation} (D : RecordDatum L) (laws : D.Laws)

section Merged

variable {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (ρ : ∀ a : Fin D.letters, MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)
  (Wp : ∀ w : List (Fin D.letters), MF.Passage (WordIdx D.letterDim w))

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

/-- **The opened coupon of a zero coupon matrix is zero** at the member frame of a merged frame (the rotation of a
coupon with more than one input). -/
theorem mergedCoupon_zero (k : Fin D.signature.coupons) (hk : D.signatureMat k = 0) :
    ((MMF).toPhysical.opening (.word (D.signature.output k)) ())ᴴ *
        (MMF).toPhysical.withSpectators (s := .word (D.signature.input k)) (t := .word (D.signature.output k))
          (P := 0) (σ := Attach.sorts (MMF).toPhysical (s := .word (D.signature.input k)) ())
          (σ' := Attach.sorts (MMF).toPhysical (s := .word (D.signature.output k)) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
          (fun _ => (D.signatureMat k).map L.complexEmbedding) *
        (MMF).toPhysical.opening (.word (D.signature.input k)) () = 0 := by
  have h0 : (D.signatureMat k).map L.complexEmbedding = 0 := by
    rw [hk]
    exact Matrix.map_zero _ (map_zero _)
  rw [h0, withSpectators_zero, Matrix.mul_zero, Matrix.zero_mul]

include laws in
/-- **The frame parts of Lemma 15.19 at the member frame of a merged frame, the root a compressed frame state, the
members zero or bank members** (Section 13): as `mergedMemberFrame_frameParts_of_state`, with every member zero or
a bank member up to a nonzero factor. -/
theorem mergedMemberFrame_frameParts_of_state_zero (w : MF.T → ℂ) (ties : MergedTies D MF slotOf ρ (MF.ιᴴ *ᵥ w))
    (hpass : ∀ (u : List (Fin D.letters)) y'' r r' y,
      L.complexEmbedding ((wordPassage (D.refPassage laws) u).c (y'', r) (r', y)) = (Wp u).pass (y'', r) (r', y))
    (hunit : ∀ u, (Wp u).CableUnitary) (hact : MergedActionTie D MF slotOf)
    (memState : Mem .empty (.letter (.inl ⟨0, Fin.elim0⟩)) (slotStateCol D MF.sortP w))
    (mem : MergedStateMembers D MF slotOf ρ typed hslot Mem Wp)
    (onto : ∀ j, ∃ u, u ∈ slotLegs D (MF.sortQ j) ∧ slotOf u = j) (hw : 0 < D.slotWidth)
    (hmul_sort : ∀ c a b, MF.sortP c ≠ MF.sortP a → MF.lineMul c (a, b) = 0)
    (memCross : ∀ {q : ℕ} (τ : Fin (q + 2) → D.sorts) (i : Fin (q + 1)),
      Mem (.letter (.inl ⟨q + 2, τ⟩)) (.letter (.inl ⟨q + 2, τ ∘ Equiv.swap i.castSucc i.succ⟩))
        (slotPBMat D MF.sortP (τ ∘ Equiv.swap i.castSucc i.succ) τ
          (slotCrossMat D MF.sortP (T := MF.T) MF.lineCross τ i)))
    (memMerge : ∀ {p : ℕ} (τ : Fin (p + 1) → D.sorts),
      Mem (.letter (.inl ⟨p + 2, Fin.snoc τ (τ (Fin.last p))⟩)) (.letter (.inl ⟨p + 1, τ⟩))
        (slotPBMat D MF.sortP τ (Fin.snoc τ (τ (Fin.last p)))
          (slotMergeMatOf D MF.sortP (T := MF.T) MF.lineMul τ)))
    (memCounit : ∀ {p : ℕ} (τ : Fin (p + 1) → D.sorts),
      Mem (.letter (.inl ⟨p + 1, τ⟩)) (.letter (.inl ⟨p, Fin.init τ⟩))
        (slotPBMat D MF.sortP (Fin.init τ) τ (slotCounitMatOf D MF.sortP (T := MF.T) MF.lineUnit τ)))
    {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} (pl : BankLetters (MMF).alphabet Rp)
    (bank : ∀ {X Y : Word (BlockLetter D.sorts D.letters)} (T : Mat (MMF).dim X Y), (MMF).Mem X Y T →
      T = 0 ∨ ∃ c : ℂ, c ≠ 0 ∧ c • T ∈ Rp.currentCodeMapBank (shores (pl.realization.realize X))
        (shores (pl.realization.realize Y)) (currents (pl.realization.realize X))
        (currents (pl.realization.realize Y)) (pl.tupleChart X) (pl.tupleChart Y))
    (typedFT : ∀ X Y : Word (Letter Rp), (actualRays Pr.field.complexEmbedding X Y).Finite) :
    ∃ (q : ℕ) (CL : RecordCodeLegs D laws q) (_ : 0 < q) (PF : PhysicalFrame D q),
      PhysicalClosure PF laws CL ∧ TopWiring PF ∧
        ∀ (s t : Shape D.letters) (a : PF.Attach s) (b : PF.Attach t),
          (projectiveRay ℂ '' Set.range
            (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite :=
  ⟨D.slotWidth, RecordCodeLegs.ofSlots D (le_refl _) laws, hw, (MMF).toPhysical,
    mergedMemberFrame_closure_of_state D laws MF slotOf ρ typed hslot Mem Wp w ties hpass hunit hact onto memState
      mem,
    topWiring_of_legOps (lineMemberFrame_topLegOpsOf D MF.merges MF.sortP MF.sortQ slotOf MF.ι MF.lineCross MF.iso
      (fun c j h => MF.z_zero c j h) hslot typed Mem MF.frob_laws' hmul_sort MF.braided' (MergedFrame.cross_typed D MF)
      onto memCross memMerge memCounit),
    (MMF).finite_of_bank_or_zero pl bank typedFT⟩

end Merged

section Copy

variable (F : CodeFamily D.sorts) {n : ℕ}
  {sort : Fin (n + 2) → D.sorts} (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X' Y' → Prop)
  (P : ∀ a : Fin D.letters, F.Carrier (Fin (D.letterDim a))) (pts : ∀ s, F.X s)
  (ρ : ∀ a : Fin D.letters, F.Pt → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)

local notation "MF" => resMemberFrame D F R full slotOf typed hslot Mem

/-- **The opened coupon of a zero coupon matrix is zero** (the rotation of a coupon with more than one input). -/
theorem coupon_zero (k : Fin D.signature.coupons) (hk : D.signatureMat k = 0) :
    ((MF).toPhysical.opening (.word (D.signature.output k)) ())ᴴ *
        (MF).toPhysical.withSpectators (s := .word (D.signature.input k)) (t := .word (D.signature.output k))
          (P := 0) (σ := Attach.sorts (MF).toPhysical (s := .word (D.signature.input k)) ())
          (σ' := Attach.sorts (MF).toPhysical (s := .word (D.signature.output k)) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
          (fun _ => (D.signatureMat k).map L.complexEmbedding) *
        (MF).toPhysical.opening (.word (D.signature.input k)) () = 0 :=
  mergedCoupon_zero D (R.toMergedFrame full) slotOf typed hslot Mem k hk

end Copy

end SymPlGH.Evaluation.Odd.Record
