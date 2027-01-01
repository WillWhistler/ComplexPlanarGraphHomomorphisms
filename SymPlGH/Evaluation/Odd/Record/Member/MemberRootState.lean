module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberAct

/-!
# The root vector from an actual frame state, and the frame parts with it

Theorem 15.1 (the root vector `m^* h`), Lemma 15.17 (an available projection is actual), Lemma 13.28 (the
frame coproduct; the regular projection is central; frame states are restricted to `K` only at the end).

The root `h` of the datum is the compression `ιᴴ w` of a frame state `w` on the reference with the empty block. The
frame coproduct of `w`, opened, is `(ιᴴ ⊗ ιᴴ) mᴴ w = compMulᴴ h` (`comul_compress_state_of`), so the field `rootVec`
of the physical closure holds when `w` and the frame coproduct are members (`mergedMemberFrame_rootVec_of_state` at
the member frame of a merged frame). The lift `ι h = ι ιᴴ w` is not needed: it is the regular projection of `w`, which
is in the span of the actual maps only.

`mergedMemberFrame_closure_of_state` and `mergedMemberFrame_frameParts_of_state` are `mergedMemberFrame_closure` and
`mergedMemberFrame_frameParts` with the membership of the lift of the root replaced by that of such a state
(`MergedStateMembers`). At the member frame of a slot resolution these are instances
(`slotMemberFrame_rootVec_of_state`, `SlotStateMembers`, `resMemberFrame_closure_of_state`,
`resMemberFrame_frameParts_of_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} (D : RecordDatum L) (laws : D.Laws)

section Merged

variable {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (ρ : ∀ a : Fin D.letters, MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)
  (Wp : ∀ w : List (Fin D.letters), MF.Passage (WordIdx D.letterDim w))

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

include laws in
/-- **The root vector from a frame state** (the field `rootVec` of `PhysicalClosure`, Theorem 15.1 and Lemma 15.17) at
the member frame of a merged frame: when the root of the datum is the compression `ιᴴ w` of a frame state `w`, `w` and
the frame coproduct are members, and the product of the datum is the compressed frame product. -/
theorem mergedMemberFrame_rootVec_of_state
    (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂))
    (w : MF.T → ℂ) (hr : ∀ i, L.complexEmbedding (D.root i) = (MF.ιᴴ *ᵥ w) i)
    (memState : Mem .empty (.letter (.inl ⟨0, Fin.elim0⟩)) (slotStateCol D MF.sortP w))
    (memComul : Mem (.letter (.inl ⟨0, Fin.elim0⟩))
      (.tensor (.tensor (.letter (.inl ⟨0, Fin.elim0⟩)) (.letter (.inl ⟨0, Fin.elim0⟩))) .empty)
      (slotComulMat D MF.sortP MF.frameMul)) :
    PhysHolds (MMF).toPhysical (m := 0) (s := .word [])
      (t := .prod (.prod .ref .ref) (.word [])) fun _ => Matrix.of fun p (_ : Unit) => (D.comul *ᵥ D.root) p.1 := by
  refine physHolds_const (MMF).toPhysical fun a => ?_
  refine ⟨((⟨0, Fin.elim0⟩, ⟨0, Fin.elim0⟩), ()), rfl,
    .comp ((MMF).gen _ memState) ((MMF).gen _ memComul), 1, one_ne_zero, fun i => i.elim0, ?_⟩
  rw [one_smul]
  have h := lineRootCol_factor D MF.merges MF.sortP MF.sortQ slotOf MF.ι MF.iso (fun c j h => MF.z_zero c j h)
    hslot typed Mem (fun tt => ∑ d, star (MF.frameMul d tt) * w d)
    (Matrix.of fun p (_ : Unit) => (D.comul *ᵥ D.root) p)
    (fun r₁ r₂ => (comul_root_eq_of_compress D MF.ι MF.frameMul laws
      (fun r r₁ r₂ => (hmul r r₁ r₂).trans (by rw [MF.mul_eq])) (MF.ιᴴ *ᵥ w) hr r₁ r₂).trans
      (comul_compress_state_of MF.iso MF.regular_left w r₁ r₂))
  rw [← slotComulMat_mul_slotStateCol] at h
  exact h

/-- **The memberships of the physical generators with the root given by a frame state** (Section 13): the fields
of `MergedMembers` other than the frame lift of the root. -/
structure MergedStateMembers : Prop where
  unit : Mem .empty (.letter (.inl ⟨0, Fin.elim0⟩)) (slotUnitCol D MF.sortP MF.frameUnit)
  comul : Mem (.letter (.inl ⟨0, Fin.elim0⟩))
    (.tensor (.tensor (.letter (.inl ⟨0, Fin.elim0⟩)) (.letter (.inl ⟨0, Fin.elim0⟩))) .empty)
    (slotComulMat D MF.sortP MF.frameMul)
  mul : ∀ {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts),
    Mem (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩))) (.letter (.inl ⟨p₁ + p₂, Fin.append τ₁ τ₂⟩))
      (mergedMulPB D MF τ₁ τ₂)
  passage : ∀ (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts),
    Mem (.tensor (.letter (.inl ⟨p, τ⟩)) ((MMF).toPhysical.lettersWord w))
      (.tensor ((MMF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))
      (mergedPassPB D MF slotOf typed hslot Mem Wp w τ)
  passageInv : ∀ (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts),
    Mem (.tensor ((MMF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))
      (.tensor (.letter (.inl ⟨p, τ⟩)) ((MMF).toPhysical.lettersWord w))
      (mergedPassGen D MF slotOf typed hslot Mem Wp w τ)ᴴ
  coupon : ∀ k : Fin D.signature.coupons,
    Mem ((MMF).toPhysical.physWord (.word (D.signature.input k)) ())
      ((MMF).toPhysical.physWord (.word (D.signature.output k)) ())
      (((MMF).toPhysical.opening (.word (D.signature.output k)) ())ᴴ *
        (MMF).toPhysical.withSpectators (s := .word (D.signature.input k)) (t := .word (D.signature.output k))
          (P := 0) (σ := Attach.sorts (MMF).toPhysical (s := .word (D.signature.input k)) ())
          (σ' := Attach.sorts (MMF).toPhysical (s := .word (D.signature.output k)) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
          (fun _ => (D.signatureMat k).map L.complexEmbedding) *
        (MMF).toPhysical.opening (.word (D.signature.input k)) ())
  rd : ∀ (a : Fin D.letters) (t : Fin (D.readerSys a).w.length) {p : ℕ} (τ : Fin p → D.sorts),
    Mem (.tensor (.letter (.inl ⟨p, τ⟩)) ((MMF).toPhysical.lettersWord [a]))
      (.tensor (.letter (.inl ⟨p + 1, Fin.snoc τ ((D.readerSys a).w.get t)⟩)) ((MMF).toPhysical.lettersWord [a]))
      (mergedRdPBAt D MF slotOf typed hslot Mem ((D.readerSys a).w.get t) a (ρ a) τ)
  res : ∀ {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts),
    Mem (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (.tensor (.letter (.inl ⟨p₁ + D.slotWord.length, Fin.append τ₁ (resSorts D)⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (mergedResCupPB D MF slotOf τ₁ τ₂)
  resRev : ∀ {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts),
    Mem (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨D.slotWord.length + p₂, Fin.append (resSorts D) τ₂⟩)))
      (mergedResRevCupPB D MF slotOf τ₁ τ₂)
  mulAdj : ∀ {p : ℕ} (τ : Fin p → D.sorts),
    Mem (.letter (.inl ⟨0 + p, Fin.append Fin.elim0 τ⟩))
      (.tensor (.letter (.inl ⟨0, Fin.elim0⟩)) (.letter (.inl ⟨p, τ⟩)))
      (mergedMulPB D MF (Fin.elim0 : Fin 0 → D.sorts) τ)ᴴ
  couponAdj : ∀ k : Fin D.signature.coupons,
    Mem ((MMF).toPhysical.physWord (.word (D.signature.output k)) ())
      ((MMF).toPhysical.physWord (.word (D.signature.input k)) ())
      (((MMF).toPhysical.opening (.word (D.signature.input k)) ())ᴴ *
        (MMF).toPhysical.withSpectators (s := .word (D.signature.output k)) (t := .word (D.signature.input k))
          (P := 0) (σ := Attach.sorts (MMF).toPhysical (s := .word (D.signature.output k)) ())
          (σ' := Attach.sorts (MMF).toPhysical (s := .word (D.signature.input k)) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
          (fun _ => (D.adj (D.signatureMat k)).map L.complexEmbedding) *
        (MMF).toPhysical.opening (.word (D.signature.output k)) ())

include laws in
/-- **The physical closure at the member frame of a merged frame, the root a compressed frame state** (Section 13 and
Lemma 15.19): from the ties with the root `ιᴴ w`, the passages through the words, the slot action, every slot carrying
a leg value, and the memberships of the physical generators and of `w`. -/
theorem mergedMemberFrame_closure_of_state (w : MF.T → ℂ) (ties : MergedTies D MF slotOf ρ (MF.ιᴴ *ᵥ w))
    (hpass : ∀ (u : List (Fin D.letters)) y'' r r' y,
      L.complexEmbedding ((wordPassage (D.refPassage laws) u).c (y'', r) (r', y)) = (Wp u).pass (y'', r) (r', y))
    (hunit : ∀ u, (Wp u).CableUnitary) (hact : MergedActionTie D MF slotOf)
    (onto : ∀ j, ∃ u, u ∈ slotLegs D (MF.sortQ j) ∧ slotOf u = j)
    (memState : Mem .empty (.letter (.inl ⟨0, Fin.elim0⟩)) (slotStateCol D MF.sortP w))
    (mem : MergedStateMembers D MF slotOf ρ typed hslot Mem Wp) :
    PhysicalClosure (MMF).toPhysical laws (RecordCodeLegs.ofSlots D (le_refl _) laws) := by
  have unitVec := lineMemberFrame_unitVec D MF.merges MF.sortP MF.sortQ slotOf MF.ι MF.iso
    (fun c j h => MF.z_zero c j h) hslot typed Mem MF.frameUnit ties.unit mem.unit
  exact
  { unit := physHolds_unit_of_unitVec _ laws unitVec
    mul := mergedMemberFrame_mul D MF slotOf typed hslot Mem laws ties.mul mem.mul
    passage := fun u => mergedMemberFrame_passage D MF slotOf typed hslot Mem Wp laws hpass mem.passage u
    passageInv := fun u => mergedMemberFrame_passageInv D MF slotOf typed hslot Mem Wp laws hpass hunit
      mem.passageInv u
    coupon := fun k => (MMF).coupon_of_mem k (mem.coupon k)
    unitVec := unitVec
    rootVec := mergedMemberFrame_rootVec_of_state D laws MF slotOf typed hslot Mem ties.mul w ties.root memState
      mem.comul
    res := mergedMemberFrame_res_cups D laws MF slotOf typed hslot Mem ties.mul hact onto mem.res
    resRev := mergedMemberFrame_resRev_cups D laws MF slotOf typed hslot Mem ties.mul hact onto mem.resRev
    rd := fun a => mergedMemberFrame_rd D MF slotOf typed hslot Mem laws a (ρ a) (ties.reader a) (mem.rd a)
    mulAdj := mergedMemberFrame_mulAdj D MF slotOf typed hslot Mem laws ties.mul mem.mulAdj
    couponAdj := fun k => MemberFrame.couponAdj_of_mem D (MMF) k (mem.couponAdj k) }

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

/-- **The memberships of the physical generators with the root given by a frame state** (Section 13): the fields
of `SlotMembers` other than the frame lift of the root. -/
structure SlotStateMembers : Prop where
  unit : Mem .empty (.letter (.inl ⟨0, Fin.elim0⟩))
    (slotUnitCol D (Sigma.fst : F.Pt → D.sorts) (F.frameUnit sort))
  comul : Mem (.letter (.inl ⟨0, Fin.elim0⟩))
    (.tensor (.tensor (.letter (.inl ⟨0, Fin.elim0⟩)) (.letter (.inl ⟨0, Fin.elim0⟩))) .empty)
    (slotComulMat D (Sigma.fst : F.Pt → D.sorts) (F.frameMul sort))
  mul : ∀ {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts),
    Mem (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩))) (.letter (.inl ⟨p₁ + p₂, Fin.append τ₁ τ₂⟩))
      (slotMulPB D F τ₁ τ₂)
  passage : ∀ (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts),
    Mem (.tensor (.letter (.inl ⟨p, τ⟩)) ((MF).toPhysical.lettersWord w))
      (.tensor ((MF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))
      (slotPassPB D F R full slotOf P typed hslot Mem w τ)
  passageInv : ∀ (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts),
    Mem (.tensor ((MF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))
      (.tensor (.letter (.inl ⟨p, τ⟩)) ((MF).toPhysical.lettersWord w))
      (slotPassGen D F R full slotOf P typed hslot Mem w τ)ᴴ
  coupon : ∀ k : Fin D.signature.coupons,
    Mem ((MF).toPhysical.physWord (.word (D.signature.input k)) ())
      ((MF).toPhysical.physWord (.word (D.signature.output k)) ())
      (((MF).toPhysical.opening (.word (D.signature.output k)) ())ᴴ *
        (MF).toPhysical.withSpectators (s := .word (D.signature.input k)) (t := .word (D.signature.output k))
          (P := 0) (σ := Attach.sorts (MF).toPhysical (s := .word (D.signature.input k)) ())
          (σ' := Attach.sorts (MF).toPhysical (s := .word (D.signature.output k)) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
          (fun _ => (D.signatureMat k).map L.complexEmbedding) *
        (MF).toPhysical.opening (.word (D.signature.input k)) ())
  rd : ∀ (a : Fin D.letters) (t : Fin (D.readerSys a).w.length) {p : ℕ} (τ : Fin p → D.sorts),
    Mem (.tensor (.letter (.inl ⟨p, τ⟩)) ((MF).toPhysical.lettersWord [a]))
      (.tensor (.letter (.inl ⟨p + 1, Fin.snoc τ ((D.readerSys a).w.get t)⟩)) ((MF).toPhysical.lettersWord [a]))
      (mergedRdPBAt D (R.toMergedFrame full) slotOf typed hslot Mem ((D.readerSys a).w.get t) a (ρ a) τ)
  res : ∀ {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts),
    Mem (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (.tensor (.letter (.inl ⟨p₁ + D.slotWord.length, Fin.append τ₁ (resSorts D)⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (slotResCupPB D F (sort := sort) slotOf τ₁ τ₂)
  resRev : ∀ {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts),
    Mem (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
      (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨D.slotWord.length + p₂, Fin.append (resSorts D) τ₂⟩)))
      (slotResRevCupPB D F (sort := sort) slotOf τ₁ τ₂)
  mulAdj : ∀ {p : ℕ} (τ : Fin p → D.sorts),
    Mem (.letter (.inl ⟨0 + p, Fin.append Fin.elim0 τ⟩))
      (.tensor (.letter (.inl ⟨0, Fin.elim0⟩)) (.letter (.inl ⟨p, τ⟩)))
      (slotMulPB D F (Fin.elim0 : Fin 0 → D.sorts) τ)ᴴ
  couponAdj : ∀ k : Fin D.signature.coupons,
    Mem ((MF).toPhysical.physWord (.word (D.signature.output k)) ())
      ((MF).toPhysical.physWord (.word (D.signature.input k)) ())
      (((MF).toPhysical.opening (.word (D.signature.input k)) ())ᴴ *
        (MF).toPhysical.withSpectators (s := .word (D.signature.output k)) (t := .word (D.signature.input k))
          (P := 0) (σ := Attach.sorts (MF).toPhysical (s := .word (D.signature.output k)) ())
          (σ' := Attach.sorts (MF).toPhysical (s := .word (D.signature.input k)) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
          (fun _ => (D.adj (D.signatureMat k)).map L.complexEmbedding) *
        (MF).toPhysical.opening (.word (D.signature.output k)) ())

include pts in
/-- The memberships at a slot resolution with the root a frame state are those at its merged frame, with the passages
through the word carriers. -/
theorem SlotStateMembers.toMerged (mem : SlotStateMembers D F R full slotOf typed hslot Mem P ρ) :
    MergedStateMembers D (R.toMergedFrame full) slotOf ρ typed hslot Mem
      (fun w => R.carrierPassage full pts (wordCarrier D F P w)) where
  unit := mem.unit
  comul := mem.comul
  mul τ₁ τ₂ := slotMulPB_eq D F R full τ₁ τ₂ ▸ mem.mul τ₁ τ₂
  passage := fun w {_} τ => slotPassPB_eq D F R full slotOf P typed pts hslot Mem w τ ▸ mem.passage w τ
  passageInv := fun w {_} τ => slotPassGen_eq D F R full slotOf P typed pts hslot Mem w τ ▸ mem.passageInv w τ
  coupon := mem.coupon
  rd := mem.rd
  res τ₁ τ₂ := slotResCupPB_eq D F R full slotOf τ₁ τ₂ ▸ mem.res τ₁ τ₂
  resRev τ₁ τ₂ := slotResRevCupPB_eq D F R full slotOf τ₁ τ₂ ▸ mem.resRev τ₁ τ₂
  mulAdj τ := slotMulPB_eq D F R full (Fin.elim0 : Fin 0 → D.sorts) τ ▸ mem.mulAdj τ
  couponAdj := mem.couponAdj

include pts in
/-- **The physical closure at the member frame of a slot resolution, the root a compressed frame state**
(Section 13 and Lemma 15.19): from the ties with the root `ιᴴ w` and the memberships of the physical generators and
of `w`. -/
theorem resMemberFrame_closure_of_state (w : F.Tup sort → ℂ) (ties : SlotTies D F R full slotOf P ρ (R.ιᴴ *ᵥ w))
    (hact : SlotActionTie D F R slotOf) (onto : ∀ j, ∃ u, u ∈ slotLegs D (sort j) ∧ slotOf u = j)
    (memState : Mem .empty (.letter (.inl ⟨0, Fin.elim0⟩)) (slotStateCol D (Sigma.fst : F.Pt → D.sorts) w))
    (mem : SlotStateMembers D F R full slotOf typed hslot Mem P ρ) :
    PhysicalClosure (MF).toPhysical laws (RecordCodeLegs.ofSlots D (le_refl _) laws) :=
  mergedMemberFrame_closure_of_state D laws (R.toMergedFrame full) slotOf ρ typed hslot Mem
    (fun u => R.carrierPassage full pts (wordCarrier D F P u)) w
    (ties.toMerged D F R full slotOf P ρ (R.ιᴴ *ᵥ w)) (wordPassage_tie D F R P laws ties.passage)
    (fun u => R.carrierPassage_cableUnitary full pts (wordCarrier D F P u))
    ((slotActionTie_iff D F R slotOf full).1 hact) onto memState
    (mem.toMerged D F R full slotOf typed hslot Mem P pts ρ)

end Copy

end SymPlGH.Evaluation.Odd.Record
