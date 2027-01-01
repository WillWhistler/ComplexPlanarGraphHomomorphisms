module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotRdHolds
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPassageInvField
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResRevHolds
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResRevCup
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotRootLift
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPassTie
public import SymPlGH.Evaluation.Odd.Record.PhysicalUnitField
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotComulField

/-!
# The physical closure of the member frame of a merged frame

Section 13 and Lemma 15.19.

`mergedMemberFrame_closure`: the fields of `PhysicalClosure` at the member frame of a merged frame `MF`, for the
code legs on the slots, from
* the ties between the record datum and the merged frame (`MergedTies`): the unit and the product of the datum are
  the compressed frame unit and product, each of its readers is the product along its reader word of the line readers
  `Σ_c z_{c,j} ⊗ ρ_c` at the slots `j` of its legs, its root is `rC`;
* passages `Wp w` of the frame through the words: the passage of the datum through each word is the passage of the
  regular part through it, and the cable of each passage is unitary (from passages through the letters:
  `mergedMemberFrame_closure_ofLetters`, with the successive passages `MergedFrame.wordPassage`);
* the memberships of the physical generators (`MergedMembers`): the frame unit, the frame lift of the root and the
  frame coproduct, the product of two references with their blocks, the passages and their adjoints, the coupons,
  the coactions of the readers, the code cups of the labelled resolution and of its reversal, and the adjoints of
  the product and of the coupons;
* the slot action of the datum is the compressed slot action of the frame (`MergedActionTie`), and every slot of the
  frame carries a leg value.

`resMemberFrame_closure` is the case of a slot resolution: its merged frame, the passages through the word carriers
(`SlotTies.toMerged`, `SlotMembers.toMerged`, the word tie `wordPassage_tie`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} (D : RecordDatum L) (laws : D.Laws)

section Merged

variable {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (ρ : ∀ a : Fin D.letters, MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
  (rC : Fin D.rdim → ℂ)

/-- **The ties of a record datum with a merged frame** (Theorem 13.16 and Lemma 13.19): the unit, the product and the
readers of the datum are the compressed frame unit, the compressed frame product and the products along the reader words
of the line readers `Σ_c z_{c,j} ⊗ ρ_c` at the slots `j` of the legs, and the root of the datum is `rC`. -/
structure MergedTies : Prop where
  unit : ∀ r, L.complexEmbedding (D.unit r) = (MF.ιᴴ *ᵥ MF.frameUnit) r
  mul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂)
  reader : ∀ (a : Fin D.letters) (i : Fin (D.readerCount a)) (k' : D.Reg) (y' : WordIdx D.letterDim [a])
    (k : D.Reg) (y : WordIdx D.letterDim [a]), L.complexEmbedding (D.wordReader a i (k', y') (k, y)) =
      legProdS (M := Matrix (D.Reg × WordIdx D.letterDim [a]) (D.Reg × WordIdx D.letterDim [a]) ℂ)
        (fun s j => mergedLineRd D MF slotOf a (ρ a) s j) (D.readerSys a).w ((D.readerSys a).legs i) (k', y') (k, y)
  root : ∀ i, L.complexEmbedding (D.root i) = rC i

variable (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)
  (Wp : ∀ w : List (Fin D.letters), MF.Passage (WordIdx D.letterDim w))

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

/-- **The memberships of the physical generators** of the closure at the member frame of a merged frame (Section 13):
the frame unit, the frame lift of the root, the frame coproduct, the product of references with blocks, the passages
through words and their adjoints, the coupons, the coactions of the readers, the compressions of the labelled resolution
and of the labelled reversed resolution, and the adjoints of the product and of the coupons. -/
structure MergedMembers : Prop where
  unit : Mem .empty (.letter (.inl ⟨0, Fin.elim0⟩)) (slotUnitCol D MF.sortP MF.frameUnit)
  root : Mem .empty (.letter (.inl ⟨0, Fin.elim0⟩)) (slotStateCol D MF.sortP (MF.ι *ᵥ rC))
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
  (rC : Fin D.rdim → ℂ)

/-- **The ties of a record datum with a slot resolution** (Theorem 13.16 and Lemma 13.19): the unit, the product, the
passages through the letters and the readers of the datum are the compressed frame unit, frame product, passages through
the carriers `P a` and the products of the line readers `Σ_c z_{c,j} ⊗ ρ_c` along the reader words, and the root of the
datum is `rC`. -/
structure SlotTies : Prop where
  unit : ∀ r, L.complexEmbedding (D.unit r) = (R.ιᴴ *ᵥ F.frameUnit sort) r
  mul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = F.compMulOf sort R.ι r (r₁, r₂)
  passage : ∀ (a : Fin D.letters) y'' r r' y,
    L.complexEmbedding (D.passage a (y'', r) (r', y)) = F.compPass (P a) sort R.ι (y'', r) (r', y)
  reader : ∀ (a : Fin D.letters) (i : Fin (D.readerCount a)) (k' : D.Reg) (y' : WordIdx D.letterDim [a])
    (k : D.Reg) (y : WordIdx D.letterDim [a]), L.complexEmbedding (D.wordReader a i (k', y') (k, y)) =
      legProdS (M := Matrix (D.Reg × WordIdx D.letterDim [a]) (D.Reg × WordIdx D.letterDim [a]) ℂ)
        (fun s j => mergedLineRd D (R.toMergedFrame full) slotOf a (ρ a) s j) (D.readerSys a).w
        ((D.readerSys a).legs i) (k', y') (k, y)
  root : ∀ i, L.complexEmbedding (D.root i) = rC i

/-- The ties with a slot resolution are the ties with its merged frame. -/
theorem SlotTies.toMerged (ties : SlotTies D F R full slotOf P ρ rC) :
    MergedTies D (R.toMergedFrame full) slotOf ρ rC where
  unit := ties.unit
  mul := ties.mul
  reader := ties.reader
  root := ties.root

local notation "MF" => resMemberFrame D F R full slotOf typed hslot Mem

/-- **The memberships of the physical generators** of the closure at the resolution member frame (Section 13): the frame
unit, the frame lift of the root, the frame coproduct, the product of references with blocks, the passages through words
and their adjoints, the coupons, the coactions of the readers, the compressions of the labelled resolution and of the
labelled reversed resolution, and the adjoints of the product and of the coupons. -/
structure SlotMembers : Prop where
  unit : Mem .empty (.letter (.inl ⟨0, Fin.elim0⟩))
    (slotUnitCol D (Sigma.fst : F.Pt → D.sorts) (F.frameUnit sort))
  root : Mem .empty (.letter (.inl ⟨0, Fin.elim0⟩)) (slotStateCol D (Sigma.fst : F.Pt → D.sorts) (R.ι *ᵥ rC))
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
/-- The memberships at a slot resolution are the memberships at its merged frame, with the passages through the
word carriers. -/
theorem SlotMembers.toMerged (mem : SlotMembers D F R full slotOf typed hslot Mem P ρ rC) :
    MergedMembers D (R.toMergedFrame full) slotOf ρ rC typed hslot Mem
      (fun w => R.carrierPassage full pts (wordCarrier D F P w)) where
  unit := mem.unit
  root := mem.root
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

end Copy

end SymPlGH.Evaluation.Odd.Record
