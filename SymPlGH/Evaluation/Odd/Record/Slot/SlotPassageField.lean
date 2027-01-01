module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMulField
public import SymPlGH.Evaluation.Frames.SlotLetterPassage
public import SymPlGH.Evaluation.Frames.CarrierTensor
public import SymPlGH.Evaluation.Frames.CarrierUnit

/-!
# The passage of a reference with its block through a word, in the member frame of a merged frame

Lemma 13.19 (the passage of a reference with its block through a word is the cable passage together with
the passages of the leg lines through the same letters; moving `γ_i(d)` from the left to the right of
`Y` by `c_Y` equals passing `d` through `Y` and merging it into that same slot there), Lemma 15.19.

For a passage `Pw` of a merged frame `MF` through a carrier (`MergedFrame.Passage`), the passage of a reference with
a block of lines through the carrier is the physical map `mergedPassMat`: the lines pass the carrier, the last line
first, then the frame (`Passage.cable`). Its opening is the passage `Pw.pass` applied to the opening
(`mergedTBO_passage`). For passages `Wp w` through the words of letters, the field `passage` of `PhysicalClosure`
holds (`mergedMemberFrame_passage`), given that these maps are members and that the passages of the datum through
the words are the passages `Wp w`.

For a slot resolution the letters carry carriers `P a` of the code family and a word carries their tensor product
(`wordCarrier`); the passages are those through the carriers (`SlotResolution.carrierPassage`), whose cables are
`letterCable` (`slotPassMat_eq`), and `slotTBO_passage`, `slotPassPB_factor`, `slotMemberFrame_passage` are the
instances.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily PhysicalFrame SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Chains (basisCol)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} (D : RecordDatum L)

namespace MemberFrame

variable {D} {q : ℕ} (MF : MemberFrame D q)

/-- The physical coordinates of a word of letters of a member frame are the coordinates of the word. -/
def wordIdxEquiv : (w : List (Fin D.letters)) →
    Index MF.dim (MF.toPhysical.lettersWord w) ≃ WordIdx D.letterDim w
  | [] => Equiv.refl Unit
  | _ :: w => (Equiv.refl _).prodCongr (wordIdxEquiv w)

/-- The chart of a word of letters of a member frame is the identification of coordinates. -/
theorem lettersChart_apply : ∀ (w : List (Fin D.letters)) (x : WordIdx D.letterDim w)
    (z : Index MF.dim (MF.toPhysical.lettersWord w)),
    MF.toPhysical.lettersChart w x z = if MF.wordIdxEquiv w z = x then 1 else 0
  | [], x, z => by
    simp only [show MF.wordIdxEquiv [] z = x from Subsingleton.elim _ _, ite_true]
    rfl
  | a :: w, x, z => by
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨(z₁ : Fin (D.letterDim a)), z₂⟩ := z
    have e : MF.wordIdxEquiv (a :: w) (z₁, z₂) = (z₁, MF.wordIdxEquiv w z₂) := rfl
    show (1 : Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ) x₁ z₁ *
        MF.toPhysical.lettersChart w x₂ z₂ = _
    rw [lettersChart_apply w x₂ z₂, Matrix.one_apply, e]
    by_cases h₁ : x₁ = z₁ <;> by_cases h₂ : MF.wordIdxEquiv w z₂ = x₂
    · simp [h₁, h₂]
    · simp only [h₁, h₂, ite_true, ite_false, mul_zero, Prod.mk.injEq, true_and]
    · simp [h₁, h₂, Ne.symm h₁]
    · simp [h₁, Ne.symm h₁]

end MemberFrame

section Merged

variable {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The passage of a reference with its block through a carrier** on physical coordinates: the lines pass the
carrier, the last line first, then the frame. -/
def mergedPassMat (Pw : MF.Passage Y) {p : ℕ} (τ : Fin p → D.sorts) :
    Matrix (Y × SlotPB D MF.sortP (T := MF.T) τ) (SlotPB D MF.sortP (T := MF.T) τ × Y) ℂ :=
  Matrix.of fun a b => Pw.cable p a.1 a.2.1 a.2.2.1 b.1.1 b.1.2.1 b.2

variable (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s)

include typed in
/-- **The opening of the passage is the compressed passage applied to the opening.** -/
theorem mergedTBO_passage (Pw : MF.Passage Y) {p : ℕ} (τ : Fin p → D.sorts) (r : D.Reg)
    (v : TypedLegs (slotLegs D) τ) (y'' : Y)
    (b : SlotPB D MF.sortP (T := MF.T) τ) (y : Y) :
    ∑ a : SlotPB D MF.sortP (T := MF.T) τ,
        lineTBO D MF.merges MF.sortP slotOf MF.ι τ (r, v) a * mergedPassMat D MF Pw τ (y'', a) (b, y) =
      ∑ r', Pw.pass (y'', r) (r', y) *
        lineTBO D MF.merges MF.sortP slotOf MF.ι τ (r', v) b := by
  obtain ⟨t, x⟩ := b
  have hR := congrFun (congrFun (Pw.lineProd_pass x.1 (legSlots D slotOf τ v) t y) (y'', r)) ()
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply, basisCol, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hR
  rw [Finset.sum_eq_single y'' (fun y₁ _ h => Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun t₃ _ => by
    rw [ite_eq_right_iff]; exact fun e => absurd e.symm h) (by simp)] at hR
  simp only [ite_true] at hR
  have hvan : ∀ y : Fin p → MF.P, ¬ (∀ l, MF.sortP (y l) = τ l) →
      MF.merges.lineProd y (legSlots D slotOf τ v) = 0 := by
    intro y hy
    refine LineMerges.lineProd_eq_zero_of_untyped _ MF.sortP MF.sortQ (fun c j h => MF.z_zero c j h) y _
      fun h => hy fun l => ?_
    rw [h l]
    exact typed _ _ (v.2 l)
  simp only [mergedTBO_eq_frameCol D MF slotOf]
  simp only [Matrix.mul_apply] at hR ⊢
  rw [hR, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₃ _ => ?_
  rw [← sum_subtype_of_vanish (fun z : Fin p → MF.P => ∀ l, MF.sortP (z l) = τ l)
    (fun z => Pw.cable p y'' t₃ z t x.1 y *
      ∑ j, MF.merges.lineProd z (legSlots D slotOf τ v) r j * MF.frameCol t₃ j ())
    (fun z hz => by simp [hvan z hz])]
  exact Finset.sum_congr rfl fun z _ => by simp only [mergedPassMat, Matrix.of_apply]; ring

variable (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)
  (Wp : ∀ w : List (Fin D.letters), MF.Passage (WordIdx D.letterDim w))

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

/-- The passage of a reference with its block through a word, on the numbered physical coordinates. -/
abbrev mergedPassPB (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts) :
    Matrix (Index (MMF).dim ((MMF).toPhysical.lettersWord w) ×
        Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ)))
      (Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ)) ×
        Index (MMF).dim ((MMF).toPhysical.lettersWord w)) ℂ :=
  Matrix.of fun a b => mergedPassMat D MF (Wp w) τ ((MMF).wordIdxEquiv w a.1, slotPB D MF.sortP τ a.2)
    (slotPB D MF.sortP τ b.1, (MMF).wordIdxEquiv w b.2)

/-- The passage of a reference with its block through a word, as a map between the physical words. -/
def mergedPassGen (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts) :
    Mat (MMF).dim ((MMF).toPhysical.physWord (.prod .ref (.word w)) (⟨p, τ⟩, ()))
      ((MMF).toPhysical.physWord (.prod (.word w) .ref) ((), ⟨p, τ⟩)) :=
  mergedPassPB D MF slotOf typed hslot Mem Wp w τ

/-- **The opening of the physical passage through a word** is the passage of the datum applied to the
opening of the source. -/
theorem mergedPassPB_factor (laws : D.Laws)
    (hpass : ∀ (w : List (Fin D.letters)) y'' r r' y,
      L.complexEmbedding ((wordPassage (D.refPassage laws) w).c (y'', r) (r', y)) =
        (Wp w).pass (y'', r) (r', y))
    (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts) :
    (MMF).toPhysical.opening (.prod (.word w) .ref) ((), ⟨p, τ⟩) *
        mergedPassGen D MF slotOf typed hslot Mem Wp w τ =
      (MMF).toPhysical.withSpectators (s := .prod .ref (.word w)) (t := .prod (.word w) .ref) (P := 0)
        (σ := Attach.sorts (MMF).toPhysical (s := .prod .ref (.word w)) (⟨p, τ⟩, ()))
        (σ' := Attach.sorts (MMF).toPhysical (s := .prod (.word w) .ref) ((), ⟨p, τ⟩))
        (finCongr ((Nat.add_comm 0 p).trans (Nat.zero_add _).symm))
        (fun _ => (wordPassage (D.refPassage laws) w).c.map L.complexEmbedding) *
        (MMF).toPhysical.opening (.prod .ref (.word w)) (⟨p, τ⟩, ()) := by
  have hb : 0 + p = p + 0 := Nat.add_comm 0 p
  refine Matrix.ext fun ⟨⟨y'', r⟩, wt⟩ ⟨(i : Fin (Fintype.card (SlotPB D MF.sortP
    (T := MF.T) τ))), (y : Index (MMF).dim ((MMF).toPhysical.lettersWord w))⟩ => ?_
  change ∑ z : Index (MMF).dim ((MMF).toPhysical.lettersWord w) ×
      Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ)),
      ((MMF).toPhysical.lettersChart w y'' z.1 *
        lineBlockOpen D MF.merges MF.sortP slotOf MF.ι τ (r, TypedLegs.right wt) z.2) *
        mergedPassPB D MF slotOf typed hslot Mem Wp w τ z (i, y) =
    ∑ x : (D.Reg × WordIdx D.letterDim w) × TypedLegs (slotLegs D) (Fin.append τ (Fin.elim0 : Fin 0 → D.sorts)),
      (if (fun j => wt.1 ((finCongr (hb.trans (Nat.zero_add _).symm)).symm (Fin.natAdd 0 j))) = x.2.1 then
        L.complexEmbedding ((wordPassage (D.refPassage laws) w).c (y'', r) x.1) else 0) *
      (lineBlockOpen D MF.merges MF.sortP slotOf MF.ι τ (x.1.1, TypedLegs.left x.2) i *
        (MMF).toPhysical.lettersChart w x.1.2 y)
  set E := (MMF).wordIdxEquiv w with hE
  -- the left side: one word coordinate, then the passage of the opening
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (E.symm y'') (fun z₁ _ hz => Finset.sum_eq_zero fun z₂ _ => by
      rw [MemberFrame.lettersChart_apply]
      have : ¬ E z₁ = y'' := fun h => hz (by rw [← h, Equiv.symm_apply_apply])
      simp [← hE, this]) (by simp)]
  simp only [MemberFrame.lettersChart_apply, ← hE, Equiv.apply_symm_apply, ite_true, one_mul, mergedPassPB,
    Matrix.of_apply]
  have hL : ∀ z₂ : Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ)),
      lineBlockOpen D MF.merges MF.sortP slotOf MF.ι τ (r, TypedLegs.right wt) z₂ =
        lineTBO D MF.merges MF.sortP slotOf MF.ι τ (r, TypedLegs.right wt)
          (slotPB D MF.sortP τ z₂) := fun _ => rfl
  simp only [hL]
  rw [(slotPB D MF.sortP τ).sum_comp (fun a =>
      lineTBO D MF.merges MF.sortP slotOf MF.ι τ (r, TypedLegs.right wt) a *
        mergedPassMat D MF (Wp w) τ (y'', a) (slotPB D MF.sortP τ i, E y)),
    mergedTBO_passage D MF slotOf typed]
  -- the right side: the legs and the word coordinate are fixed
  have hsort : ∀ j : Fin (p + 0), Fin.append τ (Fin.elim0 : Fin 0 → D.sorts) j =
      Fin.append (Fin.elim0 : Fin 0 → D.sorts) τ ((finCongr (hb.trans (Nat.zero_add _).symm)).symm
        (Fin.natAdd 0 j)) := fun j => by
    rw [Fin.elim0_append, Fin.append_elim0]
    exact congrArg τ (Fin.ext (by simp))
  let ws : TypedLegs (slotLegs D) (Fin.append τ (Fin.elim0 : Fin 0 → D.sorts)) :=
    ⟨fun j => wt.1 ((finCongr (hb.trans (Nat.zero_add _).symm)).symm (Fin.natAdd 0 j)), fun j => by
      rw [hsort j]; exact wt.2 _⟩
  have hws : TypedLegs.left ws = TypedLegs.right wt := Subtype.ext (funext fun j =>
    congrArg wt.1 (Fin.ext (by simp)))
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single ws (fun ws' _ h => Finset.sum_eq_zero fun x _ => by
      split_ifs with hc <;> first | exact absurd (Subtype.ext hc).symm h | simp) (by simp)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [Finset.sum_eq_single (E y) (fun u _ hu => by
      rw [ite_eq_left rfl]
      have : ¬ E y = u := fun h => hu h.symm
      simp [this]) (by simp)]
  rw [ite_eq_left rfl, hws, hpass]
  simp only [ite_true, mul_one]
  rfl

/-- **The passage of a reference with its block through a word** (the field `passage` of
`PhysicalClosure`, Lemma 13.19): the lines and then the frame pass the letters, when these maps are members
and the passages of the datum are the compressed passages through the word carriers. -/
theorem mergedMemberFrame_passage (laws : D.Laws)
    (hpass : ∀ (w : List (Fin D.letters)) y'' r r' y,
      L.complexEmbedding ((wordPassage (D.refPassage laws) w).c (y'', r) (r', y)) =
        (Wp w).pass (y'', r) (r', y))
    (mem : ∀ (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts),
      Mem (.tensor (.letter (.inl ⟨p, τ⟩)) ((MMF).toPhysical.lettersWord w))
        (.tensor ((MMF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))
        (mergedPassPB D MF slotOf typed hslot Mem Wp w τ))
    (w : List (Fin D.letters)) :
    PhysHolds (MMF).toPhysical (m := 0) (s := .prod .ref (.word w)) (t := .prod (.word w) .ref)
      fun _ => (wordPassage (D.refPassage laws) w).c := by
  refine (MMF).physHolds_const_of_mem fun a => ?_
  obtain ⟨⟨p, τ⟩, ⟨⟩⟩ := a
  have hb : 0 + p = p + 0 := Nat.add_comm 0 p
  refine ⟨((), ⟨p, τ⟩), hb, mergedPassPB D MF slotOf typed hslot Mem Wp w τ, 1, mem w τ, one_ne_zero,
    fun i => ?_, ?_⟩
  · change Fin.append Fin.elim0 τ i = Fin.append τ Fin.elim0 (Fin.cast hb i)
    rw [Fin.elim0_append, Fin.append_elim0]
    exact congrArg τ (Fin.ext (by simp))
  rw [one_smul]
  exact mergedPassPB_factor D MF slotOf typed hslot Mem Wp laws hpass w τ

end Merged

section Copy

variable (F : CodeFamily D.sorts) {n : ℕ} {sort : Fin (n + 2) → D.sorts} (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (P : ∀ a : Fin D.letters, F.Carrier (Fin (D.letterDim a)))

/-- **The carrier of a word of letters**: the tensor product of the carriers of its letters. -/
def wordCarrier : (w : List (Fin D.letters)) → F.Carrier (WordIdx D.letterDim w)
  | [] => CodeFamily.Carrier.unitC F
  | a :: w => (P a).tensor (wordCarrier w)

local notation "S" => R.slotReaders full

/-- **The passage of a reference with its block through a word** on physical coordinates: the lines pass
the word, the last line first, then the frame. -/
def slotPassMat (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts) :
    Matrix (WordIdx D.letterDim w × SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ)
      (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ × WordIdx D.letterDim w) ℂ :=
  Matrix.of fun a b => letterCable sort (wordCarrier D F P w) p a.1 a.2.1 a.2.2.1 b.1.1 b.1.2.1 b.2

variable (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s) (pts : ∀ s, F.X s)

/-- The passage through a word carrier is the passage of the merged frame through the carrier. -/
theorem slotPassMat_eq (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts) :
    slotPassMat D F P w τ =
      mergedPassMat D (R.toMergedFrame full) (R.carrierPassage full pts (wordCarrier D F P w)) τ := by
  ext a b
  simp only [slotPassMat, mergedPassMat, Matrix.of_apply, R.carrierPassage_cable full pts]
  rfl

variable (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X' Y' → Prop)

local notation "MF" => resMemberFrame D F R full slotOf typed hslot Mem

/-- The passage of a reference with its block through a word, on the numbered physical coordinates. -/
abbrev slotPassPB (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts) :
    Matrix (Index (MF).dim ((MF).toPhysical.lettersWord w) ×
        Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ)))
      (Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ)) ×
        Index (MF).dim ((MF).toPhysical.lettersWord w)) ℂ :=
  Matrix.of fun a b => slotPassMat D F P w τ ((MF).wordIdxEquiv w a.1, slotPB D (Sigma.fst : F.Pt → D.sorts) τ a.2)
    (slotPB D (Sigma.fst : F.Pt → D.sorts) τ b.1, (MF).wordIdxEquiv w b.2)

/-- The passage of a reference with its block through a word, as a map between the physical words. -/
def slotPassGen (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts) :
    Mat (MF).dim ((MF).toPhysical.physWord (.prod .ref (.word w)) (⟨p, τ⟩, ()))
      ((MF).toPhysical.physWord (.prod (.word w) .ref) ((), ⟨p, τ⟩)) :=
  slotPassPB D F R full slotOf P typed hslot Mem w τ

/-- The slot passage block matrix is the merged passage block matrix of the word carrier. -/
theorem slotPassPB_eq (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts) :
    slotPassPB D F R full slotOf P typed hslot Mem w τ =
      mergedPassPB D (R.toMergedFrame full) slotOf typed hslot Mem
        (fun w => R.carrierPassage full pts (wordCarrier D F P w)) w τ := by
  show Matrix.of _ = Matrix.of _
  rw [slotPassMat_eq D F R full P pts w τ]
  rfl

/-- The slot passage generator is the merged passage generator of the word carrier. -/
theorem slotPassGen_eq (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts) :
    slotPassGen D F R full slotOf P typed hslot Mem w τ =
      mergedPassGen D (R.toMergedFrame full) slotOf typed hslot Mem
        (fun w => R.carrierPassage full pts (wordCarrier D F P w)) w τ :=
  slotPassPB_eq D F R full slotOf P typed pts hslot Mem w τ

end Copy

end SymPlGH.Evaluation.Odd.Record
