module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLegOps
public import SymPlGH.Evaluation.Frames.SlotCablePassage
public import SymPlGH.Evaluation.Frames.MergedFrameCopy

/-!
# The product of two references with their blocks in the member frame of a merged frame

Theorem 13.16 (on the full frame the product is taken slotwise, the symmetries interleaving the
factors; the frame product of two references with their blocks, the first block passing the second
reference by code crossings), Lemma 13.19 (opened points), Lemma 15.19.

The member frame of a merged frame `MF` (`mergedMemberFrame`) is opened by its line merges (the merges of the code
lines into the places, compressed by `ι`). The product of two references with blocks of sorts `τ₁`, `τ₂` is the
physical map `mergedMulMat`: the lines of the first block pass the frame of the second reference (`MF.cablePass`),
then the frames are multiplied (`frameMul`), the blocks concatenated. Its opening is the compressed product of the
openings (`mergedTBO_mul`), so the field `mul` of `PhysicalClosure` holds (`mergedMemberFrame_mul`), given that these
maps are members and that the product of the datum is the compressed frame product.

For a slot resolution `R` of a full code family the member frame opened by its slot readers (`resMemberFrame`) is
the member frame of `R.toMergedFrame full` (`resMemberFrame_eq`, by `rfl`), and `slotMulMat`, `slotMulPB`,
`slotTBO_mul`, `slotMulPB_factor`, `slotMemberFrame_mul` are the instances (`slotMulMat_eq`: the cable of the merged
frame is `cablePass'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.LineMerges

variable {k : ℕ} {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] (S : LineMerges k P Q)

/-- **The merges of concatenated blocks of lines**: the lines of the first block are merged first. -/
theorem lineProd_append {p₁ : ℕ} (x₁ : Fin p₁ → P) (j₁ : Fin p₁ → Q) :
    ∀ {p₂ : ℕ} (x₂ : Fin p₂ → P) (j₂ : Fin p₂ → Q),
      S.lineProd (Fin.append x₁ x₂) (Fin.append j₁ j₂) = S.lineProd x₂ j₂ * S.lineProd x₁ j₁
  | 0, x₂, j₂ => by
    rw [S.lineProd_zero x₂ j₂, Matrix.one_mul]
    congr 1 <;> funext i <;> simp [Fin.append_right_nil]
  | p₂ + 1, x₂, j₂ => by
    have hl : ∀ {α : Type} (u : Fin p₁ → α) (v : Fin (p₂ + 1) → α),
        Fin.append (m := p₁) (n := p₂ + 1) u v (Fin.last (p₁ + p₂)) = v (Fin.last p₂) := fun u v => by
      rw [show Fin.last (p₁ + p₂) = Fin.natAdd p₁ (Fin.last p₂) from Fin.ext rfl, Fin.append_right]
    have hi : ∀ {α : Type} (u : Fin p₁ → α) (v : Fin (p₂ + 1) → α),
        Fin.init (n := p₁ + p₂) (Fin.append (m := p₁) (n := p₂ + 1) u v) = Fin.append u (Fin.init v) :=
      fun u v => by
      rw [← Fin.snoc_init_self v, Fin.append_snoc, Fin.init_snoc, Fin.init_snoc]
    rw [S.lineProd_snoc (p := p₁ + p₂) (Fin.append (m := p₁) (n := p₂ + 1) x₁ x₂), hl, hl, hi, hi,
      lineProd_append x₁ j₁ (Fin.init x₂) (Fin.init j₂), S.lineProd_snoc x₂, Matrix.mul_assoc]

end SymPlGH.Evaluation.Frames.LineMerges

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily PhysicalFrame SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} (D : RecordDatum L)

/-- The leg slots of an appended sort list are those of the two parts. -/
theorem legSlots_append {Q : Type} (slotOf : Fin D.slotWidth → Q) {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts)
    (τ₂ : Fin p₂ → D.sorts) (w : TypedLegs (slotLegs D) (Fin.append τ₁ τ₂)) :
    legSlots D slotOf (Fin.append τ₁ τ₂) w =
      Fin.append (legSlots D slotOf τ₁ (TypedLegs.left w)) (legSlots D slotOf τ₂ (TypedLegs.right w)) := by
  funext l
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

/-- A sum over a subtype equals the full sum when the summand vanishes off it. -/
theorem sum_subtype_of_vanish {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (g : α → ℂ)
    (h : ∀ y, ¬ p y → g y = 0) : ∑ x : {y // p y}, g x.1 = ∑ y, g y := by
  have h0 : ∑ x : {y // ¬ p y}, g x.1 = 0 := Finset.sum_eq_zero fun x _ => h x.1 x.2
  rw [← Fintype.sum_subtype_add_sum_subtype p g, h0, add_zero]

section Merged

variable {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)

/-- **The product of two references with their blocks** on physical coordinates: the lines of the first
block pass the frame of the second reference, the frames are multiplied, the blocks concatenated. -/
def mergedMulMat {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (SlotPB D MF.sortP (T := MF.T) (Fin.append τ₁ τ₂))
      (SlotPB D MF.sortP (T := MF.T) τ₁ × SlotPB D MF.sortP (T := MF.T) τ₂) ℂ :=
  Matrix.of fun a b => if (fun i => a.2.1 (Fin.natAdd p₁ i)) = b.2.2.1 then
    ∑ t₂', MF.frameMul a.1 (b.1.1, t₂') *
      MF.cablePass p₁ (fun i => a.2.1 (Fin.castAdd p₂ i)) t₂' b.1.2.1 b.2.1 else 0

/-- The merged block opening entries are the line products times the frame columns. -/
theorem mergedTBO_eq_frameCol {p : ℕ} (τ : Fin p → D.sorts) (r : D.Reg) (v : TypedLegs (slotLegs D) τ)
    (t : MF.T) (x : TypedPoints D MF.sortP τ) :
    lineTBO D MF.merges MF.sortP slotOf MF.ι τ (r, v) (t, x) =
      (MF.merges.lineProd x.1 (legSlots D slotOf τ v) * MF.frameCol t) r () := by
  rw [lineTBO_apply, Matrix.mul_apply, Matrix.mul_apply]
  rfl

variable (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s)

include typed in
/-- **The opening of the product is the compressed product of the openings.** -/
theorem mergedTBO_mul (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂))
    {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) (r : D.Reg)
    (w : TypedLegs (slotLegs D) (Fin.append τ₁ τ₂)) (b₁ : SlotPB D MF.sortP (T := MF.T) τ₁)
    (b₂ : SlotPB D MF.sortP (T := MF.T) τ₂) :
    ∑ a, lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.append τ₁ τ₂) (r, w) a *
        mergedMulMat D MF τ₁ τ₂ a (b₁, b₂) =
      ∑ r₁, ∑ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) *
        (lineTBO D MF.merges MF.sortP slotOf MF.ι τ₁ (r₁, TypedLegs.left w) b₁ *
          lineTBO D MF.merges MF.sortP slotOf MF.ι τ₂ (r₂, TypedLegs.right w) b₂) := by
  obtain ⟨t₁, x₁⟩ := b₁
  obtain ⟨t₂, x₂⟩ := b₂
  -- the right side: the compressed product of the two openings
  have hR : ∑ r₁, ∑ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) *
        (lineTBO D MF.merges MF.sortP slotOf MF.ι τ₁ (r₁, TypedLegs.left w) (t₁, x₁) *
          lineTBO D MF.merges MF.sortP slotOf MF.ι τ₂ (r₂, TypedLegs.right w) (t₂, x₂)) =
      (MF.Fr.mul * columnTensor
        (MF.merges.lineProd x₁.1 (legSlots D slotOf τ₁ (TypedLegs.left w)) * MF.frameCol t₁)
        (MF.merges.lineProd x₂.1 (legSlots D slotOf τ₂ (TypedLegs.right w)) * MF.frameCol t₂)) r () := by
    simp only [mergedTBO_eq_frameCol, hmul, Matrix.mul_apply (M := MF.Fr.mul), columnTensor_apply,
      Fintype.sum_prod_type]
  rw [hR, MF.mul_lineProd_right, MF.lineProd_pass]
  simp only [MF.mul_frameCol_frameCol, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  -- the left side: a sum over all lines, the lines of the second block fixed
  have hjs := legSlots_append D slotOf τ₁ τ₂ w
  have hvan : ∀ y : Fin (p₁ + p₂) → MF.P, ¬ (∀ l, MF.sortP (y l) = Fin.append τ₁ τ₂ l) →
      MF.merges.lineProd y (legSlots D slotOf (Fin.append τ₁ τ₂) w) = 0 := by
    intro y hy
    refine LineMerges.lineProd_eq_zero_of_untyped _ MF.sortP MF.sortQ (fun c j h => MF.z_zero c j h) y _
      fun h => hy fun l => ?_
    rw [h l]
    exact typed _ _ (w.2 l)
  rw [Fintype.sum_prod_type]
  simp only [mergedTBO_eq_frameCol, mergedMulMat, Matrix.of_apply]
  have hsum : ∀ t : MF.T, ∑ x : TypedPoints D MF.sortP (Fin.append τ₁ τ₂),
      (MF.merges.lineProd x.1 (legSlots D slotOf (Fin.append τ₁ τ₂) w) * MF.frameCol t) r () *
        (if (fun i => x.1 (Fin.natAdd p₁ i)) = x₂.1 then ∑ t₂', MF.frameMul t (t₁, t₂') *
          MF.cablePass p₁ (fun i => x.1 (Fin.castAdd p₂ i)) t₂' x₁.1 t₂ else 0) =
      ∑ y₁ : Fin p₁ → MF.P, (MF.merges.lineProd x₂.1 (legSlots D slotOf τ₂ (TypedLegs.right w)) *
        (MF.merges.lineProd y₁ (legSlots D slotOf τ₁ (TypedLegs.left w)) * MF.frameCol t)) r () *
          ∑ t₂', MF.frameMul t (t₁, t₂') * MF.cablePass p₁ y₁ t₂' x₁.1 t₂ := by
    intro t
    rw [sum_subtype_of_vanish (fun y : Fin (p₁ + p₂) → MF.P => ∀ l, MF.sortP (y l) = Fin.append τ₁ τ₂ l)
      (fun y => (MF.merges.lineProd y (legSlots D slotOf (Fin.append τ₁ τ₂) w) * MF.frameCol t) r () *
        (if (fun i => y (Fin.natAdd p₁ i)) = x₂.1 then ∑ t₂', MF.frameMul t (t₁, t₂') *
          MF.cablePass p₁ (fun i => y (Fin.castAdd p₂ i)) t₂' x₁.1 t₂ else 0))
      (fun y hy => by rw [hvan y hy, Matrix.zero_mul, Matrix.zero_apply, zero_mul])]
    rw [← (Fin.appendEquiv p₁ p₂).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    have hap : ∀ y₂ : Fin p₂ → MF.P, (Fin.appendEquiv p₁ p₂) (y₁, y₂) = Fin.append y₁ y₂ :=
      fun y₂ => funext fun a => Fin.appendEquiv_apply p₁ p₂ (y₁, y₂) a
    simp only [hap]
    rw [Finset.sum_eq_single x₂.1 (fun y₂ _ hy₂ => by
      simp only [Fin.append_right]
      simp [hy₂]) (by simp)]
    simp only [Fin.append_right, Fin.append_left, ite_true, hjs]
    rw [LineMerges.lineProd_append, Matrix.mul_assoc]
  simp only [hsum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t₂' _ => Finset.sum_congr rfl fun t _ => by ring

/-- The product of two references with their blocks, on the numbered physical coordinates. -/
abbrev mergedMulPB {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) (Fin.append τ₁ τ₂))))
      (Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₁)) ×
        Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₂))) ℂ :=
  (mergedMulMat D MF τ₁ τ₂).submatrix (slotPB D MF.sortP (Fin.append τ₁ τ₂))
    (Prod.map (slotPB D MF.sortP τ₁) (slotPB D MF.sortP τ₂))

variable (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)

/-- **The member frame of a merged frame**: the code legs on the slots, the blocks opened by the line merges of the
frame into the places of their legs, the members given by `Mem`. -/
abbrev mergedMemberFrame : MemberFrame D D.slotWidth :=
  lineMemberFrame D MF.merges MF.sortP MF.sortQ slotOf MF.ι MF.iso (fun c j h => MF.z_zero c j h) hslot typed Mem

/-- **The opened product of two references is the product of the datum read on the opened source** (Theorem 13.16):
the opening of the target times the physical product is the product of the datum next to the spectators times the
opening of the source. -/
theorem mergedMulPB_factor (laws : D.Laws)
    (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂))
    {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    (mergedMemberFrame D MF slotOf typed hslot Mem).toPhysical.opening .ref
        (⟨p₁ + p₂, Fin.append τ₁ τ₂⟩ : (mergedMemberFrame D MF slotOf typed hslot Mem).toPhysical.Attach .ref) *
      (show Matrix (Index (mergedMemberFrame D MF slotOf typed hslot Mem).toPhysical.B.dim
          ((mergedMemberFrame D MF slotOf typed hslot Mem).toPhysical.physWord .ref
            (⟨p₁ + p₂, Fin.append τ₁ τ₂⟩ : (mergedMemberFrame D MF slotOf typed hslot Mem).toPhysical.Attach .ref)))
        (Index (mergedMemberFrame D MF slotOf typed hslot Mem).toPhysical.B.dim
          ((mergedMemberFrame D MF slotOf typed hslot Mem).toPhysical.physWord (.prod .ref .ref)
            ((⟨p₁, τ₁⟩, ⟨p₂, τ₂⟩) : (mergedMemberFrame D MF slotOf typed hslot Mem).toPhysical.Attach
              (.prod .ref .ref)))) ℂ from mergedMulPB D MF τ₁ τ₂) =
    (mergedMemberFrame D MF slotOf typed hslot Mem).toPhysical.withSpectators (P := 0)
        (s := .prod .ref .ref) (t := .ref)
        (σ := Fin.append τ₁ τ₂) (σ' := Fin.append τ₁ τ₂)
        (finCongr ((rfl : p₁ + p₂ = p₁ + p₂).trans (Nat.zero_add _).symm))
        (fun _ => (D.regAlgebra laws).mul.map L.complexEmbedding) *
      (mergedMemberFrame D MF slotOf typed hslot Mem).toPhysical.opening (.prod .ref .ref)
        ((⟨p₁, τ₁⟩, ⟨p₂, τ₂⟩) : (mergedMemberFrame D MF slotOf typed hslot Mem).toPhysical.Attach
          (.prod .ref .ref)) := by
  refine Matrix.ext fun ⟨r, w⟩ ⟨(y₁ : Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₁))),
    (y₂ : Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₂)))⟩ => ?_
  change ∑ i, lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.append τ₁ τ₂) (r, w)
      (slotPB D MF.sortP (Fin.append τ₁ τ₂) i) *
      mergedMulMat D MF τ₁ τ₂ (slotPB D MF.sortP (Fin.append τ₁ τ₂) i)
        (slotPB D MF.sortP τ₁ y₁, slotPB D MF.sortP τ₂ y₂) =
    ∑ x : (D.Reg × D.Reg) × TypedLegs (slotLegs D) (Fin.append τ₁ τ₂),
      (if (fun i => w.1 ((finCongr ((rfl : p₁ + p₂ = p₁ + p₂).trans (Nat.zero_add _).symm)).symm
          (Fin.natAdd 0 i))) = x.2.1 then L.complexEmbedding (D.mul r x.1) else 0) *
      (lineTBO D MF.merges MF.sortP slotOf MF.ι τ₁ (x.1.1, TypedLegs.left x.2) (slotPB D MF.sortP τ₁ y₁) *
        lineTBO D MF.merges MF.sortP slotOf MF.ι τ₂ (x.1.2, TypedLegs.right x.2) (slotPB D MF.sortP τ₂ y₂))
  rw [(slotPB D MF.sortP (Fin.append τ₁ τ₂)).sum_comp (fun a =>
    lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.append τ₁ τ₂) (r, w) a *
      mergedMulMat D MF τ₁ τ₂ a (slotPB D MF.sortP τ₁ y₁, slotPB D MF.sortP τ₂ y₂)),
    mergedTBO_mul D MF slotOf typed hmul]
  have hw : (fun i => w.1 ((finCongr ((rfl : p₁ + p₂ = p₁ + p₂).trans (Nat.zero_add _).symm)).symm
      (Fin.natAdd 0 i))) = w.1 := funext fun i => congrArg w.1 (Fin.ext (by simp))
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single w (fun w' _ hw' => Finset.sum_eq_zero fun x _ => by
      split_ifs with h
      · exact absurd (Subtype.ext (h.symm.trans hw)) hw'
      · exact zero_mul _) (by simp)]
  simp only [hw, ite_true, Fintype.sum_prod_type]

/-- **The product of two references with their blocks** (the field `mul` of `PhysicalClosure`, Theorem 13.16): the frame
product after the lines of the first block pass the second reference, when these maps are members and the product of the
datum is the compressed frame product. -/
theorem mergedMemberFrame_mul (laws : D.Laws)
    (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂))
    (mem : ∀ {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts),
      Mem (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩))) (.letter (.inl ⟨p₁ + p₂, Fin.append τ₁ τ₂⟩))
        (mergedMulPB D MF τ₁ τ₂)) :
    PhysHolds (mergedMemberFrame D MF slotOf typed hslot Mem).toPhysical (m := 0) (s := .prod .ref .ref) (t := .ref)
      fun _ => (D.regAlgebra laws).mul := by
  refine (mergedMemberFrame D MF slotOf typed hslot Mem).physHolds_const_of_mem fun a => ?_
  obtain ⟨⟨p₁, τ₁⟩, ⟨p₂, τ₂⟩⟩ := a
  refine ⟨⟨p₁ + p₂, Fin.append τ₁ τ₂⟩, rfl, mergedMulPB D MF τ₁ τ₂, 1, mem τ₁ τ₂, one_ne_zero, fun i => rfl, ?_⟩
  rw [one_smul]
  exact mergedMulPB_factor (D := D) (MF := MF) (slotOf := slotOf) (typed := typed) (hslot := hslot) (Mem := Mem)
    laws hmul τ₁ τ₂

end Merged

section Copy

variable (F : CodeFamily D.sorts) {n : ℕ} {sort : Fin (n + 2) → D.sorts} (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))

/-- The slot readers of the slot resolution. -/
local notation "S" => R.slotReaders full

/-- **The product of two references with their blocks** on physical coordinates, for a code family: the lines of
the first block pass the frame of the second reference, the frames are multiplied, the blocks concatenated. -/
def slotMulMat {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) (Fin.append τ₁ τ₂))
      (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁ ×
        SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₂) ℂ :=
  Matrix.of fun a b => if (fun i => a.2.1 (Fin.natAdd p₁ i)) = b.2.2.1 then
    ∑ t₂', F.frameMul sort a.1 (b.1.1, t₂') *
      F.cablePass' sort p₁ (fun i => a.2.1 (Fin.castAdd p₂ i)) t₂' b.1.2.1 b.2.1 else 0

/-- The product of a code family is the product of the merged frame of a slot resolution. -/
theorem slotMulMat_eq {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    slotMulMat D F τ₁ τ₂ = mergedMulMat D (R.toMergedFrame full) τ₁ τ₂ := by
  ext a b
  simp only [slotMulMat, mergedMulMat, Matrix.of_apply]
  rw [R.toMergedFrame_cablePass full]
  rfl

variable (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s)

/-- The product of two references with their blocks, on the numbered physical coordinates. -/
abbrev slotMulPB {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) (Fin.append τ₁ τ₂))))
      (Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₁)) ×
        Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ₂))) ℂ :=
  (slotMulMat D F τ₁ τ₂).submatrix (slotPB D (Sigma.fst : F.Pt → D.sorts) (Fin.append τ₁ τ₂))
    (Prod.map (slotPB D (Sigma.fst : F.Pt → D.sorts) τ₁) (slotPB D (Sigma.fst : F.Pt → D.sorts) τ₂))

/-- The slot product block matrix is the merged product block matrix. -/
theorem slotMulPB_eq {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    slotMulPB D F τ₁ τ₂ = mergedMulPB D (R.toMergedFrame full) τ₁ τ₂ := by
  show (slotMulMat D F τ₁ τ₂).submatrix _ _ = (mergedMulMat D (R.toMergedFrame full) τ₁ τ₂).submatrix _ _
  rw [slotMulMat_eq D F R full]
  rfl

variable (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X' Y' → Prop)

/-- **The member frame opened by the slot readers of a slot resolution.** -/
abbrev resMemberFrame : MemberFrame D D.slotWidth :=
  slotMemberFrame D S (Sigma.fst : F.Pt → D.sorts) sort slotOf R.ι R.iso
    (fun _ _ h => R.slotRight_eq_zero h) hslot typed Mem

end Copy

end SymPlGH.Evaluation.Odd.Record
