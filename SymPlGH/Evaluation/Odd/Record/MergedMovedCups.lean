module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResRevCupBase

/-!
# Moved code cups between two references (Lemma 13.27 rule 3, Lemma 13.27)

Lemma 13.27 (the reading map `d_i = (I_E ⊗ β_i) χ^{-1}` takes a leg on the first side to the second
reference and merges it there), read in the labelled frame of Section 14: the probe `D_r` is opened at the right copy
`i` by `β_(r,i)^*`, moved through one reference segment by `χ_(D_r)` and merged at the left copy `j` by `β_(r,j)`, and
the actual probe has the same physical carrier `D_r` at both ends.

At the member frame of a merged frame, the code cups of the labelled resolution and of the labelled reversed
resolution with the end at one reference moved: that end carries the line coordinate moved by `π` and is merged into
the place `b j` in place of the place of the line `j`.

* `mergedMovedCupFrame`, `mergedMovedCupMat`, `mergedMovedCupPB`: the cups of the resolution, the right end of the cup
  of the line `j` carrying `π c'_j`, merged from the left into the place `b j` of the second frame.
  `mergedMovedCupPB_factor`: the opening of the target times these cups is any map `T` with the reading of the opened
  cups, next to the spectators, times the opening of the source. `mergedMemberFrame_movedCups`: such a map with free
  legs, vanishing off the typed leg values, is realized physically by the single member.
* `mergedMovedRevCupState`, `mergedMovedRevCupFrameOne`, `mergedMovedRevCupMat`, `mergedMovedRevCupPB`,
  `mergedMovedRevCupPB_factor`, `mergedMemberFrame_movedRevCups`: the same for the cups of the reversed resolution, the
  left end of the cup of the line `j` carrying `π c_j`, merged into the unit state at the place `b j` of the first
  frame.

At the places of the lines with `π = id` these are the cups `mergedResCupMat` and `mergedResRevCupMat`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition PhysicalFrame Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} (D : RecordDatum L)
  {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (b : Fin D.slotWord.length → MF.Q) (π : MF.P → MF.P)

/-! ## The moved cups of the resolution -/

section Cups

/-- **The left merges of the moved cups**, on the full frame: the right end of the cup of the line `j` carries `π c'_j`,
merged from the left into the place `b j`, weighted by the code cups with the line coordinates `c` of the left ends. -/
def mergedMovedCupFrame (c : Fin D.slotWord.length → MF.P) : Matrix MF.T MF.T ℂ :=
  ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) • MF.frameLeftRev (fun j => π (c' j)) b

/-- **The moved code cups of the labelled resolution** on physical coordinates: the first block gets one new last line
for each global slot, carrying a line coordinate; the frame of the second reference is multiplied on the left by the
left merges of the moved cups; the first frame and the lines of the second block are unchanged. -/
def mergedMovedCupMat {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (SlotPB D MF.sortP (T := MF.T) (Fin.append τ₁ (resSorts D)) × SlotPB D MF.sortP (T := MF.T) τ₂)
      (SlotPB D MF.sortP (T := MF.T) τ₁ × SlotPB D MF.sortP (T := MF.T) τ₂) ℂ :=
  Matrix.of fun a a' =>
    if a.1.1 = a'.1.1 ∧ (fun i => a.1.2.1 (Fin.castAdd D.slotWord.length i)) = a'.1.2.1 ∧ a.2.2.1 = a'.2.2.1 then
      mergedMovedCupFrame D MF b π (fun j => a.1.2.1 (Fin.natAdd p₁ j)) a.2.1 a'.2.1
    else 0

/-- The moved code cups of the labelled resolution on the numbered physical coordinates. -/
abbrev mergedMovedCupPB {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) (Fin.append τ₁ (resSorts D)))) ×
        Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₂)))
      (Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₁)) ×
        Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₂))) ℂ :=
  (mergedMovedCupMat D MF b π τ₁ τ₂).submatrix
    (Prod.map (slotPB D MF.sortP (Fin.append τ₁ (resSorts D))) (slotPB D MF.sortP τ₂))
    (Prod.map (slotPB D MF.sortP τ₁) (slotPB D MF.sortP τ₂))

/-- **The moved cups on the second reference**: reading the second block after the left merges of the moved cups is
the moved left merges after the reading. -/
theorem mergedMovedCup_frame_two {p₂ : ℕ} (τ₂ : Fin p₂ → D.sorts) (r₂ : D.Reg) (v₂ : TypedLegs (slotLegs D) τ₂)
    (t₂ : MF.T) (x₂ : TypedPoints D MF.sortP τ₂) (c : Fin D.slotWord.length → MF.P) :
    ∑ a₂ : SlotPB D MF.sortP (T := MF.T) τ₂,
        lineTBO D MF.merges MF.sortP slotOf MF.ι τ₂ (r₂, v₂) a₂ *
          (if a₂.2.1 = x₂.1 then mergedMovedCupFrame D MF b π c a₂.1 t₂ else 0) =
      ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) *
        (MF.leftRev (fun j => π (c' j)) b *
          (MF.merges.lineProd x₂.1 (legSlots D slotOf τ₂ v₂) * MF.ιᴴ)) r₂ t₂ := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single x₂ (fun xx _ h => Finset.sum_eq_zero fun t _ => by
    rw [ite_eq_right (fun e => h (Subtype.ext e)), mul_zero]) (by simp)]
  simp only [ite_true, lineTBO_apply]
  have e : ∑ t : MF.T, (MF.merges.lineProd x₂.1 (legSlots D slotOf τ₂ v₂) * MF.ιᴴ) r₂ t *
      mergedMovedCupFrame D MF b π c t t₂ =
      ((MF.merges.lineProd x₂.1 (legSlots D slotOf τ₂ v₂) * MF.ιᴴ) * mergedMovedCupFrame D MF b π c) r₂ t₂ :=
    (Matrix.mul_apply).symm
  rw [e]
  unfold mergedMovedCupFrame
  rw [Matrix.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, MF.iota_frameLeftRev,
    ← Matrix.mul_assoc, ← MF.leftRev_mul_lineProd, Matrix.mul_assoc]

/-- **The opened moved cups, entrywise**: read through any map `T` with the reading of the opened cups. -/
theorem mergedMovedCups_entry
    (T : (Fin D.slotWord.length → Fin D.slotWidth) → Matrix (D.Reg × D.Reg) (D.Reg × D.Reg) ℂ)
    (hT : ∀ u : TypedLegs (slotLegs D) (resSorts D),
      ∑ c : Fin D.slotWord.length → MF.P, ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) •
        (MF.merges.lineProd c (legSlots D slotOf (resSorts D) u) ⊗ₖ MF.leftRev (fun j => π (c' j)) b) = T u.1)
    (u : TypedLegs (slotLegs D) (resSorts D)) (A B : Matrix D.Reg MF.T ℂ) (r₁ r₂ : D.Reg) (t₁ t₂ : MF.T) :
    ∑ c : Fin D.slotWord.length → MF.P, (MF.merges.lineProd c (legSlots D slotOf (resSorts D) u) * A) r₁ t₁ *
        ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) *
          (MF.leftRev (fun j => π (c' j)) b * B) r₂ t₂ =
      ∑ rr : D.Reg × D.Reg, T u.1 (r₁, r₂) rr * (A rr.1 t₁ * B rr.2 t₂) := by
  calc ∑ c : Fin D.slotWord.length → MF.P, (MF.merges.lineProd c (legSlots D slotOf (resSorts D) u) * A) r₁ t₁ *
        ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) *
          (MF.leftRev (fun j => π (c' j)) b * B) r₂ t₂
      = (∑ c : Fin D.slotWord.length → MF.P, ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) •
          ((MF.merges.lineProd c (legSlots D slotOf (resSorts D) u) * A) ⊗ₖ
            (MF.leftRev (fun j => π (c' j)) b * B) : Matrix (D.Reg × D.Reg) (MF.T × MF.T) ℂ)) (r₁, r₂) (t₁, t₂) := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by ring
    _ = ((∑ c : Fin D.slotWord.length → MF.P, ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) •
          (MF.merges.lineProd c (legSlots D slotOf (resSorts D) u) ⊗ₖ MF.leftRev (fun j => π (c' j)) b)) *
          (A ⊗ₖ B : Matrix (D.Reg × D.Reg) (MF.T × MF.T) ℂ)) (r₁, r₂) (t₁, t₂) := by
        simp only [Matrix.sum_mul, Matrix.smul_mul, mul_kronecker_mul]
    _ = _ := by
        rw [hT u, Matrix.mul_apply]
        rfl

variable (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

/-- **The opened moved cups are the map they read, on the opened source** (Lemma 13.27 rule 3, Lemma 13.27): the
opening of the target times the moved cups is `T` next to the spectators times the opening of the source, for any `T`
with the reading of the opened cups. -/
theorem mergedMovedCupPB_factor
    (T : (Fin D.slotWord.length → Fin D.slotWidth) → Matrix (D.Reg × D.Reg) (D.Reg × D.Reg) ℂ)
    (hT : ∀ u : TypedLegs (slotLegs D) (resSorts D),
      ∑ c : Fin D.slotWord.length → MF.P, ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) •
        (MF.merges.lineProd c (legSlots D slotOf (resSorts D) u) ⊗ₖ MF.leftRev (fun j => π (c' j)) b) = T u.1)
    {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    (MMF).toPhysical.opening (.prod .ref .ref)
    ((⟨p₁ + D.slotWord.length, Fin.append τ₁ (resSorts D)⟩, ⟨p₂, τ₂⟩) : (MMF).toPhysical.Attach (.prod .ref .ref)) *
      (show Matrix (Index (MMF).toPhysical.B.dim ((MMF).toPhysical.physWord (.prod .ref .ref)
          ((⟨p₁ + D.slotWord.length, Fin.append τ₁ (resSorts D)⟩, ⟨p₂, τ₂⟩) :
            (MMF).toPhysical.Attach (.prod .ref .ref))))
        (Index (MMF).toPhysical.B.dim ((MMF).toPhysical.physWord (.prod .ref .ref)
          ((⟨p₁, τ₁⟩, ⟨p₂, τ₂⟩) : (MMF).toPhysical.Attach (.prod .ref .ref)))) ℂ from
        mergedMovedCupPB D MF b π τ₁ τ₂) =
    (MMF).toPhysical.withSpectators (s := .prod .ref .ref) (t := .prod .ref .ref)
        (σ := Fin.append τ₁ τ₂) (σ' := Fin.append (Fin.append τ₁ (resSorts D)) τ₂)
        (resLegs p₁ D.slotWord.length p₂) T *
      (MMF).toPhysical.opening (.prod .ref .ref) (⟨p₁, τ₁⟩, ⟨p₂, τ₂⟩) := by
  ext ⟨⟨r₁, r₂⟩, w⟩ ⟨y₁, y₂⟩
  change ∑ z : Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T)
        (Fin.append τ₁ (resSorts D)))) × Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₂)),
      (lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.append τ₁ (resSorts D)) (r₁, TypedLegs.left w)
          (slotPB D MF.sortP (Fin.append τ₁ (resSorts D)) z.1) *
        lineTBO D MF.merges MF.sortP slotOf MF.ι τ₂ (r₂, TypedLegs.right w)
          (slotPB D MF.sortP τ₂ z.2)) *
      mergedMovedCupMat D MF b π τ₁ τ₂
        (slotPB D MF.sortP (Fin.append τ₁ (resSorts D)) z.1,
          slotPB D MF.sortP τ₂ z.2)
        (slotPB D MF.sortP τ₁ y₁, slotPB D MF.sortP τ₂ y₂) =
    ∑ x' : (D.Reg × D.Reg) × TypedLegs (slotLegs D) (Fin.append τ₁ τ₂),
      (MMF).toPhysical.withSpectators (s := .prod .ref .ref) (t := .prod .ref .ref)
        (σ := Fin.append τ₁ τ₂) (σ' := Fin.append (Fin.append τ₁ (resSorts D)) τ₂)
        (resLegs p₁ D.slotWord.length p₂) T ((r₁, r₂), w) x' *
      (lineTBO D MF.merges MF.sortP slotOf MF.ι τ₁ (x'.1.1, TypedLegs.left x'.2)
          (slotPB D MF.sortP τ₁ y₁) *
        lineTBO D MF.merges MF.sortP slotOf MF.ι τ₂ (x'.1.2, TypedLegs.right x'.2)
          (slotPB D MF.sortP τ₂ y₂))
  refine (Fintype.sum_equiv (Equiv.prodCongr (slotPB D MF.sortP (Fin.append τ₁ (resSorts D)))
    (slotPB D MF.sortP τ₂)) _ (fun a =>
      (lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.append τ₁ (resSorts D)) (r₁, TypedLegs.left w) a.1 *
        lineTBO D MF.merges MF.sortP slotOf MF.ι τ₂ (r₂, TypedLegs.right w) a.2) *
      mergedMovedCupMat D MF b π τ₁ τ₂ a
        (slotPB D MF.sortP τ₁ y₁, slotPB D MF.sortP τ₂ y₂))
        (fun z => rfl)).trans ?_
  generalize slotPB D MF.sortP τ₁ y₁ = Y₁
  generalize slotPB D MF.sortP τ₂ y₂ = Y₂
  obtain ⟨t₁, x₁⟩ := Y₁
  obtain ⟨t₂, x₂⟩ := Y₂
  rw [Fintype.sum_prod_type]
  -- the frame-two factor of the moved cups
  have inner : ∀ a₁ : SlotPB D MF.sortP (T := MF.T) (Fin.append τ₁ (resSorts D)),
      ∑ a₂ : SlotPB D MF.sortP (T := MF.T) τ₂,
        (lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.append τ₁ (resSorts D)) (r₁, TypedLegs.left w) a₁ *
          lineTBO D MF.merges MF.sortP slotOf MF.ι τ₂ (r₂, TypedLegs.right w) a₂) *
        mergedMovedCupMat D MF b π τ₁ τ₂ (a₁, a₂) ((t₁, x₁), (t₂, x₂)) =
      lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.append τ₁ (resSorts D)) (r₁, TypedLegs.left w) a₁ *
        (if a₁.1 = t₁ ∧ (fun i => a₁.2.1 (Fin.castAdd D.slotWord.length i)) = x₁.1 then
          ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (a₁.2.1 (Fin.natAdd p₁ j)) (c' j)) *
            (MF.leftRev (fun j => π (c' j)) b *
              (MF.merges.lineProd x₂.1 (legSlots D slotOf τ₂ (TypedLegs.right w)) * MF.ιᴴ)) r₂ t₂ else 0) := by
    intro a₁
    rw [← mergedMovedCup_frame_two D MF slotOf b π τ₂ r₂ (TypedLegs.right w) t₂ x₂]
    split_ifs with h
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      simp only [mergedMovedCupMat, Matrix.of_apply, h, true_and]
      split_ifs <;> ring
    · rw [mul_zero]
      refine Finset.sum_eq_zero fun a₂ _ => ?_
      simp only [mergedMovedCupMat, Matrix.of_apply]
      rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩), mul_zero]
  simp only [inner]
  have h1 := mergedCup_frame_one D MF slotOf typed τ₁ r₁ (TypedLegs.left w) t₁ x₁
    (fun c => ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) *
      (MF.leftRev (fun j => π (c' j)) b *
        (MF.merges.lineProd x₂.1 (legSlots D slotOf τ₂ (TypedLegs.right w)) * MF.ιᴴ)) r₂ t₂)
  simp only at h1
  rw [h1]
  -- the source side
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  let w₀ : TypedLegs (slotLegs D) (Fin.append τ₁ τ₂) :=
    ⟨Fin.append (TypedLegs.left (TypedLegs.left w)).1 (TypedLegs.right w).1, fun i => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left, Fin.append_left]; exact (TypedLegs.left (TypedLegs.left w)).2 j
      · rw [Fin.append_right, Fin.append_right]; exact (TypedLegs.right w).2 j⟩
  have hspec : (fun i => w.1 ((resLegs p₁ D.slotWord.length p₂).symm (Fin.natAdd D.slotWord.length i))) =
      w₀.1 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [resLegs_symm_natAdd_left]
      change _ = Fin.append _ _ (Fin.castAdd p₂ j)
      rw [Fin.append_left]
      rfl
    · rw [resLegs_symm_natAdd_right]
      change _ = Fin.append _ _ (Fin.natAdd p₁ j)
      rw [Fin.append_right]
      rfl
  have hnew : (fun j => w.1 ((resLegs p₁ D.slotWord.length p₂).symm (Fin.castAdd (p₁ + p₂) j))) =
      (TypedLegs.right (TypedLegs.left w)).1 := by
    funext j
    rw [resLegs_symm_castAdd]
    rfl
  rw [Finset.sum_eq_single w₀ (fun w' _ hw' => Finset.sum_eq_zero fun rr _ => by
    simp only [PhysicalFrame.withSpectators, Matrix.of_apply]
    rw [ite_eq_right (fun h => hw' (Subtype.ext (h.symm.trans hspec))), zero_mul]) (by simp)]
  have hl : TypedLegs.left w₀ = TypedLegs.left (TypedLegs.left w) :=
    Subtype.ext (funext fun i => Fin.append_left _ _ i)
  have hr : TypedLegs.right w₀ = TypedLegs.right w := Subtype.ext (funext fun i => Fin.append_right _ _ i)
  have hws : ∀ rr : D.Reg × D.Reg, (MMF).toPhysical.withSpectators (s := .prod .ref .ref) (t := .prod .ref .ref)
      (σ := Fin.append τ₁ τ₂) (σ' := Fin.append (Fin.append τ₁ (resSorts D)) τ₂)
      (resLegs p₁ D.slotWord.length p₂) T ((r₁, r₂), w) (rr, w₀) =
      T (TypedLegs.right (TypedLegs.left w)).1 (r₁, r₂) rr := by
    intro rr
    simp only [PhysicalFrame.withSpectators, Matrix.of_apply]
    rw [ite_eq_left hspec, hnew]
  simp only [hws, hl, hr, lineTBO_apply]
  rw [← mergedMovedCups_entry D MF slotOf b π T hT (TypedLegs.right (TypedLegs.left w))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_assoc]

/-- **A map with free legs read by the moved cups is realized physically** (Lemma 13.27 rule 3, Lemma 13.27): one
new leg for each slot, of the sort of the slot, attached to the first reference at the end of its block, the second
reference unchanged; the diagram is the single member `mergedMovedCupPB`. -/
theorem mergedMemberFrame_movedCups
    (T₀ : (Fin D.slotWord.length → Fin D.slotWidth) → Matrix (D.Reg × D.Reg) (D.Reg × D.Reg) L.K)
    (hT : ∀ u : TypedLegs (slotLegs D) (resSorts D),
      ∑ c : Fin D.slotWord.length → MF.P, ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) •
        (MF.merges.lineProd c (legSlots D slotOf (resSorts D) u) ⊗ₖ MF.leftRev (fun j => π (c' j)) b) =
          (T₀ u.1).map L.complexEmbedding)
    (hoff : ∀ w : Fin D.slotWord.length → Fin D.slotWidth, (¬ ∀ j, w j ∈ slotLegs D (resSorts D j)) → T₀ w = 0)
    (mem : ∀ {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts),
      Mem (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
        (.tensor (.letter (.inl ⟨p₁ + D.slotWord.length, Fin.append τ₁ (resSorts D)⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
        (mergedMovedCupPB D MF b π τ₁ τ₂)) :
    PhysHolds (MMF).toPhysical (s := .prod .ref .ref) (t := .prod .ref .ref) T₀ := by
  intro a
  obtain ⟨⟨p₁, τ₁⟩, ⟨p₂, τ₂⟩⟩ := a
  let Fd : Diagram (MMF).toPhysical.B.Gen ((MMF).toPhysical.physWord (.prod .ref .ref) (⟨p₁, τ₁⟩, ⟨p₂, τ₂⟩))
      ((MMF).toPhysical.physWord (.prod .ref .ref)
        (⟨p₁ + D.slotWord.length, Fin.append τ₁ (resSorts D)⟩, ⟨p₂, τ₂⟩)) := (MMF).gen _ (mem τ₁ τ₂)
  have hfac : (MMF).toPhysical.opening (.prod .ref .ref)
      ((⟨p₁ + D.slotWord.length, Fin.append τ₁ (resSorts D)⟩, ⟨p₂, τ₂⟩) : (MMF).toPhysical.Attach (.prod .ref .ref)) *
        (MMF).toPhysical.B.read' Fd =
      (MMF).toPhysical.withSpectators (s := .prod .ref .ref) (t := .prod .ref .ref)
          (σ := Fin.append τ₁ τ₂) (σ' := Fin.append (Fin.append τ₁ (resSorts D)) τ₂)
          (resLegs p₁ D.slotWord.length p₂) (fun w => (T₀ w).map L.complexEmbedding) *
        (MMF).toPhysical.opening (.prod .ref .ref) (⟨p₁, τ₁⟩, ⟨p₂, τ₂⟩) :=
    mergedMovedCupPB_factor D MF slotOf b π typed hslot Mem _ hT τ₁ τ₂
  obtain ⟨h1, h2⟩ := (MMF).toPhysical.read_of_factor Fd _ hfac
  refine ⟨(⟨p₁ + D.slotWord.length, Fin.append τ₁ (resSorts D)⟩, ⟨p₂, τ₂⟩), D.slotWord.length, resSorts D,
    resLegs p₁ D.slotWord.length p₂, ⟨0, fun j => Sum.inl j⟩, fun w => (T₀ w).map L.complexEmbedding, Fd, 1,
    one_ne_zero, fun i => resLegs_sorts τ₁ (resSorts D) τ₂ i, fun w hw => ?_, by rw [one_smul]; exact h1, h2, ?_⟩
  · change (T₀ w).map L.complexEmbedding = 0
    rw [hoff w hw, Matrix.map_zero _ (map_zero _)]
  · funext u
    simp only [LegReduction.apply, Fintype.sum_unique]
    rfl

end Cups

/-! ## The moved cups of the reversed resolution -/

section RevCups

/-- **The state of the moved cups on the first side**: the frame unit right-multiplied, on the full frame, by the
images of the moved line coordinates `π c_j` at the places `b j` (line `0` outermost). -/
def mergedMovedRevCupState (c : Fin D.slotWord.length → MF.P) : MF.T → ℂ :=
  fun s => (MF.frameRightFwd (fun j => π (c j)) b * frameStateCol MF.frameUnit) s ()

/-- **The moved state multiplied into the first reference from its right**: the lines of the first block pass the
cable of the state, then the frame product. -/
def mergedMovedRevCupFrameOne {p₁ : ℕ} {τ₁ : Fin p₁ → D.sorts} (c : Fin D.slotWord.length → MF.P)
    (a a' : SlotPB D MF.sortP (T := MF.T) τ₁) : ℂ :=
  ∑ t'', MF.frameMul a.1 (a'.1, t'') * ∑ s, mergedMovedRevCupState D MF b π c s * MF.cablePass p₁ a.2.1 t'' a'.2.1 s

/-- **The moved code cups of the labelled reversed resolution** on physical coordinates: for line coordinates `c` on
the left ends and `c'` on the right ends of the cups, weighted by the code cups, the first reference multiplied on its
right by the moved state of `c`, and the lines carrying `c'` passing the cable of the second reference to the front of
its block. -/
def mergedMovedRevCupMat {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (SlotPB D MF.sortP (T := MF.T) τ₁ × SlotPB D MF.sortP (T := MF.T) (Fin.append (resSorts D) τ₂))
      (SlotPB D MF.sortP (T := MF.T) τ₁ × SlotPB D MF.sortP (T := MF.T) τ₂) ℂ :=
  Matrix.of fun a a' =>
    if (fun i => a.2.2.1 (Fin.natAdd D.slotWord.length i)) = a'.2.2.1 then
      ∑ c, ∑ c', (∏ j, MF.cup (c j) (c' j)) * mergedMovedRevCupFrameOne D MF b π c a.1 a'.1 *
        MF.cablePass D.slotWord.length (fun j => a.2.2.1 (Fin.castAdd p₂ j)) a.2.1 c' a'.2.1
    else 0

/-- The moved code cups of the labelled reversed resolution on the numbered physical coordinates. -/
abbrev mergedMovedRevCupPB {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    Matrix (Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₁)) ×
        Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) (Fin.append (resSorts D) τ₂))))
      (Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₁)) ×
        Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₂))) ℂ :=
  (mergedMovedRevCupMat D MF b π τ₁ τ₂).submatrix
    (Prod.map (slotPB D MF.sortP τ₁) (slotPB D MF.sortP (Fin.append (resSorts D) τ₂)))
    (Prod.map (slotPB D MF.sortP τ₁) (slotPB D MF.sortP τ₂))

/-- **The moved state of the cups read in the regular coordinates.** -/
theorem mergedMovedRevCupState_col (c : Fin D.slotWord.length → MF.P) :
    MF.ιᴴ * frameStateCol (mergedMovedRevCupState D MF b π c) = MF.zFwd (fun j => π (c j)) b * MF.unitCol := by
  have e : frameStateCol (mergedMovedRevCupState D MF b π c) =
      MF.frameRightFwd (fun j => π (c j)) b * frameStateCol MF.frameUnit := by
    ext s u
    cases u
    rfl
  have hu : MF.ιᴴ * frameStateCol MF.frameUnit = MF.unitCol := by
    ext i u
    cases u
    simp only [MergedFrame.unitCol, Matrix.of_apply, MF.unit_eq, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      frameStateCol]
  rw [e, ← Matrix.mul_assoc, MF.iota_frameRightFwd, Matrix.mul_assoc, hu]

variable (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s)

include typed in
/-- **The moved cups on the first reference**: the first reference multiplied on its right by the moved state of the
cups, with the lines of the first block passing the cable of the state, is read by the opening as the forward product
of the merges of the moved line coordinates at the places `b`. -/
theorem mergedMovedRevCup_frame_one {p₁ : ℕ} (τ₁ : Fin p₁ → D.sorts) (r₁ : D.Reg) (v₁ : TypedLegs (slotLegs D) τ₁)
    (t₁ : MF.T) (x₁ : TypedPoints D MF.sortP τ₁) (c : Fin D.slotWord.length → MF.P) :
    ∑ a₁ : SlotPB D MF.sortP (T := MF.T) τ₁,
        lineTBO D MF.merges MF.sortP slotOf MF.ι τ₁ (r₁, v₁) a₁ *
          mergedMovedRevCupFrameOne D MF b π c a₁ (t₁, x₁) =
      (MF.zFwd (fun j => π (c j)) b *
        (MF.merges.lineProd x₁.1 (legSlots D slotOf τ₁ v₁) * MF.frameCol t₁)) r₁ () := by
  set js := legSlots D slotOf τ₁ v₁ with hjs
  set st := mergedMovedRevCupState D MF b π c with hst
  have hR : MF.zFwd (fun j => π (c j)) b * (MF.merges.lineProd x₁.1 js * MF.frameCol t₁) =
      ∑ s, st s • ∑ x' : Fin p₁ → MF.P, ∑ t' : MF.T, MF.cablePass p₁ x' t' x₁.1 s •
        (MF.merges.lineProd x' js * ∑ t, MF.frameMul t (t₁, t') • MF.frameCol t) := by
    rw [← merged_col_mul_unit D MF (MF.merges.lineProd x₁.1 js * MF.frameCol t₁), ← MF.mul_zFwd_right,
      ← mergedMovedRevCupState_col D MF b π c, merged_adj_col_eq_sum, columnTensor_sum_smul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_smul, MF.lineProd_pass]
    simp only [MF.mul_frameCol_frameCol]
    rfl
  rw [hR, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [mergedTBO_eq_frameCol, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_sum,
    Matrix.mul_smul]
  simp only [mergedMovedRevCupFrameOne]
  rw [sum_subtype_of_vanish (fun y : Fin p₁ → MF.P => ∀ l, MF.sortP (y l) = τ₁ l)
    (fun y => ∑ t : MF.T, (MF.merges.lineProd y js * MF.frameCol t) r₁ () *
      ∑ t'', MF.frameMul t (t₁, t'') * ∑ s, st s * MF.cablePass p₁ y t'' x₁.1 s)
    (fun y hy => Finset.sum_eq_zero fun t _ => by
      rw [LineMerges.lineProd_eq_zero_of_untyped _ MF.sortP MF.sortQ (fun c j h => MF.z_zero c j h) y _
          (fun h => hy fun l => by rw [h l]; exact typed _ _ (v₁.2 l)),
        Matrix.zero_mul, Matrix.zero_apply, zero_mul])]
  simp only [Finset.mul_sum]
  have swap13 : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (G : α → β → γ → ℂ),
      ∑ a, ∑ b, ∑ c, G a b c = ∑ c, ∑ b, ∑ a, G a b c := by
    intro α β γ _ _ _ G
    calc ∑ a, ∑ b, ∑ c, G a b c = ∑ b, ∑ a, ∑ c, G a b c := Finset.sum_comm
      _ = ∑ b, ∑ c, ∑ a, G a b c := Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ c, ∑ b, ∑ a, G a b c := Finset.sum_comm
  rw [Finset.sum_congr rfl fun x' _ => swap13 (fun t t'' s' =>
    (MF.merges.lineProd x' js * MF.frameCol t) r₁ () *
      (MF.frameMul t (t₁, t'') * (st s' * MF.cablePass p₁ x' t'' x₁.1 s')))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun x' _ =>
    Finset.sum_congr rfl fun t'' _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **The opened moved reversed cups, entrywise on frame columns**: read through any map `T` with the reading of the
opened cups. -/
theorem mergedMovedRevCups_entry
    (T : (Fin D.slotWord.length → Fin D.slotWidth) → Matrix (D.Reg × D.Reg) (D.Reg × D.Reg) ℂ)
    (hT : ∀ u : TypedLegs (slotLegs D) (resSorts D),
      ∑ c : Fin D.slotWord.length → MF.P, ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) •
        (MF.zFwd (fun j => π (c j)) b ⊗ₖ MF.leftFwd c' (legSlots D slotOf (resSorts D) u)) = T u.1)
    (u : TypedLegs (slotLegs D) (resSorts D)) (a a' : Matrix D.Reg Unit ℂ) (r₁ r₂ : D.Reg) :
    ∑ c : Fin D.slotWord.length → MF.P, ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) *
        ((MF.zFwd (fun j => π (c j)) b * a) r₁ () *
          (MF.leftFwd c' (legSlots D slotOf (resSorts D) u) * a') r₂ ()) =
      ∑ rr : D.Reg × D.Reg, T u.1 (r₁, r₂) rr * (a rr.1 () * a' rr.2 ()) := by
  calc ∑ c : Fin D.slotWord.length → MF.P, ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) *
        ((MF.zFwd (fun j => π (c j)) b * a) r₁ () *
          (MF.leftFwd c' (legSlots D slotOf (resSorts D) u) * a') r₂ ())
      = (∑ c : Fin D.slotWord.length → MF.P, ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) •
          ((MF.zFwd (fun j => π (c j)) b * a) ⊗ₖ (MF.leftFwd c' (legSlots D slotOf (resSorts D) u) * a') :
            Matrix (D.Reg × D.Reg) (Unit × Unit) ℂ)) (r₁, r₂) ((), ()) := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
    _ = ((∑ c : Fin D.slotWord.length → MF.P, ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) •
          (MF.zFwd (fun j => π (c j)) b ⊗ₖ MF.leftFwd c' (legSlots D slotOf (resSorts D) u))) *
          (a ⊗ₖ a' : Matrix (D.Reg × D.Reg) (Unit × Unit) ℂ)) (r₁, r₂) ((), ()) := by
        simp only [Matrix.sum_mul, Matrix.smul_mul, mul_kronecker_mul]
    _ = _ := by
        rw [hT u, Matrix.mul_apply]
        rfl

variable (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

/-- **The opened moved reversed cups are the map they read, on the opened source** (Lemma 13.27 rule 3, Lemma 13.27):
the opening of the target times the moved reversed cups is `T` next to the spectators times the opening of the source,
for any `T` with the reading of the opened cups. -/
theorem mergedMovedRevCupPB_factor
    (T : (Fin D.slotWord.length → Fin D.slotWidth) → Matrix (D.Reg × D.Reg) (D.Reg × D.Reg) ℂ)
    (hT : ∀ u : TypedLegs (slotLegs D) (resSorts D),
      ∑ c : Fin D.slotWord.length → MF.P, ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) •
        (MF.zFwd (fun j => π (c j)) b ⊗ₖ MF.leftFwd c' (legSlots D slotOf (resSorts D) u)) = T u.1)
    {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) :
    (MMF).toPhysical.opening (.prod .ref .ref)
    ((⟨p₁, τ₁⟩, ⟨D.slotWord.length + p₂, Fin.append (resSorts D) τ₂⟩) : (MMF).toPhysical.Attach (.prod .ref .ref)) *
      (show Matrix (Index (MMF).toPhysical.B.dim ((MMF).toPhysical.physWord (.prod .ref .ref)
          ((⟨p₁, τ₁⟩, ⟨D.slotWord.length + p₂, Fin.append (resSorts D) τ₂⟩) :
            (MMF).toPhysical.Attach (.prod .ref .ref))))
        (Index (MMF).toPhysical.B.dim ((MMF).toPhysical.physWord (.prod .ref .ref)
          ((⟨p₁, τ₁⟩, ⟨p₂, τ₂⟩) : (MMF).toPhysical.Attach (.prod .ref .ref)))) ℂ from
        mergedMovedRevCupPB D MF b π τ₁ τ₂) =
    (MMF).toPhysical.withSpectators (s := .prod .ref .ref) (t := .prod .ref .ref)
        (σ := Fin.append τ₁ τ₂) (σ' := Fin.append τ₁ (Fin.append (resSorts D) τ₂))
        (resRevLegs p₁ D.slotWord.length p₂) T *
      (MMF).toPhysical.opening (.prod .ref .ref) (⟨p₁, τ₁⟩, ⟨p₂, τ₂⟩) := by
  ext ⟨⟨r₁, r₂⟩, w⟩ ⟨y₁, y₂⟩
  change ∑ z : Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ₁)) ×
        Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) (Fin.append (resSorts D) τ₂))),
      (lineTBO D MF.merges MF.sortP slotOf MF.ι τ₁ (r₁, TypedLegs.left w)
          (slotPB D MF.sortP τ₁ z.1) *
        lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.append (resSorts D) τ₂) (r₂, TypedLegs.right w)
          (slotPB D MF.sortP (Fin.append (resSorts D) τ₂) z.2)) *
      mergedMovedRevCupMat D MF b π τ₁ τ₂
        (slotPB D MF.sortP τ₁ z.1,
          slotPB D MF.sortP (Fin.append (resSorts D) τ₂) z.2)
        (slotPB D MF.sortP τ₁ y₁, slotPB D MF.sortP τ₂ y₂) =
    ∑ x' : (D.Reg × D.Reg) × TypedLegs (slotLegs D) (Fin.append τ₁ τ₂),
      (MMF).toPhysical.withSpectators (s := .prod .ref .ref) (t := .prod .ref .ref)
        (σ := Fin.append τ₁ τ₂) (σ' := Fin.append τ₁ (Fin.append (resSorts D) τ₂))
        (resRevLegs p₁ D.slotWord.length p₂) T ((r₁, r₂), w) x' *
      (lineTBO D MF.merges MF.sortP slotOf MF.ι τ₁ (x'.1.1, TypedLegs.left x'.2)
          (slotPB D MF.sortP τ₁ y₁) *
        lineTBO D MF.merges MF.sortP slotOf MF.ι τ₂ (x'.1.2, TypedLegs.right x'.2)
          (slotPB D MF.sortP τ₂ y₂))
  refine (Fintype.sum_equiv (Equiv.prodCongr (slotPB D MF.sortP τ₁)
    (slotPB D MF.sortP (Fin.append (resSorts D) τ₂))) _ (fun a =>
      (lineTBO D MF.merges MF.sortP slotOf MF.ι τ₁ (r₁, TypedLegs.left w) a.1 *
        lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.append (resSorts D) τ₂) (r₂, TypedLegs.right w) a.2) *
      mergedMovedRevCupMat D MF b π τ₁ τ₂ a
        (slotPB D MF.sortP τ₁ y₁, slotPB D MF.sortP τ₂ y₂))
        (fun z => rfl)).trans ?_
  generalize slotPB D MF.sortP τ₁ y₁ = Y₁
  generalize slotPB D MF.sortP τ₂ y₂ = Y₂
  obtain ⟨t₁, x₁⟩ := Y₁
  obtain ⟨t₂, x₂⟩ := Y₂
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ (a₁ : SlotPB D MF.sortP (T := MF.T) τ₁)
      (a₂ : SlotPB D MF.sortP (T := MF.T) (Fin.append (resSorts D) τ₂)),
      (lineTBO D MF.merges MF.sortP slotOf MF.ι τ₁ (r₁, TypedLegs.left w) a₁ *
        lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.append (resSorts D) τ₂) (r₂, TypedLegs.right w) a₂) *
      mergedMovedRevCupMat D MF b π τ₁ τ₂ (a₁, a₂) ((t₁, x₁), (t₂, x₂)) =
      ∑ c, ∑ c', (∏ j, MF.cup (c j) (c' j)) *
        ((lineTBO D MF.merges MF.sortP slotOf MF.ι τ₁ (r₁, TypedLegs.left w) a₁ *
          mergedMovedRevCupFrameOne D MF b π c a₁ (t₁, x₁)) *
        (lineTBO D MF.merges MF.sortP slotOf MF.ι (Fin.append (resSorts D) τ₂) (r₂, TypedLegs.right w) a₂ *
          (if (fun i => a₂.2.1 (Fin.natAdd D.slotWord.length i)) = x₂.1 then
            MF.cablePass D.slotWord.length (fun j => a₂.2.1 (Fin.castAdd p₂ j)) a₂.1 c' t₂ else 0))) := by
    intro a₁ a₂
    simp only [mergedMovedRevCupMat, Matrix.of_apply]
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c' _ => by ring
    · simp
  simp only [hsplit]
  have hre : ∀ (G : SlotPB D MF.sortP (T := MF.T) τ₁ →
      SlotPB D MF.sortP (T := MF.T) (Fin.append (resSorts D) τ₂) →
        (Fin D.slotWord.length → MF.P) → (Fin D.slotWord.length → MF.P) → ℂ),
      ∑ a₁, ∑ a₂, ∑ c, ∑ c', G a₁ a₂ c c' = ∑ c, ∑ c', ∑ a₁, ∑ a₂, G a₁ a₂ c c' := by
    intro G
    calc ∑ a₁, ∑ a₂, ∑ c, ∑ c', G a₁ a₂ c c' = ∑ a₁, ∑ c, ∑ c', ∑ a₂, G a₁ a₂ c c' :=
          Finset.sum_congr rfl fun a₁ _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ c, ∑ c', ∑ a₁, ∑ a₂, G a₁ a₂ c c' := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  rw [hre]
  simp only [sum_sum_mul_mul]
  simp only [mergedMovedRevCup_frame_one D MF slotOf b π typed τ₁ r₁ (TypedLegs.left w) t₁ x₁,
    mergedRevCup_frame_two D MF slotOf typed τ₂ r₂ (TypedLegs.right w) t₂ x₂]
  -- the source side
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  let w₀ : TypedLegs (slotLegs D) (Fin.append τ₁ τ₂) :=
    ⟨Fin.append (TypedLegs.left w).1 (TypedLegs.right (TypedLegs.right w)).1, fun i => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left, Fin.append_left]; exact (TypedLegs.left w).2 j
      · rw [Fin.append_right, Fin.append_right]; exact (TypedLegs.right (TypedLegs.right w)).2 j⟩
  have hspec : (fun i => w.1 ((resRevLegs p₁ D.slotWord.length p₂).symm (Fin.natAdd D.slotWord.length i))) =
      w₀.1 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [resRevLegs_symm_natAdd_left]
      change _ = Fin.append _ _ (Fin.castAdd p₂ j)
      rw [Fin.append_left]
      rfl
    · rw [resRevLegs_symm_natAdd_right]
      change _ = Fin.append _ _ (Fin.natAdd p₁ j)
      rw [Fin.append_right]
      rfl
  have hnew : (fun j => w.1 ((resRevLegs p₁ D.slotWord.length p₂).symm (Fin.castAdd (p₁ + p₂) j))) =
      (TypedLegs.left (TypedLegs.right w)).1 := by
    funext j
    rw [resRevLegs_symm_castAdd]
    rfl
  rw [Finset.sum_eq_single w₀ (fun w' _ hw' => Finset.sum_eq_zero fun rr _ => by
    simp only [PhysicalFrame.withSpectators, Matrix.of_apply]
    rw [ite_eq_right (fun h => hw' (Subtype.ext (h.symm.trans hspec))), zero_mul]) (by simp)]
  have hl : TypedLegs.left w₀ = TypedLegs.left w :=
    Subtype.ext (funext fun i => Fin.append_left _ _ i)
  have hr : TypedLegs.right w₀ = TypedLegs.right (TypedLegs.right w) :=
    Subtype.ext (funext fun i => Fin.append_right _ _ i)
  have hws : ∀ rr : D.Reg × D.Reg, (MMF).toPhysical.withSpectators (s := .prod .ref .ref) (t := .prod .ref .ref)
      (σ := Fin.append τ₁ τ₂) (σ' := Fin.append τ₁ (Fin.append (resSorts D) τ₂))
      (resRevLegs p₁ D.slotWord.length p₂) T ((r₁, r₂), w) (rr, w₀) =
      T (TypedLegs.left (TypedLegs.right w)).1 (r₁, r₂) rr := by
    intro rr
    simp only [PhysicalFrame.withSpectators, Matrix.of_apply]
    rw [ite_eq_left hspec, hnew]
  simp only [hws, hl, hr, mergedTBO_eq_frameCol D MF slotOf]
  rw [← mergedMovedRevCups_entry D MF slotOf b π T hT (TypedLegs.left (TypedLegs.right w))]

/-- **A map with free legs read by the moved reversed cups is realized physically** (Lemma 13.27 rule 3, Lemma 13.27):
one new leg for each slot, of the sort of the slot, attached to the SECOND reference at the front of its block; the
diagram is the single member `mergedMovedRevCupPB`. -/
theorem mergedMemberFrame_movedRevCups
    (T₀ : (Fin D.slotWord.length → Fin D.slotWidth) → Matrix (D.Reg × D.Reg) (D.Reg × D.Reg) L.K)
    (hT : ∀ u : TypedLegs (slotLegs D) (resSorts D),
      ∑ c : Fin D.slotWord.length → MF.P, ∑ c' : Fin D.slotWord.length → MF.P, (∏ j, MF.cup (c j) (c' j)) •
        (MF.zFwd (fun j => π (c j)) b ⊗ₖ MF.leftFwd c' (legSlots D slotOf (resSorts D) u)) =
          (T₀ u.1).map L.complexEmbedding)
    (hoff : ∀ w : Fin D.slotWord.length → Fin D.slotWidth, (¬ ∀ j, w j ∈ slotLegs D (resSorts D j)) → T₀ w = 0)
    (mem : ∀ {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts),
      Mem (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨p₂, τ₂⟩)))
        (.tensor (.letter (.inl ⟨p₁, τ₁⟩)) (.letter (.inl ⟨D.slotWord.length + p₂, Fin.append (resSorts D) τ₂⟩)))
        (mergedMovedRevCupPB D MF b π τ₁ τ₂)) :
    PhysHolds (MMF).toPhysical (s := .prod .ref .ref) (t := .prod .ref .ref) T₀ := by
  intro a
  obtain ⟨⟨p₁, τ₁⟩, ⟨p₂, τ₂⟩⟩ := a
  let Fd : Diagram (MMF).toPhysical.B.Gen ((MMF).toPhysical.physWord (.prod .ref .ref) (⟨p₁, τ₁⟩, ⟨p₂, τ₂⟩))
      ((MMF).toPhysical.physWord (.prod .ref .ref)
        (⟨p₁, τ₁⟩, ⟨D.slotWord.length + p₂, Fin.append (resSorts D) τ₂⟩)) := (MMF).gen _ (mem τ₁ τ₂)
  have hfac : (MMF).toPhysical.opening (.prod .ref .ref)
      ((⟨p₁, τ₁⟩, ⟨D.slotWord.length + p₂, Fin.append (resSorts D) τ₂⟩) : (MMF).toPhysical.Attach (.prod .ref .ref)) *
        (MMF).toPhysical.B.read' Fd =
      (MMF).toPhysical.withSpectators (s := .prod .ref .ref) (t := .prod .ref .ref)
          (σ := Fin.append τ₁ τ₂) (σ' := Fin.append τ₁ (Fin.append (resSorts D) τ₂))
          (resRevLegs p₁ D.slotWord.length p₂) (fun w => (T₀ w).map L.complexEmbedding) *
        (MMF).toPhysical.opening (.prod .ref .ref) (⟨p₁, τ₁⟩, ⟨p₂, τ₂⟩) :=
    mergedMovedRevCupPB_factor D MF slotOf b π typed hslot Mem _ hT τ₁ τ₂
  obtain ⟨h1, h2⟩ := (MMF).toPhysical.read_of_factor Fd _ hfac
  refine ⟨(⟨p₁, τ₁⟩, ⟨D.slotWord.length + p₂, Fin.append (resSorts D) τ₂⟩), D.slotWord.length, resSorts D,
    resRevLegs p₁ D.slotWord.length p₂, ⟨0, fun j => Sum.inl j⟩, fun w => (T₀ w).map L.complexEmbedding, Fd, 1,
    one_ne_zero, fun i => resRevLegs_sorts τ₁ (resSorts D) τ₂ i, fun w hw => ?_, by rw [one_smul]; exact h1, h2, ?_⟩
  · change (T₀ w).map L.complexEmbedding = 0
    rw [hoff w hw, Matrix.map_zero _ (map_zero _)]
  · funext u
    simp only [LegReduction.apply, Fintype.sum_unique]
    rfl

end RevCups

end SymPlGH.Evaluation.Odd.Record
