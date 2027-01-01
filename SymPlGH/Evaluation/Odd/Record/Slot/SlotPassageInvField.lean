module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPassageField
public import SymPlGH.Evaluation.Frames.MergedFrameWords
public import SymPlGH.Evaluation.Frames.SlotLetterCableUnitary
public import SymPlGH.Evaluation.Odd.Record.PhysicalFrameCoherence

/-!
# The inverse passage of a reference with its block through a word

Lemma 13.19 (the passages are unitary), Lemma 15.19.

When a passage of a merged frame has a unitary cable (`MergedFrame.Passage.CableUnitary`: the lines keep their sorts
while passing and the cable has orthonormal rows), the physical passage `mergedPassGen` of a reference with its
block through a word has orthonormal rows (`mergedPassGen_rows`). Its opening is the passage of the datum applied to
the opening (`mergedPassPB_factor`), and the inverse passage of the datum inverts the passage (`RefPassage.cinv_c`).
Hence the adjoint of the physical passage opens to the inverse passage (`mergedMemberFrame_passageInv`, the field
`passageInv` of `PhysicalClosure`), when it is a member.

For a slot resolution the cables are `letterCable` and unitary (`SlotResolution.carrierPassage_cableUnitary`, from
`letterCable_sorts` and `letterCable_rows`); `slotPassGen_rows` and `slotMemberFrame_passageInv` are the instances.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  (R : F.SlotResolution sort k) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (pts : ∀ s, F.X s)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The cable of the passage through a carrier is unitary.** -/
theorem SlotResolution.carrierPassage_cableUnitary (P : F.Carrier Y) :
    (R.carrierPassage full pts P).CableUnitary where
  sorts h l := by
    rw [R.carrierPassage_cable full pts] at h
    exact letterCable_sorts P h l
  rows y' y'' t' t'' x' x'' := by
    simp only [R.carrierPassage_cable full pts]
    exact letterCable_rows P y' y'' t' t'' x' x''

end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily PhysicalFrame SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} (D : RecordDatum L)

section Merged

variable {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)
  (Wp : ∀ w : List (Fin D.letters), MF.Passage (WordIdx D.letterDim w))

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

/-- **The physical passage through a word has orthonormal rows.** -/
theorem mergedPassGen_rows (hunit : ∀ w, (Wp w).CableUnitary) (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts) :
    mergedPassGen D MF slotOf typed hslot Mem Wp w τ *
      (mergedPassGen D MF slotOf typed hslot Mem Wp w τ)ᴴ = 1 := by
  set E := (MMF).wordIdxEquiv w with hE
  refine Matrix.ext fun ⟨(z : Index (MMF).dim ((MMF).toPhysical.lettersWord w)),
    (i' : Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ)))⟩
    ⟨(z' : Index (MMF).dim ((MMF).toPhysical.lettersWord w)),
    (i'' : Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ)))⟩ => ?_
  set pb := slotPB D MF.sortP (T := MF.T) τ with hpb
  change ∑ q : Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ)) ×
      Index (MMF).dim ((MMF).toPhysical.lettersWord w),
      mergedPassMat D MF (Wp w) τ (E z, pb i') (pb q.1, E q.2) *
        star (mergedPassMat D MF (Wp w) τ (E z', pb i'') (pb q.1, E q.2)) =
    (1 : Matrix (Index (MMF).dim ((MMF).toPhysical.lettersWord w) ×
      Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ)))
      (Index (MMF).dim ((MMF).toPhysical.lettersWord w) ×
      Fin (Fintype.card (SlotPB D MF.sortP (T := MF.T) τ))) ℂ) (z, i') (z', i'')
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun x _ => E.sum_comp (fun u =>
    mergedPassMat D MF (Wp w) τ (E z, pb i') (pb x, u) * star (mergedPassMat D MF (Wp w) τ (E z', pb i'') (pb x, u)))]
  rw [pb.sum_comp (fun b => ∑ u, mergedPassMat D MF (Wp w) τ (E z, pb i') (b, u) *
    star (mergedPassMat D MF (Wp w) τ (E z', pb i'') (b, u))), Fintype.sum_prod_type]
  simp only [mergedPassMat, Matrix.of_apply]
  have hvan : ∀ t, ∑ x : TypedPoints D MF.sortP τ, ∑ u,
      (Wp w).cable p (E z) (pb i').1 (pb i').2.1 t x.1 u *
        star ((Wp w).cable p (E z') (pb i'').1 (pb i'').2.1 t x.1 u) =
      ∑ x : Fin p → MF.P, ∑ u,
      (Wp w).cable p (E z) (pb i').1 (pb i').2.1 t x u *
        star ((Wp w).cable p (E z') (pb i'').1 (pb i'').2.1 t x u) := fun t =>
    sum_subtype_of_vanish (fun x : Fin p → MF.P => ∀ l, MF.sortP (x l) = τ l) (fun x => ∑ u,
      (Wp w).cable p (E z) (pb i').1 (pb i').2.1 t x u *
        star ((Wp w).cable p (E z') (pb i'').1 (pb i'').2.1 t x u)) fun x hx =>
      Finset.sum_eq_zero fun u _ => by
        by_cases h0 : (Wp w).cable p (E z) (pb i').1 (pb i').2.1 t x u = 0
        · rw [h0, zero_mul]
        · exact absurd (fun l => (((hunit w).sorts h0 l).symm.trans ((pb i').2.2 l))) hx
  simp only [hvan]
  rw [(hunit w).rows, Matrix.one_apply]
  have hiff : (E z = E z' ∧ (pb i').1 = (pb i'').1 ∧ (pb i').2.1 = (pb i'').2.1) ↔ (z, i') = (z', i'') := by
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      have : pb i' = pb i'' := Prod.ext h₂ (Subtype.ext h₃)
      rw [E.injective h₁, pb.injective this]
    · intro h
      simp only [Prod.mk.injEq] at h
      rw [h.1, h.2]
      exact ⟨rfl, rfl, rfl⟩
  simp only [hiff]

/-- **The inverse passage of a reference with its block through a word** (the field `passageInv` of
`PhysicalClosure`, Lemma 13.19): the adjoint of the physical passage, when it is a member and the passages of
the datum are the compressed passages through the word carriers. -/
theorem mergedMemberFrame_passageInv (laws : D.Laws)
    (hpass : ∀ (w : List (Fin D.letters)) y'' r r' y,
      L.complexEmbedding ((wordPassage (D.refPassage laws) w).c (y'', r) (r', y)) =
        (Wp w).pass (y'', r) (r', y))
    (hunit : ∀ w, (Wp w).CableUnitary)
    (mem : ∀ (w : List (Fin D.letters)) {p : ℕ} (τ : Fin p → D.sorts),
      Mem (.tensor ((MMF).toPhysical.lettersWord w) (.letter (.inl ⟨p, τ⟩)))
        (.tensor (.letter (.inl ⟨p, τ⟩)) ((MMF).toPhysical.lettersWord w))
        (mergedPassGen D MF slotOf typed hslot Mem Wp w τ)ᴴ)
    (w : List (Fin D.letters)) :
    PhysHolds (MMF).toPhysical (m := 0) (s := .prod (.word w) .ref) (t := .prod .ref (.word w))
      fun _ => (wordPassage (D.refPassage laws) w).cinv := by
  refine (MMF).physHolds_const_of_mem fun a => ?_
  obtain ⟨⟨⟩, ⟨p, τ⟩⟩ := a
  have hb : p + 0 = 0 + p := Nat.add_comm p 0
  refine ⟨(⟨p, τ⟩, ()), hb, (mergedPassGen D MF slotOf typed hslot Mem Wp w τ)ᴴ, 1, mem w τ, one_ne_zero,
    fun i => ?_, ?_⟩
  · change Fin.append τ Fin.elim0 i = Fin.append Fin.elim0 τ (Fin.cast hb i)
    rw [Fin.elim0_append, Fin.append_elim0]
    exact congrArg τ (Fin.ext (by simp))
  rw [one_smul]
  have hf := mergedPassPB_factor D MF slotOf typed hslot Mem Wp laws hpass w τ
  have hrows := mergedPassGen_rows D MF slotOf typed hslot Mem Wp hunit w τ
  set G := mergedPassGen D MF slotOf typed hslot Mem Wp w τ
  set A := (MMF).toPhysical.opening (.prod .ref (.word w)) (⟨p, τ⟩, ())
  set B := (MMF).toPhysical.opening (.prod (.word w) .ref) ((), ⟨p, τ⟩)
  set W := (MMF).toPhysical.withSpectators (s := .prod .ref (.word w)) (t := .prod (.word w) .ref) (P := 0)
    (σ := Attach.sorts (MMF).toPhysical (s := .prod .ref (.word w)) (⟨p, τ⟩, ()))
    (σ' := Attach.sorts (MMF).toPhysical (s := .prod (.word w) .ref) ((), ⟨p, τ⟩))
    (finCongr ((Nat.add_comm 0 p).trans (Nat.zero_add _).symm))
    (fun _ => (wordPassage (D.refPassage laws) w).c.map L.complexEmbedding)
  set Wi := (MMF).toPhysical.withSpectators (s := .prod (.word w) .ref) (t := .prod .ref (.word w)) (P := 0)
    (σ := Attach.sorts (MMF).toPhysical (s := .prod (.word w) .ref) ((), ⟨p, τ⟩))
    (σ' := Attach.sorts (MMF).toPhysical (s := .prod .ref (.word w)) (⟨p, τ⟩, ()))
    (finCongr (hb.trans (Nat.zero_add _).symm))
    (fun _ => (wordPassage (D.refPassage laws) w).cinv.map L.complexEmbedding)
  have hinv : (wordPassage (D.refPassage laws) w).cinv.map L.complexEmbedding *
      (wordPassage (D.refPassage laws) w).c.map L.complexEmbedding = 1 := by
    rw [← Matrix.map_mul, (wordPassage (D.refPassage laws) w).cinv_c, Matrix.map_one _ (map_zero _) (map_one _)]
  have hWW : Wi * W = 1 := by
    ext ⟨y, u⟩ ⟨x, u'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Wi, W, withSpectators_zero_apply]
    have hs : ∀ i : Fin (0 + p), Fin.append (Fin.elim0 : Fin 0 → D.sorts) τ i =
        Fin.append τ (Fin.elim0 : Fin 0 → D.sorts) (Fin.cast (by omega) i) := fun i => by
      rw [Fin.elim0_append, Fin.append_elim0]
      exact congrArg τ (Fin.ext (by simp))
    let v₀ : TypedLegs (slotLegs D) (Fin.append (Fin.elim0 : Fin 0 → D.sorts) τ) :=
      ⟨fun i => u.1 (Fin.cast (Nat.add_comm 0 p) i), fun i => by rw [hs i]; exact u.2 _⟩
    rw [Finset.sum_comm, Finset.sum_eq_single v₀ (fun v _ hv => Finset.sum_eq_zero fun z _ => by
        split_ifs with hc <;> first | exact absurd (Subtype.ext hc).symm hv | simp) (by simp)]
    have hv₀ : (fun i => u.1 (Fin.cast (Nat.add_comm 0 p) i)) = v₀.1 := rfl
    have hcond : ((fun i => v₀.1 (Fin.cast (Nat.add_comm p 0) i)) = u'.1) ↔ u = u' := by
      constructor
      · intro h
        exact Subtype.ext (funext fun i => by
          have := congrFun h i
          simpa [v₀] using this)
      · rintro rfl
        funext i
        simp [v₀]
    simp only [hv₀, ite_true]
    have hz := congrFun (congrFun hinv y) x
    rw [Matrix.mul_apply] at hz
    rw [Matrix.one_apply]
    by_cases hu : u = u'
    · have h' : (fun i => v₀.1 (Fin.cast (Nat.add_comm p 0) i)) = u'.1 := hcond.mpr hu
      simp only [h', ite_true, hz, Matrix.one_apply, Prod.mk.injEq, hu, and_true]
    · have h' : ¬ (fun i => v₀.1 (Fin.cast (Nat.add_comm p 0) i)) = u'.1 := fun h => hu (hcond.mp h)
      simp only [h', ite_false, mul_zero, Finset.sum_const_zero]
      have : ¬ (y, u) = (x, u') := fun h => hu (Prod.mk.inj h).2
      rw [ite_eq_right this]
  calc A * Gᴴ = Wi * W * A * Gᴴ := by rw [hWW, Matrix.one_mul]
    _ = Wi * (B * G) * Gᴴ := by rw [hf]; simp only [Matrix.mul_assoc]
    _ = Wi * B := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hrows, Matrix.mul_one]

end Merged

section Copy

variable (F : CodeFamily D.sorts) {n : ℕ} {sort : Fin (n + 2) → D.sorts} (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (P : ∀ a : Fin D.letters, F.Carrier (Fin (D.letterDim a)))
  (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s) (pts : ∀ s, F.X s)
  (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X' Y' → Prop)

local notation "MF" => resMemberFrame D F R full slotOf typed hslot Mem

end Copy

end SymPlGH.Evaluation.Odd.Record
