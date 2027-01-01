module

public import SymPlGH.Evaluation.Odd.Codes.FrobFramePassage
public import SymPlGH.Evaluation.Odd.Codes.FrobLineCup
public import SymPlGH.Evaluation.Frames.MergedFramePassage

@[expose] public section

attribute [local simp] Function.swap

/-!
# The merged frame of a Frobenius code family

Section 13 (the full frame with `n_s` slots of each sort, multiplied slotwise; its regular part `K`),
Lemma 13.19 (opened points: the merges `β_j = m(I ⊗ γ_j)` identify the full frame unitarily with copies of `K` and
turn every code crossing into exchange of copies; the passage of a merged line through a carrier), Lemma 13.27 (the
slot permutations act by `α_g`, `α_g γ_j = γ_(g j)`).

A resolution `R` of the regular frame of a Frobenius code family in coordinates `C` is a merged frame
(`Frames.MergedFrame`):

* `FrobCodeFamily.lineMul_mk`, `lineAdj_mk`, `lineCross_mk` and `lineMul_eq_zero`, `lineAdj_eq_zero`,
  `lineCross_eq_zero`: the structure constants of the codes on the lines of one sort, zero between sorts.
* `FrameResolution.sum_mergeRight_mul_conjTranspose`: the merges of the code lines into two places are orthogonal;
  `FrameResolution.lineMerges`: the merges as line merges, with the laws of the codes (`lineMerges_frobLaws`), braided
  by the crossings of the lines (`lineMerges_braided`), and moved by the slot action
  (`FrameResolution.toSlotFrame_α_mul_image`).
* `FrameResolution.toMergedFrame`: **the merged frame of the resolution**, the star of the code lines being the
  transposed cup (`lineAdj_eq_codeCup`), so that rule 3 of Lemma 13.27 holds (`MergedFrame.pairTest`);
  `FrameResolution.carrierPassage`: its passage through a carrier; `FrameResolution.mergedLetters`: its letters given
  by a family of carriers.
* `FrameResolution.pos`, `Coords.exists_mergedFrame`: a nonzero merged frame exists.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open SymPlGH.Evaluation.Frames (LineMerges MergedFrame mergeRight placeMove typedSlotPerm)
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- The line multiplication on three places of sort `s` is the multiplication of the code. -/
theorem lineMul_mk (s : σ) (g h h' : (F.code s).H) :
    F.lineMul ⟨s, g⟩ (⟨s, h⟩, ⟨s, h'⟩) = (F.code s).m g (h, h') := by
  simp [lineMul]

/-- The line multiplication vanishes unless both factors have the sort of the product. -/
theorem lineMul_eq_zero (c a b : F.LineP) (h : ¬(a.1 = c.1 ∧ b.1 = c.1)) : F.lineMul c (a, b) = 0 := by
  simp only [lineMul, of_apply, h, ↓reduceDIte]

/-- The line adjoint on two places of sort `s` is the cup of the code. -/
theorem lineAdj_mk (s : σ) (h h' : (F.code s).H) : F.lineAdj ⟨s, h⟩ ⟨s, h'⟩ = (F.code s).cup h' h := by
  simp [lineAdj]

/-- The line adjoint between places of different sorts is zero. -/
theorem lineAdj_eq_zero (c c' : F.LineP) (h : c'.1 ≠ c.1) : F.lineAdj c c' = 0 := by
  simp only [lineAdj, of_apply, h, ↓reduceDIte]

/-- The line crossing on places of sorts `s`, `t` is the self-crossing matrix of the codes. -/
theorem lineCross_mk (s t : σ) (h : (F.code s).H) (h' : (F.code t).H) (g : (F.code t).H) (g' : (F.code s).H) :
    F.lineCross (⟨t, g⟩, ⟨s, g'⟩) (⟨s, h⟩, ⟨t, h'⟩) = F.T s t (g, g') (h, h') := by
  simp [lineCross]

/-- The line crossing vanishes unless the sorts are exchanged. -/
theorem lineCross_eq_zero (ba ab : F.LineP × F.LineP) (h : ¬(ba.1.1 = ab.2.1 ∧ ba.2.1 = ab.1.1)) :
    F.lineCross ba ab = 0 := by
  simp only [lineCross, of_apply, h, ↓reduceDIte]

namespace Coords

namespace FrameResolution

variable {F} {C : F.Coords} {k : ℕ} (R : C.FrameResolution k)

/-- **The merges into two places are orthogonal** (Lemma 13.19, the law of line merges), over the lines of all
sorts. -/
theorem sum_mergeRight_mul_conjTranspose (j j' : C.PlaceQ) :
    ∑ c : F.LineP, mergeRight (C.compMul R.ι) R.image c j * (mergeRight (C.compMul R.ι) R.image c j')ᴴ =
      if j = j' then 1 else 0 := by
  obtain ⟨s, x⟩ := j
  obtain ⟨s', x'⟩ := j'
  rw [sum_sigma_of_ne s]
  · by_cases hs : s = s'
    · subst hs
      have hj : ((⟨s, x⟩ : C.PlaceQ) = ⟨s, x'⟩) ↔ x = x' := by simp
      simp only [R.mergeRight_image_mk, hj]
      exact R.sum_z_mul_conjTranspose s x x'
    · have hne : (⟨s, x⟩ : C.PlaceQ) ≠ ⟨s', x'⟩ := fun h => hs (congrArg Sigma.fst h)
      simp only [hne, ↓reduceIte]
      exact Finset.sum_eq_zero fun h _ => by
        rw [R.mergeRight_image_ne ⟨s, h⟩ ⟨s', x'⟩ hs, conjTranspose_zero, Matrix.mul_zero]
  · intro c hc
    rw [R.mergeRight_image_ne c ⟨s, x⟩ hc, Matrix.zero_mul]

/-- **The merges of the code lines into the places** (Lemma 13.19), as line merges. -/
def lineMerges : LineMerges k F.LineP C.PlaceQ :=
  ⟨mergeRight (C.compMul R.ι) R.image, R.sum_mergeRight_mul_conjTranspose⟩

/-- **The merges carry the laws of the codes** (Lemma 13.19): product, unit, star and counit. -/
theorem lineMerges_frobLaws : R.lineMerges.FrobLaws F.lineMul F.lineUnit F.lineAdj where
  mul := by
    rintro ⟨sa, ha⟩ ⟨sb, hb⟩ ⟨s, x⟩
    show mergeRight (C.compMul R.ι) R.image ⟨sb, hb⟩ ⟨s, x⟩ * mergeRight (C.compMul R.ι) R.image ⟨sa, ha⟩ ⟨s, x⟩ =
      ∑ c, F.lineMul c (⟨sa, ha⟩, ⟨sb, hb⟩) • mergeRight (C.compMul R.ι) R.image c ⟨s, x⟩
    rw [sum_sigma_of_ne s]
    · by_cases hab : sa = s ∧ sb = s
      · obtain ⟨rfl, rfl⟩ := hab
        simp only [R.mergeRight_image_mk, F.lineMul_mk]
        exact (R.sum_mul_smul_z _ ha hb x).symm
      · trans (0 : Matrix (Fin k) (Fin k) ℂ)
        · by_cases has : sa = s
          · rw [R.mergeRight_image_ne ⟨sb, hb⟩ ⟨s, x⟩ fun h => hab ⟨has, h⟩, Matrix.zero_mul]
          · rw [R.mergeRight_image_ne ⟨sa, ha⟩ ⟨s, x⟩ has, Matrix.mul_zero]
        · symm
          exact Finset.sum_eq_zero fun g _ => by rw [F.lineMul_eq_zero _ _ _ fun h => hab h, zero_smul]
    · intro c hc
      rw [R.mergeRight_image_ne c ⟨s, x⟩ hc, smul_zero]
  unit := by
    rintro ⟨s, x⟩
    show ∑ c, F.lineUnit c • mergeRight (C.compMul R.ι) R.image c ⟨s, x⟩ = 1
    rw [sum_sigma_of_ne s]
    · simp only [R.mergeRight_image_mk]
      exact R.sum_unit_smul_z s x
    · intro c hc
      rw [R.mergeRight_image_ne c ⟨s, x⟩ hc, smul_zero]
  adj := by
    rintro ⟨sc, h⟩ ⟨s, x⟩
    show (mergeRight (C.compMul R.ι) R.image ⟨sc, h⟩ ⟨s, x⟩)ᴴ =
      ∑ c', F.lineAdj ⟨sc, h⟩ c' • mergeRight (C.compMul R.ι) R.image c' ⟨s, x⟩
    rw [sum_sigma_of_ne s]
    · by_cases hs : sc = s
      · subst hs
        simp only [R.mergeRight_image_mk, F.lineAdj_mk]
        exact R.conjTranspose_z _ h x
      · rw [R.mergeRight_image_ne ⟨sc, h⟩ ⟨s, x⟩ hs, conjTranspose_zero]
        symm
        exact Finset.sum_eq_zero fun h' _ => by rw [F.lineAdj_eq_zero _ _ (Ne.symm hs), zero_smul]
    · intro c hc
      rw [R.mergeRight_image_ne c ⟨s, x⟩ hc, smul_zero]
  counit := by
    rintro ⟨s, h⟩
    show ∑ j, mergeRight (C.compMul R.ι) R.image ⟨s, h⟩ j = star (F.lineUnit ⟨s, h⟩) • (1 : Matrix (Fin k) (Fin k) ℂ)
    rw [sum_sigma_of_ne s]
    · simp only [R.mergeRight_image_mk]
      exact R.sum_z s h
    · intro j hj
      exact R.mergeRight_image_ne ⟨s, h⟩ j (Ne.symm hj)

/-- **The merges turn the crossing of two lines into the exchange of the places** (Lemma 13.19). -/
theorem lineMerges_braided : R.lineMerges.Braided F.lineCross := by
  rintro ⟨sa, ha⟩ ⟨sb, hb⟩ ⟨s, x⟩ ⟨t, y⟩
  show ∑ b' : F.LineP, ∑ a' : F.LineP, F.lineCross (b', a') (⟨sa, ha⟩, ⟨sb, hb⟩) •
      (mergeRight (C.compMul R.ι) R.image a' ⟨s, x⟩ * mergeRight (C.compMul R.ι) R.image b' ⟨t, y⟩) =
    mergeRight (C.compMul R.ι) R.image ⟨sb, hb⟩ ⟨t, y⟩ * mergeRight (C.compMul R.ι) R.image ⟨sa, ha⟩ ⟨s, x⟩
  rw [sum_sigma_of_ne sb]
  · have hin : ∀ hb' : (F.code sb).H, ∑ a' : F.LineP, F.lineCross (⟨sb, hb'⟩, a') (⟨sa, ha⟩, ⟨sb, hb⟩) •
        (mergeRight (C.compMul R.ι) R.image a' ⟨s, x⟩ * mergeRight (C.compMul R.ι) R.image ⟨sb, hb'⟩ ⟨t, y⟩) =
        ∑ ha' : (F.code sa).H, F.T sa sb (hb', ha') (ha, hb) •
          (mergeRight (C.compMul R.ι) R.image ⟨sa, ha'⟩ ⟨s, x⟩ *
            mergeRight (C.compMul R.ι) R.image ⟨sb, hb'⟩ ⟨t, y⟩) := by
      intro hb'
      rw [sum_sigma_of_ne sa]
      · simp only [F.lineCross_mk]
      · intro a' ha'
        rw [F.lineCross_eq_zero _ _ fun h => ha' h.2, zero_smul]
    simp only [hin]
    by_cases h1 : sa = s ∧ sb = t
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [R.mergeRight_image_mk]
      rw [← R.sum_cross_smul_z _ _ ha hb x y, Fintype.sum_prod_type]
    · trans (0 : Matrix (Fin k) (Fin k) ℂ)
      · refine Finset.sum_eq_zero fun hb' _ => Finset.sum_eq_zero fun ha' _ => ?_
        by_cases has : sa = s
        · rw [R.mergeRight_image_ne ⟨sb, hb'⟩ ⟨t, y⟩ fun h => h1 ⟨has, h⟩, Matrix.mul_zero, smul_zero]
        · rw [R.mergeRight_image_ne ⟨sa, ha'⟩ ⟨s, x⟩ has, Matrix.zero_mul, smul_zero]
      · symm
        by_cases has : sa = s
        · rw [R.mergeRight_image_ne ⟨sb, hb⟩ ⟨t, y⟩ fun h => h1 ⟨has, h⟩, Matrix.zero_mul]
        · rw [R.mergeRight_image_ne ⟨sa, ha⟩ ⟨s, x⟩ has, Matrix.mul_zero]
  · intro b' hb'
    exact Finset.sum_eq_zero fun a' _ => by rw [F.lineCross_eq_zero _ _ fun h => hb' h.1, zero_smul]

/-- **The slot action moves the images** (Lemma 13.27, `α_g γ_j = γ_(g j)`). -/
theorem toSlotFrame_α_mul_image (g : SymPlGH.Evaluation.Frames.SlotPerm fun s => Fintype.card (C.X s))
    (c : F.LineP) (j : C.PlaceQ) :
    R.toSlotFrame.α g * R.image c j = R.image c (placeMove C.placeEquiv g j) := by
  obtain ⟨sc, h⟩ := c
  obtain ⟨s, x⟩ := j
  have hmove : placeMove C.placeEquiv g ⟨s, x⟩ =
      ⟨s, typedSlotPerm C.X (fun s => Fintype.equivFin (C.X s)) g s x⟩ := rfl
  rw [hmove, R.toSlotFrame_α]
  by_cases hs : sc = s
  · subst hs
    rw [R.image_mk, R.image_mk, mul_colAt, mul_colAt, mul_colAt, R.α_mul_conjTranspose_ι_mul_gmat]
  · rw [R.image_ne ⟨sc, h⟩ ⟨s, x⟩ hs, R.image_ne ⟨sc, h⟩ _ hs, Matrix.mul_zero]

/-- **The merged frame of a resolution of the regular frame** (Section 13): the full frame on the words of the
frame code with its slotwise product and unit, the coordinates of the resolution and its resolved frame with the
slots numbered by the points, the slot exchanges, the places and the code lines with the structure constants of the
codes and their crossing, the star of the codes as the transposed cup, the images of the line coordinates at the
places, and the passage of a line through the frame. -/
def toMergedFrame : MergedFrame σ (fun s => Fintype.card (C.X s)) k where
  T := C.frameCode.H
  frameMul := C.fullMul
  frameUnit t := C.fullUnit t ()
  ι := R.ι
  iso := R.iso
  regular_left := R.fullMul_mul_range_kronecker_one
  regular_right := R.fullMul_mul_one_kronecker_range
  Fr := R.toSlotFrame
  mul_eq := R.compMul_eq_fullMul
  unit_eq := by
    funext i
    show C.compUnit R.ι i () = ∑ t, R.ιᴴ i t * C.fullUnit t ()
    rw [R.compUnit_eq_fullUnit]
    rfl
  slotExch g := C.exchMat (typedSlotPerm C.X (fun s => Fintype.equivFin (C.X s)) g)
  exch_regular _ := R.exchMat_mul_ι_mul_conjTranspose _
  α_eq _ := rfl
  Q := C.PlaceQ
  slotEquiv := C.placeEquiv
  P := F.LineP
  sortP := Sigma.fst
  lineMul := F.lineMul
  lineUnit := F.lineUnit
  lineAdj := F.lineAdj
  lineCross := F.lineCross
  image := R.image
  slotState := C.slotState
  image_eq _ _ := rfl
  zero c j h := C.slotState_eq_zero c j h
  merges_orth := R.sum_mergeRight_mul_conjTranspose
  frobLaws := R.lineMerges_frobLaws
  adj_cup := F.lineAdj_eq_codeCup
  braided := R.lineMerges_braided
  cross_sort a b a' b' h := F.lineCross_sort a b a' b' h
  image_move := R.toSlotFrame_α_mul_image
  linePass := C.linePass
  image_pass := R.image_pass

/-- **The passage of the merged frame through a carrier** (Lemma 13.19): the compressed cable of the carrier over the
frame word, through which a merged line passes by the passage of its code. -/
def carrierPassage {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y) : R.toMergedFrame.Passage Y where
  pass := R.carrierPass V
  framePass := C.framePass V
  pass_regular := R.framePass_range V
  pass_eq := rfl
  pass_mul := R.carrierPass_mul V
  linePass := V.linePassage
  image_pass := R.carrierPass_image V

include R in
/-- **The regular frame is nonzero** (Section 13): a resolution has at least one coordinate. -/
theorem pos : 0 < k := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hP : C.frameCode.P = 0 := by
      rw [← R.range]
      ext a b
      simp [Matrix.mul_apply]
    obtain ⟨h1, h2⟩ := C.frameCode_unit_norm
    rw [C.η_eq_P_mul_fullUnit, hP, Matrix.zero_mul, conjTranspose_zero, Matrix.zero_mul] at h1
    exact absurd (Nat.cast_eq_zero.mp (h1.symm.trans (Matrix.zero_apply _ _))) h2.ne'
  · exact hk

end FrameResolution

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
