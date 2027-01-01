module

public import SymPlGH.Evaluation.Odd.Record.FrobFusedRoot
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotClosure
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResCupCore
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResRevCupCore
public import SymPlGH.Evaluation.Odd.Record.ChargedSlotTies
public import SymPlGH.Evaluation.Odd.Codes.FrobMergedFrameFull
public import SymPlGH.Evaluation.Frames.MergedFrameReadImages
public import SymPlGH.Evaluation.Frames.FrameCarrier
public import SymPlGH.Core.GroupedAtomReturnNaturality
public import SymPlGH.Even.Record.ReadImgLineReaders
public import SymPlGH.Problem.Original.OriginalGroupedAtomReturn

/-!
# The ties of the fused datum with the merged frame of a resolution of the regular frame

Theorem 13.16 and Lemma 13.19 (opened points: moving `γ_i(d)` from the left to the right of `Y` by `c_Y` equals
passing `d` through `Y` and merging it into that same slot there), Lemma 13.27 (the slot
permutations), Lemmas 15.17 and 15.19.

When the slots of a record datum are those of a merged frame, the place of the frame carrying the global slot `(s, i)`
is the place numbered `(s, i)` (`mergedSlotPlace`): a bijection of the leg values with the places, typed and onto
(`mergedSlotPlace_typed`, `mergedSlotPlace_injective`, `mergedSlotPlace_onto`). When the slot permutations of the datum
act by the slot action of the regular part, the slot action of the datum is that of the frame
(`mergedActionTie_of`).

At charged data on the resolved frame of a resolution of the regular frame of a family of codes of
Theorem 13.16 and Lemma 13.19, the fused
datum is tied to the merged frame of the resolution (`ResolvedChargedData.fusedMergedTies`): its unit, product and root
are the unit and product of the regular part and the root `h`, and its readers are the merges of the lines carrying the
coordinates of the actions on the fused pairs, read by the actions of the coordinates (`MergedFrame.ReadImg`, the merges
at a read sort are the images of the coordinates).

A carrier read on new coordinates is a carrier (`FrobCodeFamily.Carrier.ofEquiv`: every code passes it through the
reindexing), and the passage of the regular frame through it is the reindexed passage (`carrierPass_ofEquiv`). The
passage of the merged frame through a carrier is unitary (`carrierPassage_unitary`), also with the uncut slot states
(`carrierPassageFull`, `carrierPassageFull_unitary`). The carrier of a fused letter is the carrier of its pair read on
the coordinates of the fused letter (`ResolvedChargedData.frobLetterCarrier`), the carrier of a word of fused letters
the tensor of the carriers of its letters (`frobWordCarrier`), and the passage of the fused datum through a word is the
passage of the merged frame through the carrier of the word (`frob_wordPassage_tie`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Kronecker

section Reindex

variable {Y Y' : Type}

/-- The passage across the empty cable read on new coordinates. -/
theorem unitCarrierPassage_reindexCarrier [DecidableEq Y] [DecidableEq Y'] (e : Y' ≃ Y) :
    reindexCarrierPassage e (unitCarrierPassage (H := Y)) = unitCarrierPassage (H := Y') := by
  ext ⟨y, ⟨⟩⟩ ⟨⟨⟩, y'⟩
  simp [reindexCarrierPassage, unitCarrierPassage, Matrix.one_apply, e.injective.eq_iff]

/-- **The passage laws of a code are kept by reading the carrier on new coordinates.** -/
theorem FrobPassLaws.reindexCarrier [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] {K : FrobCode}
    (e : Y' ≃ Y) {T : Matrix (Y × K.H) (K.H × Y) ℂ}
    (h : FrobPassLaws K T) : FrobPassLaws K (reindexCarrierPassage e T) where
  iso := by
    rw [reindexCarrierPassage, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h.iso,
      Matrix.submatrix_one_equiv]
  coiso := by
    rw [reindexCarrierPassage, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h.coiso,
      Matrix.submatrix_one_equiv]
  support := MatrixPassNatural.reindexCarrier h.support e
  mul := by
    have h' := MatrixPassNatural.reindexCarrier h.mul e
    rwa [reindexCarrierPassage_successiveCable] at h'
  unit := by
    have h' := MatrixPassNatural.reindexCarrier h.unit e
    rwa [unitCarrierPassage_reindexCarrier] at h'

end Reindex

namespace FrobCodeFamily

variable {τ : Type} [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily τ} {Y Y' : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

/-- **A carrier read on new coordinates**: every code passes `Y'` as it passes `Y` through `e`. -/
def Carrier.ofEquiv (e : Y' ≃ Y) (V : F.Carrier Y) : F.Carrier Y' where
  pass s := reindexCarrierPassage e (V.pass s)
  laws s := (V.laws s).reindexCarrier e
  braid s t := probeHalfBraid_reindexCarrier e (V.braid s t)

/-- The passage of a reindexed carrier is the reindexed passage. -/
theorem Carrier.ofEquiv_pass (e : Y' ≃ Y) (V : F.Carrier Y) (s : τ) :
    (V.ofEquiv e).pass s = reindexCarrierPassage e (V.pass s) := rfl

/-- The cable of a carrier read on new coordinates is the cable read on them. -/
theorem Carrier.cable_ofEquiv (e : Y' ≃ Y) (V : F.Carrier Y) :
    ∀ w : List τ, (V.ofEquiv e).cable w = reindexCarrierPassage e (V.cable w)
  | [] => (unitCarrierPassage_reindexCarrier e).symm
  | s :: w => by
    rw [Carrier.cable_cons, Carrier.cable_cons, cable_ofEquiv e V w, Carrier.ofEquiv_pass]
    exact (reindexCarrierPassage_successiveCable e _ _).symm

namespace Coords.FrameResolution

variable {Cd : F.Coords} {k : ℕ} (R : Cd.FrameResolution k)

/-- **The passage of the regular frame through a carrier read on new coordinates** is the passage read on them. -/
theorem carrierPass_ofEquiv (e : Y' ≃ Y) (V : F.Carrier Y) :
    R.carrierPass (V.ofEquiv e) = reindexCarrierPassage e (R.carrierPass V) := by
  have hf : Cd.framePass (V.ofEquiv e) = reindexCarrierPassage e (Cd.framePass V) := V.cable_ofEquiv e Cd.frameWord
  ext ⟨y', a'⟩ ⟨a, y⟩
  rw [carrierPass, carrierPass, hf, passCompress_apply]
  show _ = passCompress R.ι (Cd.framePass V) (e y', a') (a, e y)
  rw [passCompress_apply]
  rfl

/-- **The passage of the merged frame through a carrier is unitary** (Lemma 13.19): the cable of the carrier over the
frame word and the passages of its codes are unitary, and a line keeps its sort. -/
theorem carrierPassage_unitary (V : F.Carrier Y) : (R.carrierPassage V).Unitary where
  frame y' y'' t' t'' := by
    have h := congrFun (congrFun (V.cable_unitary Cd.frameWord).2 (y', t')) (y'', t'')
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] at h
    simp only [Matrix.conjTranspose_apply] at h
    exact h.trans (if_congr (Iff.of_eq (Prod.mk.injEq _ _ _ _)) rfl rfl)
  line y₁ y₂ c' c'' := by
    obtain ⟨s', h'⟩ := c'
    obtain ⟨s'', h''⟩ := c''
    show ∑ c, ∑ y, V.linePassage y₁ ⟨s', h'⟩ c y * star (V.linePassage y₂ ⟨s'', h''⟩ c y) = _
    rw [Fintype.sum_sigma]
    by_cases hs : s' = s''
    · subst hs
      rw [Finset.sum_eq_single s' (fun s _ hs' => Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun y _ => by
        rw [Carrier.linePassage_ne V (fun e => hs' e.symm), zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [Carrier.linePassage_mk]
      have h := congrFun (congrFun (V.laws s').coiso (y₁, h')) (y₂, h'')
      rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type] at h
      simp only [Matrix.conjTranspose_apply, Prod.mk.injEq] at h
      refine h.trans ?_
      by_cases hc : y₁ = y₂ ∧ h' = h''
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hc.1, congrArg (fun x : (F.code s').H => (⟨s', x⟩ : F.LineP)) hc.2⟩)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false fun e =>
          hc ⟨e.1, eq_of_heq (Sigma.mk.inj (e.2 : (⟨s', h'⟩ : F.LineP) = ⟨s', h''⟩)).2⟩)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hs (congrArg Sigma.fst h.2))]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hs' : s' = s
      · subst hs'
        rw [Carrier.linePassage_ne V (c' := ⟨s'', h''⟩) (c := ⟨s', h⟩) (fun e => hs e.symm), star_zero, mul_zero]
      · rw [Carrier.linePassage_ne V (c' := ⟨s', h'⟩) (c := ⟨s, h⟩) hs', zero_mul]
  sorts h := by
    by_contra hne
    exact h (Carrier.linePassage_ne V hne)

/-- **The passage of the merged frame with the uncut slot states through a carrier** (Lemma 13.19): the compressed
cable of the carrier over the frame word. -/
def carrierPassageFull (V : F.Carrier Y) : R.toMergedFrameFull.Passage Y where
  pass := R.carrierPass V
  framePass := Cd.framePass V
  pass_regular := R.framePass_range V
  pass_eq := rfl
  pass_mul := R.carrierPass_mul V
  linePass := V.linePassage
  image_pass := R.carrierPass_image V

/-- The full passage of a carrier is unitary. -/
theorem carrierPassageFull_unitary (V : F.Carrier Y) : (R.carrierPassageFull V).Unitary :=
  ⟨(R.carrierPassage_unitary V).frame, (R.carrierPassage_unitary V).line, (R.carrierPassage_unitary V).sorts⟩

end Coords.FrameResolution

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section MergedSlots

variable {L : ExactFieldPresentation} (D : RecordDatum L) (MF : MergedFrame D.sorts D.slots D.rdim)

/-- **The place of the frame carrying a leg value**: the global slot `(s, i)` sits at the place numbered `(s, i)`. -/
def mergedSlotPlace (v : Fin D.slotWidth) : MF.Q := MF.place (D.slotAt v).1 (D.slotAt v).2

/-- The merged place of a global slot is the place of the slot in the merged frame. -/
theorem mergedSlotPlace_globalSlot (s : D.sorts) (i : Fin (D.slots s)) :
    mergedSlotPlace D MF (D.globalSlot ⟨s, i⟩) = MF.place s i := by
  unfold mergedSlotPlace
  rw [slotAt_globalSlot_any]

/-- The merged place of a slot leg of sort `s` has sort `s`. -/
theorem mergedSlotPlace_typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (mergedSlotPlace D MF v) = s := by
  intro s v hv
  obtain ⟨i, rfl⟩ := (D.mem_slotLegSet (le_refl _)).mp hv
  have e : Fin.castLE (le_refl D.slotWidth) (D.globalSlot ⟨s, i⟩) = D.globalSlot ⟨s, i⟩ := Fin.ext rfl
  rw [e, mergedSlotPlace_globalSlot]
  exact MF.sortQ_place s i

/-- The merged places of the slots are distinct. -/
theorem mergedSlotPlace_injective : Function.Injective (mergedSlotPlace D MF) := by
  intro v v' h
  have h' : D.slotAt v = D.slotAt v' := by
    have e := congrArg MF.slotEquiv h
    simpa only [mergedSlotPlace, MergedFrame.place, Equiv.apply_symm_apply] using e
  rw [← RecordDatum.globalSlot_slotAt' D v, ← RecordDatum.globalSlot_slotAt' D v', h']

/-- Every place of the merged frame is the merged place of a slot leg of its sort. -/
theorem mergedSlotPlace_onto : ∀ j, ∃ u, u ∈ slotLegs D (MF.sortQ j) ∧ mergedSlotPlace D MF u = j := by
  intro j
  refine ⟨D.globalSlot ⟨(MF.slotEquiv j).1, (MF.slotEquiv j).2⟩,
    (D.mem_slotLegSet (le_refl _)).mpr ⟨_, Fin.ext rfl⟩, ?_⟩
  rw [mergedSlotPlace_globalSlot]
  exact MF.slotEquiv.symm_apply_apply j

/-- **The slot action of the datum is the slot action of the frame** (Lemma 13.27): when the slot permutations of the
datum act by the slot action of the regular part, every slot permutation moves the place of a global slot to the
place of its image. -/
theorem mergedActionTie_of
    (hα : ∀ (g : D.Perms) r r', L.complexEmbedding (D.slotAction g r r') = MF.Fr.α g r r') :
    MergedActionTie D MF (mergedSlotPlace D MF) := by
  intro g
  refine ⟨g, fun v => ?_, hα g⟩
  obtain ⟨x, rfl⟩ : ∃ x, v = D.globalSlot x := ⟨D.slotAt v, (RecordDatum.globalSlot_slotAt' D v).symm⟩
  obtain ⟨s, i⟩ := x
  rw [RecordDatum.slotBlock_globalSlot, mergedSlotPlace_globalSlot, mergedSlotPlace_globalSlot, MF.move_place]

end MergedSlots

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

/-- A sum over the lines of a reader supported on the lines carrying the coordinates. -/
alias sum_mul_lineReaders := SymPlGH.Evaluation.Odd.Record.ChargedInputData.sum_mul_ite_readers

/-- **A product of matrices read on new coordinates** is the product of the matrices read on them. -/
theorem finProdM_submatrix {m m' : Type} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] (e : m' ≃ m) :
    ∀ (n : ℕ) (f : Fin n → Matrix m m ℂ), (finProdM n f).submatrix e e = finProdM n fun t => (f t).submatrix e e
  | 0, _ => Matrix.submatrix_one_equiv e
  | 1, _ => rfl
  | n + 2, f => by
    show (f 0 * finProdM (n + 1) fun t => f t.succ).submatrix e e =
      (f 0).submatrix e e * finProdM (n + 1) fun t => (f t.succ).submatrix e e
    rw [← finProdM_submatrix e (n + 1), Matrix.submatrix_mul_equiv]

/-- **The product along a word of sorts at legs** is the product over the positions of the word. -/
theorem legProdS_eq_finProdM {τ : Type} {sl : τ → ℕ} {m : Type} [Fintype m] [DecidableEq m]
    (f : ∀ s, Fin (sl s) → Matrix m m ℂ) :
    ∀ (w : List τ) (l : (t : Fin w.length) → Fin (sl (w.get t))),
      legProdS f w l = finProdM w.length fun t => f (w.get t) (l t)
  | [], _ => rfl
  | [_], _ => rfl
  | s :: s' :: w, l => by
    show f s (l ⟨0, Nat.succ_pos _⟩) * legProdS f (s' :: w) (fun t => l t.succ) =
      f s (l ⟨0, Nat.succ_pos _⟩) * finProdM (w.length + 1) fun t => f ((s' :: w).get t) (l t.succ)
    exact congrArg (f s (l ⟨0, Nat.succ_pos _⟩) * ·) (legProdS_eq_finProdM f (s' :: w) fun t => l (Fin.succ t))

namespace ResolvedChargedData

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {Lt : ResolvedLetters R.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame Lt letterSort lrd) (E : X.ExtendedReaders)
  (rd : ∀ j t, R.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))


/-- **The readers of the fused letters on the lines of the merged frame** (Lemma 15.17): at each leg of the reader
system, the sum of the actions of the coordinates carried by a line, read on the coordinates of the fused letter; the
sum over the legs. -/
def fusedLineReaders (j : Fin 2) (c : R.toMergedFrameFull.P) :
    Matrix (Fin ((X.fusedDatum E).letterDim j)) (Fin ((X.fusedDatum E).letterDim j)) ℂ :=
  letI : ∀ t : Fin (@List.length σ (E.rs j).w), Fintype (E.Λ j t) := E.fintypeΛ j
  R.toMergedFrameFull.wordLineReaders (rd j) (fun (t : Fin (E.rs j).w.length) h => (E.act j t h).submatrix
    (X.fusedCoord E j) (X.fusedCoord E j)) c

/-- The coordinates of the opened fused letter as those of the opened pair word. -/
abbrev fusedOpenCoord (j : Fin 2) :
    (X.fusedDatum E).Reg × WordIdx (X.fusedDatum E).letterDim [j] ≃
      Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j) :=
  (Equiv.refl _).prodCongr ((Equiv.prodPUnit _).trans (X.fusedCoord E j))

/-- **The line reader at a leg is the opened reader of the leg** read on the coordinates of the fused letter. -/
theorem mergedLineRd_fused (j : Fin 2) (t : Fin (E.rs j).w.length) (i : Fin (X.base.slots ((E.rs j).w.get t))) :
    mergedLineRd (X.fusedDatum E) R.toMergedFrameFull (mergedSlotPlace (X.fusedDatum E) R.toMergedFrameFull) j
        (X.fusedLineReaders R E rd j) ((E.rs j).w.get t) i =
      letI := E.fintypeΛ j t
      (actionReader X.mB (E.img j t i) (E.act j t)).submatrix (X.fusedOpenCoord R E j) (X.fusedOpenCoord R E j) := by
  let _ : ∀ t : Fin (@List.length σ (E.rs j).w), Fintype (E.Λ j t) := E.fintypeΛ j
  ext ⟨x₁, x₂⟩ ⟨z₁, z₂⟩
  refine ((congrArg (fun p => ∑ c, R.toMergedFrameFull.z c p x₁ z₁ * X.fusedLineReaders R E rd j c x₂.1 z₂.1)
    (mergedSlotPlace_globalSlot (X.fusedDatum E) R.toMergedFrameFull ((E.rs j).w.get t) i)).trans
    (R.toMergedFrameFull.sum_z_wordLineReaders (rd j)
      (fun (t : Fin (E.rs j).w.length) h => (E.act j t h).submatrix (X.fusedCoord E j) (X.fusedCoord E j)) (E.rs
        j).w_nodup t i x₁ z₁ x₂.1
      z₂.1)).trans ?_
  refine (actionReader_apply _ _ _ _ _).trans ?_
  exact (actionReader_apply X.mB (E.img j t i) (E.act j t) (x₁, X.fusedCoord E j x₂.1)
    (z₁, X.fusedCoord E j z₂.1)).symm

/-- **The ties of the fused datum with the merged frame of the resolution** (Theorem 13.16 and
Lemmas 13.19, 15.17 and 15.19): the unit and the product of the fused datum are those of the regular
part, its root is `h`, and each of its
readers is the product along its legs of the merges of the lines carrying the coordinates of the actions, read by the
actions of the coordinates. -/
theorem fusedMergedTies :
    MergedTies (X.fusedDatum E) R.toMergedFrameFull (mergedSlotPlace (X.fusedDatum E) R.toMergedFrameFull)
      (X.fusedLineReaders R E rd) X.h where
  unit r := (X.unitVecC_eq r).symm.trans (congrFun R.toMergedFrame.unit_eq r)
  mul r r₁ r₂ := X.emb_mul_eq r r₁ r₂
  root i := X.hf _ (X.complexData.root_mem i)
  reader j i k' y' k'' y := by
    let _ : ∀ t : Fin (E.rs j).w.length, Fintype (E.Λ j t) := E.fintypeΛ j
    have h1 := E.readerL_emb j i (k', X.fusedCoord E j y'.1) (k'', X.fusedCoord E j y.1)
    have h2 := congrFun (congrFun (finProdM_submatrix (X.fusedOpenCoord R E j) (E.rs j).w.length
      (fun (t : Fin (E.rs j).w.length) => actionReader X.mB (E.img j t ((E.rs j).legs i t)) (E.act j t))) (k', y'))
        (k'', y)
    have h3 := legProdS_eq_finProdM (fun s i' => mergedLineRd (X.fusedDatum E) R.toMergedFrameFull
      (mergedSlotPlace (X.fusedDatum E) R.toMergedFrameFull) j (X.fusedLineReaders R E rd j) s i') (E.rs j).w
      ((E.rs j).legs i)
    refine h1.trans (h2.trans (Eq.trans ?_ (congrFun (congrFun h3 (k', y')) (k'', y)).symm))
    refine congrFun (congrFun (congrArg (finProdM (E.rs j).w.length) (funext fun t => ?_)) (k', y')) (k'', y)
    exact (X.mergedLineRd_fused R E rd j t ((E.rs j).legs i t)).symm

/-- **The slot action of the fused datum is the slot action of the merged frame** (Lemma 13.27). -/
theorem fusedMergedActionTie :
    MergedActionTie (X.fusedDatum E) R.toMergedFrameFull (mergedSlotPlace (X.fusedDatum E) R.toMergedFrameFull) :=
  mergedActionTie_of (X.fusedDatum E) R.toMergedFrameFull fun g r r' => X.hf _ (X.complexData.slotAction_mem g r r')

end ResolvedChargedData

namespace ResolvedChargedData

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort lrd)
  (E : X.ExtendedReaders)

/-- **The carrier of a fused letter** (Lemma 13.19 and Section 15): the carrier of its pair word, the tensor of the
carriers of its two letters, read on the coordinates of the fused letter. -/
def frobLetterCarrier (j : Fin 2) : F.Carrier (Fin ((X.fusedDatum E).letterDim j)) :=
  (frobPairCarrier period V W j).ofEquiv (X.fusedCoord E j)

/-- **The carrier of a word of fused letters**: the tensor of the carriers of its letters. -/
def frobWordCarrier : (w : List (Fin (X.fusedDatum E).letters)) → F.Carrier (WordIdx (X.fusedDatum E).letterDim w)
  | [] => FrobCodeFamily.Carrier.unitC F
  | a :: w => (X.frobLetterCarrier R E a).tensor (frobWordCarrier w)

/-- **The passage of the fused datum through a fused letter is the passage of the regular frame through its carrier**
(Lemma 13.19). -/
theorem frob_letterPassage_tie (j : Fin 2) (y'' : Fin ((X.fusedDatum E).letterDim j)) (r r' : Fin k)
    (y : Fin ((X.fusedDatum E).letterDim j)) :
    X.L.complexEmbedding ((X.fusedDatum E).passage j (y'', r) (r', y)) =
      R.carrierPass (X.frobLetterCarrier R E j) (y'', r) (r', y) := by
  refine (X.fused_passage_embSys E.srt E.rs E.readerL j y'' r r' y).trans ?_
  have h1 := congrFun (congrFun (X.pairPass_carrier j) (X.fusedCoord E j y'', r)) (r', X.fusedCoord E j y)
  have h2 := congrFun (congrFun (FrobCodeFamily.Coords.FrameResolution.carrierPass_ofEquiv R (X.fusedCoord E j)
    (frobPairCarrier period V W j)) (y'', r)) (r', y)
  exact h1.trans h2.symm

/-- The passages of the regular frame through the letters, cabled over a word, are the passage through the carrier of
the word. -/
theorem wordC_frobWordCarrier : ∀ w : List (Fin (X.fusedDatum E).letters),
    wordC (fun a => R.carrierPass (X.frobLetterCarrier R E a)) w = R.carrierPass (X.frobWordCarrier R E w)
  | [] => (FrobCodeFamily.Coords.FrameResolution.carrierPass_unitC R).symm
  | a :: w => (wordC_cons_successive _ a w).trans
    ((congrArg (successiveCarrierPassage (R.carrierPass (X.frobLetterCarrier R E a))) (wordC_frobWordCarrier w)).trans
      (FrobCodeFamily.Coords.FrameResolution.carrierPass_tensor R (X.frobLetterCarrier R E a)
        (X.frobWordCarrier R E w)).symm)

/-- **The passage of the fused datum through a word is the passage of the merged frame through the carrier of the
word** (Lemma 13.19: successive passages). -/
theorem frob_wordPassage_tie (laws : (X.fusedDatum E).Laws) (u : List (Fin (X.fusedDatum E).letters))
    (y'' : WordIdx (X.fusedDatum E).letterDim u) (r r' : Fin k) (y : WordIdx (X.fusedDatum E).letterDim u) :
    X.L.complexEmbedding ((wordPassage ((X.fusedDatum E).refPassage laws) u).c (y'', r) (r', y)) =
      (R.carrierPassageFull (X.frobWordCarrier R E u)).pass (y'', r) (r', y) := by
  rw [wordPassage_c, wordC_map]
  have e : (fun a => (((X.fusedDatum E).refPassage laws a).c).map X.L.complexEmbedding) =
      fun a => R.carrierPass (X.frobLetterCarrier R E a) := by
    funext a
    ext ⟨y₁, r₁⟩ ⟨r₂, y₂⟩
    exact X.frob_letterPassage_tie R E a y₁ r₁ r₂ y₂
  exact (congrFun (congrFun (congrArg (fun c => wordC c u) e) (y'', r)) (r', y)).trans
    (congrFun (congrFun (X.wordC_frobWordCarrier R E u) (y'', r)) (r', y))

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
