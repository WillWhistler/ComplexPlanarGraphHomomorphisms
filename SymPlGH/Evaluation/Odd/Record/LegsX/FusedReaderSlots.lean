module

public import SymPlGH.Evaluation.Odd.Record.LegsX.ExtendedReaders

/-!
# The reader slots of the fused letters

Lemma 15.17 (the readers of a pair are the points of the opened `J`; the projections of the
distinct points sum to the identity on the pair).

On a nonzero frame the action on a fused letter has a coordinate
(`ResolvedChargedData.ExtendedReaders.nonempty_points`) and every fused letter has a reader slot
(`ResolvedChargedData.ExtendedReaders.readerCount_pos`): the opened readers at the slots of its sort sum to the
identity of the opened pair word, which is not zero since the seeds of the leg expansion are unit vectors. On a slot
resolution of a code family the code of the sort of a fused letter has a point, the projections of its points summing
to the identity of the pair word, and the slots of a sort are as many as the points of its code
(`ChargedInputData.ExtendedReaders.readerCount_pos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Record.Legs SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted

section Fused

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P}

namespace ResolvedChargedData

variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd)

include X in
/-- The letters of the charged datum have nonzero dimension: the seeds are unit vectors. -/
theorem qP_pos : 0 < qP := by
  rcases Nat.eq_zero_or_pos qP with h | h
  · subst h
    have hn := X.norm true
    simp at hn
  · exact h

/-- The identity of the opened pair word of a fused letter is not zero on a nonzero frame. -/
theorem one_ne_zero_opened (hk : 0 < k) (a : Fin 2) :
    (1 : Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf a))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf a)) ℂ) ≠ 0 := by
  intro h
  have hq := X.qP_pos
  let y : WordIdx X.base.letterDim (X.pairOf a) := (⟨0, hq⟩, (⟨0, hq⟩, ()))
  have h1 := congrFun (congrFun h (⟨0, hk⟩, y)) (⟨0, hk⟩, y)
  simp only [Matrix.zero_apply, Matrix.one_apply_eq] at h1
  exact one_ne_zero h1

/-- A product of matrices with a zero factor is zero. -/
theorem finProdM_eq_zero {m : Type} [Fintype m] [DecidableEq m] :
    ∀ (n : ℕ) (f : Fin n → Matrix m m ℂ) (t : Fin n), f t = 0 → finProdM n f = 0
  | 0, _, t, _ => t.elim0
  | 1, f, t, h => by
    have ht : t = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst ht
    exact h
  | n + 2, f, t, h => by
    show f ⟨0, Nat.zero_lt_succ _⟩ * finProdM (n + 1) (fun t => f t.succ) = 0
    rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
    · simp only [show f ⟨0, Nat.zero_lt_succ _⟩ = 0 from h, Matrix.zero_mul]
    · rw [finProdM_eq_zero (n + 1) _ t' h, Matrix.mul_zero]

namespace ExtendedReaders

variable {X} (E : ExtendedReaders X)

/-- **The action at every leg of a fused letter has a coordinate** on a nonzero frame: the opened readers sum to the
identity of the opened pair word, which is not zero. -/
theorem nonempty_points (hk : 0 < k) (a : Fin 2) (t : Fin (E.rs a).w.length) : Nonempty (E.Λ a t) := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have hs := E.sum a
  have e : ∀ i, X.legPairReader E.srt E.rs E.img E.act a i = 0 := fun i =>
    finProdM_eq_zero _ _ t (by simp [actionReader, Finset.univ_eq_empty])
  simp only [e, Finset.sum_const_zero] at hs
  exact X.one_ne_zero_opened hk a hs.symm

/-- **Every fused letter has a reader on a nonzero frame** (Lemma 15.17): the opened readers sum to the identity of the
opened pair word, which is not zero. -/
theorem readerCount_pos (hk : 0 < k) :
    ∀ a, 0 < ((X.fusedSys E.srt E.rs E.readerL).bendDatum
      (X.fused_dual_dualSys E.srt E.rs E.readerL)).readerCount a := by
  intro a
  show 0 < (E.rs a).n
  rcases Nat.eq_zero_or_pos (E.rs a).n with h0 | hpos
  · have hs := E.sum a
    have e : ∑ i : Fin (E.rs a).n, X.legPairReader E.srt E.rs E.img E.act a i = 0 := by
      rw [Finset.sum_eq_zero]
      intro i _
      exact absurd i.2 (by omega)
    exact absurd (hs.symm.trans e) (X.one_ne_zero_opened hk a)
  · exact hpos

end ExtendedReaders

end ResolvedChargedData

namespace ChargedInputData

variable {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k}
  {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd)

include X in
/-- The letters of the charged datum have nonzero dimension: the seeds are unit vectors. -/
theorem qP_pos : 0 < qP := X.toResolved.qP_pos

namespace ExtendedReaders

variable {X} (E : ExtendedReaders X)

/-- **The code of the sort of a fused letter has a point**: its projections sum to the identity of the pair word,
whose coordinates are not empty. -/
theorem nonempty_points (a : Fin 2) : Nonempty (F.X (E.srt a)) := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have hq := X.qP_pos
  have hs := E.sum a
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hs
  let y : WordIdx X.base.letterDim (X.pairOf a) := (⟨0, hq⟩, (⟨0, hq⟩, ()))
  have h1 := congrFun (congrFun hs y) y
  simp only [Matrix.zero_apply, Matrix.one_apply_eq] at h1
  exact zero_ne_one h1

/-- **Every fused letter has a reader slot** (Lemma 15.17): the slots of a sort are as many as the points of its code,
and the code of the sort of a fused letter has a point. -/
theorem readerCount_pos :
    ∀ a, 0 < ((X.fused E.srt E.readerL).bendDatum (X.fused_dual_dual E.srt E.readerL)).readerCount a := by
  intro a
  show 0 < F.slotCount sort (E.srt a)
  rw [E.full (E.srt a)]
  have := E.nonempty_points a
  exact Fintype.card_pos

end ExtendedReaders

end ChargedInputData

end Fused

end SymPlGH.Evaluation.Odd.Record
