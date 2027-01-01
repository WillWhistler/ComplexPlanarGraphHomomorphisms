module

public import SymPlGH.Evaluation.Odd.Record.NativeRegular
public import SymPlGH.Util.SharedFacts

/-!
# The regular projection of a frame in the span of its members (Lemma 13.19)

Lemma 13.19 (the frame is split by the equality patterns. The regular part `K = OA` consists of bijective lists …
The pattern projections are in the span. Slot products, units, adjoints and permutations on the full frame are
actual), Theorem 15.22 (an actual tensor is a member up to a nonzero scalar).

Code words and charts place the frame on the slots of sorts `w` at the frame cable of the code words, charted by the
ordered product of the code charts. A matrix between the frames on the slots of sorts `w` and `w'`, possibly on
different numbers of slots, is a **scaled frame member** (`ScaledFrameMem`) when it is zero or a member up to a nonzero
factor at the charts of the two frames. Scaled frame members compose (`ScaledFrameMem.comp`) and, the bank being closed
under adjoints, are closed under adjoints (`ScaledFrameMem.adjoint`); a member at the ordered product of the first code
chart and the chart of the other slots is a scaled frame member, read on tuples (`ScaledFrameMem.of_cons`). A placement
of a code family by a record datum (`SlotPlacementData`, chart `fCh`) reads its frames at its code words and charts
(`SlotPlacementData.ScaledFrameMem`, with `scaledFrameMem_of_cons` and `scaledFrameMem_of_three`). When the COPY
products and the crossings of the codes are bank members:

* `scaledFrameMem_fTest_zero_one_two`, `scaledFrameMem_fTest_zero_one_three`: the pair test of the first two slots of
  one sort is a scaled frame member, the COPY product followed by its adjoint beside the identity of the other slots;
* `scaledFrameMem_headKron`, `scaledFrameMem_frontSwapMat`: the identity on the first slot beside a scaled frame
  member on the others, and the exchange of the first two slots, are scaled frame members;
* `scaledFrameMem_fTest`: **every pair test between slots of one sort is a scaled frame member**;
* `regularProjectionOn_mem_span`: **the regular projection of the frame is in the span of the scaled frame members**,
  the product over the pairs of distinct slots of the complements of their pair tests.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {qP : ℕ}
  {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}

/-- Reassociating three consecutive intervals of pins. -/
alias append_append_comp_cast := SymPlGH.Shared.append_append_comp_cast

/-! ### Scaled frame members at code words and charts -/

section General

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Fm : CodeFamily σ} (codeWord : σ → Word (Letter Rp))
  (codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin qP ⊕ Fin qP) (Fm.X s) ℂ)

/-- **A scaled member between the frames on the slots of sorts `w` and `w'`**, placed at the frame cables of the code
words and charted by the ordered products of the code charts, the two frames possibly on different numbers of slots:
zero, or a member up to a nonzero factor. -/
def ScaledFrameMem {N N' : ℕ} (w : Fin (N + 1) → σ) (w' : Fin (N' + 1) → σ) (M : Matrix (Fm.Tup w') (Fm.Tup w) ℂ) :
    Prop :=
  M = 0 ∨ M ∈ Rp.ScaledMem (shores (frameCableWord fun i => codeWord (w i)))
    (shores (frameCableWord fun i => codeWord (w' i))) (currents (frameCableWord fun i => codeWord (w i)))
    (currents (frameCableWord fun i => codeWord (w' i)))
    (frameCableChart (fun i => codeWord (w i)) (fun i => codeChart (w i)))
    (frameCableChart (fun i => codeWord (w' i)) (fun i => codeChart (w' i)))

variable {codeWord codeChart}

namespace ScaledFrameMem

/-- The identity of a frame is a scaled frame member when the identities of the codes are members. -/
theorem one (wire : ∀ s, (1 : Matrix (Fm.X s) (Fm.X s) ℂ) ∈ Rp.currentCodeMapBank (shores (codeWord s))
      (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s))
    {N : ℕ} (w : Fin (N + 1) → σ) : ScaledFrameMem codeWord codeChart w w 1 :=
  Or.inr (ResiduePalette.scaledMem_of_mem (frameCableChart_wire _ _ fun i => wire (w i)))

/-- **Scaled frame members compose**, through frames on any numbers of slots. -/
theorem comp (iso : ∀ s, (codeChart s)ᴴ * codeChart s = 1) {N N' N'' : ℕ} {w : Fin (N + 1) → σ}
    {w' : Fin (N' + 1) → σ} {w'' : Fin (N'' + 1) → σ} {M : Matrix (Fm.Tup w') (Fm.Tup w) ℂ}
    {M' : Matrix (Fm.Tup w'') (Fm.Tup w') ℂ} (hM : ScaledFrameMem codeWord codeChart w w' M)
    (hM' : ScaledFrameMem codeWord codeChart w' w'' M') : ScaledFrameMem codeWord codeChart w w'' (M' * M) := by
  rcases hM with rfl | hM
  · exact Or.inl (Matrix.mul_zero _)
  rcases hM' with rfl | hM'
  · exact Or.inl (Matrix.zero_mul _)
  exact Or.inr (ResiduePalette.scaledMem_series (frameCableChart_isometry _ _ fun i => iso (w' i)) hM hM')

/-- Scaled frame members are closed under adjoints when the bank is. -/
theorem adjoint (adj : Rp.AdjointClosed) {N N' : ℕ} {w : Fin (N + 1) → σ} {w' : Fin (N' + 1) → σ}
    {M : Matrix (Fm.Tup w') (Fm.Tup w) ℂ} (hM : ScaledFrameMem codeWord codeChart w w' M) :
    ScaledFrameMem codeWord codeChart w' w Mᴴ := by
  rcases hM with rfl | hM
  · exact Or.inl Matrix.conjTranspose_zero
  exact Or.inr (ResiduePalette.scaledMem_adjoint' adj hM)

/-- **A member at the ordered product of the first code chart and the chart of the other slots is a scaled frame
member**, read on tuples; the two frames may have different numbers of slots. -/
theorem of_cons {n n' : ℕ} {w : Fin (n + 2) → σ} {w' : Fin (n' + 2) → σ}
    {M : Matrix (Fm.X (w' 0) × Fm.Tup (fun i => w' i.succ)) (Fm.X (w 0) × Fm.Tup (fun i => w i.succ)) ℂ}
    (hM : M ∈ Rp.ScaledMem
      (Fin.append (shores (codeWord (w 0))) (shores (frameCableWord fun i => codeWord (w i.succ))))
      (Fin.append (shores (codeWord (w' 0))) (shores (frameCableWord fun i => codeWord (w' i.succ))))
      (Fin.append (currents (codeWord (w 0))) (currents (frameCableWord fun i => codeWord (w i.succ))))
      (Fin.append (currents (codeWord (w' 0))) (currents (frameCableWord fun i => codeWord (w' i.succ))))
      (orderedProductChart (codeChart (w 0))
        (frameCableChart (fun i => codeWord (w i.succ)) (fun i => codeChart (w i.succ))))
      (orderedProductChart (codeChart (w' 0))
        (frameCableChart (fun i => codeWord (w' i.succ)) (fun i => codeChart (w' i.succ))))) :
    ScaledFrameMem codeWord codeChart w w'
      (M.submatrix (Fin.consEquiv fun i => Fm.X (w' i)).symm (Fin.consEquiv fun i => Fm.X (w i)).symm) := by
  have hl : len (frameCableWord fun i => codeWord (w i)) =
      len (codeWord (w 0)) + len (frameCableWord fun i => codeWord (w i.succ)) := rfl
  have hl' : len (frameCableWord fun i => codeWord (w' i)) =
      len (codeWord (w' 0)) + len (frameCableWord fun i => codeWord (w' i.succ)) := rfl
  have hu (v : Fin (n + 2) → σ) (h : len (frameCableWord fun i => codeWord (v i)) =
      len (codeWord (v 0)) + len (frameCableWord fun i => codeWord (v i.succ))) :
      Fin.append (shores (codeWord (v 0))) (shores (frameCableWord fun i => codeWord (v i.succ))) ∘ Fin.cast h =
        shores (frameCableWord fun i => codeWord (v i)) := by
    rw [shores_frameCableWord_succ]
    rfl
  have hu' (v : Fin (n' + 2) → σ) (h : len (frameCableWord fun i => codeWord (v i)) =
      len (codeWord (v 0)) + len (frameCableWord fun i => codeWord (v i.succ))) :
      Fin.append (shores (codeWord (v 0))) (shores (frameCableWord fun i => codeWord (v i.succ))) ∘ Fin.cast h =
        shores (frameCableWord fun i => codeWord (v i)) := by
    rw [shores_frameCableWord_succ]
    rfl
  have hp (v : Fin (n + 2) → σ) (h : len (frameCableWord fun i => codeWord (v i)) =
      len (codeWord (v 0)) + len (frameCableWord fun i => codeWord (v i.succ))) :
      Fin.append (currents (codeWord (v 0))) (currents (frameCableWord fun i => codeWord (v i.succ))) ∘ Fin.cast h =
        currents (frameCableWord fun i => codeWord (v i)) := by
    rw [currents_frameCableWord_succ]
    rfl
  have hp' (v : Fin (n' + 2) → σ) (h : len (frameCableWord fun i => codeWord (v i)) =
      len (codeWord (v 0)) + len (frameCableWord fun i => codeWord (v i.succ))) :
      Fin.append (currents (codeWord (v 0))) (currents (frameCableWord fun i => codeWord (v i.succ))) ∘ Fin.cast h =
        currents (frameCableWord fun i => codeWord (v i)) := by
    rw [currents_frameCableWord_succ]
    rfl
  exact Or.inr (ResiduePalette.scaledMem_recastCuts hM hl hl' (hu w hl) (hu' w' hl') (hp w hl) (hp' w' hl')
    (Fin.consEquiv fun i => Fm.X (w i)).symm (Fin.consEquiv fun i => Fm.X (w' i)).symm rfl rfl)

end ScaledFrameMem

end General

namespace SlotPlacementData

variable (S : SlotPlacementData D F (Rp := Rp))

/-- The word of the frame on the slots of sorts `w`: the frame cable of their codes. -/
abbrev fW {N : ℕ} (w : Fin (N + 1) → D.sorts) : Word (Letter Rp) := frameCableWord fun i => S.codeWord (w i)

/-- **A scaled member between the frames on the slots of sorts `w` and `w'`** at the code words and charts of the
placement (`Record.ScaledFrameMem`). -/
abbrev ScaledFrameMem {N N' : ℕ} (w : Fin (N + 1) → D.sorts) (w' : Fin (N' + 1) → D.sorts)
    (M : Matrix (F.Tup w') (F.Tup w) ℂ) : Prop :=
  Record.ScaledFrameMem S.codeWord S.codeChart w w' M

variable {S}

/-- The identity is a scaled frame member. -/
theorem scaledFrameMem_one {N : ℕ} (w : Fin (N + 1) → D.sorts) : S.ScaledFrameMem w w 1 :=
  ScaledFrameMem.one (fun s => S.codeWire s) w

/-- Scaled frame members are closed under composition. -/
theorem scaledFrameMem_comp {N N' N'' : ℕ} {w : Fin (N + 1) → D.sorts} {w' : Fin (N' + 1) → D.sorts}
    {w'' : Fin (N'' + 1) → D.sorts} {M : Matrix (F.Tup w') (F.Tup w) ℂ} {M' : Matrix (F.Tup w'') (F.Tup w') ℂ}
    (hM : S.ScaledFrameMem w w' M) (hM' : S.ScaledFrameMem w' w'' M') : S.ScaledFrameMem w w'' (M' * M) :=
  ScaledFrameMem.comp (fun s => S.codeIso s) hM hM'

/-- Scaled frame members are closed under adjoints when the palette is adjoint-closed. -/
theorem scaledFrameMem_adjoint (adj : Rp.AdjointClosed) {N N' : ℕ} {w : Fin (N + 1) → D.sorts}
    {w' : Fin (N' + 1) → D.sorts} {M : Matrix (F.Tup w') (F.Tup w) ℂ} (hM : S.ScaledFrameMem w w' M) :
    S.ScaledFrameMem w' w Mᴴ :=
  ScaledFrameMem.adjoint adj hM

/-- The product of a scaled frame member with a matrix of the span of the scaled frame members is in the span. -/
theorem mul_mem_span_scaledFrameMem {N : ℕ} {w : Fin (N + 1) → D.sorts} {E Y : Matrix (F.Tup w) (F.Tup w) ℂ}
    (hE : S.ScaledFrameMem w w E) (hY : Y ∈ Submodule.span ℂ {M | S.ScaledFrameMem w w M}) :
    E * Y ∈ Submodule.span ℂ {M | S.ScaledFrameMem w w M} := by
  induction hY using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (scaledFrameMem_comp hx hE)
  | zero =>
    rw [Matrix.mul_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [Matrix.mul_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ a hx

/-- The cuts of the frame on at least three slots: those of the first two codes, then those of the frame on the
others. -/
theorem shores_fW_three {n : ℕ} (w : Fin ((n + 1) + 2) → D.sorts)
    (h : len (S.fW w) =
      len (S.codeWord (w 0)) + (len (S.codeWord (w 1)) + len (S.fW fun i : Fin (n + 1) => w i.succ.succ))) :
    Fin.append (shores (S.codeWord (w 0)))
        (Fin.append (shores (S.codeWord (w 1))) (shores (S.fW fun i : Fin (n + 1) => w i.succ.succ))) ∘
      Fin.cast h = shores (S.fW w) := by
  rw [shores_frameCableWord_succ, shores_frameCableWord_succ]
  rfl

/-- The currents of the frame word of a sort list are those of its first two sorts and the rest,
reindexed. -/
theorem currents_fW_three {n : ℕ} (w : Fin ((n + 1) + 2) → D.sorts)
    (h : len (S.fW w) =
      len (S.codeWord (w 0)) + (len (S.codeWord (w 1)) + len (S.fW fun i : Fin (n + 1) => w i.succ.succ))) :
    Fin.append (currents (S.codeWord (w 0)))
        (Fin.append (currents (S.codeWord (w 1))) (currents (S.fW fun i : Fin (n + 1) => w i.succ.succ))) ∘
      Fin.cast h = currents (S.fW w) := by
  rw [currents_frameCableWord_succ, currents_frameCableWord_succ]
  rfl

/-- The chart of the frame on at least three slots: the ordered product of the first two code charts and the chart
of the others, read on tuples. -/
theorem fCh_three_cast {n : ℕ} (w : Fin ((n + 1) + 2) → D.sorts)
    (h : len (S.fW w) =
      len (S.codeWord (w 0)) + (len (S.codeWord (w 1)) + len (S.fW fun i : Fin (n + 1) => w i.succ.succ))) :
    (orderedProductChart (S.codeChart (w 0)) (orderedProductChart (S.codeChart (w 1))
      (S.fCh fun i : Fin (n + 1) => w i.succ.succ))).submatrix (fun pins => pins ∘ Fin.cast h.symm) (tup3 w) =
      S.fCh w :=
  rfl

/-- **A member at the ordered product of the first code chart and the chart of the other slots is a scaled frame
member**, read on tuples. -/
theorem scaledFrameMem_of_cons {n : ℕ} {w w' : Fin (n + 2) → D.sorts}
    {M : Matrix (F.X (w' 0) × F.Tup (fun i => w' i.succ)) (F.X (w 0) × F.Tup (fun i => w i.succ)) ℂ}
    (hM : M ∈ Rp.ScaledMem (Fin.append (shores (S.codeWord (w 0))) (shores (S.fW fun i => w i.succ)))
      (Fin.append (shores (S.codeWord (w' 0))) (shores (S.fW fun i => w' i.succ)))
      (Fin.append (currents (S.codeWord (w 0))) (currents (S.fW fun i => w i.succ)))
      (Fin.append (currents (S.codeWord (w' 0))) (currents (S.fW fun i => w' i.succ)))
      (orderedProductChart (S.codeChart (w 0)) (S.fCh fun i => w i.succ))
      (orderedProductChart (S.codeChart (w' 0)) (S.fCh fun i => w' i.succ))) :
    S.ScaledFrameMem w w'
      (M.submatrix (Fin.consEquiv fun i => F.X (w' i)).symm (Fin.consEquiv fun i => F.X (w i)).symm) :=
  ScaledFrameMem.of_cons hM

/-- **A member at the ordered product of the first two code charts and the chart of the other slots is a scaled
frame member**, read on tuples. -/
theorem scaledFrameMem_of_three {n : ℕ} {w w' : Fin ((n + 1) + 2) → D.sorts}
    {M : Matrix ((F.X (w' 0) × F.X (w' 1)) × F.Tup (fun i : Fin (n + 1) => w' i.succ.succ))
      ((F.X (w 0) × F.X (w 1)) × F.Tup (fun i : Fin (n + 1) => w i.succ.succ)) ℂ}
    (hM : M ∈ Rp.ScaledMem
      (Fin.append (Fin.append (shores (S.codeWord (w 0))) (shores (S.codeWord (w 1))))
        (shores (S.fW fun i : Fin (n + 1) => w i.succ.succ)))
      (Fin.append (Fin.append (shores (S.codeWord (w' 0))) (shores (S.codeWord (w' 1))))
        (shores (S.fW fun i : Fin (n + 1) => w' i.succ.succ)))
      (Fin.append (Fin.append (currents (S.codeWord (w 0))) (currents (S.codeWord (w 1))))
        (currents (S.fW fun i : Fin (n + 1) => w i.succ.succ)))
      (Fin.append (Fin.append (currents (S.codeWord (w' 0))) (currents (S.codeWord (w' 1))))
        (currents (S.fW fun i : Fin (n + 1) => w' i.succ.succ)))
      (orderedProductChart (orderedProductChart (S.codeChart (w 0)) (S.codeChart (w 1)))
        (S.fCh fun i : Fin (n + 1) => w i.succ.succ))
      (orderedProductChart (orderedProductChart (S.codeChart (w' 0)) (S.codeChart (w' 1)))
        (S.fCh fun i : Fin (n + 1) => w' i.succ.succ))) :
    S.ScaledFrameMem w w' ((M.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
      (tup3 w') (tup3 w)) := by
  have h3 := ResiduePalette.scaledMem_recastCuts hM (Nat.add_assoc _ _ _).symm (Nat.add_assoc _ _ _).symm
    (append_append_comp_cast _ _ _) (append_append_comp_cast _ _ _) (append_append_comp_cast _ _ _)
    (append_append_comp_cast _ _ _) (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
    (orderedProductChart_assocRight _ _ _) (orderedProductChart_assocRight _ _ _)
  have hl : len (S.fW w) =
      len (S.codeWord (w 0)) + (len (S.codeWord (w 1)) + len (S.fW fun i : Fin (n + 1) => w i.succ.succ)) := rfl
  have hl' : len (S.fW w') =
      len (S.codeWord (w' 0)) + (len (S.codeWord (w' 1)) + len (S.fW fun i : Fin (n + 1) => w' i.succ.succ)) :=
    rfl
  exact Or.inr (ResiduePalette.scaledMem_recastCuts h3 hl hl' (shores_fW_three w hl) (shores_fW_three w' hl')
    (currents_fW_three w hl) (currents_fW_three w' hl') (tup3 w) (tup3 w') (fCh_three_cast w hl)
    (fCh_three_cast w' hl'))

variable (S)

variable (mul : ∀ s, copyMat (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
    (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (adj : Rp.AdjointClosed)

include mul adj in
/-- **The equality of the points of two codes is a member up to a factor** when the codes are equal: the COPY
product followed by its adjoint. -/
theorem eqD_scaledMem {s t : D.sorts} (h : s = t) :
    eqD (F := F) s t ∈ Rp.ScaledMem (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
      (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
      (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
      (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
      (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart s) (S.codeChart t)) := by
  subst h
  rw [eqD_self]
  exact ResiduePalette.scaledMem_series (S.codeIso s) (ResiduePalette.scaledMem_of_mem (mul s))
    (ResiduePalette.scaledMem_adjoint' adj (ResiduePalette.scaledMem_of_mem (mul s)))

include mul adj in
/-- **The pair test of two slots of one sort is a scaled frame member.** -/
theorem scaledFrameMem_fTest_zero_one_two (w : Fin (0 + 2) → D.sorts) (h : w 0 = w 1) :
    S.ScaledFrameMem w w ((F.sectorMat w)ᴴ * F.fTest 0 0 1 * F.sectorMat w) := by
  rw [sector_fTest_zero_one_two w]
  have hl : len (S.fW w) = len (S.codeWord (w 0)) + len (S.codeWord (w 1)) := rfl
  have hu : Fin.append (shores (S.codeWord (w 0))) (shores (S.codeWord (w 1))) ∘ Fin.cast hl = shores (S.fW w) := by
    rw [shores_frameCableWord_succ]
    rfl
  have hp : Fin.append (currents (S.codeWord (w 0))) (currents (S.codeWord (w 1))) ∘ Fin.cast hl =
      currents (S.fW w) := by
    rw [currents_frameCableWord_succ]
    rfl
  right
  exact ResiduePalette.scaledMem_recastCuts (S.eqD_scaledMem mul adj h) hl hl hu hu hp hp _ _ rfl rfl

include mul adj in
/-- **The pair test of the first two of at least three slots of one sort is a scaled frame member**: the equality of
their points beside the identity of the other slots. -/
theorem scaledFrameMem_fTest_zero_one_three {n : ℕ} (w : Fin ((n + 1) + 2) → D.sorts) (h : w 0 = w 1) :
    S.ScaledFrameMem w w ((F.sectorMat w)ᴴ * F.fTest (n + 1) 0 1 * F.sectorMat w) := by
  rw [sector_fTest_zero_one_three w]
  exact scaledFrameMem_of_three (ResiduePalette.scaledMem_parallel (S.eqD_scaledMem mul adj h)
    (ResiduePalette.scaledMem_of_mem (frameCableChart_wire _ _ fun i : Fin (n + 1) => S.codeWire (w i.succ.succ))))

/-- **The identity on the first slot beside a scaled frame member on the others is a scaled frame member.** -/
theorem scaledFrameMem_headKron {n : ℕ} (w : Fin ((n + 1) + 2) → D.sorts)
    {A : Matrix (F.Tup (tailSort w)) (F.Tup (tailSort w)) ℂ} (hA : S.ScaledFrameMem (tailSort w) (tailSort w) A) :
    S.ScaledFrameMem w w (F.headKron w A) := by
  rw [headKron_eq]
  rcases hA with rfl | hA
  · left
    rw [Matrix.kronecker_zero]
    rfl
  exact scaledFrameMem_of_cons (ResiduePalette.scaledMem_parallel
    (ResiduePalette.scaledMem_of_mem (S.codeWire (w 0))) hA)

include cross in
/-- **The exchange of the first two slots is a scaled frame member** between the frame and the frame with the first
two sorts exchanged: the crossing of the first two codes beside the identity of the others. -/
theorem scaledFrameMem_frontSwapMat {n : ℕ} (w : Fin ((n + 1) + 2) → D.sorts) :
    S.ScaledFrameMem w (frontSwap w) (F.frontSwapMat w) := by
  rw [frontSwapMat_eq w]
  exact scaledFrameMem_of_three (w' := frontSwap w) (ResiduePalette.scaledMem_parallel
    (ResiduePalette.scaledMem_of_mem (cross (w 0) (w 1)))
    (ResiduePalette.scaledMem_of_mem (frameCableChart_wire _ _ fun i : Fin (n + 1) => S.codeWire (w i.succ.succ))))

include mul cross adj in
/-- **Every pair test between slots of one sort is a scaled frame member**: the pair test of the first two slots is
the COPY test; the others are moved there by the exchange of the first two slots and by the identity on the first
slot. -/
theorem scaledFrameMem_fTest : ∀ (m : ℕ) (w : Fin (m + 2) → D.sorts) (i j : Fin (m + 2)), w i = w j →
    S.ScaledFrameMem w w ((F.sectorMat w)ᴴ * F.fTest m i j * F.sectorMat w) := by
  have hsame : ∀ (m : ℕ) (w : Fin (m + 2) → D.sorts) (i : Fin (m + 2)),
      S.ScaledFrameMem w w ((F.sectorMat w)ᴴ * F.fTest m i i * F.sectorMat w) := by
    intro m w i
    rw [show F.fTest m i i = 1 from physicalCopyPairTest_same F.fR F.fR_square F.fR_braid i, Matrix.mul_one,
      F.sectorMat_iso w]
    exact scaledFrameMem_one w
  have hsymm : ∀ (m : ℕ) (i j : Fin (m + 2)), F.fTest m i j = F.fTest m j i := fun m i j =>
    physicalCopyPairTest_symm F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix i j
  intro m
  induction m with
  | zero =>
    intro w i j hij
    by_cases h : i = j
    · subst h
      exact hsame 0 w i
    · fin_cases i <;> fin_cases j
      · exact absurd rfl h
      · exact S.scaledFrameMem_fTest_zero_one_two mul adj w hij
      · rw [hsymm]
        exact S.scaledFrameMem_fTest_zero_one_two mul adj w hij.symm
      · exact absurd rfl h
  | succ m ih =>
    intro w i j hij
    have key0 : ∀ j : Fin ((m + 1) + 2), w 0 = w j →
        S.ScaledFrameMem w w ((F.sectorMat w)ᴴ * F.fTest (m + 1) 0 j * F.sectorMat w) := by
      intro j hj
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact hsame _ w 0
      rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨j'', rfl⟩
      · exact S.scaledFrameMem_fTest_zero_one_three mul adj w hj
      · have ha0 : (j''.succ.succ : Fin ((m + 1) + 2)) ≠ 0 := Fin.succ_ne_zero _
        have ha1 : (j''.succ.succ : Fin ((m + 1) + 2)) ≠ 1 := fun e => Fin.succ_ne_zero _ (Fin.succ_injective _ e)
        have hloc : (F.sectorMat (frontSwap w))ᴴ * F.fTest (m + 1) 1 j''.succ.succ * F.sectorMat (frontSwap w) =
            F.headKron (frontSwap w) ((F.sectorMat (tailSort (frontSwap w)))ᴴ * F.fTest m 0 j''.succ *
              F.sectorMat (tailSort (frontSwap w))) :=
          sector_fTest_succ (frontSwap w) 0 j''.succ
        rw [sector_fTest_transfer w ha0 ha1, hloc]
        have hin := S.scaledFrameMem_headKron (frontSwap w) (ih (tailSort (frontSwap w)) 0 j''.succ hj)
        have hfs := S.scaledFrameMem_frontSwapMat cross w
        exact scaledFrameMem_comp hfs (scaledFrameMem_comp hin (scaledFrameMem_adjoint adj hfs))
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · exact key0 j hij
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · rw [hsymm]
      exact key0 _ hij.symm
    · rw [sector_fTest_succ w i' j']
      exact S.scaledFrameMem_headKron w (ih (tailSort w) i' j' hij)

include mul cross adj in
/-- **The regular projection of the frame on the slots of sorts `w` is in the span of the scaled frame members**: it
is the product over the pairs of distinct slots of the complements of their pair tests, each of which is a scaled
frame member or vanishes on the sector. -/
theorem regularProjectionOn_mem_span {m : ℕ} (w : Fin (m + 2) → D.sorts) :
    F.regularProjectionOn w ∈ Submodule.span ℂ {M | S.ScaledFrameMem w w M} := by
  let _ := F.eqRing m
  have key : ∀ t : Finset (Fin (m + 2) × Fin (m + 2)),
      ((∏ p ∈ t, (1 - F.eqE m p.1 p.2) : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) *
          F.sortProjection w =
        F.sortProjection w *
          ((∏ p ∈ t, (1 - F.eqE m p.1 p.2) : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) ∧
      (F.sectorMat w)ᴴ *
        ((∏ p ∈ t, (1 - F.eqE m p.1 p.2) : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) *
          F.sectorMat w ∈ Submodule.span ℂ {M | S.ScaledFrameMem w w M} := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      refine ⟨by rw [OneMemClass.coe_one, Matrix.one_mul, Matrix.mul_one], ?_⟩
      rw [OneMemClass.coe_one, Matrix.mul_one, F.sectorMat_iso w]
      exact Submodule.subset_span (scaledFrameMem_one w)
    | insert p t hp ih =>
      rw [Finset.prod_insert hp]
      change ((1 - F.eqE m p.1 p.2 : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) *
          ((∏ p ∈ t, (1 - F.eqE m p.1 p.2) : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) *
            F.sortProjection w = F.sortProjection w *
          (((1 - F.eqE m p.1 p.2 : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) *
            ((∏ p ∈ t, (1 - F.eqE m p.1 p.2) : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ)) ∧
        (F.sectorMat w)ᴴ *
          (((1 - F.eqE m p.1 p.2 : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) *
            ((∏ p ∈ t, (1 - F.eqE m p.1 p.2) : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ)) *
              F.sectorMat w ∈ Submodule.span ℂ {M | S.ScaledFrameMem w w M}
      have hval : ((1 - F.eqE m p.1 p.2 : F.eqAlg m) : Matrix (Fin (m + 2) → F.Pt) (Fin (m + 2) → F.Pt) ℂ) =
          1 - F.fTest m p.1 p.2 := rfl
      have hcomm : (1 - F.fTest m p.1 p.2) * F.sortProjection w = F.sortProjection w * (1 - F.fTest m p.1 p.2) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, F.fTest_sortProjection]
      rw [hval]
      refine ⟨by rw [Matrix.mul_assoc, ih.1, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc], ?_⟩
      rw [sector_mul_of_comm w hcomm]
      have e : (F.sectorMat w)ᴴ * (1 - F.fTest m p.1 p.2) * F.sectorMat w =
          1 - (F.sectorMat w)ᴴ * F.fTest m p.1 p.2 * F.sectorMat w := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, F.sectorMat_iso w]
      rw [e, Matrix.sub_mul, Matrix.one_mul]
      have hE : S.ScaledFrameMem w w ((F.sectorMat w)ᴴ * F.fTest m p.1 p.2 * F.sectorMat w) := by
        by_cases hw : w p.1 = w p.2
        · exact S.scaledFrameMem_fTest mul cross adj m w p.1 p.2 hw
        · left
          have hΛJ : F.sortProjection w * F.sectorMat w = F.sectorMat w := by
            rw [← F.sectorMat_range w, Matrix.mul_assoc, F.sectorMat_iso w, Matrix.mul_one]
          rw [Matrix.mul_assoc, ← hΛJ, ← Matrix.mul_assoc (F.fTest m p.1 p.2),
            F.fTest_sortProjection_eq_zero m w hw, Matrix.zero_mul, Matrix.mul_zero]
      exact Submodule.sub_mem _ ih.2 (mul_mem_span_scaledFrameMem hE ih.2)
  have h := (key (Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) => p.1 ≠ p.2)).2
  rw [← F.fQ_eq_prod m] at h
  exact h

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
