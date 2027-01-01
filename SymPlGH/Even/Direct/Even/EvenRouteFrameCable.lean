module

public import SymPlGH.Problem.Marked.MarkedOrderedCable
public import SymPlGH.Evaluation.Odd.BankTypedRealization
public import SymPlGH.Evaluation.Odd.Opened.Cable

/-!
# The cabled passage of the frame through a carrier as a bank member

Lemma 14.35 (every generator of the underlying disks is
realised at a boundary fixing shores and charges by retaining the range projections), Lemma 14.24 (the frame cable is
built from the code passages), Lemma 13.19 (the passage of the frame past a carrier),
Section 15 (the cabled passage of a power of codes).

The frame on the slots `0, …, N` is placed on the concatenation of the words of its slots
(`frameCableWord`), with the chart of the tuples the ordered product of the slot charts
(`frameCableChart`, slot `0` first). This chart is isometric (`frameCableChart_isometry`), vanishes
off the typed tuples (`frameCableChart_typed`) and its identity is a bank member when those of the
slots are (`frameCableChart_wire`). If every slot passes a carrier `X` by a bank member, the cabled
passage of the frame through `X`, the ordered product of the slot passages, is a bank member at the
cable chart (`currentCodeMapBank_frameCable`): the cable at `N + 2` slots is the joint passage of
slot `0` with the cable of the others (`cablePass_succ`), which is the ordered cable of two probes
(`currentCodeMapBank_orderedCable`), relabelled along `Fin.consEquiv`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces Word
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **The word of the frame on the slots `0, …, N`**: the words of the slots, concatenated in slot
order. -/
def frameCableWord : ∀ {N : ℕ}, (Fin (N + 1) → Word (Letter R)) → Word (Letter R)
  | 0, W => W 0
  | _ + 1, W => .tensor (W 0) (frameCableWord (fun i => W i.succ))

/-- The tuples of one slot are its labels. -/
def oneSlotEquiv (C : Fin 1 → Type) : (∀ i, C i) ≃ C 0 :=
  (Fin.consEquiv C).symm.trans (Equiv.prodUnique _ _)

/-- **The chart of the frame on the slots `0, …, N`**: the ordered product of the slot charts, read
on tuples. -/
def frameCableChart : ∀ {N : ℕ} {C : Fin (N + 1) → Type} (W : Fin (N + 1) → Word (Letter R)),
    (∀ i, Matrix (Fin (len (W i)) → Fin q ⊕ Fin q) (C i) ℂ) →
    Matrix (Fin (len (frameCableWord W)) → Fin q ⊕ Fin q) (∀ i, C i) ℂ
  | 0, C, _, χ => (χ 0).submatrix id (oneSlotEquiv C)
  | _ + 1, C, W, χ =>
    (orderedProductChart (χ 0) (frameCableChart (fun i => W i.succ) (fun i => χ i.succ))).submatrix id
      (Fin.consEquiv C).symm

/-- The shores of a cabled word are those of the first word followed by those of the rest. -/
theorem shores_frameCableWord_succ {N : ℕ} (W : Fin (N + 2) → Word (Letter R)) :
    shores (frameCableWord W) = Fin.append (shores (W 0)) (shores (frameCableWord (fun i => W i.succ))) :=
  shores_tensor _ _

/-- The currents of a cabled word are those of the first word followed by those of the rest. -/
theorem currents_frameCableWord_succ {N : ℕ} (W : Fin (N + 2) → Word (Letter R)) :
    currents (frameCableWord W) =
      Fin.append (currents (W 0)) (currents (frameCableWord (fun i => W i.succ))) :=
  currents_tensor _ _

/-- A relabelled isometry is an isometry. -/
theorem isometry_submatrix {X I I' : Type} [Fintype X] [Fintype I] [Fintype I'] [DecidableEq I]
    [DecidableEq I'] (A : Matrix X I ℂ) (e : I' ≃ I) (h : Aᴴ * A = 1) :
    (A.submatrix id e)ᴴ * A.submatrix id e = 1 := by
  rw [Matrix.conjTranspose_submatrix]
  change (Aᴴ).submatrix e (Equiv.refl X) * A.submatrix (Equiv.refl X) e = 1
  rw [Matrix.submatrix_mul_equiv, h]
  exact Matrix.submatrix_one_equiv _

/-- **The chart of the frame is isometric** when the slot charts are. -/
theorem frameCableChart_isometry : ∀ {N : ℕ} {C : Fin (N + 1) → Type} [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (W : Fin (N + 1) → Word (Letter R))
    (χ : ∀ i, Matrix (Fin (len (W i)) → Fin q ⊕ Fin q) (C i) ℂ), (∀ i, (χ i)ᴴ * χ i = 1) →
    (frameCableChart W χ)ᴴ * frameCableChart W χ = 1
  | 0, C, _, _, _, χ, iso => isometry_submatrix (χ 0) (oneSlotEquiv C) (iso 0)
  | _ + 1, C, _, _, W, χ, iso =>
    isometry_submatrix _ (Fin.consEquiv C).symm (orderedProductChart_isometry (χ 0) _ (iso 0)
      (frameCableChart_isometry (fun i => W i.succ) (fun i => χ i.succ) (fun i => iso i.succ)))

/-- **The chart of the frame vanishes off the typed tuples** when the slot charts do. -/
theorem frameCableChart_typed : ∀ {N : ℕ} {C : Fin (N + 1) → Type} (W : Fin (N + 1) → Word (Letter R))
    (χ : ∀ i, Matrix (Fin (len (W i)) → Fin q ⊕ Fin q) (C i) ℂ),
    (∀ i z, ¬ (∀ j, shoreSide (z j) = shores (W i) j) → ∀ x, χ i z x = 0) →
    ∀ z, ¬ (∀ j, shoreSide (z j) = shores (frameCableWord W) j) → ∀ x, frameCableChart W χ z x = 0
  | 0, C, _, _, typed, z, hz, x => typed 0 z hz (oneSlotEquiv C x)
  | _ + 1, C, W, χ, typed, z, hz, x =>
    orderedProductChart_typed (W 0) (frameCableWord (fun i => W i.succ)) (χ 0) _ (typed 0)
      (frameCableChart_typed (fun i => W i.succ) (fun i => χ i.succ) (fun i => typed i.succ)) z hz
      ((Fin.consEquiv C).symm x)

/-- **The identity of the frame is a bank member** when those of the slots are. -/
theorem frameCableChart_wire : ∀ {N : ℕ} {C : Fin (N + 1) → Type} [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (W : Fin (N + 1) → Word (Letter R))
    (χ : ∀ i, Matrix (Fin (len (W i)) → Fin q ⊕ Fin q) (C i) ℂ),
    (∀ i, (1 : Matrix (C i) (C i) ℂ) ∈ R.currentCodeMapBank (shores (W i)) (shores (W i))
      (currents (W i)) (currents (W i)) (χ i) (χ i)) →
    (1 : Matrix (∀ i, C i) (∀ i, C i) ℂ) ∈ R.currentCodeMapBank (shores (frameCableWord W))
      (shores (frameCableWord W)) (currents (frameCableWord W)) (currents (frameCableWord W))
      (frameCableChart W χ) (frameCableChart W χ)
  | 0, C, _, _, _, χ, wire => by
    have h := R.currentCodeMapBank_recastCuts (wire 0) rfl rfl rfl rfl rfl rfl (oneSlotEquiv C)
      (oneSlotEquiv C) rfl rfl
    rwa [Matrix.submatrix_one_equiv] at h
  | _ + 1, C, _, _, W, χ, wire => by
    have pair := R.currentCodeMapBank_parallel (wire 0)
      (frameCableChart_wire (fun i => W i.succ) (fun i => χ i.succ) (fun i => wire i.succ))
    rw [Matrix.one_kronecker_one] at pair
    have h := R.currentCodeMapBank_recastCuts (u' := shores (frameCableWord W))
      (v' := shores (frameCableWord W)) (p' := currents (frameCableWord W))
      (q' := currents (frameCableWord W)) (A' := frameCableChart W χ) (B' := frameCableChart W χ) pair rfl rfl
      (by rw [shores_frameCableWord_succ]; rfl) (by rw [shores_frameCableWord_succ]; rfl)
      (by rw [currents_frameCableWord_succ]; rfl) (by rw [currents_frameCableWord_succ]; rfl)
      (Fin.consEquiv C).symm (Fin.consEquiv C).symm rfl rfl
    rwa [Matrix.submatrix_one_equiv] at h

/-- **The cabled passage of the frame through a carrier is a bank member** Lemmas 13.19, 14.24 and 14.35 and Section
15: the frame placed on the concatenated slot words at the ordered product of the slot charts, when every slot passes
the carrier by a bank member at the ordered product of its chart with the chart of the carrier, and the identities of
the slots and of the carrier are members. -/
theorem currentCodeMapBank_frameCable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    {x : Fin n → Bool} {w : Fin n → R.PortCurrent} {H : Matrix (Fin n → Fin q ⊕ Fin q) X ℂ}
    (hIso : Hᴴ * H = 1) (wireH : (1 : Matrix X X ℂ) ∈ R.currentCodeMapBank x x w w H H) :
    ∀ {N : ℕ} {C : Fin (N + 1) → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (W : Fin (N + 1) → Word (Letter R)) (χ : ∀ i, Matrix (Fin (len (W i)) → Fin q ⊕ Fin q) (C i) ℂ)
    (_iso : ∀ i, (χ i)ᴴ * χ i = 1)
    (_wire : ∀ i, (1 : Matrix (C i) (C i) ℂ) ∈ R.currentCodeMapBank (shores (W i)) (shores (W i))
      (currents (W i)) (currents (W i)) (χ i) (χ i))
    (pass : ∀ i, Matrix (X × C i) (C i × X) ℂ)
    (_mem : ∀ i, pass i ∈ R.currentCodeMapBank (Fin.append (shores (W i)) x) (Fin.append x (shores (W i)))
      (Fin.append (currents (W i)) w) (Fin.append w (currents (W i)))
      (orderedProductChart (χ i) H) (orderedProductChart H (χ i))),
    cablePass pass ∈ R.currentCodeMapBank (Fin.append (shores (frameCableWord W)) x)
      (Fin.append x (shores (frameCableWord W))) (Fin.append (currents (frameCableWord W)) w)
      (Fin.append w (currents (frameCableWord W)))
      (orderedProductChart (frameCableChart W χ) H) (orderedProductChart H (frameCableChart W χ))
  | 0, C, _, _, W, χ, _, _, pass, mem => by
    have h := R.currentCodeMapBank_recastCuts (u' := Fin.append (shores (frameCableWord W)) x)
      (v' := Fin.append x (shores (frameCableWord W))) (p' := Fin.append (currents (frameCableWord W)) w)
      (q' := Fin.append w (currents (frameCableWord W))) (A' := orderedProductChart (frameCableChart W χ) H)
      (B' := orderedProductChart H (frameCableChart W χ)) (mem 0) rfl rfl rfl rfl rfl rfl
      ((oneSlotEquiv C).prodCongr (Equiv.refl X)) ((Equiv.refl X).prodCongr (oneSlotEquiv C)) rfl rfl
    convert h using 1
    funext ya cz
    simp [cablePass, cableBlocks, oneSlotEquiv, passageBlock, Matrix.submatrix_apply]
    rfl
  | N + 1, C, _, _, W, χ, iso, wire, pass, mem => by
    have tailIso := frameCableChart_isometry (fun i => W i.succ) (fun i => χ i.succ) (fun i => iso i.succ)
    have tailWire := frameCableChart_wire (fun i => W i.succ) (fun i => χ i.succ) (fun i => wire i.succ)
    have tail := currentCodeMapBank_frameCable hIso wireH (fun i => W i.succ) (fun i => χ i.succ)
      (fun i => iso i.succ) (fun i => wire i.succ) (fun i => pass i.succ) (fun i => mem i.succ)
    have two := R.currentCodeMapBank_orderedCable (iso 0) tailIso hIso (pass 0) (cablePass fun i => pass i.succ)
      (wire 0) tailWire (mem 0) tail
    have h := R.currentCodeMapBank_recastCuts (u' := Fin.append (shores (frameCableWord W)) x)
      (v' := Fin.append x (shores (frameCableWord W))) (p' := Fin.append (currents (frameCableWord W)) w)
      (q' := Fin.append w (currents (frameCableWord W))) (A' := orderedProductChart (frameCableChart W χ) H)
      (B' := orderedProductChart H (frameCableChart W χ)) two rfl rfl
      (by rw [shores_frameCableWord_succ]; rfl) (by rw [shores_frameCableWord_succ]; rfl)
      (by rw [currents_frameCableWord_succ]; rfl) (by rw [currents_frameCableWord_succ]; rfl)
      ((Fin.consEquiv C).symm.prodCongr (Equiv.refl X)) ((Equiv.refl X).prodCongr (Fin.consEquiv C).symm)
      rfl rfl
    convert h using 1
    rw [cablePass_succ]
    rfl

end SymPlGH.Record.Direct
