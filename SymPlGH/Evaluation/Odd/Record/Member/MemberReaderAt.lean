module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberReader

/-!
# The coactions of the lines of a sort on a letter, as members

Lemmas 13.19 and 15.19, and Section 15 (the reader of a letter at a point).

At a placement of the member frame of a merged frame, a coaction of the lines of a sort `s` on the word of a letter
that is a member gives the physical coaction at `s` as a member (`LinePlacement.placement_rdAt`), and so at a slot
placement of a code family (`SlotPlacementData.placement_rdAt`). These are the readers on the legs of a reader word
of several sorts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {slots : D.sorts → ℕ}
  (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)
  {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} (Lp : LinePlacement D MF.sortP MF.T (Rp := Rp))
  (sa : D.sorts) (a : Fin D.letters) (ρa : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
  (hδ : (fun (cy : Lp.LineX (sa) × Fin (D.letterDim a)) y => ρa (Lp.linePt cy.1) cy.2 y) ∈
    Rp.currentCodeMapBank (shores (Lp.letterWord a))
      (Fin.append (shores (Lp.lineWord (sa))) (shores (Lp.letterWord a))) (currents (Lp.letterWord a))
      (Fin.append (currents (Lp.lineWord (sa))) (currents (Lp.letterWord a))) (Lp.letterChart a)
      (orderedProductChart (Lp.lineChart (sa)) (Lp.letterChart a)))

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

include hδ in
/-- **The coaction of the lines of a sort on the word of a letter is a member**, at any sort equal to it. -/
theorem wordCoact_memAt (s' : D.sorts) (hs : sa = s') :
    (fun (cy : Lp.LineX s' × WordIdx D.letterDim [a]) (y : WordIdx D.letterDim [a]) =>
        ρa (Lp.linePt cy.1) cy.2.1 y.1) ∈
      Rp.currentCodeMapBank (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord [a])))
        (Fin.append (shores (Lp.lineWord s'))
          (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord [a]))))
        (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord [a])))
        (Fin.append (currents (Lp.lineWord s'))
          (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord [a]))))
        (Lp.lettersWordChart MF slotOf typed hslot Mem [a])
        (orderedProductChart (Lp.lineChart s') (Lp.lettersWordChart MF slotOf typed hslot Mem [a])) := by
  subst hs
  have E1 := Rp.currentCodeMapBank_assocOutputRight
    (Rp.currentCodeMapBank_parallel hδ (Lp.lettersWordChart_wire MF slotOf typed hslot Mem []))
  have r := Rp.currentCodeMapBank_recastCuts
    (u' := shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord [a])))
    (v' := Fin.append (shores (Lp.lineWord (sa)))
      (shores (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord [a]))))
    (p' := currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord [a])))
    (q' := Fin.append (currents (Lp.lineWord (sa)))
      (currents (Lp.placement.realization.realize ((MMF).toPhysical.lettersWord [a]))))
    (A' := Lp.lettersWordChart MF slotOf typed hslot Mem [a])
    (B' := orderedProductChart (Lp.lineChart (sa)) (Lp.lettersWordChart MF slotOf typed hslot Mem [a]))
    E1 rfl rfl (shores_tensor _ _).symm (congrArg (Fin.append (shores (Lp.lineWord (sa))))
      (shores_tensor _ _).symm) (currents_tensor _ _).symm
    (congrArg (Fin.append (currents (Lp.lineWord (sa)))) (currents_tensor _ _).symm)
    (Equiv.refl _) (Equiv.refl _) (by ext z x; rfl) (by ext z x; rfl)
  refine (congrArg (· ∈ _) ?_).mpr r
  ext ⟨c, y', u⟩ ⟨y, v⟩
  show _ = ρa (Lp.linePt c) y' y * (1 : Matrix Unit Unit ℂ) u v
  rw [show u = v from rfl, Matrix.one_apply_eq, mul_one]

set_option maxHeartbeats 1000000 in
include hδ in
/-- **The coaction at a sort is a member** (Lemma 13.19 and Section 15): the field `rd` of the members of
a merged frame at the placement, at each sort of a reader word. -/
theorem placement_rdAt {p : ℕ} (τ : Fin p → D.sorts) :
    lineBankMem D MF.sortP MF.T Lp.placement (.tensor (.letter (.inl ⟨p, τ⟩)) ((MMF).toPhysical.lettersWord [a]))
      (.tensor (.letter (.inl ⟨p + 1, Fin.snoc τ (sa)⟩)) ((MMF).toPhysical.lettersWord [a]))
      (mergedRdPBAt D MF slotOf typed hslot Mem sa a ρa τ) := by
  have hs : sa = (Fin.snoc τ (sa) : Fin (p + 1) → D.sorts) (Fin.last p) := by simp
  have G := Lp.blockCoact_mem (Fin.snoc τ (sa) : Fin (p + 1) → D.sorts) _
    (Lp.wordCoact_memAt MF slotOf typed hslot Mem sa a ρa hδ _ hs)
  have r := Rp.currentCodeMapBank_recastCuts
    (u' := shores (Lp.placement.realization.realize (.tensor
      (.letter (.inl ⟨p, Fin.init (Fin.snoc τ (sa) : Fin (p + 1) → D.sorts)⟩))
      ((MMF).toPhysical.lettersWord [a]))))
    (v' := shores (Lp.placement.realization.realize (.tensor
      (.letter (.inl ⟨p + 1, Fin.snoc τ (sa)⟩)) ((MMF).toPhysical.lettersWord [a]))))
    (p' := currents (Lp.placement.realization.realize (.tensor
      (.letter (.inl ⟨p, Fin.init (Fin.snoc τ (sa) : Fin (p + 1) → D.sorts)⟩))
      ((MMF).toPhysical.lettersWord [a]))))
    (q' := currents (Lp.placement.realization.realize (.tensor
      (.letter (.inl ⟨p + 1, Fin.snoc τ (sa)⟩)) ((MMF).toPhysical.lettersWord [a]))))
    (A' := Lp.placement.tupleChart (.tensor
      (.letter (.inl ⟨p, Fin.init (Fin.snoc τ (sa) : Fin (p + 1) → D.sorts)⟩))
      ((MMF).toPhysical.lettersWord [a])))
    (B' := Lp.placement.tupleChart (.tensor
      (.letter (.inl ⟨p + 1, Fin.snoc τ (sa)⟩)) ((MMF).toPhysical.lettersWord [a])))
    G rfl rfl (shores_tensor _ _).symm (shores_tensor _ _).symm (currents_tensor _ _).symm
    (currents_tensor _ _).symm ((Equiv.refl _).prodCongr ((MMF).wordIdxEquiv [a]))
    ((Equiv.refl _).prodCongr ((MMF).wordIdxEquiv [a]))
    (by
      ext z ⟨i, y⟩
      show _ * Lp.lettersWordChart MF slotOf typed hslot Mem [a] _ ((MMF).wordIdxEquiv [a] y) = _
      exact (congrArg (_ * ·) (Lp.lettersWordChart_apply MF slotOf typed hslot Mem [a] _ y)).trans rfl)
    (by
      ext z ⟨i, y⟩
      show _ * Lp.lettersWordChart MF slotOf typed hslot Mem [a] _ ((MMF).wordIdxEquiv [a] y) = _
      exact (congrArg (_ * ·) (Lp.lettersWordChart_apply MF slotOf typed hslot Mem [a] _ y)).trans rfl)
  have Tr := lineBankMem_resource_tensor (Fin.init_snoc (α := fun _ => D.sorts) (p := τ) (x := sa))
    Lp.placement (lineBankMem_of_mem _ r)
  refine (congrArg (lineBankMem D MF.sortP MF.T Lp.placement _ _) ?_).mpr Tr
  ext ⟨i', y'⟩ ⟨j, y⟩
  refine Eq.trans (b := mergedRdMatAt D MF sa a ρa τ
    (slotPB D MF.sortP (Fin.snoc τ (sa) : Fin (p + 1) → D.sorts) i',
      ((MMF).wordIdxEquiv [a] y').1) (slotPB D MF.sortP τ j, ((MMF).wordIdxEquiv [a] y).1)) rfl ?_
  unfold mergedRdMatAt
  rw [Matrix.of_apply]
  show _ = Lp.blockCoactMat MF.T (Fin.snoc τ (sa) : Fin (p + 1) → D.sorts)
    (fun (cy : Lp.LineX ((Fin.snoc τ (sa) : Fin (p + 1) → D.sorts) (Fin.last p)) ×
        WordIdx D.letterDim [a]) (y : WordIdx D.letterDim [a]) => ρa (Lp.linePt cy.1) cy.2.1 y.1)
    (i', (MMF).wordIdxEquiv [a] y')
    ((lineBlockCongr D MF.sortP MF.T (Fin.init_snoc (α := fun _ => D.sorts) (p := τ) (x := sa))).symm j,
      (MMF).wordIdxEquiv [a] y)
  rw [lineBlockCongr_symm]
  unfold LineCoords.blockCoactMat
  dsimp only
  erw [slotPB_lineBlockCongr]
  refine if_congr ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩ ?_ rfl
  exact congrArg (fun c => ρa c _ _) (Lp.pointsLines_pt _ _ _).symm

end LinePlacement

section Copy

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp)) (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X' Y' → Prop)
  (sa : D.sorts) (a : Fin D.letters) (ρa : F.Pt → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)

local notation "MF" => resMemberFrame D F R full slotOf typed hslot Mem

namespace SlotPlacementData

variable (hδ : (fun (cy : F.X sa × Fin (D.letterDim a)) y => ρa ⟨sa, cy.1⟩ cy.2 y) ∈
  Rp.currentCodeMapBank (shores (S.letterWord a))
    (Fin.append (shores (S.codeWord sa)) (shores (S.letterWord a))) (currents (S.letterWord a))
    (Fin.append (currents (S.codeWord sa)) (currents (S.letterWord a))) (S.letterChart a)
    (orderedProductChart (S.codeChart sa) (S.letterChart a)))

include hδ in
/-- **The coaction at a sort is a member** at the placement of a code family (Lemma 13.19): the field
`rd` of `SlotMembers` at each sort of a reader word. -/
theorem placement_rdAt {p : ℕ} (τ : Fin p → D.sorts) :
    bankMem D F sort (S.placement sort) (.tensor (.letter (.inl ⟨p, τ⟩)) ((MF).toPhysical.lettersWord [a]))
      (.tensor (.letter (.inl ⟨p + 1, Fin.snoc τ sa⟩)) ((MF).toPhysical.lettersWord [a]))
      (mergedRdPBAt D (R.toMergedFrame full) slotOf typed hslot Mem sa a ρa τ) :=
  (S.toLine sort).placement_rdAt (R.toMergedFrame full) slotOf typed hslot Mem sa a ρa hδ τ

end SlotPlacementData

end Copy

end SymPlGH.Evaluation.Odd.Record
