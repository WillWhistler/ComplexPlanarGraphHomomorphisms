module

public import SymPlGH.Problem.SavedHostMeasuredTree
public import SymPlGH.Problem.NativeSeam.NativeSeamRegionEnds

/-!
# The exact directed boundary sockets of a measured saved host
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.SavedHostTree

open SymPlGH SymPlGH.NativeOwner
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.TwoSorted.NativeSeamPlacement SymPlGH.TwoSorted.MarkedRectangularOperator
open Set
open scoped Classical

variable {q period phasePeriod n : ℕ} [Nonempty (Fin q)]
  {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {V : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {C : D.RightEntranceCarriers V period phasePeriod}
  {L : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {chart : C.OriginalHostPacketChart L}
  {tape : WordDag ℕ n} {ports : ℕ → PortRow D.residuePalette}
  {directory : ℕ → NativeArchivedHostStrip tape ports (C.source L) (nativeSourceOne C.large)}
  {fringe : (f : ArchivedHostFringe) → NativeHostFringeAt
    (sources := C.source L) (one := nativeSourceOne C.large) (nativeFringeControl L V f.2.1)}
  {S W : Type} {Port : S → Type} {A : NativeSeamPlacement D.residuePalette Port W}

local notation "Width[" t "]" => paidIntervalWidth directory fringe t

omit [Nonempty (Fin q)] in
omit [Nonempty (Fin q)] in
theorem atPin_owner {m : ℕ} {colors : Fin m → Bool}
    {G : ResidueBoundaryGadget D.residuePalette colors} (tile : A.LocatedFactor G) (i : Fin m) :
    (A.ends.symm (tile.atPin i)).1 = tile.site :=
  congrArg Sigma.fst (A.ends.symm_apply_apply ⟨tile.site,tile.measured.order i⟩)

omit [Nonempty (Fin q)] in
theorem atPin_injective {m : ℕ} {colors : Fin m → Bool}
    {G : ResidueBoundaryGadget D.residuePalette colors} (tile : A.LocatedFactor G) :
    Function.Injective tile.atPin :=
  fun _ _ h => tile.measured.order.injective
    (eq_of_heq (Sigma.mk.inj_iff.mp (A.ends.injective h)).2)

omit [Nonempty (Fin q)] in
theorem atPin_covers {m : ℕ} {colors : Fin m → Bool}
    {G : ResidueBoundaryGadget D.residuePalette colors} (tile : A.LocatedFactor G)
    (e : W × Bool) (here : (A.ends.symm e).1 = tile.site) : e ∈ range tile.atPin := by
  rcases read : A.ends.symm e with ⟨s,p⟩
  rw [read] at here
  change s = tile.site at here
  have named := A.ends.apply_symm_apply e
  rw [read] at named
  subst s
  let i := tile.measured.order.symm p
  refine ⟨i,?_⟩
  change A.ends ⟨tile.site,tile.measured.order i⟩ = e
  rw [Equiv.apply_symm_apply]
  exact named

omit [Nonempty (Fin q)] in
private theorem internal_of_mates {chosen : Set S} {a b : W × Bool}
    (same : a = (b.1,!b.2)) (aIn : (A.ends.symm a).1 ∈ chosen)
    (bIn : (A.ends.symm b).1 ∈ chosen) : a.1 ∈ A.internalWires chosen := by
  rw [same] at aIn ⊢
  rcases b with ⟨wire,bit⟩
  cases bit
  · exact fun d => Bool.rec bIn aIn d
  · exact fun d => Bool.rec aIn bIn d

/-- The complete directed boundary of a region with ordered input
and output rows. A printed pin may become internal if two of its
owner sites are joined within the region. -/
structure BodyMouths {m h : ℕ} (enter : Fin m → W × Bool) (exit : Fin h → W × Bool)
    (sites : Set S) : Prop where
  enterAt : ∀ i, (A.ends.symm (enter i)).1 ∈ sites
  exitAt : ∀ i, (A.ends.symm (exit i)).1 ∈ sites
  enterUnique : Function.Injective enter
  exitUnique : Function.Injective exit
  separated : ∀ i j, enter i ≠ exit j
  covers : ∀ p : W × Bool, (A.ends.symm p).1 ∈ sites → p.1 ∉ A.internalWires sites →
    p ∈ range (operatorContour enter exit)
omit [Nonempty (Fin q)] in
/-- Body mouths restrict to each located tile. -/
theorem BodyMouths.atTile {m h : ℕ} {colors : Fin (m+h) → Bool}
    {G : ResidueBoundaryGadget D.residuePalette colors} (tile : A.LocatedFactor G) :
    BodyMouths (A := A) (fun i => tile.atPin (Fin.castAdd h i.rev))
      (fun i => tile.atPin (Fin.natAdd m i)) {tile.site} := by
  refine ⟨fun i => atPin_owner tile _,fun i => atPin_owner tile _,?_,?_,?_,?_⟩
  · intro i j same
    exact Fin.rev_injective (Fin.ext (congrArg (fun i : Fin (m+h) => i.val) (atPin_injective tile same)))
  · intro i j same
    exact Fin.ext (Nat.add_left_cancel (congrArg (fun i : Fin (m+h) => i.val) (atPin_injective tile same)))
  · intro i j same
    have rank := congrArg (fun i : Fin (m+h) => i.val) (atPin_injective tile same)
    have more := i.rev.isLt
    simp only [Fin.val_castAdd,Fin.val_natAdd] at rank
    omega
  · intro p inside _
    obtain ⟨i,rfl⟩ := atPin_covers tile p inside
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i
    · refine ⟨Fin.castAdd h l,?_⟩
      rw [operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev]
    · exact ⟨Fin.natAdd m r,Fin.append_right _ _ r⟩


namespace BodyMouths

variable {a b c d : ℕ} {l r : Set S}
  {start : Fin a → W × Bool} {send : Fin b → W × Bool}
  {receive : Fin c → W × Bool} {finish : Fin d → W × Bool}
  (left : BodyMouths (A := A) start send l) (right : BodyMouths (A := A) receive finish r)

private theorem in_contour {α : Type} {m h : ℕ} (enter : Fin m → α) (exit : Fin h → α) (p : α) :
    p ∈ range (operatorContour enter exit) ↔ p ∈ range enter ∨ p ∈ range exit := by
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Or.inl ⟨j.rev,(Fin.append_left (enter ∘ Fin.rev) exit j).symm⟩
    · exact Or.inr ⟨j,(Fin.append_right (enter ∘ Fin.rev) exit j).symm⟩
  · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨Fin.castAdd h i.rev,by rw [operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev]⟩
    · exact ⟨Fin.natAdd m j,Fin.append_right _ _ j⟩

private theorem in_append {α : Type} {m h : ℕ} (enter : Fin m → α) (exit : Fin h → α) (p : α) :
    p ∈ range (Fin.append enter exit) ↔ p ∈ range enter ∨ p ∈ range exit := by
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Or.inl ⟨j,(Fin.append_left _ _ j).symm⟩
    · exact Or.inr ⟨j,(Fin.append_right _ _ j).symm⟩
  · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨Fin.castAdd h i,Fin.append_left _ _ i⟩
    · exact ⟨Fin.natAdd m j,Fin.append_right _ _ j⟩

omit [Nonempty (Fin q)] in
private theorem across (disjoint : Disjoint l r) {p z : W × Bool}
    (one : (A.ends.symm p).1 ∈ l) (two : (A.ends.symm z).1 ∈ r) : p ≠ z :=
  fun same => disjoint_left.mp disjoint one (same.symm ▸ two)

omit [Nonempty (Fin q)] in
private theorem append_at {m h : ℕ} {one : Fin m → W × Bool} {two : Fin h → W × Bool}
    (atOne : ∀ i, (A.ends.symm (one i)).1 ∈ l) (atTwo : ∀ i, (A.ends.symm (two i)).1 ∈ r)
    (i : Fin (m+h)) : (A.ends.symm (Fin.append one two i)).1 ∈ l ∪ r := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact Or.inl (atOne _)
  · rw [Fin.append_right]
    exact Or.inr (atTwo _)

omit [Nonempty (Fin q)] in
private theorem append_unique {m h : ℕ} {one : Fin m → W × Bool} {two : Fin h → W × Bool}
    (uniqueOne : Function.Injective one) (uniqueTwo : Function.Injective two)
    (different : ∀ i j, one i ≠ two j) : Function.Injective (Fin.append one two) := by
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    intro same <;> simp only [Fin.append_left,Fin.append_right] at same
  · exact congrArg (Fin.castAdd h) (uniqueOne same)
  · exact (different _ _ same).elim
  · exact (different _ _ same.symm).elim
  · exact congrArg (Fin.natAdd m) (uniqueTwo same)

include left

include right in
omit [Nonempty (Fin q)] in
/-- Both rows are kept in order over the disjoint physical supports. -/
theorem parallel (apart : Disjoint l r) :
    BodyMouths (A := A) (Fin.append start receive) (Fin.append send finish) (l ∪ r) := by
  refine ⟨append_at left.enterAt right.enterAt,append_at left.exitAt right.exitAt,
    append_unique left.enterUnique right.enterUnique (fun i j => across apart (left.enterAt i) (right.enterAt j)),
    append_unique left.exitUnique right.exitUnique (fun i j => across apart (left.exitAt i) (right.exitAt j)),?_,?_⟩
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp only [Fin.append_left,Fin.append_right]
    · exact left.separated _ _
    · exact across apart (left.enterAt _) (right.exitAt _)
    · exact (across apart (left.exitAt _) (right.enterAt _)).symm
    · exact right.separated _ _
  · intro socket owner exterior
    simp only [in_contour,in_append]
    rcases owner with first | second
    · have found := (in_contour _ _ _).mp (left.covers socket first (fun h => exterior (fun j => Or.inl (h j))))
      tauto
    · have found := (in_contour _ _ _).mp (right.covers socket second (fun h => exterior (fun j => Or.inr (h j))))
      tauto

omit [Nonempty (Fin q)] in
/-- Delete the two joined rows when their directed names are mates.
Every other exposed socket keeps its original name. -/
theorem series {join : Fin b → W × Bool} (last : BodyMouths (A := A) join finish r)
    (apart : Disjoint l r) (mates : ∀ i, join i = ((send i).1,!(send i).2)) :
    BodyMouths (A := A) start finish (l ∪ r) := by
  refine ⟨fun i => Or.inl (left.enterAt i),fun i => Or.inr (last.exitAt i),
    left.enterUnique,last.exitUnique,fun i j => across apart (left.enterAt i) (last.exitAt j),?_⟩
  intro socket owner exterior
  have internal (i : Fin b) : (join i).1 ∈ A.internalWires (l ∪ r) :=
    internal_of_mates (mates i) (Or.inr (last.enterAt i)) (Or.inl (left.exitAt i))
  apply (in_contour _ _ _).mpr
  rcases owner with first | second
  · rcases (in_contour _ _ _).mp (left.covers socket first (fun h => exterior (fun j => Or.inl (h j)))) with good | ⟨i,
      rfl⟩
    · exact Or.inl good
    · exact (exterior ((congrArg Prod.fst (mates i)) ▸ internal i)).elim
  · rcases (in_contour _ _ _).mp (last.covers socket second (fun h => exterior (fun j => Or.inr (h j)))) with ⟨i,
      rfl⟩ | good
    · exact (exterior (internal i)).elim
    · exact Or.inr good

omit [Nonempty (Fin q)] in
/-- Body mouths are preserved by flipping the shores. -/
theorem flip : BodyMouths (A := A) send start l := by
  refine ⟨left.exitAt,left.enterAt,left.exitUnique,left.enterUnique,fun i j => (left.separated j i).symm,?_⟩
  intro socket owner exterior
  apply (in_contour _ _ _).mpr
  exact ((in_contour _ _ _).mp (left.covers socket owner exterior)).symm

end BodyMouths

namespace MeasuredSavedHost

variable {tree : SavedHostTree} {enter : Fin (paidIntervalWidth directory fringe tree) → W × Bool}
  {exit : Fin 2 → W × Bool} {sites : Set S}

end MeasuredSavedHost
end SymPlGH.Record.SavedHostTree
