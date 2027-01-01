module

public import SymPlGH.Problem.Entrance.EntranceSharedColours

/-!
# Split the colours of named old rails and selected bank rails

An exact equivalence of rail names lets the same bank summation use
any old rail family. The old colour at each named incidence is
independent of the two paid bank assignments.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

variable {l r : ℕ} {P : Presentation l r} {C E Old Wire : Type} {Port : C → Type}
  (N : NativeSeamGraph P Port Wire) (names : (Old ⊕ (E × Bool × Fin 2)) ≃ Wire)
  (bankSide : ∀ (e : E) (b : Bool) (i : Fin 2), N.side (names (.inr (e,b,i))) = b)

abbrev TypedOld (b : Bool) := {w : Old // N.side (names (.inl w)) = b}

/-- A colouring of the named old rails. -/
abbrev EntranceNamedOldAssignment := (TypedOld N names false → Fin l) × (TypedOld N names true → Fin r)

instance [Fintype Old] : Fintype (EntranceNamedOldAssignment N names) := by
  classical
  change Fintype ((TypedOld N names false → Fin l) × (TypedOld N names true → Fin r))
  infer_instance

def labelWire (b : Bool) : TypedOld N names b ⊕ (E × Fin 2) → N.TypedWire b
  | .inl w => ⟨names (.inl w.val),w.property⟩
  | .inr (e,i) => ⟨names (.inr (e,b,i)),bankSide e b i⟩

def labelTyped (b : Bool) : TypedOld N names b ⊕ (E × Fin 2) ≃ N.TypedWire b :=
  Equiv.ofBijective (labelWire N names bankSide b) ⟨by
    rintro (a | ⟨e,i⟩) (a' | ⟨e',i'⟩) eq
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (names.injective (congrArg Subtype.val eq))))
    · exact (Sum.inl_ne_inr (names.injective (congrArg Subtype.val eq))).elim
    · exact (Sum.inr_ne_inl (names.injective (congrArg Subtype.val eq))).elim
    · exact congrArg Sum.inr (congrArg (fun p : E × Bool × Fin 2 => (p.1,p.2.2))
        (Sum.inr.inj (names.injective (congrArg Subtype.val eq)))),by
    rintro ⟨w,side⟩
    obtain ⟨a,rfl⟩ := names.surjective w
    rcases a with a | ⟨e,b',i⟩
    · exact ⟨.inl ⟨a,side⟩,rfl⟩
    · have same : b' = b := (bankSide e b' i).symm.trans side
      subst b'
      exact ⟨.inr (e,i),rfl⟩⟩

def splitNamedFunctions (b : Bool) (X : Type) :
    (N.TypedWire b → X) ≃ ((TypedOld N names b → X) × (E × Fin 2 → X)) :=
  (((labelTyped N names bankSide b).symm).arrowCongr (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

def collectNamedBanks :
    (((TypedOld N names false → Fin l) × (E × Fin 2 → Fin l)) ×
      ((TypedOld N names true → Fin r) × (E × Fin 2 → Fin r))) ≃
      EntranceNamedOldAssignment N names × EntranceBankAssignment (l := l) (r := r) (E := E) where
  toFun a := ((a.1.1,a.2.1),fun e => (fun i => a.2.2 (e,i),fun i => a.1.2 (e,i)))
  invFun a := ((a.1.1,fun (e,i) => (a.2 e).2 i),(a.1.2,fun (e,i) => (a.2 e).1 i))
  left_inv a := by rcases a with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv a := by
    refine Prod.ext rfl ?_
    funext e
    exact Prod.ext rfl rfl

/-- The original rail names give an independent old assignment
and two typed pairs at each selected native bank. -/
def entranceNamedSharedColourChart :
    N.SharedAssignment ≃ EntranceNamedOldAssignment N names × EntranceBankAssignment (l := l) (r := r) (E := E) :=
  ((splitNamedFunctions N names bankSide false (Fin l)).prodCongr
    (splitNamedFunctions N names bankSide true (Fin r))).trans (collectNamedBanks N names)

/-- Read the original colour on its given old rail name. -/
def entranceNamedOldColour (a : EntranceNamedOldAssignment N names) (w : Old) : Fin l ⊕ Fin r :=
  if left : N.side (names (.inl w)) = false then .inl (a.1 ⟨w,left⟩)
    else .inr (a.2 ⟨w,Bool.eq_true_of_ne_false left⟩)

variable (a : EntranceNamedOldAssignment N names) (b : EntranceBankAssignment (l := l) (r := r) (E := E))

abbrev fromChart := (entranceNamedSharedColourChart N names bankSide).symm (a,b)

private theorem fromChart_left (w : TypedOld N names false ⊕ (E × Fin 2)) :
    (fromChart N names bankSide a b).1 (labelWire N names bankSide false w) =
      w.elim a.1 (fun (e,i) => (b e).2 i) := by
  change (Sum.elim a.1 (fun (e,i) => (b e).2 i))
    ((labelTyped N names bankSide false).symm ((labelTyped N names bankSide false) w)) = _
  rw [Equiv.symm_apply_apply]

private theorem fromChart_right (w : TypedOld N names true ⊕ (E × Fin 2)) :
    (fromChart N names bankSide a b).2 (labelWire N names bankSide true w) =
      w.elim a.2 (fun (e,i) => (b e).1 i) := by
  change (Sum.elim a.2 (fun (e,i) => (b e).1 i))
    ((labelTyped N names bankSide true).symm ((labelTyped N names bankSide true) w)) = _
  rw [Equiv.symm_apply_apply]

/-- Reading both ends of an old rail needs only its original
shared colour in this chart, after identifying its two ends. -/
theorem entranceNamedSharedColour_old (w : Old) :
    N.sharedColour (fromChart N names bankSide a b) (names (.inl w)) = entranceNamedOldColour N names a w := by
  by_cases left : N.side (names (.inl w)) = false
  · let key := labelWire N names bankSide false (.inl ⟨w,left⟩)
    change N.sharedColour (fromChart N names bankSide a b) key.val = _
    rw [N.sharedColour_left,fromChart_left N names bankSide a b (.inl ⟨w,left⟩),entranceNamedOldColour,dite_eq_left left]
    rfl
  · let key := labelWire N names bankSide true (.inl ⟨w,Bool.eq_true_of_ne_false left⟩)
    change N.sharedColour (fromChart N names bankSide a b) key.val = _
    rw [N.sharedColour_right,fromChart_right N names bankSide a b (.inl ⟨w,Bool.eq_true_of_ne_false left⟩),
      entranceNamedOldColour,dite_eq_right left]
    rfl

/-- The old assignment respects the original shore at each named rail. -/
def EntranceNamedOldColourFits (pins : Old → Fin l ⊕ Fin r) : Prop :=
  ∀ wire, shoreSide (pins wire) = N.side (names (.inl wire))

theorem colourLeft (wire : Old) (side : N.side (names (.inl wire)) = false) :
    entranceNamedOldColour N names a wire = .inl (a.1 ⟨wire,side⟩) := dite_eq_left side

theorem colourRight (wire : Old) (side : N.side (names (.inl wire)) = true) :
    entranceNamedOldColour N names a wire = .inr (a.2 ⟨wire,side⟩) := by
  unfold entranceNamedOldColour
  rw [dite_eq_right (fun other => Bool.false_ne_true (other.symm.trans side))]

/-- The old named coordinates in the two shore words match the
support of the full assignment on the very same names. -/
def entranceNamedOldColourSupportChart : EntranceNamedOldAssignment N names ≃ {x // EntranceNamedOldColourFits N names x} := by
  let full := entranceNamedOldColour N names
  have fits (a : EntranceNamedOldAssignment N names) : EntranceNamedOldColourFits N names (full a) := by
    intro wire
    cases side : N.side (names (.inl wire))
    · change shoreSide (entranceNamedOldColour N names a wire) = false
      rw [colourLeft N names a wire side]
      rfl
    · change shoreSide (entranceNamedOldColour N names a wire) = true
      rw [colourRight N names a wire side]
      rfl
  refine Equiv.ofBijective (fun a => ⟨full a,fits a⟩) ⟨?_,?_⟩
  · intro a a' equal
    have pin := congrArg Subtype.val equal
    apply Prod.ext <;> funext w
    · exact Sum.inl.inj ((colourLeft N names a w.val w.property).symm.trans
        ((congrFun pin w.val).trans (colourLeft N names a' w.val w.property)))
    · exact Sum.inr.inj ((colourRight N names a w.val w.property).symm.trans
        ((congrFun pin w.val).trans (colourRight N names a' w.val w.property)))
  · intro x
    have left (w : TypedOld N names false) : ∃ i : Fin l, x.val w.val = Sum.inl i := by
      have side := (x.property w.val).trans w.property
      cases printed : x.val w.val with
      | inl i => exact ⟨i,rfl⟩
      | inr i =>
        rw [printed] at side
        exact (Bool.false_ne_true side.symm).elim
    have right (w : TypedOld N names true) : ∃ i : Fin r, x.val w.val = Sum.inr i := by
      have side := (x.property w.val).trans w.property
      cases printed : x.val w.val with
      | inl i =>
        rw [printed] at side
        exact (Bool.false_ne_true side).elim
      | inr i => exact ⟨i,rfl⟩
    choose first firstRead using left
    choose last lastRead using right
    refine ⟨(first,last),Subtype.ext (funext fun w => ?_)⟩
    cases side : N.side (names (.inl w))
    · exact (colourLeft N names (first,last) w side).trans (firstRead ⟨w,side⟩).symm
    · exact (colourRight N names (first,last) w side).trans (lastRead ⟨w,side⟩).symm

/-- The support chart reads the named old colour. -/
@[simp] theorem entranceNamedOldColourSupportChart_read (w : Old) :
    (entranceNamedOldColourSupportChart N names a).val w = entranceNamedOldColour N names a w := rfl

end SymPlGH.TwoSorted.NativeSourceOneRoster
