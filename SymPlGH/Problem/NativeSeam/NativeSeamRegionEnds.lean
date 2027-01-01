module

public import SymPlGH.Problem.NativeSeam.NativeSeamPlacement

/-!
# Stable directed sockets for a replacement of a placed region
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire : Type} {Port : C → Type} (A : NativeSeamPlacement R Port Wire) (selected : Set C)

/-- A cut socket is the selected end of an existing exterior wire.
The wire also retains its old direction and unselected end. -/
abbrev CutSocket := {p : A.ExteriorWire selected × Bool // (A.ends.symm (p.1.val,p.2)).1 ∈ selected}

abbrev OutsideEnd := {p : A.ExteriorWire selected × Bool // (A.ends.symm (p.1.val,p.2)).1 ∉ selected}
abbrev OutsideSite := {c : C // c ∉ selected}

def outsideEnds : (Σ c : OutsideSite selected, Port c.val) ≃ A.OutsideEnd selected :=
  (Equiv.subtypeSigmaEquiv Port (· ∉ selected)).symm.trans
    ((A.ends.subtypeEquiv (q := fun e : Wire × Bool => (A.ends.symm e).1 ∉ selected)
      (fun p => by rw [Equiv.symm_apply_apply])).trans {
      toFun := fun p => ⟨(⟨p.val.1,fun internal => p.property (internal p.val.2)⟩,p.val.2),p.property⟩
      invFun := fun p => ⟨(p.val.1.val,p.val.2),p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

variable {Y E : Type} (NewPort : Y → Type)

/-- Retained sites use their old sockets, and inserted sites use
the sockets of the replacement pieces. -/
abbrev RegionReplacementPort (sites : Set C) (oldPort : C → Type) (newPort : Y → Type) : OutsideSite sites ⊕ Y → Type
  | .inl c => oldPort c.val
  | .inr c => newPort c

variable (newEnds : (Σ c, NewPort c) ≃ A.CutSocket selected ⊕ (E × Bool))

def replacementEndNames : (A.OutsideEnd selected ⊕ (A.CutSocket selected ⊕ (E × Bool))) ≃
    (A.ExteriorWire selected ⊕ E) × Bool :=
  ((Equiv.sumAssoc _ _ _).symm.trans
    (((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun p : A.ExteriorWire selected × Bool =>
      (A.ends.symm (p.1.val,p.2)).1 ∈ selected))).sumCongr (Equiv.refl _))).trans
    (Equiv.sumProdDistrib _ _ _).symm

/-- Replace exactly the selected ends of old wires. Wires between
two exterior pieces still have both original directed ends. -/
def regionReplacementEnds : (Σ c, RegionReplacementPort selected Port NewPort c) ≃ (A.ExteriorWire selected ⊕ E) × Bool :=
  (Equiv.sumSigmaDistrib _).trans ((A.outsideEnds selected).sumCongr newEnds) |>.trans
    (A.replacementEndNames selected)

/-- The ends of retained sockets are unchanged by region replacement. -/
theorem regionReplacementEnds_retained (c : OutsideSite selected) (p : Port c.val) :
    A.regionReplacementEnds selected NewPort newEnds ⟨.inl c,p⟩ =
      (.inl ⟨A.seam c.val p,A.seam_exterior selected c.property p⟩,(A.ends ⟨c.val,p⟩).2) := rfl

/-- After region replacement, a new socket whose prescribed end is a cut socket `b` ends at the
    wire and end bit of `b`. -/
theorem regionReplacementEnds_boundary (c : Y) (p : NewPort c) (b : A.CutSocket selected)
    (edge : newEnds ⟨c,p⟩ = .inl b) :
    A.regionReplacementEnds selected NewPort newEnds ⟨.inr c,p⟩ = (.inl b.val.1,b.val.2) := by
  change (A.replacementEndNames (E := E) selected) (.inr (newEnds ⟨c,p⟩)) = _
  exact congrArg (fun next => (A.replacementEndNames (E := E) selected) (.inr next)) edge

/-- A port of an inserted coupon that ends an inserted edge is that end of the inserted edge. -/
theorem regionReplacementEnds_inserted (c : Y) (p : NewPort c) (e : E × Bool) (edge : newEnds ⟨c,p⟩ = .inr e) :
    A.regionReplacementEnds selected NewPort newEnds ⟨.inr c,p⟩ = (.inr e.1,e.2) := by
  change (A.replacementEndNames (E := E) selected) (.inr (newEnds ⟨c,p⟩)) = _
  exact congrArg (fun next => (A.replacementEndNames (E := E) selected) (.inr next)) edge

/-- A retained exterior wire end whose owner lies outside the selected region belongs to the same
    retained socket. -/
theorem regionReplacementEnd_retained (w : A.ExteriorWire selected) (b : Bool)
    (outside : (A.ends.symm (w.val,b)).1 ∉ selected) :
    let p := A.ends.symm (w.val,b)
    (A.regionReplacementEnds selected NewPort newEnds).symm (.inl w,b) = ⟨.inl ⟨p.1,outside⟩,p.2⟩ := by
  intro p
  let write := A.regionReplacementEnds selected NewPort newEnds
  apply write.injective
  have read : A.ends ⟨p.1,p.2⟩ = (w.val,b) := A.ends.apply_symm_apply _
  change write (write.symm (.inl w,b)) = write ⟨.inl ⟨p.1,outside⟩,p.2⟩
  rw [Equiv.apply_symm_apply,A.regionReplacementEnds_retained]
  exact Prod.ext (congrArg Sum.inl (Subtype.ext (congrArg Prod.fst read).symm)) (congrArg Prod.snd read).symm

/-- An end of an inserted edge belongs to the inserted socket assigned to it. -/
theorem regionReplacementEnd_inserted (e : E) (b : Bool) :
    let p := newEnds.symm (.inr (e,b))
    (A.regionReplacementEnds selected NewPort newEnds).symm (.inr e,b) = ⟨.inr p.1,p.2⟩ :=
  (Equiv.symm_apply_eq (A.regionReplacementEnds selected NewPort newEnds)).mpr
    (A.regionReplacementEnds_inserted selected NewPort newEnds _ _ (e,b) (newEnds.apply_symm_apply _)).symm

/-- An end at a cut socket belongs to the inserted socket assigned to that cut socket. -/
theorem regionReplacementEnd_boundary (b : A.CutSocket selected) :
    let p := newEnds.symm (.inl b)
    (A.regionReplacementEnds selected NewPort newEnds).symm (.inl b.val.1,b.val.2) = ⟨.inr p.1,p.2⟩ :=
  (Equiv.symm_apply_eq (A.regionReplacementEnds selected NewPort newEnds)).mpr
    (A.regionReplacementEnds_boundary selected NewPort newEnds _ _ b (newEnds.apply_symm_apply _)).symm

end SymPlGH.TwoSorted.NativeSeamPlacement
