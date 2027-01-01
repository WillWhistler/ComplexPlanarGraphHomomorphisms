module

public import SymPlGH.Problem.Native.NativeOldOwnerMacroSockets

/-!
# Transport the macro socket read of the retained owner tiles
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open SymPlGH.Record Set

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire : Type} {Port : C → Type} {A : NativeSeamPlacement R Port Wire}

/-- The connectors with at least one port in the chosen owner tiles. -/
def ownerWires (A : NativeSeamPlacement R Port Wire) (sites : Set C) : Set Wire :=
  {w | ∃ (c : sites) (p : Port c.val), A.seam c.val p = w}

namespace OldOwnerMacroSockets

variable {layout : CheckerboardMacroPlacement} {owners : Set C} {represented : Set Wire}
  (read : A.OldOwnerMacroSockets layout owners represented)

/-- Restrict to the chosen owners and precisely the wires used at
their ports. The macro names of those sites and wires stay fixed. -/
def restrictTo (sites : Set C) (included : sites ⊆ owners) :
    A.OldOwnerMacroSockets layout sites (A.ownerWires sites) := by
  let site : sites ↪ owners := ⟨fun c => ⟨c.val,included c.property⟩,
    fun _ _ same => Subtype.ext (congrArg (fun c : owners => c.val) same)⟩
  have tracked : A.ownerWires sites ⊆ represented := by
    rintro _ ⟨c,p,rfl⟩
    exact read.usesLane (site c) p
  let wire : A.ownerWires sites ↪ represented := ⟨fun w => ⟨w.val,tracked w.property⟩,
    fun _ _ same => Subtype.ext (congrArg (fun w : represented => w.val) same)⟩
  exact {
    site := site.trans read.site
    key := fun c => read.key (site c)
    ownerAt := fun c => read.ownerAt (site c)
    lane := wire.trans read.lane
    usesLane := fun c p => ⟨c,p,rfl⟩
    port := fun c p => read.port (site c) p
    portAt := fun c p => read.portAt (site c) p }

variable {T Z : Type} {Ports : T → Type} (B : NativeSeamPlacement R Ports Z)
  (sites : owners ↪ T) (wires : represented ↪ Z)
  (ports : ∀ c : owners, Port c.val ≃ Ports (sites c))

/-- The range equivalences keep a single lane name at both of its
retained ends. Transport the certificate along the actual endpoint
map, including the complete port type of each retained owner. -/
def mapPorts
    (reads : ∀ (c : owners) (p : Port c.val),
      B.ends ⟨sites c,ports c p⟩ = (wires ⟨A.seam c.val p,read.usesLane c p⟩,(A.ends ⟨c.val,p⟩).2)) :
    B.OldOwnerMacroSockets layout (range sites) (range wires) := by
  let site := Equiv.ofInjective sites sites.injective
  let wire := Equiv.ofInjective wires wires.injective
  have atSite (c : range sites) : sites (site.symm c) = c.val :=
    Equiv.apply_ofInjective_symm sites.injective c
  let oldPort (c : range sites) (p : Ports c.val) : Port (site.symm c).val :=
    (ports (site.symm c)).symm (cast (congrArg Ports (atSite c).symm) p)
  let predecessor (c : range sites) (p : Ports c.val) : represented :=
    ⟨A.seam (site.symm c).val (oldPort c p),read.usesLane (site.symm c) (oldPort c p)⟩
  have atEnd (c : range sites) (p : Ports c.val) :
      B.ends ⟨c.val,p⟩ =
        (wires (predecessor c p),(A.ends ⟨(site.symm c).val,oldPort c p⟩).2) := by
    have socket : (⟨sites (site.symm c),ports (site.symm c) (oldPort c p)⟩ : Sigma Ports) = ⟨c.val,p⟩ := by
      apply Sigma.ext (atSite c)
      change HEq (ports (site.symm c) ((ports (site.symm c)).symm (cast (congrArg Ports (atSite c).symm) p))) p
      rw [Equiv.apply_symm_apply]
      exact cast_heq _ _
    exact (congrArg B.ends socket).symm.trans (reads (site.symm c) (oldPort c p))
  have tracked (c : range sites) (p : Ports c.val) : B.seam c.val p ∈ range wires :=
    ⟨predecessor c p,(congrArg Prod.fst (atEnd c p)).symm⟩
  refine {
    site := site.symm.toEmbedding.trans read.site
    key := fun c => read.key (site.symm c)
    ownerAt := fun c => read.ownerAt (site.symm c)
    lane := wire.symm.toEmbedding.trans read.lane
    usesLane := tracked
    port := fun c p => read.port (site.symm c) (oldPort c p)
    portAt c p := ?_ }
  change checkerboardMacroSocketAtEnd layout ((read.lane (wire.symm ⟨B.seam c.val p,tracked c p⟩)).1,
      (B.ends ⟨c.val,p⟩).2) = some (read.site (site.symm c),read.port (site.symm c) (oldPort c p))
  have oldWire : (⟨B.seam c.val p,tracked c p⟩ : range wires) = wire (predecessor c p) :=
    Subtype.ext (congrArg Prod.fst (atEnd c p))
  rw [oldWire,Equiv.symm_apply_apply,congrArg Prod.snd (atEnd c p)]
  exact read.portAt (site.symm c) (oldPort c p)

end OldOwnerMacroSockets
end SymPlGH.TwoSorted.NativeSeamPlacement
