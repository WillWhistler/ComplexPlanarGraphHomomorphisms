module

public import SymPlGH.Problem.NativeSeam.NativeSeamNumberedCurrent
public import SymPlGH.Problem.NativeSeam.NativeSeamNumberedLayout
public import SymPlGH.Problem.Native.NativeRailCurrent
public import SymPlGH.Problem.NativeSeam.NativeSeamLocalWeight
/-!
# Certify a numbered native sewing from the old port currents

A seam contributes exactly the two currents at its named ends.
A private vertex contributes only its original legal current.
This certifies the literal marked roster for the public query writer.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open PlanarHom.MultiGraph SymPlGH.TwoSorted.NativeRailPlacement
open scoped BigOperators Classical

variable {l r : ℕ} {P : Presentation l r} {C Wire : Type} {Port : C → Type}
    (A : NativeSeamGraph P Port Wire)
variable (ends : ((c : C) × Port c) ≃ Wire × Bool)
variable (names : ∀ c p, (ends ⟨c,p⟩).1 = A.seam c p)

def localOfPort (p : (c : C) × Port c) : (c : C) × A.Local c :=
  ⟨p.1,A.ports p.1 p.2⟩

private theorem localOfPort_injective : Function.Injective A.localOfPort := by
  rintro ⟨c,p⟩ ⟨d,q⟩ equal
  have same := congrArg Sigma.fst equal
  change c = d at same
  subst d
  exact congrArg (Sigma.mk c)
    ((A.ports c).injective (eq_of_heq (Sigma.mk.inj_iff.mp equal).2))

include names in
private theorem endName (w : Wire) (bit : Bool) :
    let p := ends.symm (w,bit)
    A.seam p.1 p.2 = w := by
  intro p
  exact (names p.1 p.2).symm.trans (congrArg Prod.fst (ends.apply_symm_apply (w,bit)))

/-- The compensated current at the old port with this wire and end bit. -/
def endCurrent (R : ResiduePalette P) (w : Wire) (bit : Bool) : R.PortCurrent :=
  let p := A.localOfPort (ends.symm (w,bit))
  R.vertexCurrent (A.input p.1) p.2

private def endInFibre (w : Wire) (bit : Bool) : A.CurrentFibre (.inl w) :=
  let p := ends.symm (w,bit)
  ⟨A.localOfPort p,(A.vertex_port p.1 p.2).trans (congrArg Sum.inl (A.endName ends names w bit))⟩

private theorem endInFibre_bijective (w : Wire) : Function.Bijective (A.endInFibre ends names w) := by
  constructor
  · intro x y equal
    have localSame := congrArg Subtype.val equal
    have endsSame := A.localOfPort_injective localSame
    exact congrArg Prod.snd (ends.symm.injective endsSame)
  · rintro ⟨⟨c,v⟩,read⟩
    obtain ⟨p|q,rfl⟩ := (SymPlGH.orderedPortVertexEquiv (A.ports c)).surjective v
    · rw [SymPlGH.orderedPortVertexEquiv_port,A.vertex_port] at read
      have named : (ends ⟨c,p⟩).1 = w := (names c p).trans (Sum.inl.inj read)
      let bit := (ends ⟨c,p⟩).2
      have back : ends.symm (w,bit) = ⟨c,p⟩ := by
        apply ends.injective
        rw [ends.apply_symm_apply]
        exact Prod.ext named.symm rfl
      refine ⟨bit,Subtype.ext ?_⟩
      change A.localOfPort (ends.symm (w,bit)) = ⟨c,SymPlGH.orderedPortVertexEquiv (A.ports c) (.inl p)⟩
      rw [SymPlGH.orderedPortVertexEquiv_port]
      exact congrArg A.localOfPort back
    · rw [SymPlGH.orderedPortVertexEquiv_private,A.vertex_private] at read
      exact (Sum.inr_ne_inl read).elim

private def endFibreEquiv (w : Wire) : Bool ≃ A.CurrentFibre (.inl w) :=
  Equiv.ofBijective _ (A.endInFibre_bijective ends names w)

private def privateInFibre (p : (c : C) × A.Private c) : A.CurrentFibre (.inr p) :=
  ⟨⟨p.1,p.2.val⟩,A.vertex_private p.1 p.2⟩

private theorem eq_privateInFibre (p : (c : C) × A.Private c) (q : A.CurrentFibre (.inr p)) :
    q = A.privateInFibre p := by
  obtain ⟨⟨c,v⟩,read⟩ := q
  obtain ⟨b|u,rfl⟩ := (SymPlGH.orderedPortVertexEquiv (A.ports c)).surjective v
  · rw [SymPlGH.orderedPortVertexEquiv_port,A.vertex_port] at read
    exact (Sum.inl_ne_inr read).elim
  · rw [SymPlGH.orderedPortVertexEquiv_private,A.vertex_private] at read
    have same : (⟨c,u⟩ : (c : C) × A.Private c) = p := Sum.inr.inj read
    subst p
    apply Subtype.ext
    change (⟨c,SymPlGH.orderedPortVertexEquiv (A.ports c) (.inr u)⟩ : (c : C) × A.Local c) = ⟨c,u.val⟩
    rw [SymPlGH.orderedPortVertexEquiv_private]

variable (R : ResiduePalette P)

private theorem private_current (p : (c : C) × A.Private c)
    (law : R.LawOffBoundary (A.input p.1) (Set.range (A.ports p.1))) :
    R.CurrentNeutral (A.vertexSide (.inr p)) (R.vertexCurrent (A.input p.1) p.2.val) := by
  obtain ⟨c,⟨i|i,away⟩⟩ := p
  · change (R.vertexCurrent (A.input c) (.inl i)).1 = 0
    exact sub_eq_zero.mpr (((ZMod.natCast_eq_natCast_iff _ _ _).mpr (law.1 i away)).symm)
  · change (R.vertexCurrent (A.input c) (.inr i)).2 = 0
    exact sub_eq_zero.mpr (((ZMod.natCast_eq_natCast_iff _ _ _).mpr (law.2 i away)).symm)

variable [Fintype C] [Fintype Wire]

omit [Fintype Wire] in
include names in
private theorem neutralAt (law : ∀ c, R.LawOffBoundary (A.input c) (Set.range (A.ports c)))
    (balance : ∀ w, R.CurrentNeutral (A.side w) (A.endCurrent ends R w false + A.endCurrent ends R w true))
    (v : A.Vertex) :
    R.CurrentNeutral (A.vertexSide v)
      (∑ p : A.CurrentFibre v, R.vertexCurrent (A.input p.val.1) p.val.2) := by
  cases v with
  | inl w =>
    let read (p : A.CurrentFibre (.inl w)) := R.vertexCurrent (A.input p.val.1) p.val.2
    change R.CurrentNeutral (A.side w) (∑ p, read p)
    rw [← (A.endFibreEquiv ends names w).sum_comp read,Fintype.sum_bool]
    change R.CurrentNeutral (A.side w) (A.endCurrent ends R w true + A.endCurrent ends R w false)
    rw [add_comm]
    exact balance w
  | inr p =>
    let : Unique (A.CurrentFibre (.inr p)) := ⟨⟨A.privateInFibre p⟩,A.eq_privateInFibre p⟩
    rw [Fintype.sum_unique]
    exact A.private_current R p (law p.1)

omit [Fintype Wire] in
include names in
/-- The current of an assembled vertex is neutral when each actual
seam cancels and the private vertices obey their original laws. -/
theorem currentFibre_neutral (law : ∀ c, R.LawOffBoundary (A.input c) (Set.range (A.ports c)))
    (balance : ∀ w, R.CurrentNeutral (A.side w) (A.endCurrent ends R w false + A.endCurrent ends R w true))
    (v : A.Vertex) :
    R.CurrentNeutral (A.vertexSide v)
      (∑ p : A.CurrentFibre v, R.vertexCurrent (A.input p.val.1) p.val.2) :=
  A.neutralAt ends names R law balance v

/-- Sum the local original-palette reads over the shared wire colours. -/
def tensorContraction : P.field.K :=
  ∑ shared : A.SharedAssignment, ∏ c, ∑ privateColours : A.PrivateAssignment c,
    A.localFactor shared c privateColours

end SymPlGH.TwoSorted.NativeSeamGraph
