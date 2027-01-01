module

public import SymPlGH.Problem.Native.NativeTypedReferencePath
public import SymPlGH.Core.OpenReferenceBundleNaturality

/-!
# The original joint reference through one signed carrier

Each constituent uses its own original occupied chart and its own
marked passage. The combined carrier is the same signed letter,
with the ordered reference bundle and both genuine field factors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix
open scoped Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}

section Physical

variable {a b c d x : ℕ}
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {z : Fin d → Bool} {h : Fin x → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  {t : Fin d → R.PortCurrent} {g : Fin x → R.PortCurrent}
  {U V W Z X : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
  {A : NativePacketCut R emb u p U} {B : NativePacketCut R emb v q V} {C : NativePacketCut R emb w s W}
  {D : NativePacketCut R emb z t Z} {H : NativePacketCut R emb h g X}
  {f : Matrix (X × W) (U × X) ℂ} {m : Matrix (X × Z) (V × X) ℂ}

namespace NativePacketCut.PaidMap

/-- The right reference crosses first using the left occupied
identity. The left reference crosses with the right output held. -/
def referenceThroughBundle (left : (A.tensor H).PaidMap (H.tensor C) f)
    (right : (B.tensor H).PaidMap (H.tensor D) m) :
    ((A.tensor B).tensor H).PaidMap (H.tensor (C.tensor D)) (referenceBundlePass f m) :=
  let first : ((A.tensor B).tensor H).PaidMap (A.tensor (H.tensor D))
      (((1 : Matrix U U ℂ) ⊗ₖ m).submatrix id (Equiv.prodAssoc U V X)) :=
    ((identity A).tensor right).associateInputLeft
  let second : (A.tensor (H.tensor D)).PaidMap (H.tensor (C.tensor D))
      (referenceTrailingIdentity f Z) :=
    ((left.tensor (identity D)).associateInputRight).associateOutputRight
  first.series second

end NativePacketCut.PaidMap
end Physical

namespace TypedMarkedReferenceComparison

variable {Source : Type*} {start stop : Source}
  {A B C D : Source → NativeReferenceChart R emb}
  {first : ∀ i, Matrix (B i).Label (A i).Label ℂ} {second : ∀ i, Matrix (D i).Label (C i).Label ℂ}

/-- The joint original passage has the tensor comparison of
its constituents, on the exact same marked carrier. -/
def bundle (L : TypedMarkedReferenceComparison A B first start stop)
    (H : TypedMarkedReferenceComparison C D second start stop) (sameCarrier : H.carrier = L.carrier) :
    TypedMarkedReferenceComparison (fun i => (A i).pair (C i)) (fun i => (B i).pair (D i))
      (fun i => first i ⊗ₖ second i) start stop := by
  cases L with
  | mk carrier lA lB lS lT lNat =>
    cases H with
    | mk other rA rB rS rT rNat =>
      change other = carrier at sameCarrier
      subst other
      exact ⟨carrier,referenceBundlePass lA rA,referenceBundlePass lB rB,
        lS.referenceThroughBundle rS,lT.referenceThroughBundle rT,lNat.bundle rNat⟩

/-- Bundling two typed reference comparisons with the same carrier keeps that carrier. -/
@[simp] theorem bundle_carrier (L : TypedMarkedReferenceComparison A B first start stop)
    (H : TypedMarkedReferenceComparison C D second start stop) (sameCarrier : H.carrier = L.carrier) :
    (L.bundle H sameCarrier).carrier = L.carrier := by
  cases L with
  | mk carrier lA lB lS lT lNat =>
    cases H with
    | mk other rA rB rS rT rNat =>
      change other = carrier at sameCarrier
      subst other
      rfl

variable {E F : Source → NativeReferenceChart R emb}
  {third : ∀ i, Matrix (F i).Label (E i).Label ℂ}

/-- The three original code references share one old signed
carrier. Their three comparison maps act in code order. -/
def threeCodeBundle (L : TypedMarkedReferenceComparison A B first start stop)
    (M : TypedMarkedReferenceComparison C D second start stop)
    (H : TypedMarkedReferenceComparison E F third start stop)
    (middleCarrier : M.carrier = L.carrier) (lastCarrier : H.carrier = L.carrier) :
    TypedMarkedReferenceComparison (fun i => (A i).pair ((C i).pair (E i)))
      (fun i => (B i).pair ((D i).pair (F i))) (fun i => first i ⊗ₖ (second i ⊗ₖ third i)) start stop :=
  L.bundle (M.bundle H (lastCarrier.trans middleCarrier.symm)) (by rw [bundle_carrier,middleCarrier])

end TypedMarkedReferenceComparison

end SymPlGH.TwoSorted
