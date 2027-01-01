module

public import SymPlGH.Problem.Entrance.EntranceSeamIncidences

/-!
# Original host rails and native comparisons in a single seam graph

Each signed carrier retains its original fine half-ribbons and the two
bank sources of its paid comparison. The physical host keeps its two
original end names and a single shared singleton rail.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph

variable {V E H : Type} (G : MultiGraph V (E ⊕ H)) (width : E × Bool → ℕ)

/-- Only the native old carriers are expanded into fine words. A
physical host has one lane at each of its original ends. -/
def mixedEntranceWidth : (E ⊕ H) × Bool → ℕ
  | (.inl e,b) => width (e,b)
  | (.inr _,_) => 1

/-- The rails of the mixed entrance: shared rails and host rails. -/
abbrev MixedEntranceRail := EntranceSharedRail width ⊕ H

/-- The two original host half-lanes share the host name. The
native signed halves keep their own original lane ordinals. -/
def mixedEntranceOldRail : EntranceFineLane (mixedEntranceWidth (H := H) width) → MixedEntranceRail (H := H) width
  | ⟨(.inl e,b),i⟩ => .inl (.inl ⟨(e,b),i⟩)
  | ⟨(.inr h,_),_⟩ => .inr h

/-- A native carrier has its own midpoint and two bank coupons.
The physical host is a single connection between old sites. -/
def MixedEntrancePort : EntrancePaidSite V E → Type
  | .inl v => EntranceSitePort G (mixedEntranceWidth width) (.inl v)
  | .inr (.inl e) => (Bool × Fin 2) ⊕ ((b : Bool) × Fin (width (e,b)))
  | .inr (.inr _) => Fin 2

/-- Each port is attached to the exact original directed end or
one of the paid native comparison's bank incidences. -/
def mixedEntranceEndAddress : ((c : EntrancePaidSite V E) × MixedEntrancePort G width c) →
    MixedEntranceRail (H := H) width × Bool
  | ⟨.inl _,p⟩ => (mixedEntranceOldRail width p.val,p.val.1.2)
  | ⟨.inr (.inl e),.inl (b,i)⟩ => (.inl (.inr (e,b,i)),true)
  | ⟨.inr (.inl e),.inr ⟨b,i⟩⟩ => (.inl (.inl ⟨(e,b),i⟩),!b)
  | ⟨.inr (.inr (e,b)),i⟩ => (.inl (.inr (e,b,i)),false)

def mixedEntranceEndpoint : MixedEntranceRail (H := H) width × Bool →
    (c : EntrancePaidSite V E) × MixedEntrancePort G width c
  | (.inl (.inl ⟨(e,false),i⟩),false) => ⟨.inl (G.src (.inl e)),⟨⟨(.inl e,false),i⟩,rfl⟩⟩
  | (.inl (.inl ⟨(e,false),i⟩),true) => ⟨.inr (.inl e),.inr ⟨false,i⟩⟩
  | (.inl (.inl ⟨(e,true),i⟩),false) => ⟨.inr (.inl e),.inr ⟨true,i⟩⟩
  | (.inl (.inl ⟨(e,true),i⟩),true) => ⟨.inl (G.dst (.inl e)),⟨⟨(.inl e,true),i⟩,rfl⟩⟩
  | (.inl (.inr (e,b,i)),false) => ⟨.inr (.inr (e,b)),i⟩
  | (.inl (.inr (e,b,i)),true) => ⟨.inr (.inl e),.inl (b,i)⟩
  | (.inr h,false) => ⟨.inl (G.src (.inr h)),⟨⟨(.inr h,false),(0 : Fin 1)⟩,rfl⟩⟩
  | (.inr h,true) => ⟨.inl (G.dst (.inr h)),⟨⟨(.inr h,true),(0 : Fin 1)⟩,rfl⟩⟩

/-- There are exactly two named sockets of each emitted rail. The
host sockets are its original source and target, without new ports. -/
def mixedEntranceEnds : ((c : EntrancePaidSite V E) × MixedEntrancePort G width c) ≃
    MixedEntranceRail (H := H) width × Bool where
  toFun := mixedEntranceEndAddress G width
  invFun := mixedEntranceEndpoint G width
  left_inv a := by
    obtain ⟨c,p⟩ := a
    rcases c with v | (e | ⟨e,b⟩)
    · change {p : EntranceFineLane (mixedEntranceWidth width) // entranceOldEndpoint G _ p = v} at p
      obtain ⟨⟨⟨e,b⟩,i⟩,atV⟩ := p
      subst v
      rcases e with e | h
      · cases b <;> rfl
      · change Fin 1 at i
        rw [Fin.eq_zero i]
        cases b <;> rfl
    · change (Bool × Fin 2) ⊕ ((b : Bool) × Fin (width (e,b))) at p
      rcases p with ⟨b,i⟩ | ⟨b,i⟩
      · rfl
      · cases b <;> rfl
    · rfl
  right_inv a := by
    rcases a with ⟨((⟨⟨e,b⟩,i⟩ | ⟨e,b,i⟩) | h),direction⟩
    · cases b <;> cases direction <;> rfl
    · cases direction <;> rfl
    · cases direction <;> rfl

/-- The physical seam keeps the name of the original connected
rail. Only the choice between its two ends is forgotten. -/
def mixedEntranceSeam (c : EntrancePaidSite V E) (p : MixedEntrancePort G width c) : MixedEntranceRail (H := H) width :=
  (mixedEntranceEnds G width ⟨c,p⟩).1

/-- An old port of the seam graph is the old rail of its port. -/
@[simp] theorem mixedEntranceSeam_old (v : V) (p : EntranceSitePort G (mixedEntranceWidth width) (.inl v)) :
    mixedEntranceSeam G width (.inl v) p = mixedEntranceOldRail width p.val := rfl

/-- The original two attachments of a host and the two ends of
any paid half-ribbon lie in different pieces. -/
theorem mixedEntranceEnds_distinctSites
    (noHostLoops : ∀ h : H, G.src (.inr h) ≠ G.dst (.inr h)) (wire : MixedEntranceRail (H := H) width) :
    ((mixedEntranceEnds G width).symm (wire,false)).1 ≠ ((mixedEntranceEnds G width).symm (wire,true)).1 := by
  rcases wire with (⟨⟨e,b⟩,i⟩ | ⟨e,b,i⟩) | h
  · cases b
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
  · exact fun equal => Sum.inr_ne_inl (Sum.inr.inj equal)
  · exact fun equal => noHostLoops h (Sum.inl.inj equal)

/-- A local piece uses each shared rail at most once if its two
physical host ends occur at different original sites. -/
theorem mixedEntranceSeam_injective
    (noHostLoops : ∀ h : H, G.src (.inr h) ≠ G.dst (.inr h)) (c : EntrancePaidSite V E) :
    Function.Injective (mixedEntranceSeam G width c) := by
  intro p q sameRail
  let ends := mixedEntranceEnds G width
  let a := ends ⟨c,p⟩
  let b := ends ⟨c,q⟩
  have named : a.1 = b.1 := sameRail
  have atA : (ends.symm a).1 = c := congrArg Sigma.fst (ends.symm_apply_apply ⟨c,p⟩)
  have atB : (ends.symm b).1 = c := congrArg Sigma.fst (ends.symm_apply_apply ⟨c,q⟩)
  have sameDirection : a.2 = b.2 := by
    have apart := mixedEntranceEnds_distinctSites G width noHostLoops a.1
    have same : (ends.symm (a.1,a.2)).1 = (ends.symm (a.1,b.2)).1 := by
      calc
        _ = c := atA
        _ = _ := by rw [named]; exact atB.symm
    rcases sideA : a.2 <;> rcases sideB : b.2
    · rfl
    · exact (apart (by simpa only [sideA,sideB] using same)).elim
    · exact (apart (by simpa only [sideA,sideB] using same.symm)).elim
    · rfl
  exact eq_of_heq (Sigma.mk.inj_iff.mp (ends.injective (Prod.ext named sameDirection))).2

end SymPlGH.TwoSorted.NativeSourceOneRoster
