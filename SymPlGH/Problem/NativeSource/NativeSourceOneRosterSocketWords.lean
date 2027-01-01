module

public import SymPlGH.Problem.NativeSource.NativeSourceOneTensorEncoding
public import SymPlGH.Problem.NativeSource.NativeSourceOneEntranceMenu

/-!
# Use the ordered socket words in the fixed entrance menu

An extra fixed slot carries the literal encoding chosen for
the entire directed boundary. The original individual wire
incidences retain their existing encoding slots.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X U : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one a b : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}

/-- Keep the original packet and the actual chosen encoding
of the whole ordered cut in one fixed slot. -/
def NativeSourceOneEncoding.asSocketWord {A : NativeMarkedSourcePacket source a b u p X}
    (E : NativeSourceOneEncoding one A) :
    Σ original : NativeOriginalSegment source, NativeSourceOneEncoding one original.packet :=
  ⟨⟨a,b,n,u,p,X,A⟩,E⟩

namespace NativeSourceOneRoster

variable [Nonempty I]
  {L : NativeUniformCodeModel R false lc embed} {N : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData N}
  {Kind Slot Extra : Type} [Fintype Kind] [Fintype Slot] [Fintype Extra]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}

variable (roster : NativeSourceOneRoster DL DR one original kind)
  (words : Extra → Σ S : NativeOriginalSegment source, NativeSourceOneEncoding one S.packet)

/-- Keep the old individual incidences, and add the originally
ordered tensor cuts used by the fixed rectangles. -/
def withSocketWords :
    NativeSourceOneRoster DL DR one (Sum.elim original (fun i => (words i).1))
      (Sum.map kind id : Slot ⊕ Extra → Kind ⊕ Extra) where
  encoding
    | .inl s => roster.encoding s
    | .inr i => (words i).2
  duals := roster.duals

/-- Adding socket words keeps the original encodings. -/
@[simp] theorem withSocketWords_original (s : Slot) :
    (roster.withSocketWords words).encoding (.inl s) = roster.encoding s := rfl

/-- Added socket words have their own encodings. -/
@[simp] theorem withSocketWords_added (i : Extra) :
    (roster.withSocketWords words).encoding (.inr i) = (words i).2 := rfl

/-- A literal original paid rectangle whose directed boundaries
are two of the added words. -/
def socketWordCoupon (input output : Extra) {f : Matrix (words output).1.Index (words input).1.Index ℂ}
    (paid : (words input).1.packet.cut.PaidMap (words output).1.packet.cut f) :
    FixedCoupon (Sum.elim original (fun i => (words i).1))
      (Sum.map kind id : Slot ⊕ Extra → Kind ⊕ Extra) :=
  ⟨.inr input,.inr output,f,paid⟩

end NativeSourceOneRoster
end SymPlGH.TwoSorted
