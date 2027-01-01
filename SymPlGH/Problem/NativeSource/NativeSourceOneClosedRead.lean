module

public import SymPlGH.Core.Native.NativeSourceOneNetworkValue
public import SymPlGH.Problem.NativeSource.NativeSourceOneSegmentRoster

/-!
# Close the actual source-one comparison tables

Each original wire selects its two marked incidence encodings.
The closed read uses their original field tables with the exact
field factors. Only the charts used to prove the read are complex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.NativeOwner Matrix
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {U : Type} {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}

local notation "Colour" => Fin l ⊕ Fin r

namespace NativeSourceOneEncoding

variable {n m : ℕ} {u : Fin n → Bool} {v : Fin m → Bool}
  {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent}
  {a b c d : U} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {first : NativeMarkedSourcePacket source a b u p X} {last : NativeMarkedSourcePacket source c d v q Y}

/-- The original coordinate enters the encoded physical table
by the incidence inclusion followed by its occupied chart. -/
def ambientInclusion (E : NativeSourceOneEncoding one first) :
    Matrix (Fin E.arity → Colour) X ℂ := E.encoded.cut.chart * E.inclusion

/-- The ambient inclusion of a source-one encoding is an isometry. -/
theorem ambientInclusion_isometry (E : NativeSourceOneEncoding one first) :
    E.ambientInclusionᴴ * E.ambientInclusion = 1 := by
  rw [ambientInclusion,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc E.encoded.cut.chartᴴ,
    E.encoded.cut.isometry,Matrix.one_mul,E.isometry]

/-- The literal comparison table uses the two ambient inclusions
at the same original wire, including identical encodings. -/
theorem compare_table_map (E F : NativeSourceOneEncoding one first) :
    ((E.compare F).placed.table).map embed =
      (embed ((E.compare F).scale : P.field.K) * (↑(F.encoded.cut.gauge / E.encoded.cut.gauge) : ℂ)) •
        (F.ambientInclusion * E.ambientInclusionᴴ) := by
  rw [(E.compare F).read,ambientInclusion,ambientInclusion,Matrix.conjTranspose_mul]
  change (embed _ * (↑(F.encoded.cut.gauge / E.encoded.cut.gauge) : ℂ)) • _ = _
  simp only [Matrix.mul_assoc]

/-- The encoded coupon reads the old matrix with the physical
encodings at its specified cuts and its original field payment. -/
theorem encodeCoupon_table_map (E : NativeSourceOneEncoding one first) (F : NativeSourceOneEncoding one last)
    {T : Matrix Y X ℂ} (paid : first.cut.PaidMap last.cut T) :
    ((E.encodeCoupon F paid).placed.table).map embed =
      (embed ((E.encodeCoupon F paid).scale : P.field.K) * (↑(F.encoded.cut.gauge / E.encoded.cut.gauge) : ℂ)) •
        (F.ambientInclusion * T * E.ambientInclusionᴴ) := by
  rw [(E.encodeCoupon F paid).read,ambientInclusion,ambientInclusion,Matrix.conjTranspose_mul]
  change (embed _ * (↑(F.encoded.cut.gauge / E.encoded.cut.gauge) : ℂ)) • _ = _
  simp only [Matrix.mul_assoc]

end NativeSourceOneEncoding

namespace NativeSourceOneRoster

variable [Nonempty I] {L : NativeUniformCodeModel R false lc embed} {N : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData N}
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind)
  {Edge Vertex : Type} [Fintype Edge] [Fintype Vertex] [DecidableEq Vertex]
  (outVertex inVertex : Edge → Vertex)
  (outSlot inSlot : Edge → Slot) (compatible : ∀ e, kind (outSlot e) = kind (inSlot e))

local notation "before[" e "]" => roster.encoding (outSlot e)
local notation "join[" e "]" => roster.comparison (outSlot e) (inSlot e) (compatible e)
local notation "after[" e "]" => (join[e]).1
local notation "old[" e "]" => NativeOriginalSegment.Index (original (kind (outSlot e)))
local notation "out[" e "]" => (Fin (NativeSourceOneEncoding.arity before[e]) → Colour)
local notation "in[" e "]" => (Fin (NativeSourceOneEncoding.arity after[e]) → Colour)

end NativeSourceOneRoster

end SymPlGH.TwoSorted
