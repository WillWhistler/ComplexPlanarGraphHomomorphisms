module

public import SymPlGH.Paper.Witnesses.OneFacePrefixProducerWords

/-!
# Reading framed words in the machine interface

Structured programs write products and lists with framing tokens; the machine
interface of the field arithmetic writes them with length headers. Both are
standard bit machines, and each code is converted to the other in polynomial
time. `ReadsAs X E` says that the framed code `X` of a value is converted to
its code `E`; it holds for naturals, Booleans, unary naturals, and is closed
under products and lists.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

/-- Bit encodings of the machine interface. -/
local notation "Bits" => PlanarHom.Complexity.BitEncoding

/-- The framed code `X` of a value is converted in polynomial time to its code `E`. -/
def ReadsAs {α : Type} (X : SymPlGH.BitEncoding α) (E : Bits α) : Prop :=
  FP (BitEncoding.ofLocal X) E id

theorem readsAs_nat : ReadsAs SymPlGH.natBitEncoding BitEncoding.nat := fp_id _

theorem readsAs_bool : ReadsAs SymPlGH.boolBitEncoding BitEncoding.bool := fp_id _

theorem readsAs_unary : ReadsAs SymPlGH.unaryNatBitEncoding BitEncoding.unaryNat :=
  PlanarHom.SourceUnaryRecode.fp_recode

theorem readsAs_toFin {α : Type} (E : Bits α) : ReadsAs E.toFinEncoding E := fp_id _

theorem ReadsAs.prod {α β : Type} {X : SymPlGH.BitEncoding α} {Y : SymPlGH.BitEncoding β}
    {E : Bits α} {F : Bits β} (hX : ReadsAs X E) (hY : ReadsAs Y F) :
    ReadsAs (SymPlGH.prodBitEncoding X Y) (E.prod F) := by
  have h1 := (FP.ofLocalProgram (projectFirst X Y)).comp hX
  have h2 := (FP.ofLocalProgram (projectSecond X Y)).comp hY
  exact (h1.pair h2).congr fun p => by
    simp [projectFirst_run, projectSecond_run]

theorem ReadsAs.list {α : Type} {X : SymPlGH.BitEncoding α} {E : Bits α} (hX : ReadsAs X E) :
    ReadsAs (SymPlGH.listBitEncoding X) E.list := by
  let p := hX.toLocalProgram E.toFinEncoding (fun _ => rfl)
  have h1 := FP.ofLocalProgram (mapFramedList p)
  have h2 := h1.comp (PlanarHom.SourceListRecode.fp_recode E)
  refine (FP.transportInput (ea := BitEncoding.ofLocal (SymPlGH.listBitEncoding X)) id
    (fun _ => rfl) h2).congr fun xs => ?_
  simp only [Function.comp_apply, id_eq, mapFramedList_run, p]
  conv_rhs => rw [← List.map_id xs]
  exact List.map_congr_left fun a _ => FP.toLocalProgram_run _ hX _ a

/-- Values in the machine interface are written as framed codes in polynomial time. -/
def WritesAs {α : Type} (E : Bits α) (X : SymPlGH.BitEncoding α) : Prop :=
  FP E (BitEncoding.ofLocal X) id

theorem writesAs_list {α : Type} (E : Bits α) : WritesAs E.list
    (SymPlGH.listBitEncoding E.toFinEncoding) :=
  (PlanarHom.LocalListRecode.fp_recode E).transportOutput fun _ => rfl

theorem writesAs_int : WritesAs BitEncoding.int SymPlGH.intBitEncoding :=
  PlanarHom.LocalIntegerRecode.fp_recode

end SymPlGH.Paper.Witnesses
