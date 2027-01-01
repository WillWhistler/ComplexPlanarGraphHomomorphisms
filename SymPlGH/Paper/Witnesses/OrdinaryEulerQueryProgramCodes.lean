module

public import SymPlGH.Paper.Witnesses.OneFacePrefixProducerCodes

/-!
# Writing machine codes as framed codes

Values in the bit codes of the machine interface are written in polynomial time as the framed
codes of structured programs, component by component: numbers, bits, unary numbers, pairs and
lists.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

local notation "Bits" => PlanarHom.Complexity.BitEncoding

theorem writesAs_nat : WritesAs BitEncoding.nat SymPlGH.natBitEncoding := fp_id _

theorem writesAs_bool : WritesAs BitEncoding.bool SymPlGH.boolBitEncoding := fp_id _

theorem writesAs_unary : WritesAs BitEncoding.unaryNat SymPlGH.unaryNatBitEncoding :=
  PlanarHom.LocalUnaryRecode.fp_recode

theorem writesAs_local {α : Type} (X : SymPlGH.BitEncoding α) : WritesAs
    (BitEncoding.ofLocal X) X := fp_id _

theorem WritesAs.prod {α β : Type} {E : Bits α} {F : Bits β} {X : SymPlGH.BitEncoding α}
    {Y : SymPlGH.BitEncoding β} (hX : WritesAs E X) (hY : WritesAs F Y) :
    WritesAs (E.prod F) (SymPlGH.prodBitEncoding X Y) := by
  have h1 : FP (E.prod F) (BitEncoding.ofLocal
      (SymPlGH.prodBitEncoding E.toFinEncoding F.toFinEncoding)) id :=
    (PlanarHom.LocalProductRecode.fp_recode E F).transportOutput fun _ => rfl
  let p := (hX.toLocalProgram X (fun _ => rfl)).parallel (hY.toLocalProgram Y (fun _ => rfl))
  have h2 := FP.ofLocalProgram p
  refine (h1.comp h2).congr fun x => ?_
  rcases x with ⟨a, b⟩
  simp only [Function.comp_apply, id_eq, p, Program.parallel_run]
  exact Prod.ext (FP.toLocalProgram_run X hX (fun _ => rfl) a)
      (FP.toLocalProgram_run Y hY (fun _ => rfl) b)

theorem WritesAs.list {α : Type} {E : Bits α} {X : SymPlGH.BitEncoding α} (hX : WritesAs E X) :
    WritesAs E.list (SymPlGH.listBitEncoding X) := by
  have h1 := writesAs_list E
  have h2 := FP.ofLocalProgram (mapFramedList (hX.toLocalProgram X (fun _ => rfl)))
  refine (h1.comp h2).congr fun xs => ?_
  simp only [Function.comp_apply, id_eq, mapFramedList_run]
  conv_rhs => rw [← List.map_id xs]
  exact List.map_congr_left fun a _ => FP.toLocalProgram_run X hX (fun _ => rfl) a

/-- Two values computed as framed codes, paired as a framed code. -/
theorem fp_localPair {γ α β : Type} {e : Bits γ} {X : SymPlGH.BitEncoding α}
    {Y : SymPlGH.BitEncoding β}
    {f : γ → α} {g : γ → β} (hf : FP e (BitEncoding.ofLocal X) f)
        (hg : FP e (BitEncoding.ofLocal Y) g) :
    FP e (BitEncoding.ofLocal (SymPlGH.prodBitEncoding X Y)) (fun c => (f c, g c)) :=
  ((hf.pair hg).comp ((writesAs_local X).prod (writesAs_local Y))).congr fun _ => rfl

end SymPlGH.Paper.Witnesses
