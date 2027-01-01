module

public import SymPlGH.Problem.Native.NativeRailTemplateProgram
public import SymPlGH.Problem.Local.LocalPeriodRawType
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListFilter

/-!
# Number the two shores of a literal shared word

The input positions are original occurrence numbers. Filtering the
two columns preserves their order and retains every position once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPiece

open SymPlGH SymPlGH.Complexity.Structured
open scoped Classical

private abbrev N := natBitEncoding
private abbrev B := boolBitEncoding
private abbrev Word := listBitEncoding B
private abbrev Position := prodBitEncoding N B
private abbrev Positions := listBitEncoding Position
private abbrev Column := listBitEncoding N

private def keepColumn (shore : Bool) : Program (List (ℕ × Bool)) (List ℕ) Positions Column :=
  let test := (ofFiniteDomain B B (fun side => decide (side = shore))).comp (projectSecond N B)
  (mapFramedList (projectFirst N B)).comp (filterFramedList test)

variable {n : ℕ} (side : Fin n → Bool)

/-- The positions on a shore of the shared word. -/
def compactShorePositions (shore : Bool) : List ℕ :=
  ((List.ofFn (fun i => (i.val,side i))).filter (fun p => decide (p.2 = shore))).map Prod.fst

theorem CompactShoreNumbers.positions_nodup (shore : Bool) : (compactShorePositions side shore).Nodup := by
  let tagged := List.ofFn (fun i => (i.val,side i))
  have all : (tagged.map Prod.fst).Nodup := by
    dsimp only [tagged]
    rw [List.map_ofFn]
    exact List.nodup_ofFn_ofInjective (fun _ _ same => Fin.ext same)
  exact (List.Sublist.map Prod.fst List.filter_sublist).nodup all
open CompactShoreNumbers

theorem positions_mem (shore : Bool) (address : ℕ) :
    address ∈ compactShorePositions side shore ↔ ∃ i : Fin n, i.val = address ∧ side i = shore := by
  rw [compactShorePositions,List.mem_map]
  constructor
  · rintro ⟨entry,included,rfl⟩
    obtain ⟨part,bank⟩ := List.mem_filter.mp included
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp part
    exact ⟨i,rfl,of_decide_eq_true bank⟩
  · rintro ⟨i,rfl,bank⟩
    exact ⟨(i.val,side i),List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨i,rfl⟩,decide_eq_true bank⟩,rfl⟩

def shoreRank (shore : Bool) : {i : Fin n // side i = shore} ≃ Fin (compactShorePositions side shore).length :=
  (Equiv.ofBijective (fun i : {i : Fin n // side i = shore} =>
    (⟨i.val.val,(positions_mem side shore _).mpr ⟨i.val,rfl,i.property⟩⟩ :
      {p // p ∈ compactShorePositions side shore}))
    ⟨fun _ _ same => Subtype.ext (Fin.ext (congrArg Subtype.val same)),fun p => by
      obtain ⟨i,number,bank⟩ := (positions_mem side shore p.val).mp p.property
      exact ⟨⟨i,bank⟩,Subtype.ext number⟩⟩).trans
    (List.Nodup.getEquiv _ (positions_nodup side shore)).symm

def CompactShoreNumbers.complement : {i : Fin n // ¬ side i = false} ≃ {i : Fin n // side i = true} :=
  Equiv.subtypeEquivRight (fun i => by cases side i <;> simp)

/-- The original positions bijectively name the two written columns. -/
def compactShoreNumbers :
    Fin n ≃ Fin (compactShorePositions side false).length ⊕ Fin (compactShorePositions side true).length :=
  (Equiv.sumCompl (fun i : Fin n => side i = false)).symm.trans
    ((shoreRank side false).sumCongr ((complement side).trans (shoreRank side true)))

/-- The compact shore number of a vertex lies on the side of that vertex. -/
theorem compactShoreNumbers_side (i : Fin n) : shoreSide (compactShoreNumbers side i) = side i := by
  rcases found : side i
  · have read := Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin n => side i = false) found
    simp only [compactShoreNumbers,Equiv.trans_apply,read,Equiv.sumCongr_apply,Sum.map_inl]
    rfl
  · have apart : side i ≠ false := by rw [found]; decide
    have read := Equiv.sumCompl_symm_apply_of_neg (p := fun i : Fin n => side i = false) apart
    simp only [compactShoreNumbers,Equiv.trans_apply,read,Equiv.sumCongr_apply,Sum.map_inr]
    rfl

end SymPlGH.TwoSorted.NativeRailPiece
