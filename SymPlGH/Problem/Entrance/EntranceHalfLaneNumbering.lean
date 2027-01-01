module

public import SymPlGH.Problem.Entrance.EntranceHalfLaneKeys
public import SymPlGH.Problem.Entrance.EntranceSeamIncidences
public import Mathlib.Data.List.NodupEquivFin

/-!
# Attach the printed old-lane addresses to the typed seams

The two printed shore lists contain exactly the original transverse
lane keys, each once. Their numerical positions are the typed shared
addresses used when the paid query reads the measured atlas.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece

private abbrev HalfWord (i : ℕ) (row : List Bool × List Bool) : List (EntranceHalfLaneKey × Bool) :=
  (row.1.mapIdx (fun j b => ((i,false,j),b))) ++ (row.2.mapIdx (fun j b => ((i,true,j),b)))

private theorem key_group (i : ℕ) (row : List Bool × List Bool) {k : EntranceHalfLaneKey}
    (listed : k ∈ (HalfWord i row).map Prod.fst) : k.1 = i := by
  obtain ⟨a,within,rfl⟩ := List.mem_map.mp listed
  rcases List.mem_append.mp within with past | past <;>
    obtain ⟨j,valid,rfl⟩ := List.mem_mapIdx.mp past <;> rfl

private theorem group_keys_nodup (i : ℕ) (row : List Bool × List Bool) :
    ((HalfWord i row).map Prod.fst).Nodup := by
  simp only [HalfWord,List.map_append,List.mapIdx_eq_ofFn,List.map_ofFn]
  apply List.nodup_append.mpr
  refine ⟨List.nodup_ofFn_ofInjective ?_,List.nodup_ofFn_ofInjective ?_,?_⟩
  · intro a b same
    exact Fin.ext (congrArg (fun k : EntranceHalfLaneKey => k.2.2) same)
  · intro a b same
    exact Fin.ext (congrArg (fun k : EntranceHalfLaneKey => k.2.2) same)
  · intro a left b right same
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp left
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp right
    exact Bool.false_ne_true (congrArg (fun key : EntranceHalfLaneKey => key.2.1) same)

private theorem markedHalfLane_keys_nodup (words : List (List Bool × List Bool)) :
    ((entranceMarkedHalfLanes words).map Prod.fst).Nodup := by
  change ((words.mapIdx HalfWord).flatten.map Prod.fst).Nodup
  rw [List.map_flatten,List.mapIdx_eq_ofFn,List.map_ofFn,List.nodup_flatten]
  constructor
  · intro word listed
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp listed
    exact group_keys_nodup i.val (words.get i)
  · rw [List.pairwise_ofFn]
    intro i j apart
    apply List.disjoint_left.mpr
    intro a inI inJ
    exact (ne_of_lt apart) (Fin.ext ((key_group i.val (words.get i) inI).symm.trans
      (key_group j.val (words.get j) inJ)))

/-- The half-lane keys are distinct. -/
theorem entranceHalfLaneKeys_nodup (words : List (List Bool × List Bool)) (shore : Bool) :
    (entranceHalfLaneKeys words shore).Nodup := by
  let all := entranceMarkedHalfLanes words
  have kept : (all.filter (fun a => decide (a.2 = shore))).Sublist all := List.filter_sublist
  exact (kept.map Prod.fst).nodup (markedHalfLane_keys_nodup words)

section Typed

variable {E : Type} {n : ℕ} {width : E × Bool → ℕ} (edge : Fin n ≃ E)
  (side : EntranceFineLane width → Bool)

local notation "Lane" => EntranceFineLane width

/-- The key retains the directed old lane from the incidence chart. -/
def entranceHalfLaneKey (lane : Lane) : EntranceHalfLaneKey :=
  ((edge.symm lane.1.1).val,lane.1.2,lane.2.val)

theorem EntranceHalfLaneNumbering.key_injective : Function.Injective (entranceHalfLaneKey (width := width) edge) := by
  rintro ⟨⟨e,b⟩,i⟩ ⟨⟨f,c⟩,j⟩ same
  have ef : e = f := edge.symm.injective (Fin.ext (congrArg Prod.fst same))
  have bc : b = c := congrArg (fun k : EntranceHalfLaneKey => k.2.1) same
  subst f
  subst c
  exact congrArg (Sigma.mk (e,b)) (Fin.ext (congrArg (fun k : EntranceHalfLaneKey => k.2.2) same))
open EntranceHalfLaneNumbering

/-- The two numerically printed half-words of each old comparison. -/
def entranceHalfLaneWordRows : List (List Bool × List Bool) :=
  List.ofFn fun i => (List.ofFn (fun j : Fin (width (edge i,false)) => side ⟨(edge i,false),j⟩),
    List.ofFn (fun j : Fin (width (edge i,true)) => side ⟨(edge i,true),j⟩))

local notation "Rows" => entranceHalfLaneWordRows edge side
local notation "key" => entranceHalfLaneKey (width := width) edge

omit side in
private theorem key_atEdge (i : Fin n) (b : Bool) (j : Fin (width (edge i,b))) :
    (key) ⟨(edge i,b),j⟩ = (i.val,b,j.val) := by
  simp only [entranceHalfLaneKey,Equiv.symm_apply_apply]

private theorem shaped_half_word (i : Fin n) :
    HalfWord i.val ((Rows).get (i.cast List.length_ofFn.symm)) =
      (List.ofFn fun j : Fin (width (edge i,false)) => ((key) ⟨(edge i,false),j⟩,side ⟨(edge i,false),j⟩)) ++
      (List.ofFn fun j : Fin (width (edge i,true)) => ((key) ⟨(edge i,true),j⟩,side ⟨(edge i,true),j⟩)) := by
  simp only [HalfWord,List.get_eq_getElem,entranceHalfLaneWordRows,List.getElem_ofFn,Fin.val_cast,Fin.eta,
    List.mapIdx_eq_ofFn,List.length_ofFn,key_atEdge]

private theorem markedHalfLane_mem_typed (entry : EntranceHalfLaneKey × Bool) :
    entry ∈ entranceMarkedHalfLanes (Rows) ↔ ∃ i : Lane, entry = ((key) i,side i) := by
  change entry ∈ (((Rows).mapIdx HalfWord).flatten) ↔ _
  rw [List.mem_flatten]
  constructor
  · rintro ⟨word,listed,within⟩
    obtain ⟨k,bound,rfl⟩ := List.mem_mapIdx.mp listed
    let i : Fin n := ⟨k,by simpa only [entranceHalfLaneWordRows,List.length_ofFn] using bound⟩
    have read := shaped_half_word edge side i
    change HalfWord k ((Rows)[k]'bound) = _ at read
    rw [read,List.mem_append] at within
    rcases within with first | last
    · obtain ⟨j,eq⟩ := List.mem_ofFn.mp first
      exact ⟨⟨(edge i,false),j⟩,eq.symm⟩
    · obtain ⟨j,eq⟩ := List.mem_ofFn.mp last
      exact ⟨⟨(edge i,true),j⟩,eq.symm⟩
  · rintro ⟨⟨⟨e,b⟩,j⟩,rfl⟩
    obtain ⟨i,rfl⟩ := edge.surjective e
    refine ⟨HalfWord i.val ((Rows).get (i.cast List.length_ofFn.symm)),?_,?_⟩
    · apply List.mem_mapIdx.mpr
      exact ⟨i.val,(i.cast List.length_ofFn.symm).isLt,rfl⟩
    · rw [shaped_half_word]
      cases b
      · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
      · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

theorem halfLaneKeys_mem (shore : Bool) (x : EntranceHalfLaneKey) :
    x ∈ entranceHalfLaneKeys (Rows) shore ↔ ∃ i : Lane, side i = shore ∧ x = (key) i := by
  rw [entranceHalfLaneKeys,List.mem_map]
  constructor
  · rintro ⟨entry,member,rfl⟩
    obtain ⟨included,which⟩ := List.mem_filter.mp member
    obtain ⟨lane,rfl⟩ := (markedHalfLane_mem_typed edge side _).mp included
    exact ⟨lane,of_decide_eq_true which,rfl⟩
  · rintro ⟨lane,shoreOf,rfl⟩
    exact ⟨((key) lane,side lane),
      List.mem_filter.mpr ⟨(markedHalfLane_mem_typed edge side _).mpr ⟨lane,rfl⟩,decide_eq_true shoreOf⟩,
      rfl⟩

local notation "keys[" s "]" => entranceHalfLaneKeys (Rows) s

def laneRank (s : Bool) : {i : Lane // side i = s} ≃ Fin (keys[s]).length :=
  (Equiv.ofBijective (fun a : {i : Lane // side i = s} =>
    (⟨(key) a.val,(halfLaneKeys_mem edge side s _).mpr ⟨a.val,a.property,rfl⟩⟩ : {k // k ∈ keys[s]}))
    ⟨fun _ _ same => Subtype.ext (key_injective edge (congrArg Subtype.val same)),fun x => by
      obtain ⟨i,shore,read⟩ := (halfLaneKeys_mem edge side s x.val).mp x.property
      exact ⟨⟨i,shore⟩,Subtype.ext read.symm⟩⟩).trans
    (List.Nodup.getEquiv _ (entranceHalfLaneKeys_nodup _ s)).symm

def complementaryLaneShore : {i : Lane // ¬ side i = false} ≃ {i : Lane // side i = true} :=
  Equiv.subtypeEquivRight fun i => by cases side i <;> simp

/-- The counted shore lists are the exact shared numbering of the old
typed lanes. A physical lane retains its bank and its transverse key. -/
def entranceHalfLaneNumbering : Lane ≃ Fin (keys[false]).length ⊕ Fin (keys[true]).length :=
  (Equiv.sumCompl (fun i : Lane => side i = false)).symm.trans
    ((laneRank edge side false).sumCongr ((complementaryLaneShore side).trans (laneRank edge side true)))

/-- The number of a half lane lies on the shore `side lane`. -/
theorem entranceHalfLaneNumbering_shore (lane : Lane) :
    shoreSide (entranceHalfLaneNumbering edge side lane) = side lane := by
  rcases shore : side lane
  · have read := Equiv.sumCompl_symm_apply_of_pos (p := fun i : Lane => side i = false) shore
    simp only [entranceHalfLaneNumbering,Equiv.trans_apply,read,Equiv.sumCongr_apply,Sum.map_inl]
    rfl
  · have different : side lane ≠ false := by rw [shore]; decide
    have read := Equiv.sumCompl_symm_apply_of_neg (p := fun i : Lane => side i = false) different
    simp only [entranceHalfLaneNumbering,Equiv.trans_apply,read,Equiv.sumCongr_apply,Sum.map_inr]
    rfl

end Typed

end SymPlGH.TwoSorted.NativeSourceOneRoster
