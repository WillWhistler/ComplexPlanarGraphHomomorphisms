module

public import SymPlGH.Problem.Numbered.NumberedBodyGraft
public import SymPlGH.Problem.Original.OriginalChildContour
public import PlanarHom.CyclicRowCutUniqueness
public import PlanarHom.PlanarityLRRealizationRotationSystem

/-!
# Identify the printed body edit with its placed boundary

The original rotation at an owner determines the row recut at
its incoming mate. Comparison to the placed arc needs only the
cyclic successor law. Row membership and uniqueness follow from
the original arc certificate and the injective occurrence numbers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph Kasteleyn PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing PlanarityLRRealization
open Set

/-- Occurrence numbers, including the side bit, preserve multiplicity. -/
def bodyPortNumber {E : Type*} (number : E ↪ ℕ) : Dart E ↪ ℕ where
  toFun d := bodyDartNumber (number d.1) d.2
  inj' := by
    rintro ⟨e,a⟩ ⟨f,b⟩ same
    have edge := congrArg (· / 2) same
    simp only [bodyDartNumber_edge] at edge
    have identical := number.injective edge
    subst f
    cases a <;> cases b <;> simp_all [bodyDartNumber]

/-- The mate of a body port number is the number of the reversed dart. -/
@[simp] theorem bodyPortNumber_mate {E : Type*} (number : E ↪ ℕ) (d : Dart E) :
    bodyDartMate (bodyPortNumber number d) = bodyPortNumber number (d.1,!d.2) :=
  bodyDartMate_number _ _

private theorem bodyRowAfterMate_eq_of_cycle (a : ℕ) (row child : List ℕ) (rowDistinct : row.Nodup)
    (childDistinct : (child ++ [a]).Nodup) (present : a ∈ row)
    (all : ∀ p, p ∈ child ++ [a] ↔ p ∈ row)
    (successor : (child ++ [a]).formPerm = row.formPerm) :
    bodyRowAfterMate (a,row) = child := by
  obtain ⟨front,back,split⟩ := List.append_of_mem present
  have cyclic : row ~r ((back ++ front) ++ [a]) := by
    rw [split,← List.singleton_append,List.append_assoc]
    simpa only [List.append_assoc] using
      (List.isRotated_append : ((front ++ [a]) ++ back) ~r (back ++ (front ++ [a])))
  have printed := List.formPerm_eq_of_isRotated rowDistinct cyclic
  have sameNames (p : ℕ) : p ∈ child ++ [a] ↔ p ∈ (back ++ front) ++ [a] :=
    (all p).trans cyclic.mem_iff
  have read := ending_words_eq child (back ++ front) a childDistinct
    (cyclic.nodup_iff.mp rowDistinct) sameNames (successor.trans printed)
  exact (split.symm ▸ bodyRowAfterMate_at a front back (split ▸ rowDistinct)).trans
    (List.append_cancel_right read).symm

variable {V E : Type} {G : MultiGraph V E} [DecidableEq E]

/-- Each printed row is a view of the original rotation at its owner. -/
def numberedBodyRotations (number : E ↪ ℕ) (original : RotationRows G) (vertices : List V) : List (List ℕ) :=
  vertices.map (fun v => (original.row v).map (bodyPortNumber number))

/-- The original incidence law identifies the unique row read by the lookup. -/
theorem numberedBodyOwnerRow_dart (number : E ↪ ℕ) (original : RotationRows G) (vertices : List V)
    (unique : vertices.Nodup) (d : Dart E) (ownerLive : (G.dartPair d).1 ∈ vertices) :
    numberedBodyOwnerRow (bodyPortNumber number d,numberedBodyRotations number original vertices) =
      (original.row (G.dartPair d).1).map (bodyPortNumber number) := by
  let owner := (G.dartPair d).1
  obtain ⟨pre,post,split⟩ := List.append_of_mem ownerLive
  have apart := List.disjoint_of_nodup_append (split ▸ unique)
  have before (row : List ℕ) (earlier : row ∈ pre.map (fun v => (original.row v).map (bodyPortNumber number))) :
      bodyPortNumber number d ∉ row := by
    obtain ⟨site,atSite,rfl⟩ := List.mem_map.mp earlier
    intro displayed
    obtain ⟨p,member,equal⟩ := List.mem_map.mp displayed
    have same := (bodyPortNumber number).injective equal
    have atOwner := (original.mem site d).mp (same ▸ member)
    exact (List.disjoint_left.mp apart) (atOwner ▸ atSite) (List.mem_cons_self ..)
  simp only [numberedBodyRotations,split,List.map_append,List.map_cons]
  exact numberedBodyOwnerRow_at _ _ _ _
    (List.mem_map.mpr ⟨d,(original.mem owner d).mpr rfl,rfl⟩) before

private theorem map_formPerm_eq {A B : Type} [DecidableEq A] [DecidableEq B] (number : A ↪ B)
    (left right : List A) (leftDistinct : left.Nodup) (rightDistinct : right.Nodup)
    (sameNames : ∀ a, a ∈ left ↔ a ∈ right) (successor : left.formPerm = right.formPerm) :
    (left.map number).formPerm = (right.map number).formPerm := by
  ext raw
  by_cases onLeft : raw ∈ left.map number
  · obtain ⟨a,there,rfl⟩ := List.mem_map.mp onLeft
    rw [map_formPerm_apply number number.injective left leftDistinct there,
      map_formPerm_apply number number.injective right rightDistinct ((sameNames a).mp there),successor]
  · have offRight : raw ∉ right.map number := by
      intro there
      obtain ⟨a,member,name⟩ := List.mem_map.mp there
      exact onLeft (List.mem_map.mpr ⟨a,(sameNames a).mpr member,name⟩)
    rw [List.formPerm_apply_of_notMem onLeft,List.formPerm_apply_of_notMem offRight]

variable {D : PlaneDrawing G} {U : V → Set Plane} {R : E → Set Plane}
  {plate : ∀ v, ExactDrawingVertexDisk D v (U v)}
  {strip : ∀ e, ExactDrawingEdgeStrip plate e (R e)}

/-- The geometric cyclic successor law fixes the entire numerical child
row. The endpoint uses the incoming mate of the original connector. -/
theorem bodyRowAfterMate_of_measured (number : E ↪ ℕ) (original : RotationRows G)
    {d : Dart E} {child : List (Dart E)} (branch : OriginalRibbonBranch plate strip d child)
    (direction : ((d.1,!d.2) :: child).formPerm = (original.row (G.dartPair d).2).formPerm) :
    bodyRowAfterMate (bodyDartMate (bodyPortNumber number d),
      (original.row (G.dartPair d).2).map (bodyPortNumber number)) = child.map (bodyPortNumber number) := by
  let mate := (d.1,!d.2)
  let head := (G.dartPair d).2
  let print := bodyPortNumber number
  have mateOwner : (G.dartPair mate).1 = head := by
    rcases d with ⟨e,s⟩
    cases s <;> rfl
  have distinct : child.Nodup := by
    apply List.nodup_iff_injective_get.mpr
    intro i j same
    apply branch.arc.order.injective
    apply branch.arc.simple
    exact (branch.arc.atPort i).trans ((congrArg (originalDartCutPoint plate) same).trans (branch.arc.atPort j).symm)
  have mateAway : mate ∉ child := fun live => ((branch.ports mate).mp live).2 rfl
  have wholeDistinct : (child ++ [mate]).Nodup := by
    refine List.nodup_append.mpr ⟨distinct,by simp,?_⟩
    intro a live b bAt equal
    have atMate : b = mate := List.mem_singleton.mp bAt
    exact mateAway ((equal.trans atMate) ▸ live)
  have names (a : Dart E) : a ∈ child ++ [mate] ↔ a ∈ original.row head := by
    rw [List.mem_append,List.mem_singleton,branch.ports,original.mem]
    by_cases same : a = mate
    · subst a
      simp [mateOwner]
    · change ¬ a = (d.1,!d.2) at same
      simp [same,head,mate]
  have rotated : (child ++ [mate]) ~r (mate :: child) := by
    simpa only [List.singleton_append] using (List.isRotated_append : child ++ [mate] ~r [mate] ++ child)
  have rows : (child ++ [mate]).formPerm = (original.row head).formPerm :=
    (List.formPerm_eq_of_isRotated wholeDistinct rotated).trans direction
  have byNumber : ((child.map print) ++ [print mate]).formPerm = ((original.row head).map print).formPerm := by
    rw [← List.map_singleton,← List.map_append]
    exact map_formPerm_eq print _ _ wholeDistinct (original.nodup head) names rows
  have all (raw : ℕ) : raw ∈ child.map print ++ [print mate] ↔ raw ∈ (original.row head).map print := by
    rw [← List.map_singleton,← List.map_append,List.mem_map,List.mem_map]
    exact exists_congr (fun a => and_congr_left' (names a))
  rw [bodyPortNumber_mate]
  exact bodyRowAfterMate_eq_of_cycle (print mate) ((original.row head).map print) (child.map print)
    ((original.nodup head).map print.injective)
    (by rw [← List.map_singleton,← List.map_append]; exact wholeDistinct.map print.injective)
    (List.mem_map.mpr ⟨mate,(original.mem head mate).mpr mateOwner,rfl⟩) all byNumber

/-- The code recovers the actual parent cut and measured child using
only the numbered original rotations and the original connector. -/
theorem numberedBodyGraft_of_measured (number : E ↪ ℕ) (original : RotationRows G)
    (vertices : List V) (unique : vertices.Nodup) {d : Dart E} {child : List (Dart E)}
    (ownerLive : (G.dartPair d).2 ∈ vertices)
    (branch : OriginalRibbonBranch plate strip d child)
    (direction : ((d.1,!d.2) :: child).formPerm = (original.row (G.dartPair d).2).formPerm)
    (front back : List (Dart E)) (parentDistinct : (front ++ d :: back).Nodup) :
    numberedBodyGraft ((front ++ d :: back).map (bodyPortNumber number),
      (numberedBodyRotations number original vertices,bodyPortNumber number d)) =
      (front.length,1,child.map (bodyPortNumber number)) := by
  let print := bodyPortNumber number
  let mate := (d.1,!d.2)
  have owner : (G.dartPair mate).1 = (G.dartPair d).2 := by
    rcases d with ⟨e,s⟩
    cases s <;> rfl
  have localRow := numberedBodyOwnerRow_dart number original vertices unique mate (owner.symm ▸ ownerLive)
  rw [owner] at localRow
  have fromPrint := bodyRowAfterMate_of_measured number original branch direction
  have parentCut : ((front ++ d :: back).map print).idxOf (print d) = front.length := by
    have cut : (front ++ d :: back).map print = front.map print ++ print d :: back.map print := by
      simp
    exact (FiniteCycleSublistCuts.idxOf_split (parentDistinct.map print.injective) cut).trans
      (List.length_map _)
  dsimp only [numberedBodyGraft]
  rw [parentCut,bodyPortNumber_mate,localRow,← bodyPortNumber_mate number d,fromPrint]

/-- Applying the emitted numerical edit reproduces the exact graft word. -/
theorem writeBodyRoster_numberedBodyGraft_of_measured (number : E ↪ ℕ) (original : RotationRows G)
    (vertices : List V) (unique : vertices.Nodup) {d : Dart E} {child : List (Dart E)}
    (ownerLive : (G.dartPair d).2 ∈ vertices)
    (branch : OriginalRibbonBranch plate strip d child)
    (direction : ((d.1,!d.2) :: child).formPerm = (original.row (G.dartPair d).2).formPerm)
    (front back : List (Dart E)) (parentDistinct : (front ++ d :: back).Nodup) :
    let parent := (front ++ d :: back).map (bodyPortNumber number)
    let edit := numberedBodyGraft (parent,numberedBodyRotations number original vertices,bodyPortNumber number d)
    writeBodyRoster (parent,edit) = (front ++ (child ++ back)).map (bodyPortNumber number) := by
  dsimp only
  rw [numberedBodyGraft_of_measured number original vertices unique ownerLive branch direction front back parentDistinct]
  exact writeBodyRoster_at_originalCut (bodyPortNumber number) front [d] back child

/-- Selection reads the occurrence name before testing forest membership. -/
theorem numberedBodyForestPorts_map (number : E ↪ ℕ) (forest : List E) (word : List (Dart E)) :
    numberedBodyForestPorts (forest.map number,word.map (bodyPortNumber number)) =
      (word.filter (fun d => decide (d.1 ∈ forest))).map (bodyPortNumber number) := by
  rw [numberedBodyForestPorts,List.filter_map]
  congr 1
  apply List.filter_congr
  intro d _
  change decide (bodyDartNumber (number d.1) d.2 / 2 ∈ forest.map number) = decide (d.1 ∈ forest)
  rw [bodyDartNumber_edge]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [List.mem_map]
  exact ⟨fun ⟨e,member,same⟩ => (number.injective same) ▸ member,fun member => ⟨d.1,member,rfl⟩⟩

end SymPlGH
