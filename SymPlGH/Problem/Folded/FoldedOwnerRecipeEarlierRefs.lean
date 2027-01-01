module

public import SymPlGH.Problem.Folded.FoldedOwnerRecipeRead
public import SymPlGH.Problem.Initial.InitialFoldedOwnerRecipeStore
public import SymPlGH.Problem.RegionOwnerRecipe
public import SymPlGH.Problem.DetachedOwnerRecipe
public import SymPlGH.Problem.Swept.SweptRegionOwnerRecipe

/-!
# Earlier coefficient and source references in the folded archive
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted NativeSourceOneRoster

def Earlier {A : Type} (condition : ℕ → A → Prop) (rows : List A) : Prop :=
  ∀ i row, rows[i]? = some row → condition i row

private theorem Earlier.appendSingle {A : Type} {condition : ℕ → A → Prop} {rows : List A} {new : A}
    (existing : Earlier condition rows) (fresh : condition rows.length new) : Earlier condition (rows ++ [new]) := by
  intro i row found
  by_cases retained : i < rows.length
  · rw [List.getElem?_append_left retained] at found
    exact existing i row found
  · obtain ⟨fits,_⟩ := List.getElem?_eq_some_iff.mp found
    rw [List.length_append,List.length_singleton] at fits
    have address : i = rows.length := by omega
    subst i
    have same : new = row := by simpa using found
    exact same ▸ fresh

def EarlierCoefficient (i : ℕ) : FoldedOwnerRecipeEntry → Prop
  | .inl _ => True
  | .inr (.inl row) => ∀ address ∈ row.2.2.1, address < i
  | .inr (.inr (.inl (_,body,_))) =>
      (∀ component ∈ body.2.1, ∀ address ∈ component.2.2, address < i) ∧
      (∀ component ∈ body.2.2.1, ∀ address ∈ component.2.2, address < i)
  | .inr (.inr (.inr _)) => True

def EarlierSource (i : ℕ) (row : List FoldedVacuumSource) : Prop :=
  ∀ source ∈ row, source.2.1 < i

/-- The two indexed archives are acyclic. Atlas leaves and their
original attached source sites already have their own reads. -/
def FoldedOwnerRecipeStore.HasEarlierReferences (store : FoldedOwnerRecipeStore) : Prop :=
  Earlier EarlierCoefficient store.1 ∧ Earlier EarlierSource store.2

variable {l r : ℕ} (P : Presentation l r)

private theorem earlier_retained_sources (charge : Option ℕ) (rows : List FoldedVacuumSource)
    (archive : FoldedOwnerSourceArchive) (previous : Earlier EarlierSource archive)
    (early : EarlierSource archive.length rows) :
    Earlier EarlierSource (foldedRetainedSourceProgram.run ((charge,rows),archive)).2 := by
  rw [foldedRetainedSourceProgram_run]
  cases charge <;> rcases rows with _ | ⟨first,_ | ⟨second,rest⟩⟩
  all_goals first | exact previous | exact previous.appendSingle early

/-- A folded write preserves earlier references when the measured
body reads its earlier coefficient rows and original source sites. -/
theorem appendFoldedOwnerRecipe_hasEarlierReferences (receipt : CheckerboardReplayOpenFoldReceipt)
    (store : FoldedOwnerRecipeStore) (body : RationalBodyGraftInput × List BodyEdit)
    (handles : List ℕ) (original transported : List FoldedVacuumSource) (labels : Option ℕ × Option ℕ)
    (previous : store.HasEarlierReferences)
    (coefficientAddresses : ∀ address ∈ handles, address < store.1.length)
    (sourceAddresses : ∀ source ∈ original, source.2.1 < store.2.length) :
    (appendFoldedOwnerRecipe receipt store body handles original transported labels).HasEarlierReferences := by
  let opposite := original.filter (fun row => row.2.2.1 != receipt.2.1)
  let selected := if receipt.2.1 then labels.2 else labels.1
  let source := foldedRetainedSourceProgram.run ((selected,opposite),store.2)
  let slot := if receipt.2.1 then (none,source.1) else (source.1,none)
  let row : FoldedOwnerRecipeRow := (receipt,body,handles,slot,opposite,transported)
  change Earlier EarlierCoefficient (store.1 ++ [.folded row]) ∧ Earlier EarlierSource source.2
  refine ⟨previous.1.appendSingle coefficientAddresses,?_⟩
  have prior : EarlierSource store.2.length opposite := by
    intro s seen
    exact sourceAddresses s (List.mem_filter.mp seen).1
  exact earlier_retained_sources selected opposite store.2 previous.2 prior

/-- Both gathered banks refer to the entering archive. The second
shore may be allocated after the first without changing any read. -/
theorem appendSweptRegionOwnerRecipe_hasEarlierReferences (store : FoldedOwnerRecipeStore)
    (input : SweptRegionOwnerRecipeInput) (previous : store.HasEarlierReferences)
    (openAddresses : ∀ cell ∈ input.1.2.1, ∀ i ∈ cell.2.2, i < store.1.length)
    (closedAddresses : ∀ cell ∈ input.1.2.2.1, ∀ i ∈ cell.2.2, i < store.1.length)
    (sourceAddresses : ∀ row ∈ input.2.1.1, row.2.1 < store.2.length) :
    (appendSweptRegionOwnerRecipe store input).HasEarlierReferences := by
  let original := input.2.1.1
  let labels := input.2.2
  let rightRows := original.filter (fun row => row.2.2.1 != false)
  let leftRows := original.filter (fun row => row.2.2.1 != true)
  let right := foldedRetainedSourceProgram.run ((labels.1,rightRows),store.2)
  let left := foldedRetainedSourceProgram.run ((labels.2,leftRows),right.2)
  let row : FoldedOwnerRecipeEntry := .region (none,input.1,(right.1,left.1),input.2.1)
  change Earlier EarlierCoefficient (store.1 ++ [row]) ∧ Earlier EarlierSource left.2
  have kept := (foldedRetainedSourceProgram_sourceCount labels.1 rightRows store.2).1
  have first : Earlier EarlierSource right.2 :=
    earlier_retained_sources labels.1 rightRows store.2 previous.2
      (fun s seen => sourceAddresses s (List.mem_filter.mp seen).1)
  exact ⟨previous.1.appendSingle ⟨openAddresses,closedAddresses⟩,
    earlier_retained_sources labels.2 leftRows right.2 first
      (fun s seen => (sourceAddresses s (List.mem_filter.mp seen).1).trans_le kept.length_le)⟩

end SymPlGH.Record
