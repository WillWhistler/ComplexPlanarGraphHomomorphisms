module

public import SymPlGH.Problem.Native.NativeAnchorReindex
public import SymPlGH.Problem.TypedRecordClosure

/-!
# The literal occurrence chart of a typed record profile

The profile compiler keeps the original order of the non-padding
coordinates. It records each active position as an address of its
own sort, and the corresponding read is the original assignment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.AnchorWord

open SymPlGH.Record

variable {d : ℕ} {LabelSort : Type} (sortOf : Fin d → LabelSort)

/-- The labels of a given sort. -/
abbrev SortedLabel (sort : LabelSort) := {label : Fin d // sortOf label = sort}

local notation "Profile[" n "]" => (Fin n → Option LabelSort)
local notation "Assignment[" n "]" => (Fin n → Fin d)

/-- The actual input word and both lookups of its label addresses. -/
structure ProfileChart {n : ℕ} (profile : Profile[n]) where
  word : AnchorWord LabelSort
  write : ∀ a : Assignment[n], MatchesRecordSorts sortOf profile a → word.Labels (SortedLabel sortOf)
  index : ∀ s, Address s word → {i : Fin n // profile i = some s}
  address : ∀ s, {i : Fin n // profile i = some s} → Address s word
  index_read : ∀ a fits s (i : Address s word), (i.label (write a fits)).val = a (index s i).val
  address_read : ∀ a fits s i, ((address s i).label (write a fits)).val = a i.val

/-- A padding coordinate keeps the same ordered physical word. -/
def ProfileChart.extendPadding {n : ℕ} {profile : Profile[n+1]}
    (old : ProfileChart sortOf (profile ∘ Fin.castSucc)) (chosen : profile (Fin.last n) = none) :
    ProfileChart sortOf profile := by
  let oldFits (a : Assignment[n+1]) (fits : MatchesRecordSorts sortOf profile a) :
      MatchesRecordSorts sortOf (profile ∘ Fin.castSucc) (a ∘ Fin.castSucc) :=
    fun i s read => fits i.castSucc s read
  let readAddr (s : LabelSort) (i : {i : Fin (n+1) // profile i = some s}) : Address s old.word :=
    Fin.lastCases (fun impossible => by rw [chosen] at impossible; cases impossible)
      (fun j heard => old.address s ⟨j,heard⟩) i.val i.property
  exact
    { word := old.word
      write := fun a fits => old.write (a ∘ Fin.castSucc) (oldFits a fits)
      index := fun s i => ⟨(old.index s i).val.castSucc,(old.index s i).property⟩
      address := readAddr
      index_read := fun a fits s i => old.index_read (a ∘ Fin.castSucc) (oldFits a fits) s i
      address_read := by
        intro a fits s i
        obtain ⟨j,read⟩ := i
        refine Fin.lastCases ?_ (fun k => ?_) j read
        · intro impossible
          rw [chosen] at impossible
          cases impossible
        · intro heard
          simp only [readAddr,Fin.lastCases_castSucc]
          change ((old.address s ⟨k,heard⟩).label (old.write (a ∘ Fin.castSucc) (oldFits a fits))).val =
            a k.castSucc
          exact old.address_read (a ∘ Fin.castSucc) (oldFits a fits) s ⟨k,heard⟩ }

/-- An active coordinate places its own typed anchor after the prefix. -/
def ProfileChart.extendMarked {n : ℕ} {profile : Profile[n+1]}
    (old : ProfileChart sortOf (profile ∘ Fin.castSucc)) {t : LabelSort} (chosen : profile (Fin.last n) = some t) :
    ProfileChart sortOf profile := by
  let oldFits (a : Assignment[n+1]) (fits : MatchesRecordSorts sortOf profile a) :
      MatchesRecordSorts sortOf (profile ∘ Fin.castSucc) (a ∘ Fin.castSucc) :=
    fun i s read => fits i.castSucc s read
  let readAddr (s : LabelSort) (i : {i : Fin (n+1) // profile i = some s}) : Address s (.pair old.word (.atom t)) :=
    Fin.lastCases (fun heard =>
      .right ((Option.some.inj (chosen.symm.trans heard)) ▸ (Address.here : Address t (.atom t))))
      (fun j heard => .left (old.address s ⟨j,heard⟩)) i.val i.property
  let readIndex (s : LabelSort) (i : Address s (.pair old.word (.atom t))) :
      {j : Fin (n+1) // profile j = some s} :=
    match i with
    | .left k => ⟨(old.index s k).val.castSucc,(old.index s k).property⟩
    | .right .here => ⟨Fin.last n,chosen⟩
  refine
    { word := .pair old.word (.atom t)
      write := fun a fits => (old.write (a ∘ Fin.castSucc) (oldFits a fits),⟨a (Fin.last n),fits _ _ chosen⟩)
      index := readIndex
      address := readAddr
      index_read := ?_
      address_read := ?_ }
  · intro a fits s i
    cases i with
    | left k => exact old.index_read (a ∘ Fin.castSucc) (oldFits a fits) s k
    | right k => cases k; rfl
  · intro a fits s i
    obtain ⟨j,read⟩ := i
    refine Fin.lastCases ?_ (fun k => ?_) j read
    · intro heard
      obtain rfl : t = s := Option.some.inj (chosen.symm.trans heard)
      simp only [readAddr,Fin.lastCases_last]
      rfl
    · intro heard
      simp only [readAddr,Fin.lastCases_castSucc]
      change ((old.address s ⟨k,heard⟩).label (old.write (a ∘ Fin.castSucc) (oldFits a fits))).val =
        a k.castSucc
      exact old.address_read (a ∘ Fin.castSucc) (oldFits a fits) s ⟨k,heard⟩

/-- Add the last original typed position to the preceding chart. -/
def ProfileChart.extend {n : ℕ} {profile : Profile[n+1]}
    (old : ProfileChart sortOf (profile ∘ Fin.castSucc)) : ProfileChart sortOf profile :=
  match chosen : profile (Fin.last n) with
  | none => ProfileChart.extendPadding sortOf (profile := profile) old chosen
  | some t => ProfileChart.extendMarked sortOf (profile := profile) (t := t) old chosen

/-- One active label adds its original sort after the prefix.
A free padding position contributes no marked ports. -/
def profileChart : (n : ℕ) → (profile : Profile[n]) → ProfileChart sortOf profile
  | 0, _ =>
    { word := .empty
      write := fun _ _ => ()
      index := fun _ i => by cases i
      address := fun _ i => i.val.elim0
      index_read := fun _ _ _ i => by cases i
      address_read := fun _ _ _ i => i.val.elim0 }
  | n+1, profile => ProfileChart.extend sortOf (profile := profile) (profileChart n (profile ∘ Fin.castSucc))

variable {Label : LabelSort → Type}

variable {n m : ℕ} {source : Fin n → Option LabelSort} {target : Fin m → Option LabelSort}

end SymPlGH.TwoSorted.AnchorWord
