module

public import SymPlGH.Paper.Section14PlusDiscFamilySyncWrap
public import SymPlGH.Paper.Section14PlusDiscFamilyInnerE
public import SymPlGH.Paper.Section14PlusDiscNodeInvChild
public import SymPlGH.Paper.Section14PlusWrapItem
public import SymPlGH.Paper.Section14CompositeDetachedDisc
public import SymPlGH.Paper.Section14PlusDiscLetterMap

/-!
# The wraps of a string crossing the branch after cups placed later (Section 14.10, Lemma 14.47)

The disc of a crossing of the branch is the wraps by the blocks of the string round the disc of the subtree
(`crossWraps`). Cups placed later in its front go round a wrap at its two ends or into the disc inside it, through the
wrap (`DiscInsE.inner`, `DiscInnerE.wrap`). So after any history the disc is, block by block, a wrap whose inner disc
is the next level after its own history, with cups round each level at its ends (`DetWrapsH`); at the bottom the disc of
the subtree has a history of its own from the given entries (`detWraps_hist`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false

local notation "𝔻" => Disc Letter (Section14Composite.Piece P)
local notation "𝓔" => List LetterEntry
local notation "𝐊" => plusKinds Cat ws
local notation "𝐈" => [Step.compR, Step.compR, Step.tens_r, Step.tens_l]

/-- The port of a block of a string crossing the branch. -/
abbrev blockPort (r : ℕ × Bool) : ℕ × Bool := (Cat.flatAddr ws r.1, r.2)

/-- **The wraps of a string crossing the branch after a history**: each level is, up to cups at its two ends
(`EndWrap`), the wrap by its block round the next level after its own history, whose entries are those of the subtree
under the steps of the remaining wraps; the places of the front move accordingly; at the bottom the disc of the
subtree after its history. -/
inductive DetWrapsH (s : Bool) (Dc : 𝔻) (Ec : 𝓔) : List (ℕ × Bool) → 𝓔 → 𝔻 → 𝓔 → (ℕ → ℕ) → Prop
  | nil {E : 𝓔} {F : 𝔻} {E' : 𝓔} {σ : ℕ → ℕ} :
      DiscInsE (𝐊) isDiscL splitAtL cutAtL Dc E F E' σ → DetWrapsH s Dc Ec [] E F E' σ
  | cons {r : ℕ × Bool} {rs : List (ℕ × Bool)} {E : 𝓔} {F : 𝔻} {E' : 𝓔} {σ : ℕ → ℕ} {G b : 𝔻} {Wp : List Step}
      {t υ : ℕ → ℕ} {Eb : 𝓔} :
      EndWrap (𝐊) G F Wp t → G = crossWrap Cat ws s [blockPort Cat ws r] b →
      DetWrapsH s Dc Ec rs (prefL (p36WrapSteps rs.length) Ec) b Eb υ →
      (∀ e ∈ Eb, UnderE (Wp ++ 𝐈) e E') →
      (∀ j < (Cat.pws ws [blockPort Cat ws r]).length, σ j = t j ∧
        σ ((Cat.pws ws [blockPort Cat ws r]).length + ((crossWraps Cat ws s rs Dc).front (𝐊)).length + j) =
          t ((Cat.pws ws [blockPort Cat ws r]).length + (b.front (𝐊)).length + j)) →
      (∀ j < ((crossWraps Cat ws s rs Dc).front (𝐊)).length,
        σ ((Cat.pws ws [blockPort Cat ws r]).length + j) = t ((Cat.pws ws [blockPort Cat ws r]).length + υ j)) →
      DetWrapsH s Dc Ec (r :: rs) E F E' σ

theorem crossWraps_cons (s : Bool) (r : ℕ × Bool) (rs : List (ℕ × Bool)) (D : 𝔻) :
    crossWraps Cat ws s (r :: rs) D = crossWrap Cat ws s [blockPort Cat ws r] (crossWraps Cat ws s rs D) := rfl

theorem p36WrapSteps_succ (n : ℕ) : p36WrapSteps (n + 1) = 𝐈 ++ p36WrapSteps n := rfl

/-- **The history of the wraps of a string crossing the branch**, level by level: from entries containing those of the
subtree under the steps of all the wraps. -/
theorem detWraps_hist (s : Bool) (Dc : 𝔻) (Ec : 𝓔) : ∀ (rs : List (ℕ × Bool)) {E : 𝓔},
    (∀ e ∈ prefL (p36WrapSteps rs.length) Ec, UnderE [] e E) →
    ∀ {F : 𝔻} {E' : 𝓔} {σ : ℕ → ℕ}, DiscInsE (𝐊) isDiscL splitAtL cutAtL (crossWraps Cat ws s rs Dc) E F E' σ →
      DetWrapsH Cat ws s Dc Ec rs E F E' σ
  | [], _, _, _, _, _, h => .nil h
  | r :: rs, E, hu, F, E', σ, h => by
      obtain ⟨G, EG, Wp, t, τ, hw, hin, hστ, hunder⟩ := DiscInsE.inner h
      have hu' : ∀ e ∈ prefL (p36WrapSteps rs.length) Ec, UnderE 𝐈 e E := by
        intro e he
        obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp he
        obtain ⟨e0, he0, h1, h2, h3⟩ := hu (p36WrapSteps (rs.length + 1) ++ e1.1, e1.2)
          (List.mem_map.mpr ⟨e1, he1, rfl⟩)
        exact ⟨e0, he0, by rw [h1]; simp [p36WrapSteps_succ], h2, h3⟩
      rw [crossWraps_cons] at hin
      obtain ⟨b, υ, Eb, rfl, hb, hEb, hedges, hmid⟩ := DiscInnerE.wrap hu' hin
      have hrec := detWraps_hist s Dc Ec rs (E := prefL (p36WrapSteps rs.length) Ec)
        (fun e he => underE_of_mem he) hb
      have hfront : ((crossWrap Cat ws s [blockPort Cat ws r] (crossWraps Cat ws s rs Dc)).front (𝐊)).length =
          (Cat.pws ws [blockPort Cat ws r]).length + ((crossWraps Cat ws s rs Dc).front (𝐊)).length +
            (Cat.pws ws [blockPort Cat ws r]).length := by
        simp [crossWrap, Disc.front, dualStr]; omega
      refine .cons hw rfl hrec (fun e he => by
          have := (hEb e he).trans hunder
          simpa using this) ?_ ?_
      · intro j hj
        obtain ⟨h1, h2⟩ := hedges j hj
        refine ⟨by rw [hστ j (by rw [crossWraps_cons, hfront]; omega), h1], ?_⟩
        rw [hστ _ (by rw [crossWraps_cons, hfront]; omega), h2]
      · intro j hj
        rw [hστ _ (by rw [crossWraps_cons, hfront]; omega), hmid j hj]

end SymPlGH.Paper.Section14Composite
