module

public import SymPlGH.Paper.Section14PlusDetachedWrapsHist
public import SymPlGH.Paper.Section14PlusDiscFamilySyncEntry
public import SymPlGH.Paper.Section14PlusDiscNodeChildExact

/-!
# The wraps of a string crossing the branch after cups placed later, with the entries of every level
(Section 14.10, Lemma 14.47)

The disc of a crossing of the branch is the wraps by the blocks of the string round the disc of the subtree
(`crossWraps`). After any history of cups placed later in its front, every level is, up to cups at its two ends
(`EndWrap`), the wrap by its block round the next level after its own history (`DiscInsE.inner`, `DiscInnerE.wrap`).
The entries of the next level are those of the level under the steps into the disc inside (`innerE`); the entries at
the cup of the wrap stay at the cup (`DiscInnerE.edge_entry`). `DetWrapsB` records the levels with the paths `Wp` of
the wraps inside the cups at their ends and, at the bottom, the disc of the subtree after its history
(`detWrapsB_hist`).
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

/-- An entry standing under the path `p`, with `p` taken off its full path. -/
def crossStripE (p : List Step) (e : LetterEntry) : Option LetterEntry :=
  if p <+: e.1 ++ e.2.2.1 then some ([], e.2.1, ((e.1 ++ e.2.2.1).drop p.length, e.2.2.2)) else none

/-- **The entries under the path `p`**, with `p` taken off their full paths. -/
def innerE (p : List Step) (E : 𝓔) : 𝓔 := E.filterMap (crossStripE p)

/-- The entries under the steps into the discs inside `k` wraps. -/
def innerEs : ℕ → 𝓔 → 𝓔
  | 0, E => E
  | k + 1, E => innerEs k (innerE 𝐈 E)

theorem underE_innerE {p : List Step} {E : 𝓔} {e : LetterEntry} (h : e ∈ innerE p E) : UnderE p e E := by
  obtain ⟨e0, he0, h1⟩ := List.mem_filterMap.mp h
  unfold crossStripE at h1
  split_ifs at h1 with hp
  cases h1
  refine ⟨e0, he0, ?_, rfl, rfl⟩
  simp only [List.nil_append]
  exact (List.prefix_iff_eq_append.mp hp).symm

theorem mem_innerE {p rest : List Step} {E : 𝓔} {e0 : LetterEntry} (he0 : e0 ∈ E)
    (h : e0.1 ++ e0.2.2.1 = p ++ rest) : ([], e0.2.1, (rest, e0.2.2.2)) ∈ innerE p E := by
  refine List.mem_filterMap.mpr ⟨e0, he0, ?_⟩
  unfold crossStripE
  rw [h, if_pos (List.prefix_append _ _)]
  simp

theorem mem_innerEs : ∀ (k : ℕ) {E : 𝓔} {e0 : LetterEntry} {rest : List Step}, e0 ∈ E → e0.1 = [] →
    e0.1 ++ e0.2.2.1 = p36WrapSteps k ++ rest → ([], e0.2.1, (rest, e0.2.2.2)) ∈ innerEs k E
  | 0, E, e0, rest, he, h0, h => by
      obtain ⟨a, w, q, ok⟩ := e0
      simp only at h0 h
      subst h0
      simp only [p36WrapSteps, List.nil_append] at h
      subst h
      simpa [innerEs] using he
  | k + 1, E, e0, rest, he, _, h => by
      simp only [innerEs]
      have h1 := mem_innerE (rest := p36WrapSteps k ++ rest) he (by rw [h, p36WrapSteps_succ, List.append_assoc])
      exact mem_innerEs k (e0 := ([], e0.2.1, (p36WrapSteps k ++ rest, e0.2.2.2))) h1 rfl rfl

/-- The path of the level `b` of the wraps inside the cups at the ends of the levels. -/
def levelPath : List (List Step) → ℕ → List Step
  | [], _ => []
  | W :: _, 0 => W
  | W :: Ws, b + 1 => W ++ 𝐈 ++ levelPath Ws b

/-- The path of the disc of the subtree inside all the levels. -/
def wrapsPath : List (List Step) → List Step
  | [] => []
  | W :: Ws => W ++ 𝐈 ++ wrapsPath Ws

/-- **The wraps of a string crossing the branch after a history, level by level**: each level is, up to cups at its
two ends around the path `Wp` (the list of the paths is `Ws`), the wrap by its block round the next level after its own
history, whose entries are those of the level under the steps into the disc inside; the entries at the edges of the
wrap stay under `Wp`; the places of the front move accordingly; at the bottom the disc of the subtree after its
history (`Fc`, `Ec'`, `σc`). -/
inductive DetWrapsB (s : Bool) (Dc : 𝔻) :
    List (ℕ × Bool) → 𝓔 → 𝔻 → 𝓔 → (ℕ → ℕ) → List (List Step) → 𝔻 → 𝓔 → (ℕ → ℕ) → Prop
  | nil {E : 𝓔} {F : 𝔻} {E' : 𝓔} {σ : ℕ → ℕ} :
      DiscInsE (𝐊) isDiscL splitAtL cutAtL Dc E F E' σ → DetWrapsB s Dc [] E F E' σ [] F E' σ
  | cons {r : ℕ × Bool} {rs : List (ℕ × Bool)} {E : 𝓔} {F : 𝔻} {E' : 𝓔} {σ : ℕ → ℕ} {G b : 𝔻} {Wp : List Step}
      {t υ : ℕ → ℕ} {Eb : 𝓔} {Ws : List (List Step)} {Fc : 𝔻} {Ec' : 𝓔} {σc : ℕ → ℕ} :
      EndWrap (𝐊) G F Wp t → G = crossWrap Cat ws s [blockPort Cat ws r] b →
      DetWrapsB s Dc rs (innerE 𝐈 E) b Eb υ Ws Fc Ec' σc →
      (∀ e ∈ Eb, UnderE (Wp ++ 𝐈) e E') →
      (∀ e, UnderE [] e E → EdgePart (e.1 ++ e.2.2.1) → UnderE Wp e E') →
      (∀ j < (Cat.pws ws [blockPort Cat ws r]).length, σ j = t j ∧
        σ ((Cat.pws ws [blockPort Cat ws r]).length + ((crossWraps Cat ws s rs Dc).front (𝐊)).length + j) =
          t ((Cat.pws ws [blockPort Cat ws r]).length + (b.front (𝐊)).length + j)) →
      (∀ j < ((crossWraps Cat ws s rs Dc).front (𝐊)).length,
        σ ((Cat.pws ws [blockPort Cat ws r]).length + j) = t ((Cat.pws ws [blockPort Cat ws r]).length + υ j)) →
      DetWrapsB s Dc (r :: rs) E F E' σ (Wp :: Ws) Fc Ec' σc

/-- **The history of the wraps of a string crossing the branch**, level by level, with the entries of every level. -/
theorem detWrapsB_hist (s : Bool) (Dc : 𝔻) : ∀ (rs : List (ℕ × Bool)) {E : 𝓔} {F : 𝔻} {E' : 𝓔} {σ : ℕ → ℕ},
    DiscInsE (𝐊) isDiscL splitAtL cutAtL (crossWraps Cat ws s rs Dc) E F E' σ →
    ∃ Ws Fc Ec' σc, DetWrapsB Cat ws s Dc rs E F E' σ Ws Fc Ec' σc
  | [], _, _, _, _, h => ⟨_, _, _, _, .nil h⟩
  | r :: rs, E, F, E', σ, h => by
      obtain ⟨G, EG, Wp, t, τ, hw, hin, hστ, hunder⟩ := DiscInsE.inner h
      rw [crossWraps_cons] at hin
      have hin' := hin
      obtain ⟨b, υ, Eb, rfl, hb, hEb, hedges, hmid⟩ := DiscInnerE.wrap (fun e he => underE_innerE he) hin
      obtain ⟨Ws, Fc, Ec', σc, hrec⟩ := detWrapsB_hist s Dc rs hb
      have hfront : ((crossWrap Cat ws s [blockPort Cat ws r] (crossWraps Cat ws s rs Dc)).front (𝐊)).length =
          (Cat.pws ws [blockPort Cat ws r]).length + ((crossWraps Cat ws s rs Dc).front (𝐊)).length +
            (Cat.pws ws [blockPort Cat ws r]).length := by
        simp [crossWrap, Disc.front, dualStr]; omega
      refine ⟨Wp :: Ws, Fc, Ec', σc, .cons hw rfl hrec (fun e he => by
          have := (hEb e he).trans hunder
          simpa using this) ?_ ?_ ?_⟩
      · intro e he hq
        obtain ⟨b', -, hb'⟩ := DiscInnerE.edge_entry he hq hin'
        have := hb'.trans hunder
        simpa using this
      · intro j hj
        obtain ⟨h1, h2⟩ := hedges j hj
        refine ⟨by rw [hστ j (by rw [crossWraps_cons, hfront]; omega), h1], ?_⟩
        rw [hστ _ (by rw [crossWraps_cons, hfront]; omega), h2]
      · intro j hj
        rw [hστ _ (by rw [crossWraps_cons, hfront]; omega), hmid j hj]

variable {Cat ws}

/-- **The disc of the subtree at the bottom of the levels**: at the path of the subtree inside all the levels, after a
history from the entries under the steps into the discs inside all the wraps, its entries under that path. -/
theorem DetWrapsB.bottom {s : Bool} {Dc : 𝔻} {rs : List (ℕ × Bool)} {E : 𝓔} {F : 𝔻} {E' : 𝓔} {σ : ℕ → ℕ}
    {Ws : List (List Step)} {Fc : 𝔻} {Ec' : 𝓔} {σc : ℕ → ℕ} (h : DetWrapsB Cat ws s Dc rs E F E' σ Ws Fc Ec' σc) :
    FamDiscAt F (wrapsPath Ws) Fc ∧ DiscInsE (𝐊) isDiscL splitAtL cutAtL Dc (innerEs rs.length E) Fc Ec' σc ∧
      ∀ e ∈ Ec', UnderE (wrapsPath Ws) e E' := by
  induction h with
  | nil h => exact ⟨.self, h, fun e he => underE_of_mem he⟩
  | @cons r rs E F E' σ G b Wp t υ Eb Ws Fc Ec' σc hw hG hrec hEb _ _ _ ih =>
      subst hG
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨?_, h2, fun e he => ?_⟩
      · have := hw.famDiscAt.trans' (FamDiscAt.wrap h1)
        simpa [wrapsPath, List.append_assoc] using this
      · have := (h3 e he).trans hEb
        simpa [wrapsPath, List.append_assoc] using this

end SymPlGH.Paper.Section14Composite
