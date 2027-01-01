module

public import SymPlGH.Paper.Section14PlusDetachedCrossLevelsInd
public import SymPlGH.Paper.Section14PlusDetachedSubInv
public import SymPlGH.Paper.Section14PlusDetachedEqImg
public import SymPlGH.Paper.Section14PlusDetachedReadoutBase

/-!
# The entries of a crossing of the branch through the levels of its wraps (Section 14.10, Lemma 14.47)

The entries of a crossing of the branch (`detSubEntries`) contain, under the steps into the discs inside all the wraps,
the entries of its subtree (`detSubEntries_child`). An entry at the cup of the wrap of a block stays, after any history,
at the cup of that level (`DetWrapsB.edge`), which stands three leaves after the first leaf of the level
(`DetWrapsB.cupBase`). In the term of the wraps the cups of the blocks are local tensors (`crossWraps_sub_cup`) and the
disc of the subtree stands under the steps into all the wraps (`crossWraps_sub_inner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)

theorem crossWraps_sub_inner (s : Bool) (D : Disc Letter (Section14Composite.Piece P)) (q : List Step) :
    ∀ rs : List (ℕ × Bool), ((crossWraps Cat ws s rs D).term 𝐊).sub (p36WrapSteps rs.length ++ q) = (D.term 𝐊).sub q
  | [] => by simp [crossWraps, p36WrapSteps]
  | r :: rs => by
      rw [crossWraps_cons, List.length_cons, p36WrapSteps_succ, List.append_assoc]
      simpa [crossWrap, Disc.term, Term.sub] using crossWraps_sub_inner s D q rs

theorem crossWraps_sub_cup (s : Bool) (D : Disc Letter (Section14Composite.Piece P)) :
    ∀ (rs : List (ℕ × Bool)) (b : ℕ), b < rs.length →
      isAtomB (((crossWraps Cat ws s rs D).term 𝐊).sub (p36WrapSteps b ++ [Step.compL, Step.tens_r])) = true
  | [], _, hb => by simp at hb
  | r :: rs, 0, _ => by
      rw [crossWraps_cons]; simp [crossWrap, Disc.term, Term.sub, p36WrapSteps, isAtomB]
  | r :: rs, b + 1, hb => by
      rw [crossWraps_cons, p36WrapSteps_succ, List.append_assoc]
      simpa [crossWrap, Disc.term, Term.sub] using crossWraps_sub_cup s D rs b (by simpa using hb)

variable {Cat ws}

/-- **The entries at the edges of the levels stay at the edges**, after any history. -/
theorem DetWrapsB.edge {s : Bool} {Dc : Disc Letter (Section14Composite.Piece P)} {rs : List (ℕ × Bool)}
    {E : List LetterEntry} {F : Disc Letter (Section14Composite.Piece P)} {E' : List LetterEntry} {σ : ℕ → ℕ}
    {Ws : List (List Step)} {Fc : Disc Letter (Section14Composite.Piece P)} {Ec' : List LetterEntry} {σc : ℕ → ℕ}
    (h : DetWrapsB Cat ws s Dc rs E F E' σ Ws Fc Ec' σc) :
    ∀ b < rs.length, ∀ e, UnderE [] e (innerEs b E) → EdgePart (e.1 ++ e.2.2.1) → UnderE (levelPath Ws b) e E' := by
  induction h with
  | nil _ => intro b hb; simp at hb
  | @cons r rs E F E' σ G b0 Wp t υ Eb Ws Fc Ec' σc hw hG hrec hEb hedge hσe hσm ih =>
      intro b hb e he hq
      cases b with
      | zero => simpa [levelPath] using hedge e (by simpa [innerEs] using he) hq
      | succ b =>
          have h1 := (ih b (by simpa using hb) e (by simpa [innerEs] using he) hq).trans hEb
          simpa [levelPath, List.append_assoc] using h1

/-- **The levels stand at their paths** as wraps. -/
theorem DetWrapsB.levelSub {s : Bool} {Dc : Disc Letter (Section14Composite.Piece P)} {rs : List (ℕ × Bool)}
    {E : List LetterEntry} {F : Disc Letter (Section14Composite.Piece P)} {E' : List LetterEntry} {σ : ℕ → ℕ}
    {Ws : List (List Step)} {Fc : Disc Letter (Section14Composite.Piece P)} {Ec' : List LetterEntry} {σc : ℕ → ℕ}
    (h : DetWrapsB Cat ws s Dc rs E F E' σ Ws Fc Ec' σc) :
    ∀ b < rs.length, ∃ (q : ℕ × Bool) (G : Disc Letter (Section14Composite.Piece P)),
      compressedSub (𝐅 F) (levelPath Ws b) = some (𝐅 (crossWrap Cat ws s [q] G)) := by
  induction h with
  | nil _ => intro b hb; simp at hb
  | @cons r rs E F E' σ G b0 Wp t υ Eb Ws Fc Ec' σc hw hG hrec hEb hedge hσe hσm ih =>
      intro b hb
      subst hG
      cases b with
      | zero => exact ⟨_, _, by simpa [levelPath] using EndWrap.sub hw⟩
      | succ b =>
          obtain ⟨q, G', hq⟩ := ih b (by simpa using hb)
          refine ⟨q, G', ?_⟩
          rw [show levelPath (Wp :: Ws) (b + 1) = Wp ++ ([Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++
            levelPath Ws b) by simp [levelPath], compressedSub_append_bind, EndWrap.sub hw, Option.bind_some,
            compressedSub_append_bind, crossWrap_subI, Option.bind_some]
          exact hq

/-- **The cup of a level stands three leaves after its first leaf.** -/
theorem DetWrapsB.cupBase {s : Bool} {Dc : Disc Letter (Section14Composite.Piece P)} {rs : List (ℕ × Bool)}
    {E : List LetterEntry} {F : Disc Letter (Section14Composite.Piece P)} {E' : List LetterEntry} {σ : ℕ → ℕ}
    {Ws : List (List Step)} {Fc : Disc Letter (Section14Composite.Piece P)} {Ec' : List LetterEntry} {σc : ℕ → ℕ}
    (h : DetWrapsB Cat ws s Dc rs E F E' σ Ws Fc Ec' σc) {b : ℕ} (hb : b < rs.length) (o : ℕ) :
    compressedBase (𝐅 F) (levelPath Ws b ++ [Step.compL, Step.tens_r]) o =
      compressedBase (𝐅 F) (levelPath Ws b) o + 3 := by
  obtain ⟨q, G, hq⟩ := h.levelSub b hb
  rw [compressedBase_append_of _ _ _ _ _ hq, detFlatten_crossWrap]
  simp [compressedBase, leafCount_detPortIds]

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData}

theorem mem_idxEntries {o n bound : ℕ} {idx : ℕ × ℕ → Option ℕ} {tgt : ℕ → List Step × ℕ × ℕ} {e : LetterEntry}
    (h : e ∈ idxEntries o n bound idx tgt) :
    ∃ x j, idx x = some j ∧ o ≤ x.1 ∧ x.1 < o + n ∧ x.2 < bound ∧
      e = partL (tgt j).1 x.1 (.ext rotOneTag [x.2, (tgt j).2.1, (tgt j).2.2]) := by
  unfold idxEntries at h
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
  obtain ⟨p, hp, h⟩ := List.mem_filterMap.mp h
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨(o + a, p), j, hj, by simp, by simpa using ha, by simpa using hp, rfl⟩

variable (Cat : PlusCatalogue P) (r : Record)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program

/-- **The entries of the subtree of a crossing lie, under the steps into the discs inside all the wraps, among the
entries of the crossing.** -/
theorem detSubEntries_child (tm cj : CExpr P.R.signature) (D Dc : Disc Letter (Section14Composite.Piece P))
    (oT oc k : ℕ) (im imc : ℕ × ℕ → Option DImg) (h1 : oT ≤ oc) (h2 : oc + leafCount cj ≤ oT + leafCount tm)
    (hbound : letterBound 𝐖 cj ≤ letterBound 𝐖 tm)
    (him : ∀ x : ℕ × ℕ, oc ≤ x.1 → x.1 < oc + leafCount cj → im x = (imc x).map (dimgPre (p36WrapSteps k)))
    (hsub : ∀ q, (D.term 𝐊).sub (p36WrapSteps k ++ q) = (Dc.term 𝐊).sub q) :
    ∀ e ∈ detSubEntries Cat r cj Dc oc imc, e ∈ innerEs k (detSubEntries Cat r tm D oT im) := by
  intro e he
  obtain ⟨x, j, hj, hx1, hx2, hx3, rfl⟩ := mem_idxEntries he
  obtain ⟨dI, hdI, rfl⟩ := Option.map_eq_some_iff.mp hj
  obtain ⟨hdI1, hdI2⟩ := Option.filter_eq_some_iff.mp hdI
  have hm : im x = some (dimgPre (p36WrapSteps k) dI) := by rw [him x hx1 hx2, hdI1]; rfl
  have hat : isAtomB ((D.term 𝐊).sub (dimgPre (p36WrapSteps k) dI).1) = true := by
    simpa [dimgPre, hsub] using hdI2
  have hmem := idxEntries_mem (o := oT) (nLeaves := leafCount tm) (bound := letterBound 𝐖 tm)
    (idx := fun x => ((im x).filter fun dI => isAtomB ((D.term 𝐊).sub dI.1)).map fun _ => Nat.pair x.1 x.2)
    (tgt := fun j => (((im (Nat.unpair j)).filter fun dI => isAtomB ((D.term 𝐊).sub dI.1))).getD ([], 0, 0))
    (x := x) (j := Nat.pair x.1 x.2) (by simp [hm, hat]) (by omega) (by omega) (by omega)
  have ht : (((im (Nat.unpair (Nat.pair x.1 x.2))).filter fun dI => isAtomB ((D.term 𝐊).sub dI.1))).getD ([], 0, 0) =
      dimgPre (p36WrapSteps k) dI := by
    rw [Nat.unpair_pair, hm]; simp [Option.filter, hat]
  have ht' : (((imc (Nat.unpair (Nat.pair x.1 x.2))).filter fun dI => isAtomB ((Dc.term 𝐊).sub dI.1))).getD ([], 0, 0) =
      dI := by
    rw [Nat.unpair_pair, hdI1]; simp [Option.filter, hdI2]
  rw [ht] at hmem
  simp only [ht']
  have := mem_innerEs k hmem rfl (rest := dI.1) (by simp [partL, dimgPre])
  simpa [partL, dimgPre, detSubEntries] using this

end SymPlGH.Paper.Section14Record
