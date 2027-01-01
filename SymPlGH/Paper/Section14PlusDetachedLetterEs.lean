module

public import SymPlGH.Paper.Section14PlusDetachedLetterImg
public import SymPlGH.Paper.Section14PlusDiscRotatePlaced
public import SymPlGH.Paper.Section14PlusDiscLetterMapApartRoot

/-!
# The letter entries of a detached tree (Section 14.10, Lemma 14.47)

At a node `.detached t w` whose expansion stands at the leaf `o` of `D⁺`, every letter of the expansion with a letter
of its disc (`detNodeImg`) at a local tensor of the disc gets the entry of one letter (`rotOneTag`, read by
`extMapOne`) at that local tensor (`Record.detachedLetterEs`). The entries read their parts (`Record.detachedLetterEs_placed`)
and cover distinct letters of the leaves of the expansion (`Record.detachedLetterEs_apart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P)

set_option quotPrecheck false
set_option hygiene false

local notation "𝔻" => Disc Letter (Piece P)

/-- Whether a part of a term is a local tensor. -/
def isAtomB {W A : Type} : Option (Term W A) → Bool
  | some (.atom _) => true
  | _ => false

theorem isAtomB_iff {W A : Type} {u : Option (Term W A)} : isAtomB u = true ↔ ∃ a, u = some (.atom a) := by
  constructor
  · intro h
    rcases u with _ | ⟨_ | a | _ | _⟩ <;> simp_all [isAtomB]
  · rintro ⟨a, rfl⟩; rfl

/-- A bound on the letter numbers of the leaves of an expression. -/
def letterBound (ws : WordProgram) (c : CExpr P.R.signature) : ℕ :=
  ((leavesFrom c 0).map fun e => (runSrc ws e.2 0).length + (runTgt ws e.2 0).length).sum

variable (K : RecordKit) (r : Record) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

local notation "𝐊" => plusKinds Cat r.program
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- **The letters of a detached tree read at its disc `Δ`**: the letter of the disc of a letter of the expansion,
where it lies at a local tensor of `Δ`. -/
def Record.detImgAt (i : ℕ) (t : RTree) (m : Letter) (l : List Item) (Δ : 𝔻) (o : ℕ) (x : ℕ × ℕ) : Option DImg :=
  (detNodeImg Cat r.program (rleg) i m t (Record.gapPlan Cat K r) (Cat.ports r.program (dualItems l)) o x).filter
    fun dI => isAtomB ((Δ.term (𝐊)).sub dI.1)

/-- **The entries of the letters of a detached tree** whose expansion stands at the leaf `o`: one letter each. -/
def Record.detEntries (i : ℕ) (t : RTree) (m : Letter) (l : List Item) (Δ : 𝔻) (o : ℕ) : List LetterEntry :=
  idxEntries o (leafCount (Record.xAt Cat K r i)) (letterBound (Cat.plusProgram r.program) (Record.xAt Cat K r i))
    (fun x => (Record.detImgAt Cat K r i t m l Δ o x).map fun _ => Nat.pair x.1 x.2)
    (fun j => (Record.detImgAt Cat K r i t m l Δ o (Nat.unpair j)).getD ([], 0, 0))

/-- **The letter entries of a detached tree** (`ExtLetterEs`): those of its disc and, in the first place of its
construction (C1), of its body. -/
def Record.detachedLetterEs : ExtLetterEs := fun i o _ =>
  match r.exprs[i]?, (Record.partsAt' Cat leg cands K r i).disc with
  | some (.detached t w), some Δ =>
      match (K.detached t r.program w).src, t.items with
      | [m], some l =>
          (Record.detEntries Cat K r i t m l Δ o, prefL [Step.tens_l] (Record.detEntries Cat K r i t m l Δ o))
      | _, _ => ([], [])
  | _, _ => ([], [])

/-! ## The parts of a detached tree -/

/-- **The parts of a detached tree**: its disc and the construction (C1) with the one disc. -/
theorem Record.partsAt'_detached {i : ℕ} {t : RTree} {w : ℕ} (he : r.exprs[i]? = some (.detached t w)) :
    Record.partsAt' Cat leg cands K r i =
      match (K.detached t r.program w).src with
      | [m] =>
          match detachedDisc Cat r.program leg i m t (Record.gapPlan Cat K r) with
          | some Δ => discParts Δ
          | none => ⟨none, none, none⟩
      | _ => ⟨none, none, none⟩ := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [partsAt'_eq_env Cat leg cands K r i hi, he']
  rfl

theorem Record.detached_body {i : ℕ} {t : RTree} {w : ℕ} (he : r.exprs[i]? = some (.detached t w)) {Δ : 𝔻}
    (hΔ : (Record.partsAt' Cat leg cands K r i).disc = some Δ) :
    (Record.partsAt' Cat leg cands K r i).body = some (.disc Δ .nil) := by
  rw [Record.partsAt'_detached Cat K r leg cands he] at hΔ ⊢
  split at hΔ
  · split at hΔ
    · simp only [discParts, Option.some.injEq] at hΔ ⊢; rw [hΔ]
    · cases hΔ
  · cases hΔ

/-! ## Placement -/

variable {extOK : ℕ → ℕ → List ℕ → Term Letter (Piece P) → Prop}
  (hext : ∀ o p dl dp a, extOK o rotOneTag [p, dl, dp] (.atom a))

local notation "𝐎" => okD Cat K r extOK

include hext in
/-- **The entries of the letters of a detached tree read their parts**: each stands at a local tensor of the disc. -/
theorem Record.detEntries_placed (i : ℕ) (t : RTree) (m : Letter) (l : List Item) (Δ : 𝔻) (o : ℕ) :
    ∀ e ∈ Record.detEntries Cat K r i t m l Δ o, EntPlaced (𝐊) isDiscL (𝐎) Δ e := by
  intro e he
  obtain ⟨x, j, hx, rfl⟩ := idxEntries_one he
  obtain ⟨dI, hdI, hj⟩ := Option.map_eq_some_iff.mp hx
  subst hj
  have hunp : Nat.unpair (Nat.pair x.1 x.2) = x := by simp
  simp only [hunp, hdI, Option.getD_some]
  obtain ⟨-, hat⟩ := Option.filter_eq_some_iff.mp hdI
  obtain ⟨a, ha⟩ := isAtomB_iff.mp hat
  exact entPlaced_atomOne Cat K r hext ha _ _ _ _

include hext in
/-- **The entries of a detached tree read their parts**, in its disc and in its construction (C1). -/
theorem Record.detachedLetterEs_placed {i : ℕ} {t : RTree} {w : ℕ} (he : r.exprs[i]? = some (.detached t w))
    (o : ℕ) (sub : ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry) :
    (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      ∀ e ∈ (Record.detachedLetterEs Cat K r leg cands i o sub).1, EntPlaced (𝐊) isDiscL (𝐎) Δ e) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
      ∀ e ∈ (Record.detachedLetterEs Cat K r leg cands i o sub).2, BEntPlaced (𝐊) isDiscL (𝐎) b e) := by
  have hD : ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      ∀ e ∈ (Record.detachedLetterEs Cat K r leg cands i o sub).1, EntPlaced (𝐊) isDiscL (𝐎) Δ e := by
    intro Δ hΔ e he'
    unfold Record.detachedLetterEs at he'
    rw [he, hΔ] at he'
    dsimp only at he'
    split at he'
    · exact Record.detEntries_placed Cat K r hext i t _ _ Δ o e he'
    · cases he'
  refine ⟨hD, fun b hb e he' => ?_⟩
  rcases hΔ : (Record.partsAt' Cat leg cands K r i).disc with _ | Δ
  · unfold Record.detachedLetterEs at he'
    rw [he, hΔ] at he'
    cases he'
  rw [Record.detached_body Cat K r leg cands he hΔ, Option.some.injEq] at hb
  subst hb
  have h1 : (Record.detachedLetterEs Cat K r leg cands i o sub).2 =
      prefL [Step.tens_l] (Record.detachedLetterEs Cat K r leg cands i o sub).1 := by
    unfold Record.detachedLetterEs
    rw [he, hΔ]
    dsimp only
    split <;> rfl
  rw [h1] at he'
  exact disc_placed (hD Δ hΔ) e he'

/-! ## Apartness -/

variable {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

/-- **The entries of a detached tree cover distinct letters of the leaves of its expansion**, where an entry of one
letter covers its letter only. -/
theorem Record.detachedLetterEs_apart (hcov : ∀ o p dl dp x, extCov o rotOneTag [p, dl, dp] x → x = (o, p))
    (i o : ℕ) (sub : ℕ → List Step → List LetterEntry × List LetterEntry × List LetterEntry) :
    InvL extCov (Record.detachedLetterEs Cat K r leg cands i o sub).1 o (leafCount (Record.xAt Cat K r i)) ∧
      InvL extCov (Record.detachedLetterEs Cat K r leg cands i o sub).2 o (leafCount (Record.xAt Cat K r i)) := by
  unfold Record.detachedLetterEs
  split
  · split
    · dsimp only
      unfold Record.detEntries
      exact ⟨idxEntries_apart hcov _ _ _ _ _, (idxEntries_apart hcov _ _ _ _ _).prefL _⟩
    · exact ⟨InvL.nil _ _, InvL.nil _ _⟩
  · exact ⟨InvL.nil _ _, InvL.nil _ _⟩

end SymPlGH.Paper.Section14Composite
