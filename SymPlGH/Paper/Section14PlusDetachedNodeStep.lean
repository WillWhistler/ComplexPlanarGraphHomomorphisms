module

public import SymPlGH.Paper.Section14PlusDetachedTopNode
public import SymPlGH.Paper.Section14PlusDetachedTopLm
public import SymPlGH.Paper.Section14PlusDetachedImgAtom
public import SymPlGH.Paper.Section14PlusDetachedEqLink
public import SymPlGH.Paper.Section14PlusDiscNodeStepAt
public import SymPlGH.Paper.Section14PlusDiscRotSidesTrack

/-!
# The step of a detached tree (Section 14.10, Lemma 14.47)

The disc of a detached tree is its last local tensor followed by the disc of the tree. After the cups placed later it
is, inside cups placed at the ends of its front, the last local tensor followed by the disc of the tree with a history
of its own (`DiscInsE.localOne`); the entries of the letters of the node go along, so that the letter map reads the
letters of `incl`, `one` and `two` at their copies and the letters of `χ_Y` and `1_Y` where the letters of the target
of the tree map go. With the invariant of the tree at its place (`Record.DetSubInv`), the simulation of the node by
its written-out disc follows (`nodeSimS_detTop`), and carries over to the cups at the ends (`EndWrap.nodeSimS_at`):
`Record.nodeInvDisc_detached_of`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {U : ℕ × ℕ → Prop} {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐱" => Record.xAt Cat K r
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- **The disc of a detached tree**: the last local tensor, then the disc of the tree. -/
theorem Record.detached_discEq {i : ℕ} {t : RTree} {w : ℕ} {m : Letter} (he : r.exprs[i]? = some (.detached t w))
    (hsrc : (K.detached t r.program w).src = [m]) {Δ : Disc Letter (Section14Composite.Piece P)}
    (hΔ : (Record.partsAt' Cat leg cands K r i).disc = some Δ) :
    ∃ (incl one two : CExpr P.R.signature) (dt : Disc Letter (Section14Composite.Piece P)) (jd : ℕ),
      Cat.occAt r.program leg i 0 (Cat.inclusion (Cat.side m) m) (Cat.wl m)
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] = some incl ∧
      Cat.occAt r.program leg i 1 (Cat.eqOne (Cat.side m)) [] [Cat.colourLetter (Cat.side m) false] = some one ∧
      detTree Cat r.program leg i (Cat.side m) t 2 (Record.gapPlan Cat K r) = some (dt, jd) ∧
      Cat.occAt r.program leg i jd (Cat.eqTwo (Cat.side m))
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] = some two ∧
      Δ = .local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl one two)))
        (.disc dt .nil) := by
  rw [Record.partsAt'_detached Cat K r leg cands he, hsrc] at hΔ
  dsimp only at hΔ
  split at hΔ
  · rename_i Δ' hΔ'
    simp only [discParts, Option.some.injEq] at hΔ
    subst hΔ
    simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ'
    obtain ⟨incl, h1, one, h2, ⟨dt, jd⟩, h3, two, h4, rfl⟩ := hΔ'
    exact ⟨incl, one, two, dt, jd, h1, h2, h3, h4, rfl⟩
  · cases hΔ

/-- **The entries of a detached tree** are those read at its disc. -/
theorem Record.letterEs'_detachedNode {i o : ℕ} {t : RTree} {w : ℕ} {m : Letter} {l : List Item}
    (he : r.exprs[i]? = some (.detached t w)) (hsrc : (K.detached t r.program w).src = [m])
    (hl : t.items = some l) {Δ : Disc Letter (Section14Composite.Piece P)}
    (hΔ : (Record.partsAt' Cat leg cands K r i).disc = some Δ)
    (hE : ∀ o sub, ext i o sub = Record.detachedLetterEs Cat K r leg cands i o sub) :
    (Record.letterEs' Cat K r leg cands ext i o).1 = Record.detEntries Cat K r i t m l Δ o := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
  simp only [he']
  rw [hE]
  unfold Record.detachedLetterEs
  rw [he, hΔ]
  dsimp only
  rw [hsrc, hl]

/-- **The entry of a letter of a detached tree read at a local tensor of its disc.** -/
theorem Record.detEntries_mem {i o : ℕ} {t : RTree} {m : Letter} {l : List Item}
    {Δ : Disc Letter (Section14Composite.Piece P)} {x : ℕ × ℕ} {dI : DImg}
    (hlo : o ≤ x.1) (hhi : x.1 < o + leafCount (𝐱 i)) (hb : x.2 < letterBound 𝐖 (𝐱 i))
    (hx : Record.detImgAt Cat K r i t m l Δ o x = some dI) :
    partL dI.1 x.1 (.ext rotOneTag [x.2, dI.2.1, dI.2.2]) ∈ Record.detEntries Cat K r i t m l Δ o := by
  unfold Record.detEntries
  have hunp : Nat.unpair (Nat.pair x.1 x.2) = x := by simp
  have h := idxEntries_mem (o := o) (nLeaves := leafCount (𝐱 i)) (bound := letterBound 𝐖 (𝐱 i))
    (idx := fun x => (Record.detImgAt Cat K r i t m l Δ o x).map fun _ => Nat.pair x.1 x.2)
    (tgt := fun j => (Record.detImgAt Cat K r i t m l Δ o (Nat.unpair j)).getD ([], 0, 0))
    (x := x) (j := Nat.pair x.1 x.2) (by simp [hx]) hlo hhi hb
  simpa [hunp, hx] using h

variable {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

set_option maxHeartbeats 4000000 in
/-- **The disc of a detached tree after the cups placed later, and the letter map at its letters**: inside cups placed
at the ends of its front, the last local tensor followed by the disc of the tree with a history of its own (carrying
the entries read under `[compR, tens_l]`); a letter read at the last local tensor goes to its copy there, a letter read
at a local tensor of the disc of the tree to that local tensor moved along the history. -/
theorem Record.detached_histLm {i o : ℕ} {t : RTree} {w : ℕ} {m : Letter} {l : List Item}
    (he : r.exprs[i]? = some (.detached t w)) (hsrc : (K.detached t r.program w).src = [m])
    (hl : t.items = some l) {q : Word} {TP : Section14Composite.Piece P} {dt : Disc Letter (Section14Composite.Piece P)}
    (hΔ : (Record.partsAt' Cat leg cands K r i).disc = some (.local q (some (.atom TP)) (.disc dt .nil)))
    (hE : ∀ o sub, ext i o sub = Record.detachedLetterEs Cat K r leg cands i o sub)
    (hext : ∀ base oT tag args x y, extMap base oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E') :
    ∃ (Fdt : Disc Letter (Section14Composite.Piece P)) (Ed' : List LetterEntry) (Wp : List Step) (s τ : ℕ → ℕ)
      (fdt : List Step → List Step),
      EndWrap 𝐊 (.local q (some (.atom TP)) (.disc Fdt .nil)) F Wp s ∧
      FamDiscAt Δr Pth F ∧
      DiscInsE 𝐊 isDiscL splitAtL cutAtL dt
        ((Record.detEntries Cat K r i t m l (.local q (some (.atom TP)) (.disc dt .nil)) o).filterMap
          (stripE [Step.compR, Step.tens_l])) Fdt Ed' τ ∧
      (∀ j < (dt.front 𝐊).length, σ j = s (τ j)) ∧
      (∀ e ∈ Ed', ∃ e0 ∈ 𝐄, e0.1 ++ e0.2.2.1 = (Pth ++ Wp ++ [Step.compR, Step.tens_l]) ++ (e.1 ++ e.2.2.1) ∧
        e0.2.1 = e.2.1 ∧ e0.2.2.2 = e.2.2.2) ∧
      (∀ x off lt, o ≤ x.1 → x.1 < o + leafCount (𝐱 i) → x.2 < letterBound 𝐖 (𝐱 i) →
        Record.detImgAt Cat K r i t m l (.local q (some (.atom TP)) (.disc dt .nil)) o x =
          some ([Step.compL], off, lt) →
        𝐌 x = (compressedBase 𝐜𝐃 (Pth ++ Wp ++ [Step.compL]) 0 + off, lt)) ∧
      (∀ x p off lt, o ≤ x.1 → x.1 < o + leafCount (𝐱 i) → x.2 < letterBound 𝐖 (𝐱 i) →
        Record.detImgAt Cat K r i t m l (.local q (some (.atom TP)) (.disc dt .nil)) o x =
          some ([Step.compR, Step.tens_l] ++ p, off, lt) →
        𝐌 x = (compressedBase 𝐜𝐃 (Pth ++ Wp ++ [Step.compR, Step.tens_l] ++ fdt p) 0 + off, lt)) := by
  obtain ⟨Δ, hΔ', hfam, hins, hroot⟩ := hlink
  rw [hΔ, Option.some.injEq] at hΔ'
  subst hΔ'
  have hEq := Record.letterEs'_detachedNode (ext := ext) he hsrc hl hΔ hE (o := o)
  set Δ : Disc Letter (Section14Composite.Piece P) := .local q (some (.atom TP)) (.disc dt .nil) with hΔdef
  set E := Record.detEntries Cat K r i t m l Δ o with hEdef
  rw [hEq] at hins
  obtain ⟨Fdt, Ed', Wp, s, τ, hwr, hdt, hστ, hunder, hunderL⟩ :=
    DiscInsE.localOne hins (E.filterMap (stripE [Step.compR, Step.tens_l])) (fun e h => stripE_under h)
      (E.filterMap (stripE [Step.compL])) (fun e h => stripE_under h)
  obtain ⟨fdt, hfdt⟩ := DiscInsE.track_atoms hdt
  -- a root entry from an entry of `E'`
  have root : ∀ (pre : List Step) e, UnderE pre e E' → ∃ e0 ∈ 𝐄,
      e0.1 ++ e0.2.2.1 = (Pth ++ pre) ++ (e.1 ++ e.2.2.1) ∧ e0.2.1 = e.2.1 ∧ e0.2.2.2 = e.2.2.2 := by
    intro pre e ⟨e1, he1, k1, k2, k3⟩
    obtain ⟨e0, he0, j1, j2, j3⟩ := hroot e1 he1
    exact ⟨e0, he0, by rw [j1, k1, List.append_assoc], j2.trans k2, j3.trans k3⟩
  refine ⟨Fdt, Ed', Wp, s, τ, fdt, hwr, hfam, hdt, hστ, ?_, ?_, ?_⟩
  · intro e he'
    obtain ⟨e0, he0, h1, h2, h3⟩ := root _ e (hunder e he')
    exact ⟨e0, he0, by rw [h1]; simp, h2, h3⟩
  · intro x off lt hlo hhi hb hx
    have hmem := Record.detEntries_mem hlo hhi hb hx
    have hs := mem_stripE (pre := [Step.compL]) (p := []) hmem rfl (by simp [partL])
    obtain ⟨e0, he0, h1, -, h3⟩ := root _ _ (hunderL _ hs)
    rw [Record.letterMapD'_oneLetter 𝐜𝐃 hext hap hmap1 he0 (x := x) (dl := off) (dp := lt) (by rw [h3]; rfl), h1]
    simp [partL]
  · intro x p off lt hlo hhi hb hx
    have hmem := Record.detEntries_mem hlo hhi hb hx
    have hs := mem_stripE (pre := [Step.compR, Step.tens_l]) (p := p) hmem rfl (by simp [partL])
    have hat : ∃ a, (dt.term 𝐊).sub p = some (.atom a) := by
      obtain ⟨-, hat⟩ := Option.filter_eq_some_iff.mp hx
      obtain ⟨a, ha⟩ := isAtomB_iff.mp hat
      refine ⟨a, ?_⟩
      rw [← ha]
      have : (Δ.term 𝐊).sub [Step.compR, Step.tens_l] = some (dt.term 𝐊) := by
        simp [hΔdef, Disc.term, Body.term, Term.sub]
      rw [Term.sub_append _ _ _ _ this]
    obtain ⟨a, ha⟩ := hat
    obtain ⟨-, hent⟩ := hfdt p a ha
    obtain ⟨e', he', hp', hk'⟩ := hent _ hs (by simp) (by simp [isDiscL, partL])
    obtain ⟨e0, he0, h1, -, h3⟩ := root _ e' (hunder e' he')
    rw [Record.letterMapD'_oneLetter 𝐜𝐃 hext hap hmap1 he0 (x := x) (dl := off) (dp := lt) (by rw [h3, hk']; rfl), h1, hp']
    simp [List.append_assoc]

end SymPlGH.Paper.Section14Record
