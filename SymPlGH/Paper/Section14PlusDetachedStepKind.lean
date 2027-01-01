module

public import SymPlGH.Paper.Section14PlusDetachedNodeShapes
public import SymPlGH.Paper.Section14PlusDetachedTreeAll
public import SymPlGH.Paper.Section14PlusDiscCupImgListed

/-!
# The step of the detached trees, in the form of the dispatcher (Section 14.10, Lemma 14.47)

Every detached tree standing in `D⁺` at a seat has its invariant (`Record.hdetached_seated`), from the common facts,
the invariant of every subtree of its tree (`Record.detSubInv_all`) and the facts of the node beyond its three local
tensors (`Record.DetNodeFactsR2`), in the form of the step of the detached trees of the dispatchers
(`Record.step_of_kinds`, `Record.letterStepSimOnS_of_seatedKinds`).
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
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐱" => Record.xAt Cat K r
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐈𝐧𝐯" => Record.NodeInv Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X (plusPasses 𝐖) U yT yD Δr

/-- **The step of the detached trees at their seats**, in the form of the dispatchers: every detached tree standing in
`D⁺` at a seat has its invariant. -/
theorem Record.hdetached_seated (seat : ℕ → ℕ → Prop)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a) (hactMul : ∀ t a b, act t (a * b) = act t a * act t b)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1)
    (hvr : Δr.Valid 𝐊) (hdr : PartsDen Cat r.program (Δr.term 𝐊)) (hW : Cat.WordsListed r.program)
    (hB : Backward r.program)
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet 𝐖 (Record.plusD Cat K r) 0 x)
    (hleg : ∀ (i : ℕ) (t : RTree) (w : ℕ), r.exprs[i]? = some (.detached t w) → ∀ j o a, rleg i j o a = leg i j o a)
    (hext : ∀ base oT tag args x y, extMap base oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    (hE : ∀ i t w, r.exprs[i]? = some (.detached t w) →
      ∀ o sub, ext i o sub = Record.detachedLetterEs Cat K r leg cands i o sub)
    (hNB : ∀ (i : ℕ) (t : RTree) (w : ℕ), r.exprs[i]? = some (.detached t w) → t.NodesBelow r.program.length)
    (hnode : ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) →
      ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
        (runTgt (𝐖) (𝐱 i) o).length ≤ (Δ.front 𝐊).length ∧
        inLettersC P.X (𝐖) (𝐱 i) = inLettersC P.X (𝐖) (𝐅 Δ) ∧ 𝐎 (𝐱 i) = 𝐎 (𝐅 Δ))
    (hfacts : ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) → seat i o →
      Record.DetNodeFactsR2 (Cat := Cat) (K := K) (r := r) (leg := leg) (cands := cands) (ext := ext) (T := T)
        (code := code) (act := act) (U := U) (yT := yT) (yD := yD) (Δr := Δr) i o) :
    ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → seat a o' → 𝐈𝐧𝐯 a o') → seat i o → 𝐈𝐧𝐯 i o := by
  intro i o t w hw he _ hs
  have htree := fun s => Record.detSubInv_all (Cat := Cat) (K := K) (r := r) (leg := leg) (cands := cands)
    (ext := ext) (extMap := extMap) (T := T) (code := code) (act := act) (U := U) (yT := yT) (yD := yD) (Δr := Δr)
    (i := i) (s := s) hact hone hσ hσc rfl rfl rfl rfl hW hU hUl (hleg i t w he) hext hap hmap1
    (fun C hC hb => cupImg_blank_len code hact hone hσ hC hb) (blank_emptyId Cat r.program T) hvr hdr hB
  exact Record.nodeInv_detached_of hw he hact hone hactMul hσ hσc hvr hdr (hleg i t w he) (hE i t w he) hext hap hmap1 hUl
    (hnode i o t w hw he) (fun s j oT G => htree s t (hNB i t w he) j oT G)
    (Record.detNodeFacts_of_R hact hσc (Record.detNodeFactsR_of_R2 hU hw (hfacts i o t w hw he hs)))

/-- **The step of the detached trees**, in the form of `Record.step_of_kinds` (every place a seat). -/
theorem Record.hdetached
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a) (hactMul : ∀ t a b, act t (a * b) = act t a * act t b)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1)
    (hvr : Δr.Valid 𝐊) (hdr : PartsDen Cat r.program (Δr.term 𝐊)) (hW : Cat.WordsListed r.program)
    (hB : Backward r.program)
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet 𝐖 (Record.plusD Cat K r) 0 x)
    (hleg : ∀ (i : ℕ) (t : RTree) (w : ℕ), r.exprs[i]? = some (.detached t w) → ∀ j o a, rleg i j o a = leg i j o a)
    (hext : ∀ base oT tag args x y, extMap base oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    (hE : ∀ i t w, r.exprs[i]? = some (.detached t w) →
      ∀ o sub, ext i o sub = Record.detachedLetterEs Cat K r leg cands i o sub)
    (hNB : ∀ (i : ℕ) (t : RTree) (w : ℕ), r.exprs[i]? = some (.detached t w) → t.NodesBelow r.program.length)
    (hnode : ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) →
      ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
        (runTgt (𝐖) (𝐱 i) o).length ≤ (Δ.front 𝐊).length ∧
        inLettersC P.X (𝐖) (𝐱 i) = inLettersC P.X (𝐖) (𝐅 Δ) ∧ 𝐎 (𝐱 i) = 𝐎 (𝐅 Δ))
    (hfacts : ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) →
      Record.DetNodeFactsR2 (Cat := Cat) (K := K) (r := r) (leg := leg) (cands := cands) (ext := ext) (T := T)
        (code := code) (act := act) (U := U) (yT := yT) (yD := yD) (Δr := Δr) i o) :
    ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐈𝐧𝐯 a o') → 𝐈𝐧𝐯 i o := by
  intro i o t w hw he hpre
  exact Record.hdetached_seated (fun _ _ => True) hact hone hactMul hσ hσc hvr hdr hW hB hU hUl hleg hext hap
    hmap1 hE hNB hnode (fun i o t w hw he _ => hfacts i o t w hw he) i o t w hw he (fun a ha o' hw' _ => hpre a ha o' hw') trivial

end SymPlGH.Paper.Section14Record
