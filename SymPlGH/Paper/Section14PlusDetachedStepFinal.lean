module

public import SymPlGH.Paper.Section14PlusDetachedUaChain
public import SymPlGH.Paper.Section14PlusDetachedNodePlace

/-!
# The step of a detached tree from the variables at its places (Section 14.10, Lemma 14.47)

With `U` closed under the steps, the facts of a detached tree follow from the facts of the program and of `U`, except
for the variables at its places (`Record.DetNodeFactsP`): the invariant of the node (`Record.nodeInv_detached_P`), and
the step of the detached trees in the form of the dispatchers (`Record.hdetached_seatedP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (ext : ExtLetterEs) {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (U : ℕ × ℕ → Prop) (yT yD : List (Fin d))
  (Δr : Disc Letter (Section14Composite.Piece P))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐱" => Record.xAt Cat K r
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐭𝐜" => topCL code act 𝐈 𝐎

/-- **The variables at the places of a detached tree.** -/
def Record.DetNodeFactsP (i o : ℕ) : Prop :=
  ∀ (t : RTree) (w : ℕ) (m : Letter) (l : List Item) (incl one tm two : CExpr P.R.signature) (jt : ℕ),
    r.exprs[i]? = some (.detached t w) → (K.detached t r.program w).src = [m] → t.items = some l →
    Cat.occAt r.program (rleg) i 0 (Cat.inclusion (Cat.side m) m) (Cat.wl m)
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] = some incl →
    Cat.occAt r.program (rleg) i 1 (Cat.eqOne (Cat.side m)) [] [Cat.colourLetter (Cat.side m) false] = some one →
    Cat.treeMap r.program (rleg) i (Cat.side m) t 2 = some (tm, jt) →
    Cat.occAt r.program (rleg) i jt (Cat.eqTwo (Cat.side m))
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] = some two →
    (∀ iT vbT lT, PosAtL 𝐎 1 (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT lT →
      ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∀ iD vbD lD, PosAtL 𝐎 1 (𝐜𝐃) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0) iD vbD lD →
        (yT.drop vbT).take (nVars incl) = (yD.drop vbD).take (nVars incl) ∧
        (yT.drop (vbT + nVars incl)).take (nVars one) = (yD.drop (vbD + nVars incl)).take (nVars one) ∧
        (yT.drop (vbT + nVars incl + nVars one)).take (nVars tm) =
          (yD.drop (vbD + nVars incl + nVars one + nVars two)).take (nVars tm) ∧
        (∀ ρ, 𝐭𝐜 two ((yT.drop (vbT + nVars incl + nVars one + nVars tm)).take (nVars two)) ρ = 1) ∧
        (∀ ρ, 𝐭𝐜 two ((yD.drop (vbD + nVars incl + nVars one)).take (nVars two)) ρ = 1))



variable {Cat K r leg cands ext T code act U yT yD Δr} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1

set_option maxHeartbeats 4000000 in
/-- **The invariant of the disc of a detached tree** from the variables at its places. -/
theorem Record.nodeInvDisc_detached_P {i o : ℕ} {t : RTree} {w : ℕ}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.detached t w))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a) (hactMul : ∀ t a b, act t (a * b) = act t a * act t b)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1)
    (hvr : Δr.Valid 𝐊) (hdr : PartsDen Cat r.program (Δr.term 𝐊)) (hB : Backward r.program)
    (hNB : t.NodesBelow r.program.length) (hLT : LetTyped P.X 𝐖 (𝐱 i))
    (hleg : ∀ j o a, rleg i j o a = leg i j o a)
    (hE : ∀ o sub, ext i o sub = Record.detachedLetterEs Cat K r leg cands i o sub)
    (hext : ∀ base oT tag args x y, extMap base oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet 𝐖 (Record.plusD Cat K r) 0 x)
    (hUstep : ∀ st x z, StepJoins 𝐖 (plusPasses 𝐖) (Record.plusD Cat K r) st x z → (U x ↔ U z))
    (hnode : ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      (runTgt (𝐖) (𝐱 i) o).length ≤ (Δ.front 𝐊).length ∧
      inLettersC P.X (𝐖) (𝐱 i) = inLettersC P.X (𝐖) (𝐅 Δ) ∧ 𝐎 (𝐱 i) = 𝐎 (𝐅 Δ))
    (htree : ∀ s j oT G, Record.DetSubInv Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X (plusPasses 𝐖) U yT yD Δr
      i s t j oT G)
    (hfacts : Record.DetNodeFactsP (Cat := Cat) (K := K) (r := r) (leg := leg) (cands := cands) (ext := ext)
      (T := T) (code := code) (act := act) (yT := yT) (yD := yD) (Δr := Δr) i o) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X (plusPasses 𝐖) U yT yD Δr i o := by
  intro iT vbT lT hT
  refine Record.nodeInvDisc_detached_of hw he hact hone hactMul hσ hσc hvr hdr hleg hE hext hap hmap1 hUl hnode htree
    (Record.detNodeFacts_of_S hact hσc hw he hB hNB hLT hU hUl hT.posAt ?_) iT vbT lT hT
  intro t' w' m l incl one tm two jt he' hsrc hl hI hO htm h2
  rw [he, Option.some.injEq, ENode.detached.injEq] at he'
  obtain ⟨rfl, rfl⟩ := he'
  obtain ⟨m', l', incl', one', tm', two', jt', hsrc', hl', hI', hO', htm', h2', hx⟩ := Record.xAt_detached hw he
  rw [hsrc, List.cons.injEq] at hsrc'
  obtain ⟨rfl, -⟩ := hsrc'
  rw [hl, Option.some.injEq] at hl'
  subst hl'
  rw [hI, Option.some.injEq] at hI'
  rw [hO, Option.some.injEq] at hO'
  rw [htm, Option.some.injEq, Prod.mk.injEq] at htm'
  obtain ⟨rfl, rfl⟩ := htm'
  rw [h2, Option.some.injEq] at h2'
  subst hI' hO' h2'
  have hps := detEntPorts (Cat := Cat) hNB hl
  have hout := entDetOut (hx ▸ hLT) hps
  obtain ⟨-, -, -, -, s2, -⟩ := Record.detNode_tensors (T := T) (code := code) (act := act) hact hσc hI hO h2
  exact ⟨Record.detached_hUa code act yT hact hUstep hps (hx ▸ hT) hout s2,
    hfacts t w m l incl one tm two jt he hsrc hl hI hO htm h2⟩

local notation "𝐈𝐧𝐯" => Record.NodeInv Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X (plusPasses 𝐖) U yT yD Δr

/-- **The step of the detached trees at their seats**, in the form of the dispatchers, from the variables at their
places. -/
theorem Record.hdetached_seatedP (seat : ℕ → ℕ → Prop)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a) (hactMul : ∀ t a b, act t (a * b) = act t a * act t b)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1)
    (hvr : Δr.Valid 𝐊) (hdr : PartsDen Cat r.program (Δr.term 𝐊)) (hW : Cat.WordsListed r.program)
    (hB : Backward r.program) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hLT : ∀ i o, WrapNodeAt Cat K r i o → LetTyped P.X 𝐖 (𝐱 i))
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet 𝐖 (Record.plusD Cat K r) 0 x)
    (hUstep : ∀ st x z, StepJoins 𝐖 (plusPasses 𝐖) (Record.plusD Cat K r) st x z → (U x ↔ U z))
    (hleg : ∀ (i : ℕ) (t : RTree) (w : ℕ), r.exprs[i]? = some (.detached t w) → ∀ j o a, rleg i j o a = leg i j o a)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → Blank T P.X 𝐖 (𝐅 C) ∧ ∀ o', (runTgt 𝐖 (𝐅 C) o').length = (C.front 𝐊).length)
    (he0 : Blank T P.X 𝐖 (flatten Cat r.program (.ident [])))
    (hext : ∀ base oT tag args x y, extMap base oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    (hE : ∀ i t w, r.exprs[i]? = some (.detached t w) →
      ∀ o sub, ext i o sub = Record.detachedLetterEs Cat K r leg cands i o sub)
    (hnode : ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) →
      ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
        (runTgt (𝐖) (𝐱 i) o).length ≤ (Δ.front 𝐊).length ∧
        inLettersC P.X (𝐖) (𝐱 i) = inLettersC P.X (𝐖) (𝐅 Δ) ∧ 𝐎 (𝐱 i) = 𝐎 (𝐅 Δ))
    (hfacts : ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) → seat i o →
      Record.DetNodeFactsP (Cat := Cat) (K := K) (r := r) (leg := leg) (cands := cands) (ext := ext)
        (T := T) (code := code) (act := act) (yT := yT) (yD := yD) (Δr := Δr) i o) :
    ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → seat a o' → 𝐈𝐧𝐯 a o') → seat i o → 𝐈𝐧𝐯 i o := by
  intro i o t w hw he _ hs
  have hNB := detEntBelow hbelow he
  have htree := fun s => Record.detSubInv_all (Cat := Cat) (K := K) (r := r) (leg := leg) (cands := cands)
    (ext := ext) (extMap := extMap) (T := T) (code := code) (act := act) (U := U) (yT := yT) (yD := yD) (Δr := Δr)
    (i := i) (s := s) hact hone hσ hσc rfl rfl rfl rfl hW hU hUl (hleg i t w he) hext hap hmap1 hcup he0 hvr hdr hB
  have hinv := Record.nodeInvDisc_detached_P hw he hact hone hactMul hσ hσc hvr hdr hB hNB (hLT i o hw)
    (hleg i t w he) (hE i t w he) hext hap hmap1 hU hUl hUstep (hnode i o t w hw he)
    (fun s j oT G => htree s t hNB j oT G) (hfacts i o t w hw he hs)
  rcases hΔ : (Record.partsAt' Cat leg cands K r i).disc with _ | Δ
  · exact Record.nodeInv_of_none (by
      rw [Record.partsAt'_detached Cat K r leg cands he] at hΔ ⊢
      split at hΔ
      · split at hΔ
        · cases hΔ
        · rfl
      · rfl)
  have hP : Record.partsAt' Cat leg cands K r i = discParts Δ := by
    rw [Record.partsAt'_detached Cat K r leg cands he] at hΔ ⊢
    split at hΔ
    · split at hΔ
      · simp only [discParts, Option.some.injEq] at hΔ; rw [hΔ]
      · cases hΔ
    · cases hΔ
  exact Record.nodeInv_of_discParts hP hact (blank_emptyId Cat r.program T)
    (Record.hconv_discParts hP (Record.letterEs'_detached_body he (hE i t w he))) hinv


variable {kD : List PlusVarKey} {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}

/-- **The step of the detached trees at their seats with keys** (`Record.SeatK`), at the legs of the discs, in the form
of the seated dispatcher: the variables at the places come from the keyed tuples and the label `1` of `two`. -/
theorem Record.hdetached_seatedK (hL : leg = Record.discLeg Cat K r)
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a) (hactMul : ∀ t a b, act t (a * b) = act t a * act t b)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1)
    (hvr : Δr.Valid 𝐊) (hdr : PartsDen Cat r.program (Δr.term 𝐊)) (hW : Cat.WordsListed r.program)
    (hB : Backward r.program) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hLT : ∀ i o, WrapNodeAt Cat K r i o → LetTyped P.X 𝐖 (𝐱 i))
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet 𝐖 (Record.plusD Cat K r) 0 x)
    (hUstep : ∀ st x z, StepJoins 𝐖 (plusPasses 𝐖) (Record.plusD Cat K r) st x z → (U x ↔ U z))
    (hleg : ∀ (i : ℕ) (t : RTree) (w : ℕ), r.exprs[i]? = some (.detached t w) → ∀ j o a, rleg i j o a = leg i j o a)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → Blank T P.X 𝐖 (𝐅 C) ∧ ∀ o', (runTgt 𝐖 (𝐅 C) o').length = (C.front 𝐊).length)
    (he0 : Blank T P.X 𝐖 (flatten Cat r.program (.ident [])))
    (hext : ∀ base oT tag args x y, extMap base oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    (hE : ∀ i t w, r.exprs[i]? = some (.detached t w) →
      ∀ o sub, ext i o sub = Record.detachedLetterEs Cat K r leg cands i o sub)
    (hnode : ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) →
      ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
        (runTgt (𝐖) (𝐱 i) o).length ≤ (Δ.front 𝐊).length ∧
        inLettersC P.X (𝐖) (𝐱 i) = inLettersC P.X (𝐖) (𝐅 Δ) ∧ 𝐎 (𝐱 i) = 𝐎 (𝐅 Δ))
    (hkeyed : ∀ vT vD : ℕ, (Record.textKeys Cat K (rotTextKeys Cat r.program (r.exprLegs K)) r)[vT]? = kD[vD]? →
      ((Record.textKeys Cat K (rotTextKeys Cat r.program (r.exprLegs K)) r)[vT]?).isSome → yT[vT]? = yD[vD]?)
    (htwo : ∀ (i : ℕ) (t : RTree) (w : ℕ) (m : Letter) (tm : CExpr P.R.signature) (jt v : ℕ),
      r.exprs[i]? = some (.detached t w) → (K.detached t r.program w).src = [m] →
      Cat.treeMap r.program (rleg) i (Cat.side m) t 2 = some (tm, jt) →
      (Record.textKeys Cat K (rotTextKeys Cat r.program (r.exprLegs K)) r)[v]? = some (.occ i jt) →
      ∃ c, yT[v]? = some c ∧ Expr.decodePerm code c = some 1) :
    ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → Record.SeatK Cat K r cands ext Δr kD rotD a o' → 𝐈𝐧𝐯 a o') → Record.SeatK Cat K r cands ext Δr kD rotD i o → 𝐈𝐧𝐯 i o := by
  subst hL
  intro i o t w hw he hpre hs
  exact Record.hdetached_seatedP (Record.SeatK Cat K r cands ext Δr kD rotD) hact hone hactMul hσ hσc hvr hdr hW hB
    hbelow hLT hU hUl hUstep hleg hcup he0 hext hap hmap1 hE hnode
    (fun i o t w hw he hs => Record.detNode_place hact hE hext hap hmap1 hkeyed htwo hw hs) i o t w hw he hpre hs

end SymPlGH.Paper.Section14Record
