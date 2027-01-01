module

public import SymPlGH.Paper.Section14PlusDetachedStepKind
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetLookup
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetOut
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetBelow
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetTotal

/-!
# The step of a detached tree from the chains and the variables at its places (Section 14.10, Lemma 14.47)

The facts of a detached tree (`Record.DetNodeFacts`) follow from the nodes of its tree lying in the backward program,
the letters of its expansion, the colour bit and the letters of `U` at the leaves, except for the chains of the letters
of `1_Y` to the target of the tree map and the variables at its places (`Record.DetNodeFactsS`):
`Record.nodeInvDisc_detached_S`, `Record.nodeInv_detached_S`.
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

/-- **The chains of the letters of `1_Y` and the variables at the places of a detached tree.** -/
def Record.DetNodeFactsS (i o : ℕ) : Prop :=
  ∀ (t : RTree) (w : ℕ) (m : Letter) (l : List Item) (incl one tm two : CExpr P.R.signature) (jt : ℕ),
    r.exprs[i]? = some (.detached t w) → (K.detached t r.program w).src = [m] → t.items = some l →
    Cat.occAt r.program (rleg) i 0 (Cat.inclusion (Cat.side m) m) (Cat.wl m)
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] = some incl →
    Cat.occAt r.program (rleg) i 1 (Cat.eqOne (Cat.side m)) [] [Cat.colourLetter (Cat.side m) false] = some one →
    Cat.treeMap r.program (rleg) i (Cat.side m) t 2 = some (tm, jt) →
    Cat.occAt r.program (rleg) i jt (Cat.eqTwo (Cat.side m))
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] = some two →
    (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt 𝐖 (Cat.idPorts r.program (Cat.ports r.program (dualItems l)))
        (o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
          leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) +
          leafCount two))[k]? = some x → U x.1 →
      ∃ a : (ℕ × ℕ) × Bool, (runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[k]? = some a ∧ U a.1) ∧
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

/-- **The facts of a detached tree at a place of its expansion**, from the facts of the program and of `U`. -/
theorem Record.detNodeFacts_of_S (hact : ∀ t, act t 1 = 1)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1) {i o : ℕ} {t : RTree} {w : ℕ}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.detached t w)) (hB : Backward r.program)
    (hNB : t.NodesBelow r.program.length) (hLT : LetTyped P.X 𝐖 (𝐱 i))
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hUl : ∀ x, U x → LeafLet 𝐖 (Record.plusD Cat K r) 0 x) {iT vbT : ℕ}
    (hT : PosAt (Record.plusD Cat K r) (𝐱 i) o iT vbT)
    (h : Record.DetNodeFactsS Cat K r leg cands ext T code act U yT yD Δr i o) :
    Record.DetNodeFacts Cat K r leg cands ext T code act U yT yD Δr i o := by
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
  obtain ⟨lI, lO, l2, sO, s2, t2, bI, bO, b2, mI, oI, oO, o2⟩ := Record.detNode_tensors hact hσc hI hO h2
  obtain ⟨c1, c2, c3, c4⟩ := Record.detNode_colour hU hw hx hO
  have hout := entDetOut (hx ▸ hLT) hps
  have hoTm : 𝐎 tm = 𝐎 (Cat.idPorts r.program (Cat.ports r.program (dualItems l))) := by
    show wordPerm T.σ _ = wordPerm T.σ _
    rw [hout, (rot_idPorts_letters (Cat := Cat) (ws := r.program) _).2]
  obtain ⟨hCLf, hIYf⟩ := Record.detached_lookup hps hU hUl (hx ▸ hT) hout
  obtain ⟨hUa, hpl⟩ := h t w m l incl one tm two jt he hsrc hl hI hO htm h2
  exact ⟨hps, lI, lO, l2, sO, s2, t2, bI, bO, b2, mI, oI, oO, o2, hoTm,
    fun o' k a ha => detTreeImg_total hB hNB htm (Record.gapPlan Cat K r) o' k a ha,
    c1, c2, c3, c4, hCLf, hIYf, hUa, hpl⟩

end SymPlGH.Paper.Section14Record
