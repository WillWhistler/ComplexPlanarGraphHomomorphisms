module

public import SymPlGH.Paper.Section14PlusDiscNodeSimS
public import SymPlGH.Paper.Section14PlusDiscFamilyInsAt
public import SymPlGH.Paper.Section14PlusDiscLetterPlace
public import SymPlGH.Paper.Section14PlusDiscNodeSimRoot

/-!
# The simulation of the nodes at their places in the disc of the root (Section 14.10, Lemma 14.47)

A node standing at the leaf `o` of `D⁺` has its disc in the disc of the root at a path `P`: a disc of the family there
is its disc with the cups placed later in its front, and its letter entries, moved with those cups (`insEL`), are root
entries under `P` (`Record.DLinkDisc`). The invariant of the node (`Record.NodeInvDisc`) is the simulation of its
expansion by the written-out part there, up to the places the cups move (`NodeSimS`). At the root, with no cup placed
later, it is the simulation of `D⁺` by the written-out term of the disc of the root, hence the matching of the steps
(`Record.letterStepSimOnS_of_nodeInv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

section History

variable {W A : Type} (K : Kinds W A) {π : Type} (isDisc : π → Bool) (splitAt : ℕ → π → Option (π × π))
  (cutAt : ℕ → ℕ → π → Option (π × π))

/-- **A disc with its entries, after cups placed in allowed places of its front**: the disc, its entries moved by each
cup (`insEL`, the entry of the new cup with any leaf and kind), and the map of the places of the front. -/
inductive DiscInsE : Disc W A → List (List Step × List W × (List Step × ℕ × π)) → Disc W A →
    List (List Step × List W × (List Step × ℕ × π)) → (ℕ → ℕ) → Prop
  | refl (d : Disc W A) (E : List (List Step × List W × (List Step × ℕ × π))) : DiscInsE d E d E id
  | cup {d F : Disc W A} {E E' : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ} (n : ℕ) (X : List W)
      (k : List Step × ℕ × π) :
      DiscInsE d E F E' σ → F.Placeable K n → n ≤ (F.front K).length → (∀ w ∈ X, ¬ K.colour w) →
      DiscInsE d E (F.insertCup K n X) (insEL K isDisc splitAt cutAt F n X k E') (insShift n (2 * X.length) ∘ σ)

variable {K isDisc splitAt cutAt}

/-- The history of the disc alone. -/
theorem DiscInsE.toAt {d F : Disc W A} {E E' : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ}
    (h : DiscInsE K isDisc splitAt cutAt d E F E' σ) : DiscInsAt K d F σ := by
  induction h with
  | refl => exact .refl _
  | cup n X _ _ hp hn hX ih => exact .cup n X ih hp hn hX

variable (K isDisc splitAt cutAt)

/-- **An entry of a construction (C1) after a cup of `X` is placed at the position `n` of its front**, as `insEnt`
for a disc: a part read as a whole disc that the cup cuts stays, split at the cut; an identity split by the cup goes
to its two halves; another part goes to the moved path. -/
def bodyInsEnt (b : Body W A) (n : ℕ) (X : List W)
    (e : List Step × List W × (List Step × ℕ × π)) : List (List Step × List W × (List Step × ℕ × π)) :=
  let P := e.1 ++ e.2.2.1
  let moved := [(Body.insT K b n X P, e.2.1, ([], e.2.2.2))]
  if isDisc e.2.2.2.2 then
    match (Body.insCut K b n X P).bind fun k => cutAt k X.length e.2.2.2.2 with
    | some pr => [(P, e.2.1, ([], e.2.2.2.1, pr.1)), (P, e.2.1, ([], e.2.2.2.1, pr.2))]
    | none => moved
  else
    match Body.insId K b n X P with
    | some s =>
        match splitAt s.2.2 e.2.2.2.2 with
        | some pr => [(s.1, e.2.1, ([], e.2.2.2.1, pr.1)), (s.2.1, e.2.1, ([], e.2.2.2.1, pr.2))]
        | none => moved
    | none => moved

/-- **The entries of a construction (C1) after a cup of `X` is placed** at the position `n`: the new cup and the old
entries moved. -/
def bodyInsEL (b : Body W A) (n : ℕ) (X : List W) (k : List Step × ℕ × π)
    (es : List (List Step × List W × (List Step × ℕ × π))) : List (List Step × List W × (List Step × ℕ × π)) :=
  (b.insNew K n X, X, k) :: es.flatMap (bodyInsEnt K isDisc splitAt cutAt b n X)

/-- **A construction (C1) with its entries, after cups placed in allowed places of its front.** -/
inductive BodyInsE : Body W A → List (List Step × List W × (List Step × ℕ × π)) → Body W A →
    List (List Step × List W × (List Step × ℕ × π)) → (ℕ → ℕ) → Prop
  | refl (b : Body W A) (E : List (List Step × List W × (List Step × ℕ × π))) : BodyInsE b E b E id
  | cup {b B : Body W A} {E E' : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ} (n : ℕ) (X : List W)
      (k : List Step × ℕ × π) :
      BodyInsE b E B E' σ → B.Placeable K n → n ≤ (B.front K).length → (∀ w ∈ X, ¬ K.colour w) →
      BodyInsE b E (B.insertCup K n X) (bodyInsEL K isDisc splitAt cutAt B n X k E') (insShift n (2 * X.length) ∘ σ)

variable {K isDisc splitAt cutAt}

/-- The history of the construction alone. -/
theorem BodyInsE.toAt {b B : Body W A} {E E' : List (List Step × List W × (List Step × ℕ × π))} {σ : ℕ → ℕ}
    (h : BodyInsE K isDisc splitAt cutAt b E B E' σ) : BodyInsAt K b B σ := by
  induction h with
  | refl => exact .refl _
  | cup n X _ _ hp hn hX ih => exact .cup n X ih hp hn hX

end History

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (ext : ExtLetterEs) (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr P.R.signature → H)
  (X : CompressedExpansion P.R.signature) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (U : ℕ × ℕ → Prop)
  (yT yD : List (Fin d)) (Δr : Disc Letter (Section14Composite.Piece P))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃

/-- **The disc of the node `i` standing at the leaf `o` of `D⁺` at the path `P` of the disc `Δr` of the root**: the disc
`F` of the family at `P` is its disc with cups placed later in allowed places of its front, with the map `σ` of the
places, and each of its letter entries moved with those cups (`E'`) is a root entry with the same path under `P` (the
position and the path inside the term joined), leaf and kind. -/
def Record.DLinkDisc (i o : ℕ) (Pth : List Step) (F : Disc Letter (Section14Composite.Piece P)) (σ : ℕ → ℕ) (E' : List LetterEntry) :
    Prop :=
  ∃ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ ∧ FamDiscAt Δr Pth F ∧
    DiscInsE (𝐊) isDiscL splitAtL cutAtL Δ (Record.letterEs' Cat K r leg cands ext i o).1 F E' σ ∧
    ∀ e ∈ E', ∃ e0 ∈ 𝐄, e0.1 ++ e0.2.2.1 = Pth ++ (e.1 ++ e.2.2.1) ∧ e0.2.1 = e.2.1 ∧ e0.2.2.2 = e.2.2.2

/-- **The invariant of the node `i` standing at the leaf `o`**: at every place of its expansion in `D⁺` (leaf, first
composite, first variable, right lift) and every place of its disc in the disc of the root (`Record.DLinkDisc`, with the
first composite, first variable and right lift of the written-out disc), the expansion is simulated by the written-out
disc up to the places moved by the cups placed later, where the two right lifts are equal; the input letters and the
output permutations of the two agree. -/
def Record.NodeInvDisc (i o : ℕ) : Prop :=
  ∀ iT vbT lT, PosAtL outP 1 (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT lT →
    ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∀ iD vbD lD, PosAtL outP 1 (𝐜𝐃) (flatten Cat r.program (F.term (𝐊))) (compressedBase (𝐜𝐃) Pth 0) iD vbD lD →
        lT = lD →
        NodeSimS T code act inProgram outP X (𝐖) passes (𝐌) U (Record.plusD Cat K r) (𝐜𝐃) yT yD σ
          (Record.xAt Cat K r i) (flatten Cat r.program (F.term (𝐊))) o (compressedBase (𝐜𝐃) Pth 0) vbT vbD lT lD ∧
        inLettersC X (𝐖) (Record.xAt Cat K r i) = inLettersC X (𝐖) (flatten Cat r.program (F.term (𝐊))) ∧
        outP (Record.xAt Cat K r i) = outP (flatten Cat r.program (F.term (𝐊)))

/-- **The construction (C1) of the node `i` standing at the leaf `o` as a segment at the path `Pth`** of the disc of the
root: a disc of the family at `Pd` is a construction (C1) whose discs and legs are `Bpre`, then `Bimg`, then `Bpost`, and
the segment starts after those of `Bpre` (and after the local tensor in the port, if any), `Bimg` being the
construction of the node with cups placed in allowed places of its front (map `σ`), and its letter entries moved with
those cups (`E'`) root entries with the same path under `Pth`, leaf and kind. -/
def Record.DLinkBody (i o : ℕ) (Pth : List Step) (Bimg Bpost : Body Letter (Section14Composite.Piece P))
    (σ : ℕ → ℕ) (E' : List LetterEntry) : Prop :=
  ∃ b, (Record.partsAt' Cat leg cands K r i).body = some b ∧
    (∃ (Pd : List Step) (q : Word) (lam : Option (Term Letter (Section14Composite.Piece P)))
        (Bpre : Body Letter (Section14Composite.Piece P)),
      FamDiscAt Δr Pd (.local q lam (Bpre.append (Bimg.append Bpost))) ∧
      Pth = Pd ++ (if lam.isSome then [Step.compR] else []) ++ tensRs Bpre.items.length) ∧
    BodyInsE (𝐊) isDiscL splitAtL cutAtL b (Record.letterEs' Cat K r leg cands ext i o).2.1 Bimg E' σ ∧
    ∀ e ∈ E', ∃ e0 ∈ 𝐄, e0.1 ++ e0.2.2.1 = Pth ++ (e.1 ++ e.2.2.1) ∧ e0.2.1 = e.2.1 ∧ e0.2.2.2 = e.2.2.2

/-- **The invariant of the construction (C1) of the node `i`**: at every place as a segment, the expansion is simulated
by the written-out segment on its own (with its identity of the empty string at the end), at the leaf and first
variable of the segment in the disc of the root and the right lift of the segment before the rest, up to the places
moved by the cups placed later. -/
def Record.NodeInvBody (i o : ℕ) : Prop :=
  ∀ iT vbT lT, PosAtL outP 1 (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT lT →
    ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E' →
      ∀ iD vbD lD, PosAtL outP 1 (𝐜𝐃) (flatten Cat r.program ((Bimg.append Bpost).term (𝐊)))
          (compressedBase (𝐜𝐃) Pth 0) iD vbD lD →
        lT = permLift (outP (flatten Cat r.program (Bpost.term (𝐊)))) lD →
        NodeSimS T code act inProgram outP X (𝐖) passes (𝐌) U (Record.plusD Cat K r) (𝐜𝐃) yT yD σ
          (Record.xAt Cat K r i) (flatten Cat r.program (Bimg.term (𝐊))) o (compressedBase (𝐜𝐃) Pth 0) vbT vbD lT
          (permLift (outP (flatten Cat r.program (Bpost.term (𝐊)))) lD) ∧
        inLettersC X (𝐖) (Record.xAt Cat K r i) = inLettersC X (𝐖) (flatten Cat r.program (Bimg.term (𝐊))) ∧
        outP (Record.xAt Cat K r i) = outP (flatten Cat r.program (Bimg.term (𝐊)))

/-- **The local tensor in its port of the node `i` at the path `Pth`** of the disc of the root: a part that every cup
keeps, and its letter entries root entries with the same path under `Pth`, leaf and kind. -/
def Record.DLinkPort (i o : ℕ) (Pth : List Step) (t : Term Letter (Section14Composite.Piece P)) : Prop :=
  (Record.partsAt' Cat leg cands K r i).port = some t ∧ Section14Composite.KeptAt (𝐊) Δr Pth t ∧
    ∀ e ∈ (Record.letterEs' Cat K r leg cands ext i o).2.2, ∃ e0 ∈ 𝐄,
      e0.1 ++ e0.2.2.1 = Pth ++ (e.1 ++ e.2.2.1) ∧ e0.2.1 = e.2.1 ∧ e0.2.2.2 = e.2.2.2

/-- **The invariant of the local tensor in its port of the node `i`**: the expansion is simulated by the written-out
local tensor at its place. -/
def Record.NodeInvPort (i o : ℕ) : Prop :=
  ∀ iT vbT lT, PosAtL outP 1 (Record.plusD Cat K r) (Record.xAt Cat K r i) o iT vbT lT →
    ∀ Pth t, Record.DLinkPort Cat K r leg cands ext Δr i o Pth t →
      ∀ iD vbD lD, PosAtL outP 1 (𝐜𝐃) (flatten Cat r.program t) (compressedBase (𝐜𝐃) Pth 0) iD vbD lD →
        lT = lD →
        NodeSim T code act inProgram outP X (𝐖) passes (𝐌) U (Record.plusD Cat K r) (𝐜𝐃) yT yD
          (Record.xAt Cat K r i) (flatten Cat r.program t) o (compressedBase (𝐜𝐃) Pth 0) vbT vbD lT lD ∧
        inLettersC X (𝐖) (Record.xAt Cat K r i) = inLettersC X (𝐖) (flatten Cat r.program t) ∧
        outP (Record.xAt Cat K r i) = outP (flatten Cat r.program t)

variable {Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr}

/-- **The root**: with the disc `Δr` of the root, its invariant gives the simulation of `D⁺` by the written-out disc of
the root as a whole. -/
theorem Record.nodeSim_of_nodeInv (hΔ : (Record.partsAt' Cat leg cands K r r.rootNode).disc = some Δr)
    (hx : Record.xAt Cat K r r.rootNode = Record.plusD Cat K r)
    (hinv : Record.NodeInvDisc Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr
      r.rootNode 0) :
    NodeSim T code act inProgram outP X (𝐖) passes (𝐌) U (Record.plusD Cat K r) (𝐜𝐃) yT yD
      (Record.plusD Cat K r) (𝐜𝐃) 0 0 0 0 1 1 := by
  have hT : PosAtL outP 1 (Record.plusD Cat K r) (Record.xAt Cat K r r.rootNode) 0 0 0 1 := by
    rw [hx]; exact .refl
  have hL : Record.DLinkDisc Cat K r leg cands ext Δr r.rootNode 0 [] Δr id 𝐄 :=
    ⟨Δr, hΔ, .self, .refl _ _, fun e he => ⟨e, he, by simp, rfl, rfl⟩⟩
  have h := (hinv 0 0 1 hT [] Δr id 𝐄 hL 0 0 1 (by simpa [compressedBase] using PosAtL.refl) rfl).1
  rw [hx] at h
  simpa only [compressedBase] using h.toSim

/-- **The matching of the steps of `D⁺` in the written-out disc of the root** up to sorts, from the invariant of the
root and the typed letters of the images. -/
theorem Record.letterStepSimOnS_of_nodeInv (hΔ : (Record.partsAt' Cat leg cands K r r.rootNode).disc = some Δr)
    (hx : Record.xAt Cat K r r.rootNode = Record.plusD Cat K r)
    (hinv : Record.NodeInvDisc Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr
      r.rootNode 0)
    (hent : ∀ x a, U x → LeafEntry T inProgram outP X (𝐖) 1 (Record.plusD Cat K r) 0 x a →
      ∃ a', LeafEntry T inProgram outP X (𝐖) 1 (𝐜𝐃) 0 (𝐌 x) a' ∧ RT.letterSort a' = RT.letterSort a) :
    LetterStepSimOnS T code act inProgram outP X (𝐖) passes 1 (Record.plusD Cat K r) (𝐜𝐃) yT yD (𝐌) U :=
  letterStepSimOnS_of_nodeSim (Record.nodeSim_of_nodeInv hΔ hx hinv) hent

end SymPlGH.Paper.Section14Record
