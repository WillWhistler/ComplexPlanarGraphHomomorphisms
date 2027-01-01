module

public import SymPlGH.Paper.Section14PlusDiscKeySeatBody
public import SymPlGH.Paper.Section14PlusDiscCloseDec
public import SymPlGH.Paper.Section14PlusDiscRotateDec
public import SymPlGH.Paper.Section14PlusDiscRotatePlaced
public import SymPlGH.Paper.Section14PlusDiscC1Body
public import SymPlGH.Paper.Section14PlusRotSeamDLeaves
public import SymPlGH.Paper.Section14PlusDiscNodeTyping

/-!
# The passage of the seats at a record, with its entries (Section 14.10, Lemma 14.47)

With the entries of the maps of rotated forms, the rotations, the closings and the detached trees read at their own
(`Record.rotExtLetterEs`) and the keys `rotDiscKeysS` of the maps of rotated forms, the seats pass from every node to its
children (`Record.seatStepsRun_at`): the construction entries of a node whose parts are a disc alone are its disc entries
(`Record.letterEs'_body_c1`), the entries of the child of a closing and of a rotation stand in those of the node
(`Record.letterEs'_close`, `Record.letterEs'_rotate`), and the discs of the nodes are valid (`Record.partsAt'_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {cands : Bool → List Letter} {r : Record}
  {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}
  {Δr : Disc Letter (Section14Composite.Piece P)} {ext : ExtLetterEs}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐥" => Record.discLeg Cat K r
local notation "𝐤𝐩" => Record.keyPartsAt Cat K cands r rotD
local notation "𝐤𝐃" => Record.discKeys' Cat K cands r rotD r.rootNode
local notation "𝐒𝐞" => Record.ReaderSeat Cat K r (Record.discLeg Cat K r) cands ext Δr 𝐤𝐃 𝐤𝐩

/-- **The passage of the seats**, the seats of the constructions of the children of a juxtaposition and of a tensor of
maps proved. -/
theorem Record.seatStepsRun' (hrot : RotDiscLeavesOK' Cat K cands r rotD)
    (hbody : ∀ i o Δ, Record.partsEnv' Cat K cands r i = discParts Δ →
      (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).2.1 =
        prefL [Step.tens_l] (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).1)
    (hshape : ExprsTgtShape r.exprs)
    (hv : ∀ (i : ℕ) (Δ : Disc Letter (Section14Composite.Piece P)),
      (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ → Δ.Valid (𝐊))
    (hLc : ∀ (i o a n p : ℕ), r.exprs[i]? = some (.close a n p) →
      (∃ Δ, (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ) →
      ∀ e ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext a
        (Record.childOff Cat K r i [Step.compL] o)).1,
      ([Step.compL] ++ e.1, e.2) ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).1)
    (hLr : ∀ (i o a k : ℕ), r.exprs[i]? = some (.rotate a k) →
      (∃ Δ, (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ) →
      ∀ c, (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some c →
      ∀ e ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext a
        (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1,
        (rotatePath c.1.length ++ e.1, e.2) ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).1)
    (hpl : ∀ (i p a n : ℕ), r.exprs[i]? = some (.placeCup p a n) →
      ∀ c da, (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c →
      (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r a).disc = some da →
      da.Valid (𝐊) ∧ da.Placeable (𝐊) (discLetters Cat r.program c.1).length ∧
        (discLetters Cat r.program c.1).length ≤ (Disc.front (𝐊) da).length ∧
        ∀ X ∈ cupBlocks Cat r.program p (Record.gapPlan Cat K r), ∀ w ∈ X, ¬ (𝐊).colour w) :
    SeatStepsRun Cat K r cands ext Δr 𝐤𝐃 rotD :=
  Record.seatStepsRun hrot hbody hshape hv hLc hLr hpl
    (fun _ _ _ _ he _ _ _ _ _ hl hd => Record.bodySeat_child_two hrot (fun i o Δ h => hbody i o Δ h) he hl hd)

section Conc

variable (Cat K r cands) in
/-- The entries of the maps of rotated forms, the rotations, the closings and the detached trees, read at their own. -/
abbrev Record.extC : ExtLetterEs :=
  Record.rotExtLetterEs Cat K r (Record.discLeg Cat K r) cands (rotSidesEntries Cat r.program)
    (Record.rotateLetterEs Cat K r) (Record.closeLetterEs Cat K r) (Record.detachedLetterEs Cat K r (Record.discLeg Cat K r) cands)

local notation "𝐞𝐱" => Record.extC Cat K cands r
local notation "𝐊𝐒" => rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI

/-- **The entries of the child of a closing stand in those of the node**, where the node has a disc. -/
theorem Record.closeEntries_at {i o a n p : ℕ} (he : r.exprs[i]? = some (.close a n p))
    (hΔ : ∃ Δ, (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ) :
    ∀ e ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands 𝐞𝐱 a
        (Record.childOff Cat K r i [Step.compL] o)).1,
      ([Step.compL] ++ e.1, e.2) ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands 𝐞𝐱 i o).1 := by
  obtain ⟨Δ, hΔ⟩ := hΔ
  have hΔ' : (Record.partsEnv' Cat K cands r i).disc = some Δ := hΔ
  rw [Record.partsEnv'_node he (by intro _ _ _ _ h; cases h)] at hΔ'
  simp only [nodeParts] at hΔ'
  split at hΔ'
  · rename_i da cd hda hcd
    have ha : a < i := by by_contra h; simp [Record.envParts', h] at hda
    intro e hmem
    rw [Record.letterEs'_close he ha hcd (fun o sub => Record.rotExtLetterEs_close Cat K r _ cands _ _ he o sub)]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨e, hmem, rfl⟩)
  · simp at hΔ'

/-- **The entries of the child of a rotation stand in those of the node**, where the node has a disc. -/
theorem Record.rotateEntries_at {i o a k : ℕ} (he : r.exprs[i]? = some (.rotate a k))
    (hΔ : ∃ Δ, (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ) :
    ∀ c, (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some c →
      ∀ e ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands 𝐞𝐱 a
        (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1,
        (rotatePath c.1.length ++ e.1, e.2) ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands 𝐞𝐱 i o).1 := by
  obtain ⟨Δ, hΔ⟩ := hΔ
  have hΔ' : (Record.partsEnv' Cat K cands r i).disc = some Δ := hΔ
  rw [Record.partsEnv'_node he (by intro _ _ _ _ h; cases h)] at hΔ'
  simp only [nodeParts] at hΔ'
  split at hΔ'
  · rename_i da c0 hda hc0
    have ha : a < i := by by_contra h; simp [Record.envParts', h] at hda
    intro c hc e hmem
    rw [Record.letterEs'_rotate he ha hc (fun o sub => Record.rotExtLetterEs_rotate Cat K r _ cands _ _ he o sub)]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨e, hmem, rfl⟩)
  · simp at hΔ'

/-- **The passage of the seats at a record**, with its entries and the keys `rotDiscKeysS` of the maps of rotated
forms, where the discs of the nodes are valid (`hv`, from `Record.partsAt'_letters`), the targets have their shape
(`hshape`), and the cups placed in a front go at allowed places (`hpl`). -/
theorem Record.seatStepsRun_at (hshape : ExprsTgtShape r.exprs)
    (hv : ∀ (i : ℕ) (Δ : Disc Letter (Section14Composite.Piece P)),
      (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ → Δ.Valid (𝐊))
    (hpl : ∀ (i p a n : ℕ), r.exprs[i]? = some (.placeCup p a n) →
      ∀ c da, (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c →
      (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r a).disc = some da →
      da.Valid (𝐊) ∧ da.Placeable (𝐊) (discLetters Cat r.program c.1).length ∧
        (discLetters Cat r.program c.1).length ≤ (Disc.front (𝐊) da).length ∧
        ∀ X ∈ cupBlocks Cat r.program p (Record.gapPlan Cat K r), ∀ w ∈ X, ¬ (𝐊).colour w) :
    SeatStepsRun Cat K r cands 𝐞𝐱 Δr (Record.discKeys' Cat K cands r 𝐊𝐒 r.rootNode) 𝐊𝐒 :=
  Record.seatStepsRun' (rotDiscKeysS_ok' Cat K r cands)
    (fun i o Δ h => Record.letterEs'_body_c1 Cat K r (Record.discLeg Cat K r) cands i o Δ h) hshape hv
    (fun _ _ _ _ _ he hΔ => Record.closeEntries_at he hΔ) (fun _ _ _ _ he hΔ => Record.rotateEntries_at he hΔ) hpl

/-- **The passage of the seats at a record**, the discs of the nodes valid from the values of the nodes
(`Record.partsAt'_letters`). -/
theorem Record.seatStepsRun_val {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
    (HD : ValueHyps Cat dimE K wk m (Record.discLeg Cat K r) r) (hnc : NoColourLegs Cat K r)
    (hrotL : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands) (hshape : ExprsTgtShape r.exprs)
    (hpl : ∀ (i p a n : ℕ), r.exprs[i]? = some (.placeCup p a n) →
      ∀ c da, (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c →
      (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r a).disc = some da →
      da.Valid (𝐊) ∧ da.Placeable (𝐊) (discLetters Cat r.program c.1).length ∧
        (discLetters Cat r.program c.1).length ≤ (Disc.front (𝐊) da).length ∧
        ∀ X ∈ cupBlocks Cat r.program p (Record.gapPlan Cat K r), ∀ w ∈ X, ¬ (𝐊).colour w) :
    SeatStepsRun Cat K r cands 𝐞𝐱 Δr (Record.discKeys' Cat K cands r 𝐊𝐒 r.rootNode) 𝐊𝐒 :=
  Record.seatStepsRun_at hshape
    (fun _ Δ hΔ => ((Record.partsAt'_letters (cands := cands) HD hnc hrotL hS
      (Record.lt_of_partsAt'_disc Cat _ cands K r hΔ)).1 Δ hΔ).1) hpl

end Conc

end SymPlGH.Paper.Section14Record
