module

public import SymPlGH.Paper.Section14PlusDiscKeySeatPort
public import SymPlGH.Paper.Section14PlusDiscReaderRun
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupTreeAt

/-!
# The passage of the seats from a node to its children at a record (Section 14.10, Lemma 14.47)

A seat of a node or an expansion without variables (`Record.ReaderSeatV`, with the keys of the disc of the root and of
the parts of the nodes) passes to every child at its leaf (`Record.seatStepsRun`): a seat of the node gives a seat of the
child at the place of its insertion history (`Record.seat_child_*`), and where the expansion of the node has no
variables, nor has the expansion of a child inside it (`Record.noVars_wrapChild`). Where the disc of a composite of
maps is the disc of its first node, the second node is a tree of identities in its port, without variables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section NoVars

variable {n : ℕ} {S : CouponSignature n}

theorem IsIdTree.varKinds_nil {g : CExpr S} (h : IsIdTree g) : CExpr.varKinds g = [] := by
  induction h with
  | identity p => rfl
  | tensor _ _ iha ihb => simp [CExpr.varKinds, iha, ihb]

theorem varKinds_nil_of_sub {c e : CExpr S} {p : List Step} (hp : compressedSub c p = some e)
    (hz : CExpr.varKinds c = []) : CExpr.varKinds e = [] := by
  obtain ⟨i', v', -, h1, h2⟩ := posAt_sub_bounds p c e 0 0 0 PosAt.refl hp
  have hc : nVars c = 0 := by simp [nVars, hz]
  have : nVars e = 0 := by omega
  simpa [nVars] using this

end NoVars

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {cands : Bool → List Letter} {r : Record}
  {rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey}
  {Δr : Disc Letter (Section14Composite.Piece P)} {ext : ExtLetterEs}

set_option quotPrecheck false
set_option hygiene false

local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐤𝐩" => Record.keyPartsAt Cat K cands r rotD
local notation "𝐤𝐃" => Record.discKeys' Cat K cands r rotD r.rootNode
local notation "𝐋𝐛" => Record.DLinkBody Cat K r (Record.discLeg Cat K r) cands ext Δr
local notation "𝐒𝐞" => Record.ReaderSeat Cat K r (Record.discLeg Cat K r) cands ext Δr 𝐤𝐃 𝐤𝐩
local notation "𝐒𝐕" => Record.ReaderSeatV Cat K r (Record.discLeg Cat K r) cands ext Δr 𝐤𝐃 𝐤𝐩

/-- **A child of a node whose expansion has no variables has none**, where the node has an expansion. -/
theorem Record.noVars_wrapChild {i a : ℕ} {E : ENode} {p : List Step} (he : r.exprs[i]? = some E)
    (hch : WrapChild E a p) (hc : ∃ c, r.plusAt Cat (rleg) K i = some c)
    (hz : CExpr.varKinds (Record.xAt Cat K r i) = []) : CExpr.varKinds (Record.xAt Cat K r a) = [] := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hc' := hc
  rw [plusAt_eq _ _ _ _ _ hi, he'] at hc'
  obtain ⟨x, hx, hp⟩ := hch.sub hc'
  by_cases ha : a < i
  · simp only [ha, ite_true] at hx
    have hxi : Record.xAt Cat K r i = c := by simp [Record.xAt, hc]
    have hxa : Record.xAt Cat K r a = x := by simp [Record.xAt, hx]
    rw [hxi] at hz
    rw [hxa]
    exact varKinds_nil_of_sub hp hz
  · simp [ha] at hx

/-- **A seat or no variables passes to a child**, from the passage of the seats. -/
theorem Record.seatV_child {i o a oa : ℕ} {E : ENode} {p : List Step} (he : r.exprs[i]? = some E)
    (hch : WrapChild E a p) (hc : ∃ c, r.plusAt Cat (rleg) K i = some c) (h : 𝐒𝐞 i o → 𝐒𝐕 a oa) :
    𝐒𝐕 i o → 𝐒𝐕 a oa := by
  rintro (hs | hz)
  · exact h hs
  · exact Or.inr (Record.noVars_wrapChild he hch hc hz)

/-- **The seats of the children of a juxtaposition or a tensor of maps**, from the seats of their constructions (C1)
at a seat of the construction of the node (`hbd`). -/
theorem Record.seat_child_two (hrot : RotDiscLeavesOK' Cat K cands r rotD) {i o a b : ℕ}
    (he : r.exprs[i]? = some (.juxt a b) ∨ r.exprs[i]? = some (.mtensor a b))
    (hbd : ∀ Pth Bimg Bpost σ E', 𝐋𝐛 i o Pth Bimg Bpost σ E' →
      Record.DSliceBody Cat r Δr 𝐤𝐃 𝐤𝐩 i Pth Bimg Bpost →
      𝐒𝐞 a (Record.childOff Cat K r i [Step.tens_l] o) ∧ 𝐒𝐞 b (Record.childOff Cat K r i [Step.tens_r] o))
    (hs : 𝐒𝐞 i o) :
    𝐒𝐞 a (Record.childOff Cat K r i [Step.tens_l] o) ∧ 𝐒𝐞 b (Record.childOff Cat K r i [Step.tens_r] o) := by
  rcases hs with ⟨Pth, F, σ, E', hl, hd⟩ | ⟨Pth, Bimg, Bpost, σ, E', hl, hd⟩ | ⟨Pth, t, hl, hd⟩
  · have hsd := Record.dKeySlice_of_dSliceDisc hl hd
    rcases he with he | he
    · obtain ⟨⟨p, Fa, τa, Ea, hla, hsa⟩, ⟨q, Fb, τb, Eb, hlb, hsb⟩⟩ := Record.dKeySlice_child_juxt hrot he hl hsd
      exact ⟨Or.inl ⟨p, Fa, τa, Ea, hla, Record.dSliceDisc_of hsa Fa⟩,
        Or.inl ⟨q, Fb, τb, Eb, hlb, Record.dSliceDisc_of hsb Fb⟩⟩
    · obtain ⟨⟨p, Fa, τa, Ea, hla, hsa⟩, ⟨q, Fb, τb, Eb, hlb, hsb⟩⟩ :=
        Record.dKeySlice_child_mtensor hrot he hl hsd
      exact ⟨Or.inl ⟨p, Fa, τa, Ea, hla, Record.dSliceDisc_of hsa Fa⟩,
        Or.inl ⟨q, Fb, τb, Eb, hlb, Record.dSliceDisc_of hsb Fb⟩⟩
  · exact hbd Pth Bimg Bpost σ E' hl hd
  · rcases he with he | he
    · exfalso
      obtain ⟨ht, -, -⟩ := hl
      change (Record.partsEnv' Cat K cands r i).port = some t at ht
      rw [Record.partsEnv'_node he (by intro _ _ _ _ h; cases h)] at ht
      simp [nodeParts] at ht
    · exact Record.portSeat_child_mtensor hrot he hl hd

/-- **The passage of the seats from a node to its children at a record**, from the keys of the maps of rotated forms
(`hrot`), the construction entries of the nodes whose parts are a disc alone (`hbody`), the shape of the targets
(`hshape`), the valid discs of the nodes (`hv`), the entries of the children of the closings and the rotations (`hLc`,
`hLr`), the places of the cups placed in a front (`hpl`), and the seats of the constructions of the children of a
juxtaposition and of a tensor of maps at a seat of the construction of the node (`hbd`). -/
theorem Record.seatStepsRun (hrot : RotDiscLeavesOK' Cat K cands r rotD)
    (hbody : ∀ i o Δ, Record.partsEnv' Cat K cands r i = discParts Δ →
      (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).2.1 =
        prefL [Step.tens_l] (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).1)
    (hshape : ExprsTgtShape r.exprs)
    (hv : ∀ (i : ℕ) (Δ : Disc Letter (Section14Composite.Piece P)), (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ → Δ.Valid (𝐊))
    (hLc : ∀ (i o a n p : ℕ), r.exprs[i]? = some (.close a n p) →
      (∃ Δ, (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ) → ∀ e ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext a
        (Record.childOff Cat K r i [Step.compL] o)).1,
      ([Step.compL] ++ e.1, e.2) ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).1)
    (hLr : ∀ (i o a k : ℕ), r.exprs[i]? = some (.rotate a k) →
      (∃ Δ, (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r i).disc = some Δ) → ∀ c, (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some c →
      ∀ e ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext a
        (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1,
        (rotatePath c.1.length ++ e.1, e.2) ∈ (Record.letterEs' Cat K r (Record.discLeg Cat K r) cands ext i o).1)
    (hpl : ∀ (i p a n : ℕ), r.exprs[i]? = some (.placeCup p a n) →
      ∀ c da, (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c →
      (Record.partsAt' Cat (Record.discLeg Cat K r) cands K r a).disc = some da →
      da.Valid (𝐊) ∧ da.Placeable (𝐊) (discLetters Cat r.program c.1).length ∧
        (discLetters Cat r.program c.1).length ≤ (Disc.front (𝐊) da).length ∧
        ∀ X ∈ cupBlocks Cat r.program p (Record.gapPlan Cat K r), ∀ w ∈ X, ¬ (𝐊).colour w)
    (hbd : ∀ (i o a b : ℕ), (r.exprs[i]? = some (.juxt a b) ∨ r.exprs[i]? = some (.mtensor a b)) →
      ∀ Pth Bimg Bpost σ E', 𝐋𝐛 i o Pth Bimg Bpost σ E' →
      Record.DSliceBody Cat r Δr 𝐤𝐃 𝐤𝐩 i Pth Bimg Bpost →
      𝐒𝐞 a (Record.childOff Cat K r i [Step.tens_l] o) ∧ 𝐒𝐞 b (Record.childOff Cat K r i [Step.tens_r] o)) :
    SeatStepsRun Cat K r cands ext Δr 𝐤𝐃 rotD where
  juxt i o a b he hc hs :=
    ⟨Record.seatV_child he .juxtL hc (fun h => Or.inl (Record.seat_child_two hrot (Or.inl he)
        (hbd i o a b (Or.inl he)) h).1) hs,
      Record.seatV_child he .juxtR hc (fun h => Or.inl (Record.seat_child_two hrot (Or.inl he)
        (hbd i o a b (Or.inl he)) h).2) hs⟩
  mtensor i o a b he hc hs :=
    ⟨Record.seatV_child he .mtensorL hc (fun h => Or.inl (Record.seat_child_two hrot (Or.inr he)
        (hbd i o a b (Or.inr he)) h).1) hs,
      Record.seatV_child he .mtensorR hc (fun h => Or.inl (Record.seat_child_two hrot (Or.inr he)
        (hbd i o a b (Or.inr he)) h).2) hs⟩
  apply i o m a he hc hs :=
    ⟨Record.seatV_child he .applyL hc (fun h => Or.inl (Record.seat_child_apply hbody hrot he h).1) hs,
      Record.seatV_child he .applyR hc (fun h => Or.inl (Record.seat_child_apply hbody hrot he h).2) hs⟩
  mcomp i o a b he hc hs := by
    refine ⟨Record.seatV_child he .mcompL hc (fun h => ?_) hs, Record.seatV_child he .mcompR hc (fun h => ?_) hs⟩
    · rcases Record.seat_child_mcomp hbody hrot he h with ⟨-, h1⟩ | ⟨h1, -⟩ <;> exact Or.inl h1
    · rcases Record.seat_child_mcomp hbody hrot he h with ⟨⟨Δa, t, T, -, ht, -, hz, -⟩, -⟩ | ⟨-, h2⟩
      · exact Or.inr (partsAt'_port_isIdTree Cat (Record.discLeg Cat K r) cands K r ht hz).varKinds_nil
      · exact Or.inl h2
  scalar i o c a he hc hs := Record.seatV_child he .scalar hc (fun h => Or.inl (Record.seat_child_scalar he h)) hs
  placeCup i o p a n he hc hs := by
    refine Record.seatV_child he .placeCup hc (fun h => ?_) hs
    rcases Record.seat_child_placeCup he h (hpl i p a n he) with h1 | ⟨w, hw⟩
    · exact Or.inl h1
    · exact Or.inr (partsAt'_port_isIdTree Cat (Record.discLeg Cat K r) cands K r hw rfl).varKinds_nil
  close i o a n p he hc hs :=
    Record.seatV_child he .close hc (fun h => Or.inl (Record.seat_child_close hbody hrot he h (hv i)
      (hLc i o a n p he))) hs
  rotate i o a k he hc hs :=
    Record.seatV_child he .rotate hc (fun h => Or.inl (Record.seat_child_rotate hbody hrot he h (hv i)
      (hLr i o a k he))) hs
  bend i o a k he _ _ := (Record.seat_child_bend hshape he).elim

/-- **The passage of the seats to every child at its leaf**, in the form of the children of the expansion
(`WrapChild`), from the passage at the nodes without readers of their own and at the maps of rotated forms. -/
theorem SeatStepsRun.wrapChild {kD : List PlusVarKey}
    (h : SeatStepsRun Cat K r cands ext Δr kD rotD)
    (hrotMap : ∀ (i o tR tL a k : ℕ), r.exprs[i]? = some (.rotMap tR tL a k) →
      (∃ c, r.plusAt Cat (rleg) K i = some c) →
      Record.ReaderSeatV Cat K r (Record.discLeg Cat K r) cands ext Δr kD 𝐤𝐩 i o →
      Record.ReaderSeatV Cat K r (Record.discLeg Cat K r) cands ext Δr kD 𝐤𝐩 a
        (Record.childOff Cat K r i [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)) :
    ∀ (i o a : ℕ) (E : ENode) (p : List Step), WrapChild E a p → r.exprs[i]? = some E →
      (∃ c, r.plusAt Cat (rleg) K i = some c) →
      Record.ReaderSeatV Cat K r (Record.discLeg Cat K r) cands ext Δr kD 𝐤𝐩 i o →
      Record.ReaderSeatV Cat K r (Record.discLeg Cat K r) cands ext Δr kD 𝐤𝐩 a (Record.childOff Cat K r i p o) := by
  intro i o a E p hch he hc hs
  cases hch with
  | juxtL => exact (h.juxt i o _ _ he hc hs).1
  | juxtR => exact (h.juxt i o _ _ he hc hs).2
  | mtensorL => exact (h.mtensor i o _ _ he hc hs).1
  | mtensorR => exact (h.mtensor i o _ _ he hc hs).2
  | mcompL => exact (h.mcomp i o _ _ he hc hs).1
  | mcompR => exact (h.mcomp i o _ _ he hc hs).2
  | applyL => exact (h.apply i o _ _ he hc hs).1
  | applyR => exact (h.apply i o _ _ he hc hs).2
  | placeCup => exact h.placeCup i o _ _ _ he hc hs
  | rotate => exact h.rotate i o _ _ he hc hs
  | close => exact h.close i o _ _ _ he hc hs
  | scalar => exact h.scalar i o _ _ he hc hs
  | bend => exact h.bend i o _ _ he hc hs
  | rotMap => exact hrotMap i o _ _ _ _ he hc hs

end SymPlGH.Paper.Section14Record
