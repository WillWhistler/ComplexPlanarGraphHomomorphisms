module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarSeat
public import SymPlGH.Paper.Section14PlusDiscNodeStepAt
public import SymPlGH.Paper.Section14PlusDiscNodeChildExact
public import SymPlGH.Paper.Section14PlusDiscNodeChildBend
public import SymPlGH.Paper.Section14PlusDiscC1Body
public import SymPlGH.Paper.Section14PlusDiscNodeTyping
public import SymPlGH.Paper.Section14PlusDiscNodeStepScalar
public import SymPlGH.Paper.Section14PlusDiscCloseDec
public import SymPlGH.Paper.Section14PlusDiscPlaceCupChild
public import SymPlGH.Paper.Section14PlusDiscRotateDec
public import SymPlGH.Paper.Section14PlusDiscCupImgListed

/-!
# The matching of the steps of `D⁺` in the disc of the root, node by node (Section 14.10, Lemma 14.47)

The matching of the steps of `D⁺` in the written-out disc of the root (`LetterStepSimOnS`) follows from the invariants
of the nodes (`Record.NodeInv`), obtained by a strong induction over the nodes standing in `D⁺` along a set of seats
(`Record.letterStepSimOnS_of_seatedKinds`). Here the steps of the kinds of nodes are given at the concrete letter
entries of the maps of rotated forms, the rotations, the closings and the detached trees:

* `Record.childInv_seated`: the invariant of a direct child from the invariants of the earlier seated nodes, when the
  seats pass to the direct children;
* `Record.hconv_of_parts`: a construction (C1) of a node without parts or whose parts are a disc alone is that disc;
* `Record.seatStep_scalar`, `Record.seatStep_apply`: the steps of a scalar times a node and of an application;
* `Record.letterStepSimOnS_root`: the matching at the root from the steps of the other kinds.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
/-- The letter entries of the maps of rotated forms, the rotations, the closings and the detached trees. -/
local notation "𝐞" => Record.rotExtLetterEs Cat K r leg cands (rotSidesEntries Cat r.program)
  (Record.rotateLetterEs Cat K r) (Record.closeLetterEs Cat K r) (Record.detachedLetterEs Cat K r leg cands)
local notation "𝐌" => Record.letterMapD' Cat K r leg cands 𝐞 extMap 𝐜𝐃
local notation "𝐈𝐧𝐯" => Record.NodeInv Cat K r leg cands 𝐞 extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr

variable {seat : ℕ → ℕ → Prop}

/-- The invariants of the earlier seated nodes standing in `D⁺`. -/
local notation "𝐏𝐫𝐞" i => ∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → seat a o' → 𝐈𝐧𝐯 a o'

/-- **The invariant of a direct child**, from the invariants of the earlier seated nodes, when the seat of a node passes
to its direct children at their leaves. -/
theorem Record.childInv_seated
    (hseatC : ∀ i o E a p, WrapNodeAt Cat K r i o → r.exprs[i]? = some E → WrapChild E a p → seat i o →
      seat a (Record.childOff Cat K r i p o))
    {i o a : ℕ} {E : ENode} {p : List Step} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some E)
    (hch : WrapChild E a p) (ih : 𝐏𝐫𝐞 i) (hs : seat i o) : 𝐈𝐧𝐯 a (Record.childOff Cat K r i p o) := by
  obtain ⟨ha, hwa⟩ := Record.childAt Cat K r hw he hch
  exact ih a ha _ hwa (hseatC i o E a p hw he hch hs)

/-- **The construction (C1) of a node without parts, or whose parts are a disc alone, is that disc** at its place. -/
theorem Record.hconv_of_parts {i o : ℕ}
    (hP : Record.partsAt' Cat leg cands K r i = ⟨none, none, none⟩ ∨
      ∃ Δ, Record.partsAt' Cat leg cands K r i = discParts Δ) :
    ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands 𝐞 Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands 𝐞 Δr i o (Pth ++ [Step.tens_l]) F σ E'' := by
  rcases hP with h0 | ⟨Δ, hΔ⟩
  · intro _ _ _ _ _ hl
    obtain ⟨b, hb, -⟩ := hl
    rw [h0] at hb; cases hb
  · exact Record.hconv_discParts hΔ (Record.letterEs'_body_c1 Cat K r leg cands i o Δ hΔ)

/-- **The step of a scalar times a node**: its invariant is that of the node. -/
theorem Record.seatStep_scalar
    (hseatC : ∀ i o E a p, WrapNodeAt Cat K r i o → r.exprs[i]? = some E → WrapChild E a p → seat i o →
      seat a (Record.childOff Cat K r i p o)) :
    ∀ i o c a, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.scalar c a) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o := by
  intro i o c a hw he ih hs
  have ha := (Record.childAt Cat K r hw he WrapChild.scalar).1
  have hI := Record.childInv_seated hseatC hw he WrapChild.scalar ih hs
  exact ⟨Record.nodeInvDisc_scalar he ha hI.1, Record.nodeInvBody_scalar he ha hI.2.1,
    Record.nodeInvPort_scalar he ha hI.2.2⟩

/-- **The step of an application** `.apply m a`: its parts are a disc alone (the local tensor in the port of `a`
followed by the construction (C1) of `m`), or none. -/
theorem Record.seatStep_apply
    (hseatC : ∀ i o E a p, WrapNodeAt Cat K r i o → r.exprs[i]? = some E → WrapChild E a p → seat i o →
      seat a (Record.childOff Cat K r i p o))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands) :
    ∀ i o m a, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.apply m a) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o := by
  intro i o m a hw he ih hs
  have hxc := Record.xAt_apply hw he
  have hIa := Record.childInv_seated hseatC hw he WrapChild.applyL ih hs
  have hIm := Record.childInv_seated hseatC hw he WrapChild.applyR ih hs
  have hwm := (Record.childAt Cat K r hw he WrapChild.applyR).2
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hP := Record.partsAt'_apply (Cat := Cat) (leg := leg) (cands := cands) (K := K) he
  rcases compParts_cases (Cat := Cat) (r := r) (Record.envParts' Cat leg cands K r i a)
    (Record.envParts' Cat leg cands K r i m) with h0 | ⟨l, b, -, -, hd⟩
  · exact Record.nodeInv_of_none (hP.trans h0)
  · refine Record.nodeInv_of_discParts (hP.trans hd) hact (blank_emptyId Cat r.program T)
      (Record.hconv_of_parts (Or.inr ⟨_, hP.trans hd⟩)) ?_
    refine Record.nodeInvDisc_comp_at (code := code) hxc hact hone hσ hvR hdR ?_ hIa.2.2 hIm.2.1
    intro Pth F σ E' hl
    obtain ⟨l', b', G, Wp, s, σG, B, Eb, -, hb', h1, h2, h3, -, -, h6, h7⟩ :=
      Record.dLink_child_apply_exact he hl
    refine ⟨G, Wp, s, σG, l', B, Eb, h1, h2, fun k hk => h3 k ?_, h6, h7⟩
    obtain ⟨c, hc, -⟩ := hwm
    have hlen := (Record.nodeLetters_body HD hnc hrot hS (by have := hxc.2.1; omega : m < r.exprs.length) hc hb').2.2
    rw [hxc.2.2] at hk
    simp only [runTgt] at hk
    rwa [hlen] at hk

/-- **A construction (C1) of a node that is its disc alone is that disc** at its place under `[tens_l]`: where every
construction of the node is its disc followed by nothing, and the construction entries of the node are its disc
entries under `[tens_l]`. -/
theorem Record.hconv_of_body {i o : ℕ}
    (hb : ∀ bd, (Record.partsAt' Cat leg cands K r i).body = some bd →
      ∃ Δ, bd = .disc Δ .nil ∧ (Record.partsAt' Cat leg cands K r i).disc = some Δ)
    (hE : (Record.letterEs' Cat K r leg cands 𝐞 i o).2.1 =
      prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands 𝐞 i o).1) :
    ∀ Pth Bimg Bpost σ E', Record.DLinkBody Cat K r leg cands 𝐞 Δr i o Pth Bimg Bpost σ E' →
      ∃ (F : Disc Letter (Section14Composite.Piece P)) (E'' : List LetterEntry), Bimg = .disc F .nil ∧
        Record.DLinkDisc Cat K r leg cands 𝐞 Δr i o (Pth ++ [Step.tens_l]) F σ E'' := by
  intro Pth Bimg Bpost σ E' hlink
  obtain ⟨b, hbd, ⟨Pd, q, lam, Bpre, hfam, rfl⟩, hh, hroot⟩ := hlink
  obtain ⟨Δ, rfl, hΔ⟩ := hb b hbd
  rw [hE] at hh
  obtain ⟨F, Ed', rfl, hF, rfl⟩ := BodyInsE.single rfl rfl hh
  refine ⟨F, Ed', rfl, Δ, hΔ, ?_, hF, fun e he => ?_⟩
  · have hB := famDiscAtB_append_discT F Bpost Bpre
    have hBp : Bpre.append ((Body.disc F .nil).append Bpost) = Bpre.append (.disc F Bpost) := by
      simp [Body.append]
    rw [hBp] at hfam
    cases lam with
    | none =>
        have := FamDiscAt.trans' hfam (.body hB)
        simpa [List.append_assoc] using this
    | some l =>
        have := FamDiscAt.trans' hfam (.bodyL hB)
        simpa [List.append_assoc] using this
  · obtain ⟨e0, he0, k1, k2, k3⟩ := hroot ([Step.tens_l] ++ e.1, e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)
    exact ⟨e0, he0, by rw [k1]; simp, k2, k3⟩

/-- The construction entries of a cup placed in a front are its disc entries under `[tens_l]`. -/
theorem Record.letterEs'_placeCup_body {i o p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n)) :
    (Record.letterEs' Cat K r leg cands 𝐞 i o).2.1 =
      prefL [Step.tens_l] (Record.letterEs' Cat K r leg cands 𝐞 i o).1 := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
  simp only [he']

/-- The construction (C1) of a cup placed in a front is its disc followed by nothing. -/
theorem Record.partsAt'_placeCup_body {i p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n)) :
    ∀ bd, (Record.partsAt' Cat leg cands K r i).body = some bd →
      ∃ Δ, bd = .disc Δ .nil ∧ (Record.partsAt' Cat leg cands K r i).disc = some Δ := by
  intro bd hbd
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [partsAt'_eq_env Cat leg cands K r i hi, he',
    nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)] at hbd ⊢
  simp only [nodeParts] at hbd ⊢
  split at hbd
  · simp only [Option.map_eq_some_iff] at hbd
    obtain ⟨da, hda, rfl⟩ := hbd
    exact ⟨_, rfl, by simp [hda]⟩
  · cases hbd

/-- **The step of a cup placed in a front**: from the invariant of its node at the same disc, the letters of the
identities beside the cup and of the cup read at the target of the disc (`hchild`), and the invariant of its local
tensor in its port (`hport`). -/
theorem Record.seatStep_placeCup
    (hseatC : ∀ i o E a p, WrapNodeAt Cat K r i o → r.exprs[i]? = some E → WrapChild E a p → seat i o →
      seat a (Record.childOff Cat K r i p o))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hchild : ∀ i o p a n, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.placeCup p a n) →
      ∀ (g : CExpr P.R.signature), Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) g →
      𝐎 (Record.xAt Cat K r a) = 𝐎 g ∧
      ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands 𝐞 Δr i o Pth F σ E' →
      ∃ σa Ea, Record.DLinkDisc Cat K r leg cands 𝐞 Δr a o Pth F σa Ea ∧
        (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runSrc (𝐖) g (o + leafCount (Record.xAt Cat K r a)))[k]? = some x →
          U x.1 → ∃ z, ((runTgt (𝐖) (flatten Cat r.program (F.term 𝐊)) (compressedBase (𝐜𝐃) Pth 0))[σa k]?).map
            Prod.fst = some z ∧
            WireMove T code act 𝐈 𝐎 P.X (𝐖) passes 1 (𝐜𝐃) yD z (𝐌 x.1) 1) ∧
        (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt (𝐖) g (o + leafCount (Record.xAt Cat K r a)))[k]? = some x →
          U x.1 → ∃ z, ((runTgt (𝐖) (flatten Cat r.program (F.term 𝐊)) (compressedBase (𝐜𝐃) Pth 0))[σ k]?).map
            Prod.fst = some z ∧
            WireMove T code act 𝐈 𝐎 P.X (𝐖) passes 1 (𝐜𝐃) yD (𝐌 x.1) z 1))
    (hport : ∀ i o p a n, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.placeCup p a n) →
      Record.NodeInvPort Cat K r leg cands 𝐞 extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o) :
    ∀ i o p a n, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.placeCup p a n) → (𝐏𝐫𝐞 i) → seat i o →
      𝐈𝐧𝐯 i o := by
  intro i o p a n hw he ih hs
  obtain ⟨ha, c, -, hx⟩ := Record.xAt_placeCup hw he
  have hoL : Record.childOff Cat K r i [Step.compL] o = o := by
    simp [Record.childOff, hx, compressedBase]
  have hIa := Record.childInv_seated hseatC hw he WrapChild.placeCup ih hs
  obtain ⟨hout, hch⟩ := hchild i o p a n hw he _ hx
  have hi₁ := IsIdTree.idPorts Cat r.program (Cat.ports r.program c.1)
  have hi₂ := IsIdTree.idPorts Cat r.program (Cat.ports r.program c.2)
  have hdisc := Record.nodeInvDisc_absorb ⟨ha, hx⟩ hact hone hout
    (by simp [OccFree, occFree_idPorts]) (by simp [compPairs, hi₁.compPairs_nil, hi₂.compPairs_nil])
    (fun e he => by
      simp only [leavesFrom, List.mem_append, List.mem_singleton] at he
      rcases he with he | he | he
      · exact hi₁.leaves _ e he
      · subst he; simp
      · exact hi₂.leaves _ e he) hch (hoL ▸ hIa.1)
  exact ⟨hdisc, Record.nodeInvBody_of_disc hact (blank_emptyId Cat r.program T)
    (Record.hconv_of_body (Record.partsAt'_placeCup_body he) (Record.letterEs'_placeCup_body he)) hdisc,
    hport i o p a n hw he⟩

/-- A cup placed in a front whose node has no disc has no disc. -/
theorem Record.partsAt'_placeCup_none {i p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n)) (ha : a < i)
    (hda : (Record.partsAt' Cat leg cands K r a).disc = none) : (Record.partsAt' Cat leg cands K r i).disc = none := by
  have hA : (Record.envParts' Cat leg cands K r i a).disc = none := by
    simpa [Record.envParts', ha] using hda
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [partsAt'_eq_env Cat leg cands K r i hi, he',
    nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
  simp only [nodeParts]
  split <;> simp [hA]

/-- **The step of a cup placed in a front** at the disc of the root: the letters of the identities and the cup after
its node read at the target of the disc (`Record.placeCup_child`), the output permutation of its node
(`Record.placeCup_out`), and the invariant of its local tensor in its port (`hport`). -/
theorem Record.seatStep_placeCup'
    (hseatC : ∀ i o E a p, WrapNodeAt Cat K r i o → r.exprs[i]? = some E → WrapChild E a p → seat i o →
      seat a (Record.childOff Cat K r i p o))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (hAS : Section14Composite.AtomShapes Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : (Record.letterEs' Cat K r leg cands 𝐞 r.rootNode 0).1.Pairwise (CoverApart extCov))
    (hpp : ∀ i p a n : ℕ, r.exprs[i]? = some (.placeCup p a n) → p < r.program.length)
    (hpl : ∀ i p a n : ℕ, r.exprs[i]? = some (.placeCup p a n) → ∀ c da,
      (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c →
      (Record.partsAt' Cat leg cands K r a).disc = some da →
      da.Valid (𝐊) ∧ da.Placeable (𝐊) (discLetters Cat r.program c.1).length ∧
        (discLetters Cat r.program c.1).length ≤ (Disc.front (𝐊) da).length ∧
        ∀ Y ∈ cupBlocks Cat r.program p (Record.gapPlan Cat K r), ∀ w ∈ Y, ¬ (𝐊).colour w)
    (hlen : ∀ i p a n : ℕ, r.exprs[i]? = some (.placeCup p a n) →
      (portWordAt (𝐖) (Cat.flatAddr r.program p, false)).length =
        (cupBlocks Cat r.program p (Record.gapPlan Cat K r)).flatten.length)
    (hport : ∀ i o p a n, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.placeCup p a n) →
      Record.NodeInvPort Cat K r leg cands 𝐞 extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o) :
    ∀ i o p a n, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.placeCup p a n) → (𝐏𝐫𝐞 i) → seat i o →
      𝐈𝐧𝐯 i o := by
  intro i o p a n hw he ih hs
  obtain ⟨ha, c, hc, hx⟩ := Record.xAt_placeCup hw he
  rcases hda : (Record.partsAt' Cat leg cands K r a).disc with _ | da
  · have hn := Record.partsAt'_placeCup_none (Cat := Cat) (leg := leg) (cands := cands) he ha hda
    refine ⟨?_, ?_, hport i o p a n hw he⟩
    · intro _ _ _ _ _ _ _ _ hl
      obtain ⟨Δ, hΔ, -⟩ := hl
      rw [hn] at hΔ; cases hΔ
    · intro _ _ _ _ _ _ _ _ _ hl
      obtain ⟨b, hb, -⟩ := hl
      obtain ⟨Δ, -, hΔ⟩ := Record.partsAt'_placeCup_body he b hb
      rw [hn] at hΔ; cases hΔ
  · obtain ⟨hva, hpa, hna, hX⟩ := hpl i p a n he c da hc hda
    have hout := Record.placeCup_out (T := T) HD hnc hrot hS hσ hw he hc hx hda hva hpa hna hX
    have hch := Record.placeCup_child (T := T) (act := act) (code := code) (passes := passes) (U := U) (yD := yD) HD hnc hrot hS hw he
      (hpp i p a n he) hext hap hact hvR hdR hAS (hpl i p a n he) (hlen i p a n he) hc hx
    have hoL : Record.childOff Cat K r i [Step.compL] o = o := by
      simp [Record.childOff, hx, compressedBase]
    have hIa := Record.childInv_seated hseatC hw he WrapChild.placeCup ih hs
    have hi₁ := IsIdTree.idPorts Cat r.program (Cat.ports r.program c.1)
    have hi₂ := IsIdTree.idPorts Cat r.program (Cat.ports r.program c.2)
    have hdisc := Record.nodeInvDisc_absorb ⟨ha, hx⟩ hact hone hout
      (by simp [OccFree, occFree_idPorts]) (by simp [compPairs, hi₁.compPairs_nil, hi₂.compPairs_nil])
      (fun e he => by
        simp only [leavesFrom, List.mem_append, List.mem_singleton] at he
        rcases he with he | he | he
        · exact hi₁.leaves _ e he
        · subst he; simp
        · exact hi₂.leaves _ e he) hch (hoL ▸ hIa.1)
    exact ⟨hdisc, Record.nodeInvBody_of_disc hact (blank_emptyId Cat r.program T)
      (Record.hconv_of_body (Record.partsAt'_placeCup_body he) (Record.letterEs'_placeCup_body he)) hdisc,
      hport i o p a n hw he⟩

/-- **The parts and the disc entries of a composite of maps** `.mcomp a b`: the disc of `a` kept, the identities of
`b` read at the target of the disc; or the composite of the local tensor in the port of `a` with the construction
(C1) of `b`. -/
theorem Record.mcomp_cases {i o a b : ℕ} (he : r.exprs[i]? = some (.mcomp a b)) (ha : a < i) (hb : b < i) :
    (∃ Δ t, (Record.partsAt' Cat leg cands K r a).disc = some Δ ∧
      (Record.envParts' Cat leg cands K r i b).port = some t ∧ t.atoms = 0 ∧
      Record.partsAt' Cat leg cands K r i = discParts Δ ∧
      (Record.letterEs' Cat K r leg cands 𝐞 i o).1 =
        partL [] (Record.childOff Cat K r i [Step.compR] o)
          (.front (idTreeLens (𝐖) (Record.xAt Cat K r b)) 0 0 none) ::
          (Record.letterEs' Cat K r leg cands 𝐞 a (Record.childOff Cat K r i [Step.compL] o)).1) ∨
    (Record.partsAt' Cat leg cands K r i =
        compParts Cat r.program (Record.envParts' Cat leg cands K r i a) (Record.envParts' Cat leg cands K r i b) ∧
      (Record.letterEs' Cat K r leg cands 𝐞 i o).1 =
        innerL [Step.compL] (Record.letterEs' Cat K r leg cands 𝐞 a (Record.childOff Cat K r i [Step.compL] o)).2.2 ++
          prefL [Step.compR] (Record.letterEs' Cat K r leg cands 𝐞 b (Record.childOff Cat K r i [Step.compR] o)).2.1) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rcases hA : (Record.envParts' Cat leg cands K r i a).disc with _ | Δ <;>
    rcases hB : (Record.envParts' Cat leg cands K r i b).port with _ | t <;>
    rcases hT : (r.exprLegs K b).map Prod.snd with _ | T
  all_goals try
    (right
     constructor
     · rw [partsAt'_eq_env Cat leg cands K r i hi, he',
         nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
       simp [nodeParts, regroupParts, hA, hB, hT]
     · conv_lhs => rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
       simp [he', hA, hB, hT, ha, hb])
  by_cases hc : t.atoms = 0 ∧ GapsOK Cat r.program Δ T
  · left
    refine ⟨Δ, t, by simpa [Record.envParts', ha] using hA, rfl, hc.1, ?_, ?_⟩
    · rw [partsAt'_eq_env Cat leg cands K r i hi, he',
        nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp [nodeParts, regroupParts, hA, hB, hT, hc]
    · conv_lhs => rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
      simp only [he', hA, hB, hT, ha, hc, dite_true, and_self, ↓reduceIte, List.cons.injEq, and_true]
      unfold idTreeLens
      congr 3
      funext e
      rcases e with ⟨o', c⟩
      cases c <;> rfl
  · right
    constructor
    · rw [partsAt'_eq_env Cat leg cands K r i hi, he',
        nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
      simp [nodeParts, regroupParts, hA, hB, hT, hc]
    · conv_lhs => rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
      simp [he', hA, hB, hT, ha, hb, hc]

/-- **The step of a composite of maps** `.mcomp a b`: where the disc of `a` is kept, the identities of `b` are read at
the target of the disc through the entry of the target of the disc; otherwise as for an application. -/
theorem Record.seatStep_mcomp
    (hseatC : ∀ i o E a p, WrapNodeAt Cat K r i o → r.exprs[i]? = some E → WrapChild E a p → seat i o →
      seat a (Record.childOff Cat K r i p o))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : (Record.letterEs' Cat K r leg cands 𝐞 r.rootNode 0).1.Pairwise (CoverApart extCov)) :
    ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.mcomp a b) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o := by
  intro i o a b hw he ih hs
  obtain ⟨ha, hb, hx⟩ := Record.xAt_mcomp hw he
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hIa := Record.childInv_seated hseatC hw he WrapChild.mcompL ih hs
  have hIb := Record.childInv_seated hseatC hw he WrapChild.mcompR ih hs
  have hwa := (Record.childAt Cat K r hw he WrapChild.mcompL).2
  have hwb := (Record.childAt Cat K r hw he WrapChild.mcompR).2
  rcases Record.mcomp_cases (o := o) he ha hb with ⟨Δ, t, hΔa, hB, hz, hP, hL⟩ | ⟨hP, hL⟩
  · -- the disc of `a` kept
    have hg : IsIdTree (Record.xAt Cat K r b) := envParts'_port_isIdTree Cat leg cands K r hB hz
    have hoL : Record.childOff Cat K r i [Step.compL] o = o := by simp [Record.childOff, hx, compressedBase]
    have hoR : Record.childOff Cat K r i [Step.compR] o = o + leafCount (Record.xAt Cat K r a) := by
      simp [Record.childOff, hx, compressedBase]
    have hΔi : (Record.partsAt' Cat leg cands K r i).disc = some Δ := by rw [hP]; rfl
    obtain ⟨ci, hci, -⟩ := hw
    obtain ⟨ca, hca, -⟩ := hwa
    have loi := Record.nodeLetters_disc HD hnc hrot hS hi hci hΔi
    have loa := Record.nodeLetters_disc HD hnc hrot hS (ha.trans hi) hca hΔa
    have hout : 𝐎 (Record.xAt Cat K r a) = 𝐎 (Record.xAt Cat K r b) := by
      simp only [outPC]; rw [loa.2.1, ← loi.2.1, hx]; rfl
    have hmemF : (([] : List Step), ([] : Word), ([] : List Step), o + leafCount (Record.xAt Cat K r a),
        LetterPart.front (idTreeLens (𝐖) (Record.xAt Cat K r b)) 0 0 none) ∈
        (Record.letterEs' Cat K r leg cands 𝐞 i o).1 := by
      rw [hL, hoR]; exact List.mem_cons_self ..
    have hlenT := loi.2.2 o
    rw [hx] at hlenT
    simp only [runTgt] at hlenT
    have hch : ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands 𝐞 Δr i o Pth F σ E' →
        ∃ σa Ea, Record.DLinkDisc Cat K r leg cands 𝐞 Δr a o Pth F σa Ea ∧
          (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool),
            (runSrc (𝐖) (Record.xAt Cat K r b) (o + leafCount (Record.xAt Cat K r a)))[k]? = some x →
            U x.1 → ∃ z, ((runTgt (𝐖) (flatten Cat r.program (F.term 𝐊)) (compressedBase (𝐜𝐃) Pth 0))[σa k]?).map
              Prod.fst = some z ∧ WireMove T code act 𝐈 𝐎 P.X (𝐖) passes 1 (𝐜𝐃) yD z (𝐌 x.1) 1) ∧
          (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool),
            (runTgt (𝐖) (Record.xAt Cat K r b) (o + leafCount (Record.xAt Cat K r a)))[k]? = some x →
            U x.1 → ∃ z, ((runTgt (𝐖) (flatten Cat r.program (F.term 𝐊)) (compressedBase (𝐜𝐃) Pth 0))[σ k]?).map
              Prod.fst = some z ∧ WireMove T code act 𝐈 𝐎 P.X (𝐖) passes 1 (𝐜𝐃) yD (𝐌 x.1) z 1) := by
      intro Pth F σ E' hlink
      obtain ⟨Δi, hΔi', hF, hh, hroot⟩ := hlink
      rw [hΔi] at hΔi'; cases hΔi'
      obtain ⟨E0, h2, hsE⟩ := DiscInsE.sub
        (E0 := (Record.letterEs' Cat K r leg cands 𝐞 a (Record.childOff Cat K r i [Step.compL] o)).1)
        (fun e he => by rw [hL]; exact List.mem_cons_of_mem _ he) hh
      rw [hoL] at h2
      refine ⟨σ, E0, ⟨Δ, hΔa, hF, h2, fun e he => hroot e (hsE e he)⟩, ?_, ?_⟩
      · intro k x hk _
        obtain ⟨h1, h2'⟩ := hg.identsLetter_src hk
        have hkl := (List.getElem?_eq_some_iff.mp hk).1
        rw [hg.ends] at hkl
        have hr := letterMapD'_front_ins (g := extMap) hext hap hvR hdR hF hh hroot hmemF h1 h2'
          (by simp [winOK]) (by omega)
        exact ⟨𝐌 x.1, by simpa using hr, ⟨[], rfl, rfl⟩⟩
      · intro k x hk _
        obtain ⟨h1, h2'⟩ := hg.identsLetter_tgt hk
        have hkl := (List.getElem?_eq_some_iff.mp hk).1
        have hr := letterMapD'_front_ins (g := extMap) hext hap hvR hdR hF hh hroot hmemF h1 h2'
          (by simp [winOK]) (by omega)
        exact ⟨𝐌 x.1, by simpa using hr, ⟨[], rfl, rfl⟩⟩
    rw [hoL] at hIa
    exact Record.nodeInv_of_discParts hP hact (blank_emptyId Cat r.program T)
      (Record.hconv_of_parts (Or.inr ⟨Δ, hP⟩))
      (Record.nodeInvDisc_absorb ⟨ha, hx⟩ hact hone hout hg.occFree (hg.compPairs_nil _ _) (hg.leaves _) hch hIa.1)
  · -- a composite
    rcases compParts_cases (Cat := Cat) (r := r) (Record.envParts' Cat leg cands K r i a)
      (Record.envParts' Cat leg cands K r i b) with h0 | ⟨l, bb, hl, hbb, hd⟩
    · exact Record.nodeInv_of_none (hP.trans h0)
    · have hl' : (Record.partsAt' Cat leg cands K r a).port = some l := by simpa [Record.envParts', ha] using hl
      have hbb' : (Record.partsAt' Cat leg cands K r b).body = some bb := by
        simpa [Record.envParts', hb] using hbb
      have hΔi : (Record.partsAt' Cat leg cands K r i).disc = some (.local (l.src 𝐊) (some l) bb) := by
        rw [hP, hd]; rfl
      refine Record.nodeInv_of_discParts (hP.trans hd) hact (blank_emptyId Cat r.program T)
        (Record.hconv_of_parts (Or.inr ⟨_, hP.trans hd⟩)) ?_
      refine Record.nodeInvDisc_comp_at (code := code) ⟨ha, hb, hx⟩ hact hone hσ hvR hdR ?_ hIa.2.2 hIb.2.1
      intro Pth F σ E' hlink
      obtain ⟨G, Wp, s, σG, B, Eb, h1, h2, h3, -, -, h6, h7⟩ := Record.dLink_comp_exact hl' hbb' hΔi hL hlink
      refine ⟨G, Wp, s, σG, l, B, Eb, h1, h2, fun k hk => h3 k ?_, h6, h7⟩
      obtain ⟨cb, hcb, -⟩ := hwb
      have hlen := (Record.nodeLetters_body HD hnc hrot hS (hb.trans hi) hcb hbb').2.2
      rw [hx] at hk
      simp only [runTgt] at hk
      rwa [hlen] at hk

/-- **The expansion of a rotation** `.rotate a k`: the cups of the dual ports of the first part of the split, the
identities of the dual ports beside the expansion of the node and the identities of the ports, and the caps of the
ports beside the identities of the rest. -/
theorem Record.xAt_rotate_c {i o a k : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.rotate a k)) :
    a < i ∧ ∃ c₁ c₂ : List Item, (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some (c₁, c₂) ∧
      Record.xAt Cat K r i = .comp (Cat.cupPorts r.program (dualPorts (Cat.ports r.program c₁)))
        (.comp (.tensor (Cat.idPorts r.program (dualPorts (Cat.ports r.program c₁)))
            (.tensor (Record.xAt Cat K r a) (Cat.idPorts r.program (Cat.ports r.program c₁))))
          (.tensor (Cat.capPorts r.program (Cat.ports r.program c₁))
            (Cat.idPorts r.program (Cat.ports r.program c₂ ++ Cat.ports r.program c₁)))) := by
  obtain ⟨c0, hc, -⟩ := hw
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hc' := hc
  rw [plusAt_eq _ _ _ _ _ hi, he'] at hc'
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
  obtain ⟨x, hx, la, hla, ⟨c₁, c₂⟩, hsp, rfl⟩ := hc'
  by_cases ha : a < i
  · simp only [ha, ↓reduceIte] at hx
    refine ⟨ha, c₁, c₂, by simp [hla, hsp], ?_⟩
    simp [Record.xAt, hc, hx]
  · simp only [ha, ↓reduceIte] at hx; cases hx

/-- **The step of a rotation** `.rotate a k`: its parts are a disc alone (the pairing of the wraps of the disc of its
node), or none; the disc from the invariant of the disc of its node (`Record.nodeInvDisc_rotateVal`). -/
theorem Record.seatStep_rotate
    (hseatC : ∀ i o E a p, WrapNodeAt Cat K r i o → r.exprs[i]? = some E → WrapChild E a p → seat i o →
      seat a (Record.childOff Cat K r i p o))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : (Record.letterEs' Cat K r leg cands 𝐞 r.rootNode 0).1.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v)) :
    ∀ i o a k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.rotate a k) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o := by
  intro i o a k hw he ih hs
  obtain ⟨ha, c₁, c₂, hc, hx⟩ := Record.xAt_rotate_c hw he
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hoff : Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o =
      o + leafCount (Cat.cupPorts r.program (dualPorts (Cat.ports r.program c₁))) +
        leafCount (Cat.idPorts r.program (dualPorts (Cat.ports r.program c₁))) := by
    simp [Record.childOff, hx, compressedBase]
  have hIa := Record.childInv_seated hseatC hw he WrapChild.rotate ih hs
  rw [hoff] at hIa
  have hdisc := Record.nodeInvDisc_rotateVal (ext := 𝐞) he hc hx
    (fun o sub => Record.rotExtLetterEs_rotate Cat K r leg cands _ _ he o sub)
    (fun Δ hΔ => ((Record.partsAt'_letters HD hnc hrot hS hi).1 Δ hΔ).1) hvR hdR hext hap hg hact hone hσ
    (fun C hC hb => cupImg_blank_len code hact hone hσ hC hb)
    (blank_emptyId Cat r.program T) HD hnc hrot hS hIa.1
  have hP := Record.partsAt'_rotate Cat K r leg cands he
  rw [hc] at hP
  rcases hda : (Record.envParts' Cat leg cands K r i a).disc with _ | da
  · rw [hda] at hP
    exact Record.nodeInv_of_none hP
  · rw [hda] at hP
    exact Record.nodeInv_of_discParts hP hact (blank_emptyId Cat r.program T)
      (Record.hconv_of_parts (Or.inr ⟨_, hP⟩)) hdisc

/-- **The expansion of a closing** `.close a n p`: the expansion of its node followed by the cap of the string of `p`
between the identities of the ports of the two outer parts of the split of the items. -/
theorem Record.xAt_close_cd {i o a n p : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.close a n p)) :
    a < i ∧ ∃ cd : (List Item × List Item) × (List Item × List Item),
      ((r.exprLegs K a).bind fun la => (splitItems r.program n la.2).bind fun c =>
        (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = some cd ∧
      Record.xAt Cat K r i = .comp (Record.xAt Cat K r a)
        (.tensor (Cat.idPorts r.program (Cat.ports r.program cd.1.1))
          (.tensor (.cap (Cat.flatAddr r.program p, true)) (Cat.idPorts r.program (Cat.ports r.program cd.2.2)))) := by
  obtain ⟨c0, hc, -⟩ := hw
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hc' := hc
  rw [plusAt_eq _ _ _ _ _ hi, he'] at hc'
  simp only [PlusCatalogue.nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc'
  obtain ⟨x, hx, la, hla, c, hsp, dd, hdd, rfl⟩ := hc'
  by_cases ha : a < i
  · simp only [ha, ↓reduceIte] at hx
    refine ⟨ha, (c, dd), by simp [hla, hsp, hdd], ?_⟩
    simp [Record.xAt, hc, hx]
  · simp only [ha, ↓reduceIte] at hx; cases hx

/-- **The step of a closing** `.close a n p`: its parts are a disc alone (the pairing of the disc of its node), or
none; the disc from the invariant of the disc of its node (`Record.nodeInvDisc_closeVal`). -/
theorem Record.seatStep_close
    (hseatC : ∀ i o E a p, WrapNodeAt Cat K r i o → r.exprs[i]? = some E → WrapChild E a p → seat i o →
      seat a (Record.childOff Cat K r i p o))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hpw : ∀ i a n p : ℕ, r.exprs[i]? = some (.close a n p) → p < r.program.length)
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : (Record.letterEs' Cat K r leg cands 𝐞 r.rootNode 0).1.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v)) :
    ∀ i o a n p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.close a n p) → (𝐏𝐫𝐞 i) → seat i o →
      𝐈𝐧𝐯 i o := by
  intro i o a n p hw he ih hs
  obtain ⟨ha, cd, hcd, hx⟩ := Record.xAt_close_cd hw he
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  have hoL : Record.childOff Cat K r i [Step.compL] o = o := by
    simp [Record.childOff, hx, compressedBase]
  have hIa := Record.childInv_seated hseatC hw he WrapChild.close ih hs
  rw [hoL] at hIa
  have hdisc := Record.nodeInvDisc_closeVal (ext := 𝐞) he (hpw i a n p he) hcd hx
    (fun o sub => Record.rotExtLetterEs_close Cat K r leg cands _ _ he o sub)
    (fun Δ hΔ => ((Record.partsAt'_letters HD hnc hrot hS hi).1 Δ hΔ).1) hvR hdR hext hap hg hact hone hσ
    (fun C hC hb => cupImg_blank_len code hact hone hσ hC hb)
    (blank_emptyId Cat r.program T) HD hnc hrot hS hIa.1
  have hP := Record.partsAt'_close Cat K r leg cands he
  rw [hcd] at hP
  rcases hda : (Record.envParts' Cat leg cands K r i a).disc with _ | da
  · rw [hda] at hP
    exact Record.nodeInv_of_none hP
  · rw [hda] at hP
    exact Record.nodeInv_of_discParts hP hact (blank_emptyId Cat r.program T)
      (Record.hconv_of_parts (Or.inr ⟨_, hP⟩)) hdisc

end SymPlGH.Paper.Section14Record
