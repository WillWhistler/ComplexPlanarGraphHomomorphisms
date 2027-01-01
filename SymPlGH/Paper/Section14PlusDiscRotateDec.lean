module

public import SymPlGH.Paper.Section14PlusDiscCloseDec
public import SymPlGH.Paper.Section14PlusDiscRotateActual
public import SymPlGH.Paper.Section14PlusDiscRotateInv
public import SymPlGH.Paper.Section14PlusDiscNodeChildRotSlot
public import SymPlGH.Paper.Section14PlusDiscFamilySyncEntry
public import SymPlGH.Paper.Section14PlusDiscFamilySyncBase
public import SymPlGH.Paper.Section14PlusDiscFamilyRotEntries
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupBounds
public import SymPlGH.Paper.Section14PlusDiscFamilyCapBounds
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupWidths
public import SymPlGH.Paper.Section14PlusDiscRotSidesPorts
public import SymPlGH.Paper.Section14PlusDiscRotSidesPieces

/-!
# The places of a rotation in the disc of the root (Section 14.10, Lemma 14.47)

At a place of the disc of a rotation in the disc of the root (`Record.DLinkDisc`), its disc after the cups placed later
is, inside the cups placed at the ends of its front, the pairing of the wraps of the disc of its node with cups placed in
them (`DiscInsE.inner`, `DiscInnerE.pair`); inside the wraps the disc of the node has a history of its own
(`DiscAfterE.project_sync`). The letters of the rotation are read in that pairing: the cups and the identities of the
ports at the cup letters of the wraps and the identities of the dual ports at their left identities, which keep their
places in the wraps (`DiscInnerE.edge_sync`), the caps at the cap of the pairing (`DiscInnerE.cap_entry`), the last
identities through the entries of the target of the disc (`letterMapD'_front_ins`). With the rotation simulated at the
wraps after the cups (`nodeSimS_rotateA`) this gives the step of a rotation (`Record.nodeInvDisc_rotateDisc`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program

/-- **The entries of a rotation** `.rotate a k` whose target items split into `c`: those of its ports, then those of
its node inside the wraps. -/
theorem Record.letterEs'_rotate {i o a k : ℕ} {c : List Item × List Item}
    (he : r.exprs[i]? = some (.rotate a k)) (ha : a < i)
    (hc : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some c)
    (hE : ∀ o sub, ext i o sub = Record.rotateLetterEs Cat K r i o sub) :
    (Record.letterEs' Cat K r leg cands ext i o).1 =
      rotateEntries Cat r.program c.1 c.2 (Record.childOff Cat K r i [Step.compL] o)
          (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_l] o)
          (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_r] o)
          (Record.childOff Cat K r i [Step.compR, Step.compR, Step.tens_l] o)
          (Record.childOff Cat K r i [Step.compR, Step.compR, Step.tens_r] o) ++
        prefL (rotatePath c.1.length) (Record.letterEs' Cat K r leg cands ext a
          (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o)).1 := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
  simp only [he']
  rw [hE]
  unfold Record.rotateLetterEs
  rw [he]
  dsimp only
  rw [hc]
  simp [ha]

section Step

variable {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {c₁ c₂ : List Item}

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐱" => Record.xAt Cat K r
local notation "𝐰" w:arg => wordPerm T.σ (List.map P.X.letterOf w)
local notation "𝐩𝐬" => Cat.ports r.program c₁
local notation "𝐫𝐬" => Cat.ports r.program c₂
local notation "𝐔" => Cat.cupPorts r.program (dualPorts 𝐩𝐬)
local notation "𝐐" => Cat.idPorts r.program (dualPorts 𝐩𝐬)
local notation "𝐏" => Cat.idPorts r.program 𝐩𝐬
local notation "𝐙" => CExpr.tensor (Cat.capPorts r.program 𝐩𝐬) (Cat.idPorts r.program (𝐫𝐬 ++ 𝐩𝐬))
local notation "𝐥𝐬" => rotateLens Cat r.program c₁
local notation "𝐪𝐬" => Section14Composite.leafPorts Cat r.program (Cat.pws r.program 𝐩𝐬)
local notation "𝐧" => (portLens 𝐖 𝐩𝐬).sum
local notation "𝐘" => WordNode.dualWord (discLetters Cat r.program c₁)
local notation "𝐩𝐩" => (⟨.pairing, Cat.capPorts r.program (Section14Composite.leafPorts Cat r.program (discLetters Cat r.program c₁)),
  WordNode.dualWord (discLetters Cat r.program c₁) ++ discLetters Cat r.program c₁, []⟩ : Section14Composite.Piece P)
local notation "𝐅𝐜" => flatten Cat r.program (Disc.term 𝐊 (wrapItems Cat r.program da0 c₁))

/-- **The step of a rotation from its entries.** At a rotation `.rotate a k` whose target items split into `c₁` (the
items rotated) and `c₂`, with expansion `cups_{Y^∨} ; (1_{Y^∨} ⊗ x_a ⊗ 1_Y) ; (caps_Y ⊗ 1_{c₂ Y})`: where `ext` gives
the entries of the rotation there, the disc of the rotation is valid, the entries of the root are apart and read one
letter at their own letter, the disc of the root is valid and denotes, the node has no input letters and the output
letters of the two parts of its target, and its disc the same output and a front as long as its target, the invariant
of the node gives the invariant of the rotation. -/
theorem Record.nodeInvDisc_rotateDisc {i o a k : ℕ}
    (he : r.exprs[i]? = some (.rotate a k))
    (hc : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some (c₁, c₂))
    (hx : 𝐱 i = .comp 𝐔 (.comp (.tensor 𝐐 (.tensor (𝐱 a) 𝐏)) 𝐙))
    (hE : ∀ o sub, ext i o sub = Record.rotateLetterEs Cat K r i o sub)
    (hv : ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ → Δ.Valid 𝐊)
    (hvr : Δr.Valid 𝐊) (hdr : PartsDen Cat r.program (Δr.term 𝐊))
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T P.X (𝐖) (𝐅 C) ∧ ∀ o', (runTgt (𝐖) (𝐅 C) o').length = (C.front 𝐊).length)
    (he0 : Blank T P.X (𝐖) (flatten Cat r.program (.ident [])))
    (hW : Cat.WordsListed r.program)
    (hJin : inLen 𝐖 (𝐱 a) = 0) (hj : 𝐎 (𝐱 a) = 𝐰 (Cat.pws r.program 𝐩𝐬 ++ Cat.pws r.program 𝐫𝐬))
    (hdaT : ∀ da, (Record.partsAt' Cat leg cands K r a).disc = some da →
      inLen 𝐖 (𝐅 da) = 0 ∧ 𝐎 (𝐅 da) = 𝐎 (𝐱 a) ∧ ∀ o', (runTgt 𝐖 (𝐱 a) o').length = (da.front 𝐊).length)
    (hIa : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr a
      (o + leafCount 𝐔 + leafCount 𝐐)) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o := by
  have hoCq : Record.childOff Cat K r i [Step.compL] o = o := by simp [Record.childOff, hx, compressedBase]
  have hoQ : Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_l] o = o + leafCount 𝐔 := by
    simp [Record.childOff, hx, compressedBase]
  have hoa : Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_l] o =
      o + leafCount 𝐔 + leafCount 𝐐 := by
    simp [Record.childOff, hx, compressedBase]
  have hoP : Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_r, Step.tens_r] o =
      o + leafCount 𝐔 + leafCount 𝐐 + leafCount (𝐱 a) := by
    simp [Record.childOff, hx, compressedBase]
  have hoC : Record.childOff Cat K r i [Step.compR, Step.compR, Step.tens_l] o =
      o + leafCount 𝐔 + leafCount (CExpr.tensor 𝐐 (.tensor (𝐱 a) 𝐏)) := by
    simp [Record.childOff, hx, compressedBase]
  have hoR : Record.childOff Cat K r i [Step.compR, Step.compR, Step.tens_r] o =
      o + leafCount 𝐔 + leafCount (CExpr.tensor 𝐐 (.tensor (𝐱 a) 𝐏)) + leafCount (Cat.capPorts r.program 𝐩𝐬) := by
    simp [Record.childOff, hx, compressedBase]
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have ha : a < i := by
    by_contra ha
    have hn : r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K i = none := by
      rw [plusAt_eq _ _ _ _ _ hi, he']; simp [PlusCatalogue.nodePlus, ha]
    have hx' := hx
    simp [Record.xAt, hn] at hx'
  have hEi := Record.letterEs'_rotate (leg := leg) (cands := cands) he ha hc hE (o := o)
  simp only at hEi
  intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
  subst hl
  obtain ⟨Δi, hΔi, hF, hh, hroot⟩ := hlink
  have hP := Record.partsAt'_rotate Cat K r leg cands he
  rcases hda : (Record.envParts' Cat leg cands K r i a).disc with _ | da0
  · rw [hP, hda] at hΔi; simp at hΔi
  have hΔi' := hΔi
  rw [hP, hda, hc] at hΔi
  simp only [discParts, Option.some.injEq] at hΔi
  subst hΔi
  have hvi := hv _ hΔi'
  obtain ⟨-, hda'⟩ := envParts'_disc Cat leg cands K r hda
  obtain ⟨hdaIn, hdaO, hdaL⟩ := hdaT da0 hda'
  have hn1 : (discLetters Cat r.program c₁).length = 𝐧 := by
    simp [discLetters, portLens, PlusCatalogue.pws, List.length_flatMap]
  have hYd : (WordNode.dualWord (discLetters Cat r.program c₁)).length = 𝐧 := by
    rw [← hn1]; simp [WordNode.dualWord]
  obtain ⟨G, EG, Wp, s, τ, hw, hin, hστ, hEG⟩ := DiscInsE.inner hh
  obtain ⟨D, R', Ea1, rfl, hDh, hE1⟩ := DiscInnerE.pair
      (Ea := prefL (p36WrapSteps c₁.length)
        (Record.letterEs' Cat K r leg cands ext a (o + leafCount 𝐔 + leafCount 𝐐)).1) hvi
      (fun e he => by
        simp only [prefL, List.mem_map] at he
        obtain ⟨e', he', rfl⟩ := he
        refine ⟨(rotatePath c₁.length ++ e'.1, e'.2), ?_, by simp [rotatePath], rfl, rfl⟩
        rw [hEi, hoa]; exact List.mem_append_right _ (List.mem_map.mpr ⟨e', he', rfl⟩)) hin
  obtain ⟨p, Fa, Ea, τa, hs, hA, hEa, hτ⟩ := DiscAfterE.project_sync hvi.1
      (frontSeg_wrapItems Cat r.program c₁ da0) (fun e he => underE_pref (List.mem_map.mpr ⟨e, he, rfl⟩))
      (by rw [hYd, hn1]; omega) hDh
  rw [hYd] at hDh hτ
  rw [hn1] at hs hτ
  have hGfam := FamDiscAt.trans' hF hw.famDiscAt
  have hDfam : FamDiscAt Δr (Pth ++ Wp ++ [Step.compL]) D := FamDiscAt.trans' hGfam (.pairing .self)
  have hla : Record.DLinkDisc Cat K r leg cands ext Δr a (o + leafCount 𝐔 + leafCount 𝐐)
      (Pth ++ Wp ++ [Step.compL] ++ p) Fa τa Ea := by
    refine ⟨da0, hda', ?_, hA.toInner.toE, fun e he => ?_⟩
    · have := FamDiscAt.trans' hGfam (.pairing hs.seg.fam)
      simpa [List.append_assoc] using this
    · obtain ⟨e0, he0, k1, k2, k3⟩ := UnderE.trans (UnderE.trans (UnderE.trans (hEa e he) hE1) hEG) hroot
      exact ⟨e0, he0, by rw [k1]; simp, k2, k3⟩
  have hcupB : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) → Blank T P.X (𝐖) (𝐅 C) :=
    fun C hC hb => (hcup C hC hb).1
  have hbF : BendsListed Cat (F.term 𝐊) :=
    FamDiscAt.bendsListed hF (BendsListed.of_targets Cat fun a ha => (hdr.1 a ha).2.2)
  have hFs := famDiscAt_compressedSub (Cat := Cat) (r := r) hF
  have hbaseG : compressedBase 𝐜𝐃 (Pth ++ Wp) 0 = compressedBase (𝐅 F) Wp (compressedBase 𝐜𝐃 Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hFs
  have hsubG : compressedSub 𝐜𝐃 (Pth ++ Wp) = some (𝐅 (Disc.pairing D [] 𝐘 R' 𝐩𝐩)) := by
    rw [compressedSub_append_bind, hFs]; exact EndWrap.sub hw
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_L hcupB he0 hw hbF _ _ _ _ hD
  rw [← hbaseG] at hG
  have hFv := hF.valid hvr
  have hFd := hF.partsDen hdr
  have hvD := hDfam.valid hvr
  have hdD := hDfam.partsDen hdr
  have hFc := hG.compL
  obtain ⟨t', hpa⟩ := hs.posAtL code hact hone hσ hdD hFc
  rw [wrapItems_base da0 c₁ _ le_rfl, wrapItems_lift hσ hW da0 c₁ _ le_rfl,
    List.take_of_length_le (by simp)] at hpa
  have hoPw : (𝐰 (wrapWord Cat r.program c₁))⁻¹ = 𝐎 𝐏 := by
    rw [wrapWord_eq_dual, rotOut_dual T P.X hσ, inv_inv, outPC_idPorts]; rfl
  change PosAtL 𝐎 1 𝐜𝐃 (𝐅 Fa) _ t' vbD (permLift (𝐰 (wrapWord Cat r.program c₁))⁻¹ lT) at hpa
  rw [hoPw, ← hs.base] at hpa
  have hbA : compressedBase 𝐜𝐃 (Pth ++ Wp ++ [Step.compL] ++ p) 0 =
      compressedBase (𝐅 D) p (compressedBase 𝐜𝐃 (Pth ++ Wp) 0) := by
    rw [List.append_assoc, compressedBase_append_of _ _ _ _ _ hsubG]; rfl
  rw [hx] at hT
  have hTa := hT.compR.compL.tens_r.tens_l
  have hA' := hIa _ _ _ hTa _ _ _ _ hla _ _ _ (hbA ▸ hpa) rfl
  rw [hbA] at hA'
  set oD := compressedBase 𝐜𝐃 (Pth ++ Wp) 0 with hoD
  change PosAtL 𝐎 1 𝐜𝐃 (CExpr.comp (𝐅 D) (.tensor (Cat.idPorts r.program [])
    (.tensor (Cat.capPorts r.program 𝐪𝐬) (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program R')))))
    oD iG vbD lT at hG
  have hu : 𝐥𝐬.sum ≤ 2 * 𝐧 := by rw [← portLens_sum_rotateLens]; omega
  have hLw : Cat.Listed (discLetters Cat r.program c₂ ++ discLetters Cat r.program c₁) := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact pws_listedW Cat r.program hW _ x h
    · exact pws_listedW Cat r.program hW _ x h
  have hoRs : 𝐎 (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program R')) =
      𝐰 (Cat.pws r.program 𝐫𝐬 ++ Cat.pws r.program 𝐩𝐬) := by
    have hag := DiscIns.agree (code := code) (d := d) hact hone hσ hin.toE.toAt.forget
      (bendsListed_of_famDiscAt hdr hGfam)
    have h2 := hag.output
    have h0 : 𝐎 (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program [])) = 1 :=
      rotOut_empty T P.X Cat r.program
    simp only [flatten, Disc.term, outPC_comp, outPC_tensor] at h2
    rw [h0, outPC_capPorts] at h2
    simp only [mul_one] at h2
    rw [← h2, rotOut_id T P.X hLw]
    rfl
  have hRl : Cat.Listed R' := (hGfam.partsDen hdr).2 R' (by simp [Disc.term, Term.idents])
  have hr2 : ∀ q ∈ Section14Composite.leafPorts Cat r.program R', (portWordAt 𝐖 q).length = 1 :=
    portWordAt_leafPorts_length Cat r.program hRl
  have hlenL : ∀ c : List Item, (discLetters Cat r.program c).length = (portLens 𝐖 (Cat.ports r.program c)).sum := by
    intro c; simp [discLetters, portLens, PlusCatalogue.pws, List.length_flatMap]
  have hfrontI : ((Disc.pairing (wrapItems Cat r.program da0 c₁) [] 𝐘
      (discLetters Cat r.program c₂ ++ discLetters Cat r.program c₁) 𝐩𝐩).front 𝐊).length =
      (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)).sum := by
    simp only [Disc.front, List.nil_append, List.length_append, hlenL, portLens, List.map_append, List.sum_append]
  have hσr : ∀ j < (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)).sum, τ j < (Section14Composite.leafPorts Cat r.program R').length := by
    intro j hj
    have h := (hin.toE.toAt.slot (j := j) (by rw [hfrontI]; exact hj)).1
    simpa [Disc.front, Section14Composite.leafPorts] using h
  have hn : 𝐧 = 𝐥𝐬.sum := portLens_sum_rotateLens (Cat := Cat) (ws := r.program) (c₁ := c₁)
  have hLG : ∀ e ∈ EG, UnderE (Pth ++ Wp) e 𝐄 := fun e he => UnderE.trans (hEG e he) hroot
  have hwr : ∀ (t : ℕ) (q' : List Step) (e : LetterEntry), t < c₁.length → EdgePart q' → e.1 = [] →
      e.2.2.1 = rotatePath t ++ q' → e ∈ (Record.letterEs' Cat K r leg cands ext i o).1 →
      LetterReadAt 𝐜𝐃 𝐄 (compressedBase 𝐅𝐜 (p36WrapSteps t ++ q') oD) e.2.2.2.1 e.2.2.2.2 := by
    intro t q' e ht hq h1 h2 hm
    obtain ⟨it, hit, hseg⟩ := frontSeg_wrapItems_at Cat r.program da0 c₁ t ht
    obtain ⟨it2, hit2, hsub⟩ := wrapItems_sub Cat r.program da0 c₁ t ht
    rw [hit] at hit2; cases hit2
    have he' : UnderE (Step.compL :: p36WrapSteps t) (([], e.2.1, (q', e.2.2.2)) : LetterEntry)
        (Record.letterEs' Cat K r leg cands ext i o).1 :=
      ⟨e, hm, by simp [h1, h2, rotatePath], rfl, rfl⟩
    have hsum : (𝐥𝐬.take t).sum ≤ 2 * 𝐘.length := by
      have := List.sum_take_add_sum_drop 𝐥𝐬 t
      rw [hYd]; omega
    obtain ⟨q, b, hsync, hU⟩ := DiscInnerE.edge_sync hin hvi hseg hsum he' (by simpa using hq)
    have hsb : compressedSub (𝐅 D) q = some (𝐅 (Disc.wrap [] (WordNode.dualWord (discLetters Cat r.program [it]))
        (.ident (WordNode.dualWord (discLetters Cat r.program [it]))) b)) :=
      compressedSub_flatten (FamDiscAt.sub hsync.seg.fam)
    refine LetterReadAt.of_under hGfam hLG hU ?_ rfl
    show compressedBase (𝐅 D) (q ++ ([] ++ q')) oD = compressedBase 𝐅𝐜 (p36WrapSteps t ++ q') oD
    rw [List.nil_append, compressedBase_append_of _ _ _ _ _ hsb, hsync.base oD,
      compressedBase_append_of _ _ _ _ _ hsub]
    rcases hq with rfl | rfl
    · rw [compressedBase_plainWrap_cup, compressedBase_plainWrap_cup]
    · rw [compressedBase_plainWrap_left, compressedBase_plainWrap_left]
  have hcupR : ∀ x j, cupGroupIndex (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)) o x = some j → U x →
      𝐌 x = rotateKey 𝐅𝐜 𝐥𝐬 oD j := by
    intro x j hx _
    obtain ⟨hlo, hhi, hjs⟩ := cupGroupIndex_bounds hx
    have hx2 := cupGroupIndex_lt_sum hx
    rw [cupGroupLens_dual_sum Cat r.program] at hjs hx2
    obtain ⟨ht, -, -, -⟩ := lensSplit_active (show j < 𝐥𝐬.sum by omega)
    rw [rotateLens_length] at ht
    have hne : dualPorts 𝐩𝐬 ≠ [] := by
      intro h; rw [h] at hx; simp [cupGroupLens, cupGroupIndex] at hx
    have hleaf : leafCount 𝐔 = 3 * (cupGroupLens 𝐖 (dualPorts 𝐩𝐬)).length - 2 := by
      obtain ⟨q, qs, hq⟩ := List.exists_cons_of_ne_nil hne
      rw [hq, cupGroup_count Cat r.program]; simp [cupGroupLens]; omega
    have hm : partL (rotateCupKey 𝐥𝐬 j).1 x.1 (.ext rotOneTag [x.2, (rotateCupKey 𝐥𝐬 j).2.1,
        (rotateCupKey 𝐥𝐬 j).2.2]) ∈ (Record.letterEs' Cat K r leg cands ext i o).1 := by
      rw [hEi]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ ?_))))
      refine idxEntries_mem ?_ (by rw [hoCq]; exact hlo) (by rw [hoCq, hleaf]; omega)
        (by rw [cupGroupLens_dual_sum Cat r.program]; omega)
      rw [hoCq, hx]; simp [Option.filter, ← hn, hjs]
    have hrd := hwr _ [Step.compL, Step.tens_r] _ ht (Or.inl rfl) rfl (by simp [partL, rotateCupKey]) hm
    simp only [partL, rotateCupKey] at hrd
    rw [LetterReadAt.one hext hap hg hrd]
    rfl
  have hQ : ∀ (x : ℕ × ℕ) (j : ℕ), o + leafCount 𝐔 ≤ x.1 →
      identsLetter (portLens 𝐖 (dualPorts 𝐩𝐬)) (x.1 - (o + leafCount 𝐔)) x.2 = some j → U x →
      𝐌 x = rotateLeft 𝐅𝐜 𝐥𝐬 oD j := by
    intro x j hx hi' _
    have hj := (identsLetter_bounds hi').2
    rw [portLens_dualPorts, List.sum_reverse] at hj
    obtain ⟨ht, hlo', hhi', hu'⟩ := lensSplit_active (show j < 𝐥𝐬.sum by omega)
    have ht' := ht
    rw [rotateLens_length] at ht'
    have hm : partL (rotatePath (lensSplit 𝐥𝐬 j).1 ++ [Step.compR, Step.compR, Step.tens_l])
        (Record.childOff Cat K r i [Step.compR, Step.compL, Step.tens_l] o)
        (.idents (portLens 𝐖 (dualPorts 𝐩𝐬)) (𝐥𝐬.take (lensSplit 𝐥𝐬 j).1).sum
          (some ((𝐥𝐬.take (lensSplit 𝐥𝐬 j).1).sum + 𝐥𝐬.getD (lensSplit 𝐥𝐬 j).1 0))) ∈
        (Record.letterEs' Cat K r leg cands ext i o).1 := by
      rw [hEi]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ ?_))))
      exact List.mem_map.mpr ⟨_, List.mem_range.mpr ht', rfl⟩
    have hrd := hwr _ [Step.compR, Step.compR, Step.tens_l] _ ht' (Or.inr rfl) rfl rfl hm
    simp only [partL] at hrd
    rw [LetterReadAt.idents hext hap hrd (by rw [hoQ]; exact hx) (by rw [hoQ]; exact hi')
      (by simp only [winOK, Option.all_some, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo', hhi'⟩),
      rotateLeft, hu']
  have hPr : ∀ (x : ℕ × ℕ) (i' : ℕ), o + leafCount 𝐔 + leafCount 𝐐 + leafCount (𝐱 a) ≤ x.1 →
      identsLetter (portLens 𝐖 𝐩𝐬) (x.1 - (o + leafCount 𝐔 + leafCount 𝐐 + leafCount (𝐱 a))) x.2 = some i' →
      U x → 𝐌 x = rotateKey 𝐅𝐜 𝐥𝐬 oD (𝐧 - 1 - i') := by
    intro x i' hx hi' _
    obtain ⟨hhi, hi's⟩ := identsLetter_at_bounds hi'
    have hx2 := identsLetter_lt_sum hi'
    have hne : 𝐩𝐬 ≠ [] := by
      intro h; rw [h] at hi'; simp [portLens, identsLetter] at hi'
    have hleaf : leafCount 𝐏 = (portLens 𝐖 𝐩𝐬).length := by
      rw [leafCount_idPorts_ne Cat (ws := r.program) hne]; simp [portLens]
    obtain ⟨ht, -, -, -⟩ := lensSplit_active (show 𝐥𝐬.sum - 1 - i' < 𝐥𝐬.sum by omega)
    rw [rotateLens_length] at ht
    have hm : partL (rotateCupKey 𝐥𝐬 (𝐥𝐬.sum - 1 - i')).1 x.1 (.ext rotOneTag [x.2,
        (rotateCupKey 𝐥𝐬 (𝐥𝐬.sum - 1 - i')).2.1, (rotateCupKey 𝐥𝐬 (𝐥𝐬.sum - 1 - i')).2.2]) ∈
        (Record.letterEs' Cat K r leg cands ext i o).1 := by
      rw [hEi]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
      refine idxEntries_mem (tgt := fun i => rotateCupKey 𝐥𝐬 (𝐥𝐬.sum - 1 - i)) ?_ (by rw [hoP]; exact hx)
        (by rw [hoP, hleaf]; omega) (by omega)
      rw [hoP, hi']; simp [Option.filter, ← hn, hi's]
    have hrd := hwr _ [Step.compL, Step.tens_r] _ ht (Or.inl rfl) rfl (by simp [partL, rotateCupKey]) hm
    simp only [partL, rotateCupKey] at hrd
    rw [LetterReadAt.one hext hap hg hrd, hn]
    rfl
  have hcR : ∀ x j, capGroupIndex (portLens 𝐖 𝐩𝐬)
      (o + leafCount 𝐔 + leafCount (CExpr.tensor 𝐐 (.tensor (𝐱 a) 𝐏))) x = some j → U x →
      𝐌 x = (oD + leafCount (𝐅 D) + 1 + capSlotBase Cat r.program 𝐪𝐬 j, 0) := by
    intro x j hx _
    obtain ⟨hlo, hhi, hjs⟩ := capGroupIndex_bounds Cat r.program hx
    have hx2 := capGroupIndex_lt_sum hx
    have hm : partL (rotCapKey Cat r.program 𝐪𝐬 j).1 x.1 (.ext rotOneTag [x.2, (rotCapKey Cat r.program 𝐪𝐬 j).2.1,
        (rotCapKey Cat r.program 𝐪𝐬 j).2.2]) ∈ (Record.letterEs' Cat K r leg cands ext i o).1 := by
      rw [hEi]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      exact idxEntries_mem (by rw [hoC]; exact hx) (by rw [hoC]; exact hlo) (by rw [hoC]; exact hhi) (by omega)
    have hU := DiscInnerE.cap_entry hin (underE_of_mem hm) rfl
    have h1 : leafCount (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program [])) = 1 := by
      rfl
    have hrd := LetterReadAt.of_under (Δ := Δr) hGfam hLG hU
      (b := oD + leafCount (𝐅 D) + leafCount (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program [])))
      (by simp [partL, rotCapKey, flatten, Disc.term, compressedBase]; rfl) rfl
    rw [h1] at hrd
    simp only [rotCapKey] at hrd
    rw [LetterReadAt.one hext hap hg hrd]
  have hid : ∀ (x : ℕ × ℕ) j, o + leafCount 𝐔 + leafCount (CExpr.tensor 𝐐 (.tensor (𝐱 a) 𝐏)) +
      leafCount (Cat.capPorts r.program 𝐩𝐬) ≤ x.1 →
      identsLetter (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)) (x.1 - (o + leafCount 𝐔 + leafCount (CExpr.tensor 𝐐 (.tensor (𝐱 a) 𝐏)) +
        leafCount (Cat.capPorts r.program 𝐩𝐬))) x.2 = some j → U x →
      ((runTgt 𝐖 (CExpr.comp (𝐅 D) (.tensor (Cat.idPorts r.program [])
        (.tensor (Cat.capPorts r.program 𝐪𝐬) (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program R')))))
        oD)[τ j]?).map Prod.fst = some (𝐌 x) := by
    intro x j hx hi' _
    have hjb := (identsLetter_bounds hi').2
    have hm : ([], [], [], o + leafCount 𝐔 + leafCount (CExpr.tensor 𝐐 (.tensor (𝐱 a) 𝐏)) +
        leafCount (Cat.capPorts r.program 𝐩𝐬), LetterPart.front (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)) 0 0 none) ∈
        (Record.letterEs' Cat K r leg cands ext i o).1 := by
      rw [hEi, hoR]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
    have h := letterMapD'_front_ins hext hap hvr hdr hF hh hroot hm hx hi' rfl
      (by rw [hfrontI]; omega)
    rw [Nat.zero_add, hστ j (by rw [hfrontI]; exact hjb)] at h
    have hτk := (hin.toE.toAt.slot (j := j) (by rw [hfrontI]; exact hjb)).1
    rw [EndWrap.get hw hFv hFd _ _ hτk, ← hbaseG] at h
    exact h
  have hsim := nodeSimS_rotateA (passes := passes) (U := U) hσ hT.posAt hG hact hone hW hDh hvi.1 hu hvD hdD
    hs.seg hA.toInner.toE.toAt hτ hA'.1 hJin hdaIn hdaO hj (hdaL _) hoRs hr2 hσr hcupR hQ hPr hcR hid
  have hwrap := EndWrap.nodeSimS_L hact hone hcup he0 hw hbF (compressedBase 𝐜𝐃 Pth 0) (by rw [← hbaseG]; exact hsim)
  obtain ⟨hlI, hlO⟩ := EndWrap.letters_L hcupB he0 hw hbF
  have hD0 : inLen 𝐖 (𝐅 D) = 0 := by
    have hbD := bendsListed_of_famDiscAt hdr hDfam
    have hagD := DiscIns.agree (code := code) (d := d) hact hone hσ hDh.toInner.toE.toAt.forget hbD
    rw [← length_inLettersC P.X, ← hagD.input, length_inLettersC, wrapItems_inLen Cat r.program da0 hdaIn]
  rw [hx]
  refine ⟨hwrap.congr_σ_lt fun k hk => (hστ k ?_).symm, ?_, ?_⟩
  · rw [hfrontI]
    have hEt : runTgt 𝐖 (CExpr.comp 𝐔 (.comp (.tensor 𝐐 (.tensor (𝐱 a) 𝐏)) 𝐙)) o =
        runTgt 𝐖 (Cat.capPorts r.program 𝐩𝐬) (o + leafCount 𝐔 + leafCount (CExpr.tensor 𝐐 (.tensor (𝐱 a) 𝐏))) ++
          runTgt 𝐖 (Cat.idPorts r.program (𝐫𝐬 ++ 𝐩𝐬)) (o + leafCount 𝐔 +
            leafCount (CExpr.tensor 𝐐 (.tensor (𝐱 a) 𝐏)) + leafCount (Cat.capPorts r.program 𝐩𝐬)) := rfl
    rw [hEt, List.length_append, runTgt_capPorts, ← runSrc_idPortsR, wireIdents_length] at hk
    simpa using hk
  · rw [hlI]
    have h1 : inLettersC P.X 𝐖 𝐔 = [] := by
      rw [← List.length_eq_zero_iff, length_inLettersC, ← length_runSrc 𝐖 _ 0, runSrc_cupPorts]; rfl
    have h2 : inLettersC P.X 𝐖 (𝐅 D) = [] := by
      rw [← List.length_eq_zero_iff, length_inLettersC, hD0]
    simp only [flatten, Disc.term, inLettersC, h1] at h2 ⊢
    rw [h2]
  · rw [hlO]
    have h0 : 𝐎 (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program [])) = 1 :=
      rotOut_empty T P.X Cat r.program
    simp only [flatten, Disc.term, outPC_comp, outPC_tensor]
    rw [outPC_capPorts, outPC_capPorts, h0, hoRs, outPC_idPorts]
    simp [PlusCatalogue.pws, List.flatMap_append]

/-- **The step of a rotation from its entries and the values of the nodes**: as `Record.nodeInvDisc_rotateDisc`, the
input and output letters of the node, of its disc and the front of its disc coming from the values of the nodes
(`Record.rotate_child`, `Record.nodeLetters_disc`). -/
theorem Record.nodeInvDisc_rotateVal {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ} {i o a k : ℕ}
    (he : r.exprs[i]? = some (.rotate a k))
    (hc : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some (c₁, c₂))
    (hx : 𝐱 i = .comp 𝐔 (.comp (.tensor 𝐐 (.tensor (𝐱 a) 𝐏)) 𝐙))
    (hE : ∀ o sub, ext i o sub = Record.rotateLetterEs Cat K r i o sub)
    (hv : ∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ → Δ.Valid 𝐊)
    (hvr : Δr.Valid 𝐊) (hdr : PartsDen Cat r.program (Δr.term 𝐊))
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hcup : ∀ C, CupImg 𝐊 C → BendsListed Cat (C.term 𝐊) →
      Blank T P.X (𝐖) (𝐅 C) ∧ ∀ o', (runTgt (𝐖) (𝐅 C) o').length = (C.front 𝐊).length)
    (he0 : Blank T P.X (𝐖) (flatten Cat r.program (.ident [])))
    (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands)
    (hIa : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr a
      (o + leafCount 𝐔 + leafCount 𝐐)) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  obtain ⟨ha, la, hla, -, hch⟩ := Record.rotate_child HD hnc hrot hS hi he
  have hcA : ∃ cA, r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K a =
      some cA := by
    rcases hca : r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K a with
      _ | cA
    · have hn : r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K i =
          none := by
        rw [plusAt_eq _ _ _ _ _ hi, he']; simp [PlusCatalogue.nodePlus, ha, hca]
      have hx' := hx
      simp [Record.xAt, hn] at hx'
    · exact ⟨cA, rfl⟩
  obtain ⟨cA, hcA⟩ := hcA
  obtain ⟨hJin, hout, -⟩ := hch cA hcA
  have hs : splitItems r.program k la.2 = some (c₁, c₂) := by
    rw [hla] at hc; simpa using hc
  have hj : 𝐎 (𝐱 a) = 𝐰 (Cat.pws r.program 𝐩𝐬 ++ Cat.pws r.program 𝐫𝐬) := by
    simp only [outPC]; rw [hout _ hs]; rfl
  have hdaT : ∀ da, (Record.partsAt' Cat leg cands K r a).disc = some da →
      inLen 𝐖 (𝐅 da) = 0 ∧ 𝐎 (𝐅 da) = 𝐎 (𝐱 a) ∧ ∀ o', (runTgt 𝐖 (𝐱 a) o').length = (da.front 𝐊).length := by
    intro da hda
    obtain ⟨li, lo, hl⟩ := Record.nodeLetters_disc HD hnc hrot hS (by omega) hcA hda
    refine ⟨?_, by simp only [outPC, lo], hl⟩
    rw [← length_inLettersC P.X, ← li, length_inLettersC P.X, hJin]
  exact Record.nodeInvDisc_rotateDisc he hc hx hE hv hvr hdr hext hap hg hact hone hσ hcup he0 HD.pieces.listed hJin hj
    hdaT hIa

end Step
end SymPlGH.Paper.Section14Record
