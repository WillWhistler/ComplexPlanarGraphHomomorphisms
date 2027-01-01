module

public import SymPlGH.Paper.Section14PlusDiscEntClose
public import SymPlGH.Paper.Section14PlusDiscRotateDec
public import SymPlGH.Paper.Section14PlusDiscFamilyEntWings
public import SymPlGH.Paper.Section14PlusDiscFamilyEntZ
public import SymPlGH.Paper.Section14PlusDiscFamilyEntCupSlot
public import SymPlGH.Paper.Section14PlusDiscFamilyEntLeftSlot

/-!
# The typed letters of the images at a rotation (Section 14.10, Lemma 14.47)

At a place of the disc of a rotation `.rotate a k` in the disc of the root, its disc after the cups placed later is,
inside the cups placed at the ends of its front, the pairing of the wraps of the disc of its node with cups placed in
them (`DiscInsE.inner`, `DiscInnerE.pair`); every wrap stays a wrap at its place and right lift, with cups placed in the
disc it wraps (`DiscAfterE.wrapAt`, `FrontSync.posAtL`), and the output permutation of that disc is the one before the
cups. So the typed letters of the cups and of the identities of the ports of the expansion are those of the cups of the
wraps (`cupSlot_entry`), the typed letters of the identities of the dual ports those of the left identities of the wraps
(`idSlot_entry`), where the right lifts agree since the output of the node is that of its ports and the rest
(`wrapItems_out`). Those of the node are at their images by its invariant, those of the caps and the last identities at
the cap of the pairing and the target of the disc (`Record.entSim_rotZ`). This gives the step of a rotation
(`Record.entInvDisc_rotateDisc`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Words

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐗" it:arg => WordNode.dualWord (discLetters Cat ws [it])

/-- **The word of the wraps of a rotation at the wrap number `t`**: the words of the outer wraps, of the wrap and of the
inner wraps. -/
theorem wrapWord_outer_inner {c : List Item} {t : ℕ} {it : Item} (hit : c.reverse[t]? = some it) :
    wrapWord Cat ws c = (c.reverse.take t).flatMap (fun it => 𝐗 it) ++
      (𝐗 it ++ (c.reverse.drop (t + 1)).flatMap (fun it => 𝐗 it)) := by
  unfold wrapWord
  conv_lhs => rw [← List.take_append_drop t c.reverse]
  rw [List.flatMap_append, List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hit).1,
    (List.getElem?_eq_some_iff.mp hit).2]
  simp

/-- The letters of the outer wraps are the letter counts of the outer wraps. -/
theorem length_outerWraps (c : List Item) (t : ℕ) :
    ((c.reverse.take t).flatMap (fun it => 𝐗 it)).length = ((rotateLens Cat ws c).take t).sum := by
  rw [rotateLens, ← List.map_reverse, ← List.map_take, List.length_flatMap]
  simp [WordNode.dualWord]

/-- The word of the inner wraps is the word of the wraps of the first items. -/
theorem wrapWord_take_inner (c : List Item) (t : ℕ) :
    wrapWord Cat ws (c.take (c.length - 1 - t)) = (c.reverse.drop (t + 1)).flatMap (fun it => 𝐗 it) := by
  unfold wrapWord
  rw [List.drop_reverse, show c.length - (t + 1) = c.length - 1 - t by omega]

end Words

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {act : H → RT.Perms → RT.Perms} {U : ℕ × ℕ → Prop}
  {Δr : Disc Letter (Section14Composite.Piece P)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop} {dimE : ℕ → ℕ}
  {c₁ c₂ : List Item}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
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
local notation "𝐗" it:arg => WordNode.dualWord (discLetters Cat r.program [it])
local notation "𝐋𝐄" => LeafEntry T 𝐈 𝐎 P.X 𝐖 1 𝐜𝐃 0

/-- **The typed letters of the images at a rotation.** At a rotation `.rotate a k` whose target items split into `c₁`
(the items rotated) and `c₂`, with expansion `cups_{Y^∨} ; (1_{Y^∨} ⊗ x_a ⊗ 1_Y) ; (caps_Y ⊗ 1_{c₂ Y})`: where `ext`
gives the entries of the rotation there, the disc of the rotation is valid, the entries of the root are apart and read
one letter at their own letter, the disc of the root is valid and denotes, the node has no input letters and the output
letters of the two parts of its target, and its disc the same output and a front as long as its target, the invariant
of the typed letters of the node gives that of the rotation. -/
theorem Record.entInvDisc_rotateDisc (code : RT.Perms ↪ Fin d) {i o a k : ℕ}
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
    (hdualL : ∀ (m : H) (y : Letter),
      T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hpiece : PieceHyps Cat r.program dimE)
    (hj : 𝐎 (𝐱 a) = 𝐰 (Cat.pws r.program 𝐩𝐬 ++ Cat.pws r.program 𝐫𝐬))
    (hdaT : ∀ da, (Record.partsAt' Cat leg cands K r a).disc = some da → 𝐎 (𝐅 da) = 𝐎 (𝐱 a))
    (hIa : Record.EntInvDisc Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr a (o + leafCount 𝐔 + leafCount 𝐐)) :
    Record.EntInvDisc Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr i o := by
  have hW : Cat.WordsListed r.program := hpiece.listed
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
  have hdaO := hdaT da0 hda'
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
  have hFs := famDiscAt_compressedSub (Cat := Cat) (r := r) hF
  have hbaseG : compressedBase 𝐜𝐃 (Pth ++ Wp) 0 = compressedBase (𝐅 F) Wp (compressedBase 𝐜𝐃 Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hFs
  have hsubG : compressedSub 𝐜𝐃 (Pth ++ Wp) = some (𝐅 (Disc.pairing D [] 𝐘 R' 𝐩𝐩)) := by
    rw [compressedSub_append_bind, hFs]; exact EndWrap.sub hw
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_at code hact hone hσ hw (hF.partsDen hdr) _ _ _ _ hD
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
  set oD := compressedBase 𝐜𝐃 (Pth ++ Wp) 0 with hoD
  change PosAtL 𝐎 1 𝐜𝐃 (CExpr.comp (𝐅 D) (.tensor (Cat.idPorts r.program [])
    (.tensor (Cat.capPorts r.program 𝐪𝐬) (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program R')))))
    oD iG vbD lT at hG
  have hlenL : ∀ c : List Item, (discLetters Cat r.program c).length = (portLens 𝐖 (Cat.ports r.program c)).sum := by
    intro c; simp [discLetters, portLens, PlusCatalogue.pws, List.length_flatMap]
  have hfrontI : ((Disc.pairing (wrapItems Cat r.program da0 c₁) [] 𝐘
      (discLetters Cat r.program c₂ ++ discLetters Cat r.program c₁) 𝐩𝐩).front 𝐊).length =
      (portLens 𝐖 (𝐫𝐬 ++ 𝐩𝐬)).sum := by
    simp only [Disc.front, List.nil_append, List.length_append, hlenL, portLens, List.map_append, List.sum_append]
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
  rw [hx]
  have hQw : Cat.pws r.program (dualPorts 𝐩𝐬) = wrapWord Cat r.program c₁ := pws_dualPorts_wrapWord Cat r.program c₁
  have hWlen : (wrapWord Cat r.program c₁).length = 𝐥𝐬.sum := by
    unfold wrapWord; rw [rotateLens, ← List.map_reverse, List.length_flatMap]; simp [WordNode.dualWord]
  have hXl : ∀ it, Cat.Listed (𝐗 it) := fun it => PlusCatalogue.listed_dual.mpr (pws_listedW Cat r.program hW _)
  -- the wraps at their places after the cups placed later
  have hwrapT : ∀ t it, c₁.reverse[t]? = some it → ∃ b i' v',
      PosAtL 𝐎 1 𝐜𝐃 (CExpr.comp (.tensor (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program []))
          (Cat.cupPorts r.program (Section14Composite.leafPorts Cat r.program (𝐗 it))))
        (.comp (.tensor (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program (𝐗 it)))
            (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program (dualStr 𝐊 (𝐗 it)))))
          (.tensor (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program (𝐗 it)))
            (.tensor (𝐅 b) (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program (dualStr 𝐊 (𝐗 it))))))))
        (compressedBase 𝐅𝐜 (p36WrapSteps t) oD) i' v' (𝐰 ((c₁.reverse.take t).flatMap fun it => 𝐗 it) * lT) ∧
      𝐎 (𝐅 b) = 𝐎 (𝐅 (wrapItems Cat r.program da0 (c₁.take (c₁.length - 1 - t)))) := by
    intro t it hit
    have ht : t < c₁.length := by
      have := (List.getElem?_eq_some_iff.mp hit).1; simpa using this
    obtain ⟨it2, hit2, hseg⟩ := frontSeg_wrapItems_at Cat r.program da0 c₁ t ht
    rw [hit] at hit2; cases hit2
    have hbd : (𝐥𝐬.take t).sum ≤ 2 * 𝐧 := by
      have := List.sum_take_add_sum_drop 𝐥𝐬 t; omega
    obtain ⟨P', b, υ, hsync, hb, -, -⟩ := hDh.wrapAt hvi.1 hseg hbd
    obtain ⟨i', hi'⟩ := hsync.posAtL code hact hone hσ hdD hFc
    rw [wrapItems_lift hσ hW da0 c₁ t ht.le] at hi'
    have hdb := hsync.seg.fam.partsDen hdD
    have hf : FamDiscAt (Disc.wrap [] (𝐗 it) (.ident (𝐗 it)) b) [.compR, .compR, .tens_r, .tens_l] b := .wrap .self
    have hb' := BendsListed.of_targets Cat (t := b.term 𝐊) (fun x hx => ((hf.partsDen hdb).1 x hx).2.2)
    simp only [permLift, inv_inv] at hi'
    exact ⟨b, i', _, hi', (hb.forget.agree (code := code) hact hone hσ hb').output.symm⟩
  -- a letter of the dual ports in its wrap
  have hsplit : ∀ j, j < 𝐥𝐬.sum → ∃ t u it, c₁.reverse[t]? = some it ∧ lensSplit 𝐥𝐬 j = (t, u) ∧
      u < (𝐗 it).length ∧ j = ((c₁.reverse.take t).flatMap fun it => 𝐗 it).length + u := by
    intro j hj
    obtain ⟨ht, hlo, hhi, hu⟩ := lensSplit_active hj
    have ht' : (lensSplit 𝐥𝐬 j).1 < c₁.reverse.length := by
      rw [rotateLens_length] at ht; simpa using ht
    have hit : c₁.reverse[(lensSplit 𝐥𝐬 j).1]? = some c₁.reverse[(lensSplit 𝐥𝐬 j).1] :=
      List.getElem?_eq_getElem ht'
    have hg := rotateLens_getD Cat r.program hit
    refine ⟨_, _, _, hit, rfl, ?_, ?_⟩
    · simp only [WordNode.dualWord, List.length_reverse, List.length_map]; omega
    · rw [length_outerWraps Cat r.program]; omega
  have hsubW : ∀ t it, c₁.reverse[t]? = some it → compressedSub 𝐅𝐜 (p36WrapSteps t) =
      some (𝐅 (Disc.wrap [] (𝐗 it) (.ident (𝐗 it)) (wrapItems Cat r.program da0 (c₁.take (c₁.length - 1 - t))))) := by
    intro t it hit
    have ht : t < c₁.length := by
      have := (List.getElem?_eq_some_iff.mp hit).1; simpa using this
    obtain ⟨it2, hit2, hsub⟩ := wrapItems_sub Cat r.program da0 c₁ t ht
    rw [hit] at hit2; cases hit2
    exact hsub
  have hjlen : ∀ j (l : H) (b0 : Fin RT.letters),
      (T.word (List.map P.X.letterOf (Cat.pws r.program (dualPorts 𝐩𝐬))) l)[j]? = some b0 → j < 𝐥𝐬.sum := by
    intro j l b0 hb0
    have := (List.getElem?_eq_some_iff.mp hb0).1
    rwa [LiftedLetters.length_word, List.length_map, hQw, hWlen] at this
  -- the cups of the wraps
  have hcupE : ∀ (j : ℕ) (b0 : Fin RT.letters),
      (T.word (List.map P.X.letterOf (Cat.pws r.program (dualPorts 𝐩𝐬))) lT)[j]? = some b0 →
      ∃ a', 𝐋𝐄 (rotateKey 𝐅𝐜 𝐥𝐬 oD j) a' ∧ RT.letterSort a' = RT.letterSort b0 := by
    intro j b0 hb0
    obtain ⟨t, u, it, hit, hls, hus, hjs⟩ := hsplit j (hjlen j lT b0 hb0)
    obtain ⟨b, i', v', hwp, -⟩ := hwrapT t it hit
    rw [hQw, wrapWord_outer_inner Cat r.program hit, List.map_append, List.map_append, T.word_append, T.word_append, hjs,
      List.getElem?_append_right (by rw [LiftedLetters.length_word, List.length_map]; omega),
      LiftedLetters.length_word, List.length_map, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [LiftedLetters.length_word, List.length_map]; exact hus)] at hb0
    have h := cupSlot_entry hσ (hXl it) hwp.compL.tens_r hb0
    refine ⟨b0, ?_, rfl⟩
    unfold rotateKey
    rw [hls, compressedBase_append_of _ _ _ _ _ (hsubW t it hit), compressedBase_plainWrap_cup]
    exact h
  -- the left identities of the wraps
  have hleftE : ∀ (j : ℕ) (b0 : Fin RT.letters),
      (T.word (List.map P.X.letterOf (Cat.pws r.program (dualPorts 𝐩𝐬)))
        (leftLift T.σ (List.map P.X.letterOf (Cat.pws r.program (dualPorts 𝐩𝐬)))
          (permLift (𝐎 (.tensor (𝐱 a) 𝐏)) lT)))[j]? = some b0 →
      ∃ a', 𝐋𝐄 (rotateLeft 𝐅𝐜 𝐥𝐬 oD j) a' ∧ RT.letterSort a' = RT.letterSort b0 := by
    intro j b0 hb0
    have hjl : j < 𝐥𝐬.sum := by
      have := (List.getElem?_eq_some_iff.mp hb0).1
      rwa [LiftedLetters.length_word, List.length_map, hQw, hWlen] at this
    obtain ⟨t, u, it, hit, hls, hus, hjs⟩ := hsplit j hjl
    obtain ⟨b, i', v', hwp, hob⟩ := hwrapT t it hit
    rw [hQw, wrapWord_outer_inner Cat r.program hit, hjs,
      typed_append_right T _ _ _ (by rw [List.length_append]; omega), typed_append_left T _ _ _ hus] at hb0
    have hkey : 𝐰 (Cat.pws r.program 𝐩𝐬) = (𝐰 ((c₁.reverse.drop (t + 1)).flatMap fun it => 𝐗 it) * 𝐰 (𝐗 it) *
        𝐰 ((c₁.reverse.take t).flatMap fun it => 𝐗 it))⁻¹ := by
      have h1 := congrArg (fun w => 𝐰 w) (wrapWord_outer_inner Cat r.program hit)
      simp only [List.map_append, wordPerm_append] at h1
      rw [wrapWord_eq_dual Cat r.program, rotOut_dual T P.X hσ] at h1
      rw [← h1, inv_inv]; rfl
    have hlift : permLift (𝐎 (.tensor (𝐅 b)
        (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program (dualStr 𝐊 (𝐗 it))))))
        (𝐰 ((c₁.reverse.take t).flatMap fun it => 𝐗 it) * lT) =
        leftLift T.σ (List.map P.X.letterOf ((c₁.reverse.drop (t + 1)).flatMap fun it => 𝐗 it))
          (permLift (𝐎 (.tensor (𝐱 a) 𝐏)) lT) := by
      rw [outPC_tensor, outPC_tensor, rotOut_D T P.X hσ (hXl it), hob, wrapItems_out hσ hW da0, hdaO, hj,
        wrapWord_take_inner Cat r.program, outPC_idPorts]
      simp only [List.map_append, wordPerm_append] at hkey ⊢
      rw [hkey]
      simp only [permLift, leftLift]
      group
    have h := idSlot_entry (hXl it) hwp.compR.compR.tens_l (by rw [hlift]; exact hb0)
    refine ⟨b0, ?_, rfl⟩
    unfold rotateLeft
    rw [hls, compressedBase_append_of _ _ _ _ _ (hsubW t it hit), compressedBase_plainWrap_left]
    exact h
  have hdD' := hGfam.partsDen hdr
  have hvG := hGfam.valid hvr
  refine Record.entSim_comp (Record.entSim_wingCup hσ hdualL hds hcupR hcupE) ?_
  refine Record.entSim_comp (Record.entSim_tensor (Record.entSim_wingQ hQ hleftE)
    (Record.entSim_tensor hA' (Record.entSim_wingP hσ hdualL hds hPr hcupE))) ?_
  exact Record.entSim_rotZ hσ hdualL hds hin.toE.toAt hpiece hvG hdD' hG rfl
    (by simp [Disc.front, PlusCatalogue.pws, List.flatMap_append, discLetters]) (pws_listedW Cat r.program hW _)
    hcR hid

end SymPlGH.Paper.Section14Record
