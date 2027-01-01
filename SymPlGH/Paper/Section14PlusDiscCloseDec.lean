module

public import SymPlGH.Paper.Section14PlusDiscCloseInv
public import SymPlGH.Paper.Section14PlusDiscCloseCap
public import SymPlGH.Paper.Section14PlusDiscCloseNode
public import SymPlGH.Paper.Section14PlusDiscRotatePlaced
public import SymPlGH.Paper.Section14PlusDiscRotateSim
public import SymPlGH.Paper.Section14PlusDiscNodeChildPair
public import SymPlGH.Paper.Section14PlusDiscFamilySyncLookup
public import SymPlGH.Paper.Section14PlusDiscFamilySurfRead
public import SymPlGH.Paper.Section14PlusDiscFamilySurfCore
public import SymPlGH.Paper.Section14PlusDiscFamilyInsSeq
public import SymPlGH.Paper.Section14PlusDiscNodeTyping
public import SymPlGH.Paper.Section14PlusRootSimFacts

/-!
# The places of a closing in the disc of the root (Section 14.10, Lemma 14.47)

At a place of the disc of a closing in the disc of the root (`Record.DLinkDisc`), its disc after the cups placed later
is, inside the cups placed at the ends of its front, the pairing of the disc of its node with cups placed in it and the
identities beside the pairing widened (`DiscInsE.inner`, `DiscInnerE.pairL`). The letters of the closing are read in
that pairing: the identities through the entries of the target of the disc (`letterMapD'_front_ins`), the cap through
its entries, which stay at the cap of the pairing (`DiscInnerE.pairCap_entry`). This gives the places asked for by the
step of a closing, and the step (`Record.nodeInvDisc_closeDisc`).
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

/-- **The entries of a closing** `.close a n p` whose items split into `cd`: those of its node under the first arm of the
pairing, then those of its ports. -/
theorem Record.letterEs'_close {i o a n p : ℕ} {cd : (List Item × List Item) × (List Item × List Item)}
    (he : r.exprs[i]? = some (.close a n p)) (ha : a < i)
    (hcd : ((r.exprLegs K a).bind fun la => (splitItems r.program n la.2).bind fun c =>
      (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = some cd)
    (hE : ∀ o sub, ext i o sub = Record.closeLetterEs Cat K r i o sub) :
    (Record.letterEs' Cat K r leg cands ext i o).1 =
      prefL [Step.compL] (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compL] o)).1 ++
        closePortEntries Cat r.program cd.1.1 cd.2.2 p (Record.childOff Cat K r i [Step.compR, Step.tens_l] o)
          (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o)
          (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o) := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
  simp only [he']
  rw [hE]
  unfold Record.closeLetterEs
  rw [he]
  dsimp only
  rw [hcd]
  simp [ha]

section Step

variable {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐱" => Record.xAt Cat K r

/-- **The step of a closing from its entries.** At a closing `.close a n p` whose items split into `cd` (the items
`c₁` before the paired parts, `d₂` after them), with expansion `x_a ; (1_{c₁} ⊗ cap_p ⊗ 1_{d₂})`: where `ext` gives the
entries of the closing there, the disc of the closing is valid, the entries of the root are apart and read one letter at
their own letter, the disc of the root is valid and denotes, and the output of the node is that of the part below it,
the invariant of the node gives the invariant of the closing. -/
theorem Record.nodeInvDisc_closeDisc {i o a n p : ℕ} {cd : (List Item × List Item) × (List Item × List Item)}
    (he : r.exprs[i]? = some (.close a n p)) (hpw : p < r.program.length)
    (hcd : ((r.exprLegs K a).bind fun la => (splitItems r.program n la.2).bind fun c =>
      (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = some cd)
    (hx : 𝐱 i = .comp (𝐱 a) (.tensor (Cat.idPorts r.program (Cat.ports r.program cd.1.1))
      (.tensor (.cap (Cat.flatAddr r.program p, true)) (Cat.idPorts r.program (Cat.ports r.program cd.2.2)))))
    (hE : ∀ o sub, ext i o sub = Record.closeLetterEs Cat K r i o sub)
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
    (hoT : 𝐎 (𝐱 a) = 𝐎 (.tensor (Cat.idPorts r.program (Cat.ports r.program cd.1.1))
      (.tensor (.cap (Cat.flatAddr r.program p, true)) (Cat.idPorts r.program (Cat.ports r.program cd.2.2)))))
    (hIa : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr a o) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o := by
  have hoa : Record.childOff Cat K r i [Step.compL] o = o := by simp [Record.childOff, hx, compressedBase]
  have hoL : Record.childOff Cat K r i [Step.compR, Step.tens_l] o = o + leafCount (𝐱 a) := by
    simp [Record.childOff, hx, compressedBase]
  have hoC : Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o =
      o + leafCount (𝐱 a) + leafCount (Cat.idPorts r.program (Cat.ports r.program cd.1.1)) := by
    simp [Record.childOff, hx, compressedBase]
  have hoR : Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o =
      o + leafCount (𝐱 a) + leafCount (Cat.idPorts r.program (Cat.ports r.program cd.1.1)) + 1 := by
    simp [Record.childOff, hx, compressedBase, leafCount]
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have ha : a < i := by
    by_contra ha
    have hn : r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K i = none := by
      rw [plusAt_eq _ _ _ _ _ hi, he']; simp [PlusCatalogue.nodePlus, ha]
    have hx' := hx
    simp [Record.xAt, hn] at hx'
  refine Record.nodeInvDisc_close ⟨ha, hx⟩ hact hone hcup
    (BendsListed.of_targets Cat fun a ha => (hdr.1 a ha).2.2) he0 hoT ?_ hIa
  intro Pth F σ E' hlink
  obtain ⟨Δi, hΔi, hF, hh, hroot⟩ := hlink
  have hP := Record.partsAt'_close Cat K r leg cands he
  rcases hda : (Record.envParts' Cat leg cands K r i a).disc with _ | da0
  · rw [hP, hda] at hΔi; simp at hΔi
  have hΔi' := hΔi
  rw [hP, hda, hcd] at hΔi
  simp only [discParts, Option.some.injEq] at hΔi
  subst hΔi
  have hvi := hv _ hΔi'
  obtain ⟨-, hda'⟩ := envParts'_disc Cat leg cands K r hda
  have hEi := Record.letterEs'_close (leg := leg) (cands := cands) he ha hcd hE (o := o)
  obtain ⟨G, EG, Wp, s, τ, hw, hin, hστ, hEG⟩ := DiscInsE.inner hh
  have hL' : ∀ e ∈ (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compL] o)).1,
      UnderE [Step.compL] e (Record.letterEs' Cat K r leg cands ext i o).1 := fun e he =>
    underE_pref (by rw [hEi]; exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
  obtain ⟨D, L', R', τd, Ea, rfl, hD, hLL, hτL, hτR, hdL, hdY, hdR, hEa⟩ := DiscInnerE.pairL hvi hL' hin
  have hGfam := FamDiscAt.trans' hF hw.famDiscAt
  have hFv := hF.valid hvr
  have hFd := hF.partsDen hdr
  have hFsub := famDiscAt_compressedSub (Cat := Cat) (r := r) hF
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 = compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hFsub
  have hlenL : ∀ c : List Item, (discLetters Cat r.program c).length = (portLens 𝐖 (Cat.ports r.program c)).sum := by
    intro c; simp [discLetters, portLens, PlusCatalogue.pws, List.length_flatMap]
  have hT1 : ∀ o', (runTgt 𝐖 (Cat.idPorts r.program (Cat.ports r.program cd.1.1)) o').length =
      (discLetters Cat r.program cd.1.1).length := fun o' => by
    rw [← runSrc_idPortsR, wireIdents_length, hlenL]
  have hT2 : ∀ o', (runTgt 𝐖 (Cat.idPorts r.program (Cat.ports r.program cd.2.2)) o').length =
      (discLetters Cat r.program cd.2.2).length := fun o' => by
    rw [← runSrc_idPortsR, wireIdents_length, hlenL]
  have hfront : (Disc.front 𝐊 (Disc.pairing da0 (discLetters Cat r.program cd.1.1) (Cat.flatW (r.program.word p))
      (discLetters Cat r.program cd.2.2) ⟨.pairing, .cap (Cat.flatAddr r.program p, true),
        Cat.flatW (r.program.word p) ++ WordNode.dualWord (Cat.flatW (r.program.word p)), []⟩)).length =
      (discLetters Cat r.program cd.1.1).length + (discLetters Cat r.program cd.2.2).length := by
    simp [Disc.front]
  have htgt : ∀ k (x : (ℕ × ℕ) × Bool), (runTgt 𝐖 (.tensor (Cat.idPorts r.program (Cat.ports r.program cd.1.1))
      (.tensor (.cap (Cat.flatAddr r.program p, true)) (Cat.idPorts r.program (Cat.ports r.program cd.2.2))))
      (o + leafCount (𝐱 a)))[k]? = some x → U x.1 →
      ((runTgt 𝐖 (flatten Cat r.program (.tensor (.ident L') (.tensor (.atom ⟨.pairing,
        .cap (Cat.flatAddr r.program p, true), Cat.flatW (r.program.word p) ++
          WordNode.dualWord (Cat.flatW (r.program.word p)), []⟩) (.ident R'))))
        (compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (𝐅 D))).map Prod.fst)[τ k]? = some (𝐌 x.1) := by
    intro k x hx hu
    have hEt : runTgt 𝐖 (.tensor (Cat.idPorts r.program (Cat.ports r.program cd.1.1))
        (.tensor (.cap (Cat.flatAddr r.program p, true)) (Cat.idPorts r.program (Cat.ports r.program cd.2.2))))
        (o + leafCount (𝐱 a)) =
        runTgt 𝐖 (Cat.idPorts r.program (Cat.ports r.program cd.1.1)) (o + leafCount (𝐱 a)) ++
          ([] ++ runTgt 𝐖 (Cat.idPorts r.program (Cat.ports r.program cd.2.2))
            (o + leafCount (𝐱 a) + leafCount (Cat.idPorts r.program (Cat.ports r.program cd.1.1)) + 1)) := rfl
    rw [hEt, List.nil_append] at hx
    have hkb : k < (discLetters Cat r.program cd.1.1).length + (discLetters Cat r.program cd.2.2).length := by
      have := (List.getElem?_eq_some_iff.mp hx).1
      rw [List.length_append, hT1, hT2] at this; exact this
    have hread : ((runTgt 𝐖 (𝐅 F) (compressedBase (𝐜𝐃) Pth 0))[σ k]?).map Prod.fst = some (𝐌 x.1) := by
      by_cases hk1 : k < (discLetters Cat r.program cd.1.1).length
      · rw [List.getElem?_append_left (by rw [hT1]; exact hk1)] at hx
        obtain ⟨ho, hj⟩ := identsLetter_tgt Cat r.program _ _ _ _ hx
        have hm : ([], [], [], o + leafCount (𝐱 a), LetterPart.front (portLens 𝐖 (Cat.ports r.program cd.1.1)) 0 0
            none) ∈ (Record.letterEs' Cat K r leg cands ext i o).1 := by
          rw [hEi, ← hoL]; exact List.mem_append_right _ (List.mem_cons_self ..)
        have h := letterMapD'_front_ins hext hap hvr hdr hF hh hroot hm ho hj rfl (by rw [hfront]; omega)
        simpa using h
      · rw [List.getElem?_append_right (by rw [hT1]; omega), hT1] at hx
        obtain ⟨ho, hj⟩ := identsLetter_tgt Cat r.program _ _ _ _ hx
        have hm : ([], [], [], o + leafCount (𝐱 a) + leafCount (Cat.idPorts r.program (Cat.ports r.program cd.1.1)) + 1,
            LetterPart.front (portLens 𝐖 (Cat.ports r.program cd.2.2)) (discLetters Cat r.program cd.1.1).length 0
            none) ∈ (Record.letterEs' Cat K r leg cands ext i o).1 := by
          rw [hEi, ← hoR]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
        have h := letterMapD'_front_ins hext hap hvr hdr hF hh hroot hm ho hj rfl (by rw [hfront]; omega)
        rwa [show (discLetters Cat r.program cd.1.1).length + (k - (discLetters Cat r.program cd.1.1).length) = k by
          omega] at h
    rw [hστ k (by rw [hfront]; exact hkb)] at hread
    have hτk := (hin.toE.toAt.slot (by rw [hfront]; exact hkb)).1
    rw [EndWrap.get hw hFv hFd _ _ hτk, ← hbaseG] at hread
    rw [List.getElem?_map]
    exact hread
  have hY : (portWordAt 𝐖 (Cat.flatAddr r.program p, true)).length = (Cat.flatW (r.program.word p)).length := by
    rw [bLam_dual, PlusCatalogue.bLam, portWordAt_flatAddr_false (Cat := Cat) (ws := r.program) hpw]
  have hidG := (hGfam.partsDen hdr).2
  have hLl : Cat.Listed L' := hidG L' (by simp [Disc.term, Term.idents])
  have hRl : Cat.Listed R' := hidG R' (by simp [Disc.term, Term.idents])
  have hS1 : ∀ o', (runSrc 𝐖 (Cat.idPorts r.program (Cat.ports r.program cd.1.1)) o').length =
      (discLetters Cat r.program cd.1.1).length := fun o' => by rw [wireIdents_length, hlenL]
  have hSL : ∀ o', (runSrc 𝐖 (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program L')) o').length =
      L'.length := fun o' => by rw [rotPos_ends, bandIds_tgt Cat r.program _ hLl]
  have hTL : ∀ o', (runTgt 𝐖 (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program L')) o').length =
      L'.length := fun o' => by rw [bandIds_tgt Cat r.program _ hLl]
  have hcapl : ∀ o', (runSrc 𝐖 (CExpr.cap (Cat.flatAddr r.program p, true) : CExpr P.R.signature) o').length =
      2 * (Cat.flatW (r.program.word p)).length := by
    intro o'; simp only [runSrc, lettersAt, List.length_append, List.length_reverse, List.length_map,
      List.length_range]; rw [hY]; omega
  refine ⟨_, D, Wp, s, τ, τd, L', _, R', _, Ea, hw, rfl, ?_, ?_, ?_, ?_, htgt, ?_, ?_⟩
  · intro k hk
    apply hστ k
    rw [hfront]
    have hEt : runTgt 𝐖 (𝐱 i) o =
        runTgt 𝐖 (Cat.idPorts r.program (Cat.ports r.program cd.1.1)) (o + leafCount (𝐱 a)) ++
          ([] ++ runTgt 𝐖 (Cat.idPorts r.program (Cat.ports r.program cd.2.2))
            (o + leafCount (𝐱 a) + leafCount (Cat.idPorts r.program (Cat.ports r.program cd.1.1)) + 1)) := by
      rw [hx]; rfl
    rw [hEt, List.length_append, List.nil_append, hT1, hT2] at hk
    exact hk
  · refine ⟨da0, hda', FamDiscAt.trans' hGfam (.pairing .self), by rw [← hoa]; exact hD,
      fun e he => underE_trans3 (hEa e he) hEG hroot⟩
  · have hag := DiscIns.agree (code := code) (d := d) hact hone hσ hin.toE.toAt.forget (bendsListed_of_famDiscAt hdr hGfam)
    have h2 := hag.output
    simp only [flatten, Disc.term, outPC_comp] at h2
    rw [hoT]
    simp only [flatten] at h2 ⊢
    rw [← h2, outPC_tensor, outPC_tensor, outPC_tensor, outPC_tensor, outPC_idPorts, outPC_idPorts,
      rotOut_id T P.X (w := discLetters Cat r.program cd.1.1) (pws_listedW Cat r.program hW _),
      rotOut_id T P.X (w := discLetters Cat r.program cd.2.2) (pws_listedW Cat r.program hW _)]
    rfl
  · intro k b hb hu
    have hEs : runSrc 𝐖 (.tensor (Cat.idPorts r.program (Cat.ports r.program cd.1.1))
        (.tensor (.cap (Cat.flatAddr r.program p, true)) (Cat.idPorts r.program (Cat.ports r.program cd.2.2))))
        (o + leafCount (𝐱 a)) =
        runSrc 𝐖 (Cat.idPorts r.program (Cat.ports r.program cd.1.1)) (o + leafCount (𝐱 a)) ++
          (runSrc 𝐖 (CExpr.cap (Cat.flatAddr r.program p, true))
              (o + leafCount (𝐱 a) + leafCount (Cat.idPorts r.program (Cat.ports r.program cd.1.1))) ++
            runSrc 𝐖 (Cat.idPorts r.program (Cat.ports r.program cd.2.2))
              (o + leafCount (𝐱 a) + leafCount (Cat.idPorts r.program (Cat.ports r.program cd.1.1)) + 1)) := rfl
    have hEt : runTgt 𝐖 (.tensor (Cat.idPorts r.program (Cat.ports r.program cd.1.1))
        (.tensor (.cap (Cat.flatAddr r.program p, true)) (Cat.idPorts r.program (Cat.ports r.program cd.2.2))))
        (o + leafCount (𝐱 a)) =
        runTgt 𝐖 (Cat.idPorts r.program (Cat.ports r.program cd.1.1)) (o + leafCount (𝐱 a)) ++
          ([] ++ runTgt 𝐖 (Cat.idPorts r.program (Cat.ports r.program cd.2.2))
            (o + leafCount (𝐱 a) + leafCount (Cat.idPorts r.program (Cat.ports r.program cd.1.1)) + 1)) := rfl
    set oZ := compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (𝐅 D) with hoZ
    have hZs : runSrc 𝐖 (flatten Cat r.program (.tensor (.ident L') (.tensor (.atom ⟨.pairing,
        .cap (Cat.flatAddr r.program p, true), Cat.flatW (r.program.word p) ++
          WordNode.dualWord (Cat.flatW (r.program.word p)), []⟩) (.ident R')))) oZ =
        runSrc 𝐖 (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program L')) oZ ++
          (runSrc 𝐖 (CExpr.cap (Cat.flatAddr r.program p, true))
              (oZ + leafCount (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program L'))) ++
            runSrc 𝐖 (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program R'))
              (oZ + leafCount (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program L')) + 1)) := rfl
    have hZt : runTgt 𝐖 (flatten Cat r.program (.tensor (.ident L') (.tensor (.atom ⟨.pairing,
        .cap (Cat.flatAddr r.program p, true), Cat.flatW (r.program.word p) ++
          WordNode.dualWord (Cat.flatW (r.program.word p)), []⟩) (.ident R')))) oZ =
        runTgt 𝐖 (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program L')) oZ ++
          ([] ++ runTgt 𝐖 (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program R'))
              (oZ + leafCount (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program L')) + 1)) := rfl
    rw [List.getElem?_map] at hb
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [hEs] at hy
    rw [hZs, List.map_append]
    by_cases hk1 : k < (discLetters Cat r.program cd.1.1).length
    · rw [List.getElem?_append_left (by rw [hS1]; exact hk1)] at hy
      have hyT : (runTgt 𝐖 (.tensor (Cat.idPorts r.program (Cat.ports r.program cd.1.1))
          (.tensor (.cap (Cat.flatAddr r.program p, true)) (Cat.idPorts r.program (Cat.ports r.program cd.2.2))))
          (o + leafCount (𝐱 a)))[k]? = some y := by
        rw [hEt, List.getElem?_append_left (by rw [hT1]; exact hk1), ← runSrc_idPortsR]; exact hy
      have h := htgt k y hyT hu
      have hτ := hτL k hk1
      rw [hZt, List.map_append, List.getElem?_append_left (by rw [List.length_map, hTL]; exact hτ)] at h
      rw [hdL k hk1, List.getElem?_append_left (by rw [List.length_map, hSL]; exact hτ), rotPos_ends]
      exact h
    by_cases hk2 : k < (discLetters Cat r.program cd.1.1).length + 2 * (Cat.flatW (r.program.word p)).length
    · rw [List.getElem?_append_right (by rw [hS1]; omega), hS1,
        List.getElem?_append_left (by rw [hcapl]; omega)] at hy
      obtain ⟨h1, h2, h3⟩ := runSrc_cap_at Cat r.program _ _
        (oZ + leafCount (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program L'))) _ y hy
      have hm : partL [Step.compR, Step.tens_r, Step.tens_l] y.1.1 (.ext rotOneTag [y.1.2, 0, y.1.2]) ∈
          (Record.letterEs' Cat K r leg cands ext i o).1 := by
        rw [hEi]
        refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
        exact idxEntries_mem (o := Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o) (nLeaves := 1)
          (bound := (portWordAt 𝐖 (Cat.flatAddr r.program p, true)).length)
          (idx := fun x => if x.1 = Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o then
            some x.2 else none)
          (tgt := fun q => ([Step.compR, Step.tens_r, Step.tens_l], 0, q)) (x := y.1) (j := y.1.2)
          (by simp [h1, hoC]) (by rw [h1, hoC]) (by rw [h1, hoC]; omega) h2
      have hU := (DiscInnerE.pairCap_entry (underE_of_mem hm) rfl hin).2
      have hrd := LetterReadAt.of_under (Δ := Δr) hGfam (fun e he => UnderE.trans (hEG e he) hroot) hU
        (b := oZ + leafCount (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program L')))
        (by simp [partL, flatten, Disc.term, compressedBase, hoZ]) rfl
      have hM := LetterReadAt.one hext hap hg (x := y.1) hrd
      rw [hdY k (by omega) (by omega), List.getElem?_append_right (by rw [List.length_map, hSL]; omega),
        List.length_map, hSL, List.map_append, List.getElem?_append_left (by rw [List.length_map, hcapl]; omega),
        show k + (L'.length - (discLetters Cat r.program cd.1.1).length) - L'.length =
          k - (discLetters Cat r.program cd.1.1).length by omega, List.getElem?_map, h3, hM]
      rfl
    · rw [List.getElem?_append_right (by rw [hS1]; omega), hS1,
        List.getElem?_append_right (by rw [hcapl]; omega), hcapl] at hy
      have hyT : (runTgt 𝐖 (.tensor (Cat.idPorts r.program (Cat.ports r.program cd.1.1))
          (.tensor (.cap (Cat.flatAddr r.program p, true)) (Cat.idPorts r.program (Cat.ports r.program cd.2.2))))
          (o + leafCount (𝐱 a)))[k - 2 * (Cat.flatW (r.program.word p)).length]? = some y := by
        rw [hEt, List.getElem?_append_right (by rw [hT1]; omega), hT1, List.nil_append, ← runSrc_idPortsR,
          show k - 2 * (Cat.flatW (r.program.word p)).length - (discLetters Cat r.program cd.1.1).length =
            k - (discLetters Cat r.program cd.1.1).length - 2 * (Cat.flatW (r.program.word p)).length by omega]
        exact hy
      have h := htgt _ y hyT hu
      have hτ := hτR (k - 2 * (Cat.flatW (r.program.word p)).length) (by omega)
      rw [hZt, List.map_append, List.getElem?_append_right (by rw [List.length_map, hTL]; omega),
        List.length_map, hTL, List.nil_append] at h
      rw [hdR k (by omega), List.getElem?_append_right (by rw [List.length_map, hSL]; omega), List.length_map, hSL,
        List.map_append, List.getElem?_append_right (by rw [List.length_map, hcapl]; omega), List.length_map, hcapl,
        rotPos_ends,
        show τ (k - 2 * (Cat.flatW (r.program.word p)).length) + 2 * (Cat.flatW (r.program.word p)).length -
          L'.length - 2 * (Cat.flatW (r.program.word p)).length =
            τ (k - 2 * (Cat.flatW (r.program.word p)).length) - L'.length by omega]
      exact h
  · exact Occless.occFree (⟨occless_idPorts Cat r.program _, trivial, occless_idPorts Cat r.program _⟩ :
      Occless (flatten Cat r.program (.tensor (.ident L') (.tensor (.atom ⟨.pairing,
        .cap (Cat.flatAddr r.program p, true), Cat.flatW (r.program.word p) ++
          WordNode.dualWord (Cat.flatW (r.program.word p)), []⟩) (.ident R')))))
  · simp [nVars, CExpr.varKinds, flatten]

/-- **The step of a closing from its entries and the values of the nodes**: as `Record.nodeInvDisc_closeDisc`, the
output of the node and the words of the program coming from the values of the nodes (`Record.close_child`). -/
theorem Record.nodeInvDisc_closeVal {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ} {i o a n p : ℕ}
    {cd : (List Item × List Item) × (List Item × List Item)}
    (he : r.exprs[i]? = some (.close a n p)) (hpw : p < r.program.length)
    (hcd : ((r.exprLegs K a).bind fun la => (splitItems r.program n la.2).bind fun c =>
      (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = some cd)
    (hx : 𝐱 i = .comp (𝐱 a) (.tensor (Cat.idPorts r.program (Cat.ports r.program cd.1.1))
      (.tensor (.cap (Cat.flatAddr r.program p, true)) (Cat.idPorts r.program (Cat.ports r.program cd.2.2)))))
    (hE : ∀ o sub, ext i o sub = Record.closeLetterEs Cat K r i o sub)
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
    (hIa : Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr a o) :
    Record.NodeInvDisc Cat K r leg cands ext extMap T code act 𝐈 𝐎 P.X passes U yT yD Δr i o := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  have hP := Record.partsAt'_close Cat K r leg cands he
  rcases hda : (Record.envParts' Cat leg cands K r i a).disc with _ | da0
  · intro _ _ _ _ _ _ _ _ hlink
    obtain ⟨Δ, hΔ, -⟩ := hlink
    rw [hP, hda] at hΔ; simp at hΔ
  have hΔ : (Record.partsAt' Cat leg cands K r i).disc = some (.pairing da0 (discLetters Cat r.program cd.1.1)
      (Cat.flatW (r.program.word p)) (discLetters Cat r.program cd.2.2) ⟨.pairing, .cap (Cat.flatAddr r.program p, true),
        Cat.flatW (r.program.word p) ++ WordNode.dualWord (Cat.flatW (r.program.word p)), []⟩) := by
    rw [hP, hda, hcd]; rfl
  obtain ⟨ha, hda'⟩ := envParts'_disc Cat leg cands K r hda
  have hc : ∃ c, r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K a =
      some c := by
    rcases hca : r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K a with
      _ | c
    · have hn : r.plusAt Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K i =
          none := by
        rw [plusAt_eq _ _ _ _ _ hi, he']; simp [PlusCatalogue.nodePlus, ha, hca]
      have hx' := hx
      simp [Record.xAt, hn] at hx'
    · exact ⟨c, rfl⟩
  obtain ⟨c, hc⟩ := hc
  have hoT := (Record.close_child (T := T) HD hnc hrot hS hσ hi (by omega) hc (Cat.flatAddr r.program p, true) hΔ
    hda').1
  exact Record.nodeInvDisc_closeDisc he hpw hcd hx hE hv hvr hdr hext hap hg hact hone hσ hcup he0 HD.pieces.listed
    hoT hIa

end Step

end SymPlGH.Paper.Section14Record
