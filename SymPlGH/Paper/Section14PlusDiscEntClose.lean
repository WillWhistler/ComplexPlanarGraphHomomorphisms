module

public import SymPlGH.Paper.Section14PlusDiscEntStepsLight
public import SymPlGH.Paper.Section14PlusDiscEntLoc
public import SymPlGH.Paper.Section14PlusDiscCloseDec
public import SymPlGH.Paper.Section14PlusDiscFamilyEntTarget
public import SymPlGH.Paper.Section14PlusDiscFamilyEntPerm
public import SymPlGH.Paper.Section14PlusDiscFamilyEntId

/-!
# The typed letters of the images at a closing (Section 14.10, Lemma 14.47)

At a place of the disc of a closing `.close a n p` in the disc of the root, its disc after the cups placed later is,
inside the cups placed at the ends of its front, the pairing of the disc of its node with cups placed in it and the
identities beside the pairing widened (`DiscInsE.inner`, `DiscInnerE.pairL`). The widened identities have the output
permutations of the identities before the widening (`DiscInnerE.pair_sides`), so the right lift of the cap of the pairing
is that of the cap of the expansion. The typed letters of the expansion are then at their images: those of the node by
its invariant, those of the identities at the target of the disc (`typed_target_of_discInsAt`), read at the two sides of
the front (`typed_append_left`, `typed_append_right`), and those of the cap at the cap of the pairing
(`Record.entInvDisc_closeDisc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool}
  {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}

/-- **The sides of the inner image of a pairing**: every value `g` kept by the placing of a cup in a word is kept on the
two sides of the pairing by the cups placed inside it. -/
theorem DiscInnerE.pair_sides {β : Type} (g : List W → β)
    (hg : ∀ (V : List W) (n : ℕ) (X : List W), g (V.take n ++ (X ++ dualStr K X) ++ V.drop n) = g V)
    {d : Disc W A} {L Y R : List W} {pp : A} {E : List (List Step × List W × (List Step × ℕ × π))} :
    ∀ {G : Disc W A} {EG : List (List Step × List W × (List Step × ℕ × π))} {τ : ℕ → ℕ},
      DiscInnerE K isDisc splitAt cutAt (.pairing d L Y R pp) E G EG τ →
      ∃ (D : Disc W A) (L' R' : List W), G = .pairing D L' Y R' pp ∧ g L' = g L ∧ g R' = g R
  | _, _, _, .refl _ _ => ⟨d, L, R, rfl, rfl, rfl⟩
  | _, _, _, .cup n X _ hi _ h0 hn _ => by
      obtain ⟨D, L', R', rfl, hL, hR⟩ := DiscInnerE.pair_sides g hg hi
      have h1 := Nat.not_le.mpr hn
      by_cases h2 : n ≤ L'.length
      · refine ⟨D.insertCup K n X, L'.take n ++ (X ++ dualStr K X) ++ L'.drop n, R', ?_, by rw [hg, hL], hR⟩
        simp [Disc.insertCup, h0, h1, h2]
      · refine ⟨D.insertCup K (n + 2 * Y.length) X, L',
          R'.take (n - L'.length) ++ (X ++ dualStr K X) ++ R'.drop (n - L'.length), ?_, hL, by rw [hg, hR]⟩
        simp [Disc.insertCup, h0, h1, h2]

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section Typed

variable {P : PlusData} {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)

/-- **The typed letters of the first side of a word** are those of the side at the lift past the second side. -/
theorem typed_append_left (u v : Word) (l : H) {j : ℕ} (hj : j < u.length) :
    (T.word ((u ++ v).map P.X.letterOf) (leftLift T.σ ((u ++ v).map P.X.letterOf) l))[j]? =
      (T.word (u.map P.X.letterOf) (leftLift T.σ (u.map P.X.letterOf) (leftLift T.σ (v.map P.X.letterOf) l)))[j]? := by
  have hx : (u ++ v)[j]? = some u[j] := by
    rw [List.getElem?_append_left hj]; exact List.getElem?_eq_getElem hj
  have hx' : u[j]? = some u[j] := List.getElem?_eq_getElem hj
  rw [band_word_get T P.X.letterOf _ l hx, band_word_get T P.X.letterOf _ _ hx', List.drop_append_of_le_length hj.le]
  simp only [leftLift, List.map_append, wordPerm_append, mul_inv_rev, mul_assoc]

/-- **The typed letters of the second side of a word** are those of the side at the same lift. -/
theorem typed_append_right (u v : Word) (l : H) {j : ℕ} (hj : j < v.length) :
    (T.word ((u ++ v).map P.X.letterOf) (leftLift T.σ ((u ++ v).map P.X.letterOf) l))[u.length + j]? =
      (T.word (v.map P.X.letterOf) (leftLift T.σ (v.map P.X.letterOf) l))[j]? := by
  have hx : (u ++ v)[u.length + j]? = some v[j] := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact List.getElem?_eq_getElem hj
  have hx' : v[j]? = some v[j] := List.getElem?_eq_getElem hj
  rw [band_word_get T P.X.letterOf _ l hx, band_word_get T P.X.letterOf _ _ hx', ← List.drop_drop, List.drop_left]

end Typed

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {U : ℕ × ℕ → Prop}
  {d : ℕ} {act : H → RT.Perms → RT.Perms} {Δr : Disc Letter (Section14Composite.Piece P)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop} {dimE : ℕ → ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐱" => Record.xAt Cat K r
local notation "𝐄𝐒" => Record.EntSim Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr

/-- **The typed letters of the images at a closing.** At a closing `.close a n p` whose items split into `cd`, with
expansion `x_a ; (1_{c₁} ⊗ cap_p ⊗ 1_{d₂})`: where `ext` gives the entries of the closing there, the disc of the
closing is valid, the entries of the root are apart and read one letter at their own letter, and the disc of the root
is valid and denotes, the invariant of the typed letters of the node gives that of the closing. -/
theorem Record.entInvDisc_closeDisc (code : RT.Perms ↪ Fin d) {i o a n p : ℕ} {cd : (List Item × List Item) × (List Item × List Item)}
    (he : r.exprs[i]? = some (.close a n p))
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
    (hpiece : PieceHyps Cat r.program dimE)
    (hIa : Record.EntInvDisc Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr a o) :
    Record.EntInvDisc Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr i o := by
  intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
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
  have hhAt := hh.toAt
  obtain ⟨G, EG, Wp, s, τ, hw, hin, -, hEG⟩ := DiscInsE.inner hh
  have hL' : ∀ e ∈ (Record.letterEs' Cat K r leg cands ext a (Record.childOff Cat K r i [Step.compL] o)).1,
      UnderE [Step.compL] e (Record.letterEs' Cat K r leg cands ext i o).1 := fun e he =>
    underE_pref (by rw [hEi]; exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
  obtain ⟨D, L', R', τd, Ea, rfl, hDa, -, -, -, -, -, -, hEa⟩ := DiscInnerE.pairL hvi hL' hin
  obtain ⟨D2, L2, R2, hG2, -, hR2⟩ := DiscInnerE.pair_sides (fun w : Word => wordPerm T.σ (w.map P.X.letterOf))
    (fun V n X => by rw [dualStr_eq]; exact wordPerm_insert_cup hσ V X n) hin
  simp only [Disc.pairing.injEq] at hG2
  obtain ⟨-, -, -, rfl, -⟩ := hG2
  have hGfam := FamDiscAt.trans' hF hw.famDiscAt
  have hFv := hF.valid hvr
  have hFd := hF.partsDen hdr
  have hFsub := famDiscAt_compressedSub (Cat := Cat) (r := r) hF
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 = compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hFsub
  have hsubG : compressedSub (𝐜𝐃) (Pth ++ Wp) = some (𝐅 (.pairing D L' (Cat.flatW (r.program.word p)) R'
      ⟨.pairing, .cap (Cat.flatAddr r.program p, true), Cat.flatW (r.program.word p) ++
        WordNode.dualWord (Cat.flatW (r.program.word p)), []⟩)) := by
    rw [compressedSub_append_bind, hFsub]; exact EndWrap.sub hw
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_at code hact hone hσ hw (hF.partsDen hdr) _ _ _ _ hD
  rw [← hbaseG] at hG
  have hGt : 𝐅 (.pairing D L' (Cat.flatW (r.program.word p)) R'
      ⟨.pairing, .cap (Cat.flatAddr r.program p, true), Cat.flatW (r.program.word p) ++
        WordNode.dualWord (Cat.flatW (r.program.word p)), []⟩) = .comp (𝐅 D)
      (.tensor (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program L'))
        (.tensor (.cap (Cat.flatAddr r.program p, true))
          (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program R')))) := by
    simp [Disc.term, flatten]
  beta_reduce at hG
  rw [hGt] at hG hsubG
  have hbL : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.compL]) 0 = compressedBase (𝐜𝐃) (Pth ++ Wp) 0 := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG]; simp [compressedBase]
  rw [hx] at hT ⊢
  -- the node
  have hA := hIa _ _ _ hT.compL _ _ _ _
    ⟨da0, hda', FamDiscAt.trans' hGfam (.pairing .self), by rw [← hoa]; exact hDa,
      fun e he => underE_trans3 (hEa e he) hEG hroot⟩ _ _ _ (hbL ▸ hG.compL) hl
  refine Record.entSim_comp hA ?_
  -- the identities and the cap
  have hfront : Disc.front 𝐊 (Disc.pairing da0 (discLetters Cat r.program cd.1.1) (Cat.flatW (r.program.word p))
      (discLetters Cat r.program cd.2.2) ⟨.pairing, .cap (Cat.flatAddr r.program p, true),
        Cat.flatW (r.program.word p) ++ WordNode.dualWord (Cat.flatW (r.program.word p)), []⟩) =
      discLetters Cat r.program cd.1.1 ++ discLetters Cat r.program cd.2.2 := by
    simp [Disc.front]
  have hcap1 : 𝐎 (CExpr.cap (Cat.flatAddr r.program p, true) : CExpr P.R.signature) = 1 := rfl
  refine Record.entSim_tensor ?_ (Record.entSim_tensor ?_ ?_)
  · -- the identities of the first part
    refine Record.entSim_idPorts_of_entry fun x j h1 h2 hx b hb => ?_
    have hm : ([], [], [], o + leafCount (𝐱 a), LetterPart.front (portLens 𝐖 (Cat.ports r.program cd.1.1)) 0 0
        none) ∈ (Record.letterEs' Cat K r leg cands ext i o).1 := by
      rw [hEi, ← hoL]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have hj : j < (discLetters Cat r.program cd.1.1).length := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      simpa [LiftedLetters.length_word, discLetters] using this
    have hmap := letterMapD'_front_ins hext hap hvr hdr hF hh hroot hm h1 h2 rfl
      (by rw [hfront, List.length_append]; omega)
    rw [Nat.zero_add] at hmap
    refine typed_target_of_discInsAt hσ hhAt hpiece hFv hFd hD hmap ?_
    rw [hfront, typed_append_left T _ _ lD hj]
    rw [outPC_tensor, outPC_idPorts, hcap1, mul_one] at hb
    simpa [discLetters, permLift, leftLift, hl] using hb
  · -- the cap
    intro x b hxU ⟨e, hem, k, hk⟩
    simp only [leafInfo, List.mem_singleton] at hem
    subst hem
    rcases hk with ⟨hk1, hk2⟩ | ⟨hk1, -⟩
    swap
    · simp [runTgt] at hk1
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [List.getElem?_map] using hk1)
    set oZ := compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (𝐅 D) with hoZ
    obtain ⟨hy1, hy2, hy3⟩ := runSrc_cap_at Cat r.program _ _
      (oZ + leafCount (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program L'))) _ y hy
    have hmE : partL [Step.compR, Step.tens_r, Step.tens_l] y.1.1 (.ext rotOneTag [y.1.2, 0, y.1.2]) ∈
        (Record.letterEs' Cat K r leg cands ext i o).1 := by
      rw [hEi]
      refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
      exact idxEntries_mem (o := Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o) (nLeaves := 1)
        (bound := (portWordAt 𝐖 (Cat.flatAddr r.program p, true)).length)
        (idx := fun x => if x.1 = Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o then
          some x.2 else none)
        (tgt := fun q => ([Step.compR, Step.tens_r, Step.tens_l], 0, q)) (x := y.1) (j := y.1.2)
        (by simp [hy1, hoC]) (by rw [hy1, hoC]) (by rw [hy1, hoC]; omega) hy2
    have hU := (DiscInnerE.pairCap_entry (underE_of_mem hmE) rfl hin).2
    have hrd := LetterReadAt.of_under (Δ := Δr) hGfam (fun e he => UnderE.trans (hEG e he) hroot) hU
      (b := oZ + leafCount (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program L')))
      (by simp [partL, flatten, Disc.term, compressedBase, hoZ]) rfl
    have hM := LetterReadAt.one hext hap hg (x := y.1) hrd
    have hidG := (hGfam.partsDen hdr).2
    have hRl : Cat.Listed R' := hidG R' (by simp [Disc.term, Term.idents])
    have hlift : permLift (𝐎 (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program R'))) lD =
        permLift (𝐎 (Cat.idPorts r.program (Cat.ports r.program cd.2.2))) lT := by
      rw [rotOut_id T P.X hRl, outPC_idPorts, hl]
      exact congrArg (fun h => permLift h lD) hR2
    refine ⟨b, ?_, rfl⟩
    rw [hM]
    apply LeafEntry.mono (leafInfo_sub_of_posAtL hG.compR.tens_r.tens_l)
    refine ⟨_, List.mem_singleton_self _, k, .inl ⟨?_, ?_⟩⟩
    · simp only [Nat.add_zero]; rw [hy3]; rfl
    · rw [hlift]; exact hk2
  · -- the identities of the second part
    refine Record.entSim_idPorts_of_entry fun x j h1 h2 hx b hb => ?_
    have hm : ([], [], [], o + leafCount (𝐱 a) + leafCount (Cat.idPorts r.program (Cat.ports r.program cd.1.1)) + 1,
        LetterPart.front (portLens 𝐖 (Cat.ports r.program cd.2.2)) (discLetters Cat r.program cd.1.1).length 0
        none) ∈ (Record.letterEs' Cat K r leg cands ext i o).1 := by
      rw [hEi, ← hoR]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
    have hj : j < (discLetters Cat r.program cd.2.2).length := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      simpa [LiftedLetters.length_word, discLetters] using this
    have hmap := letterMapD'_front_ins hext hap hvr hdr hF hh hroot hm h1 h2 rfl
      (by rw [hfront, List.length_append]; omega)
    refine typed_target_of_discInsAt hσ hhAt hpiece hFv hFd hD hmap ?_
    rw [hfront, typed_append_right T _ _ lD hj, ← hl]
    simpa [discLetters] using hb

end SymPlGH.Paper.Section14Record
