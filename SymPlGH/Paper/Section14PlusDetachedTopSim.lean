module

public import SymPlGH.Paper.Section14PlusDetachedTopParts
public import SymPlGH.Paper.Section14PlusDetachedCrossLeftStrand
public import SymPlGH.Paper.Section14PlusDetachedSimCopy
public import SymPlGH.Paper.Section14PlusDetachedSimCrossing
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupSide

/-!
# The last local tensor of a detached tree simulated by its disc (Section 14.10, Lemma 14.47)

The expansion of a detached tree on the wire `m` is
`incl ; (1_{A^∨} ⊗ (one ; φ) ⊗ 1_A) ; (1_{A^∨} ⊗ χ_Y) ; (two ⊗ 1_Y)`, its disc written out
`T_top ; (D_φ ⊗ 1)` with the last local tensor
`T_top = incl ; (1_{A^∨} ⊗ one ⊗ 1_A) ; (((1_{A^∨} ⊗ cup_A) ; (two ⊗ 1_{A^∨})) ⊗ 1_A ⊗ 1_A)`.
The letters of `incl`, `one` and `two` go to their copies in `T_top`; a letter of `χ_Y` or of `1_Y` off the colour
letter goes where the letter of the target of `φ` of its letter of the string goes. When the tree map `φ` is
simulated by the disc `D_φ`, the expansion is simulated by the written-out disc (`nodeSimS_detTop`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The expression of the last local tensor of a detached tree** (`topPiece`). -/
def detTopE (s : Bool) (incl one two : CExpr P.R.signature) : CExpr P.R.signature :=
  .comp incl (.comp (.tensor (.identity (Cat.colourPort ws s true))
      (.tensor one (.identity (Cat.colourPort ws s false))))
    (.tensor (.comp (.tensor (.identity (Cat.colourPort ws s true)) (.cup (Cat.colourPort ws s false)))
        (.tensor two (.identity (Cat.colourPort ws s true))))
      (.tensor (.identity (Cat.colourPort ws s false)) (.identity (Cat.colourPort ws s false)))))

theorem topPiece_expr (s : Bool) (U : Word) (incl one two : CExpr P.R.signature) :
    (topPiece Cat ws s U incl one two).expr = detTopE Cat ws s incl one two := rfl

variable {Cat ws} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop} {cT cD : CExpr P.R.signature} {yT yD : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐓" => TSideSim T code act inProgram outP X 𝐖 (plusPasses 𝐖) lm U cT cD yT yD
local notation "𝐰" => WireMove T code act inProgram outP X 𝐖 (plusPasses 𝐖) 1 cD yD

theorem detSrcMoves_comp (ρ : H) (f g : CExpr P.R.signature) (vb : ℕ) (y : List (Fin d)) (j : ℕ) :
    srcMoves T code act inProgram outP X 𝐖 ρ (.comp f g) vb y j =
      srcMoves T code act inProgram outP X 𝐖 ρ f vb y j := by
  rw [srcMoves]

theorem detSrcMoves_tensorR (ρ : H) (f g : CExpr P.R.signature) (vb : ℕ) (y : List (Fin d)) {j : ℕ}
    (hj : ¬ j < inLen 𝐖 f) :
    srcMoves T code act inProgram outP X 𝐖 ρ (.tensor f g) vb y j =
      srcMoves T code act inProgram outP X 𝐖 ρ g (vb + nVars f) y (j - inLen 𝐖 f) := by
  rw [srcMoves, if_neg hj]

theorem detPosAt_congr {c e : CExpr P.R.signature} {o o' i vb : ℕ} (h : PosAt c e o i vb) (ho : o = o') :
    PosAt c e o' i vb := ho ▸ h

theorem detTSide_congr {e : CExpr P.R.signature} {o o' vb : ℕ} {l : H} (h : 𝐓 e o vb l) (ho : o = o') :
    𝐓 e o' vb l := ho ▸ h

theorem detRunTgt_congr {c : CExpr P.R.signature} {o o' : ℕ} (h : o = o') : runTgt 𝐖 c o = runTgt 𝐖 c o' :=
  h ▸ rfl

theorem detRunSrc_congr {c : CExpr P.R.signature} {o o' : ℕ} (h : o = o') : runSrc 𝐖 c o = runSrc 𝐖 c o' :=
  h ▸ rfl

theorem leafCount_identity' (p : ℕ × Bool) : leafCount (CExpr.identity (S := P.R.signature) p) = 1 := rfl

variable {s : Bool} {Y : List (ℕ × Bool)} {incl one tm two : CExpr P.R.signature}

local notation "𝐢𝐀" => CExpr.identity (S := P.R.signature) (Cat.colourPort ws s true)
local notation "𝐢𝐁" => CExpr.identity (S := P.R.signature) (Cat.colourPort ws s false)
local notation "𝐂𝐋" => Cat.crossLeft ws s false Y
local notation "𝐈𝐘" => Cat.idPorts ws Y
local notation "𝐋𝐢" => leafCount incl
local notation "𝐋𝐨" => leafCount one
local notation "𝐨𝐓" => o + leafCount incl + 1 + leafCount one
local notation "𝐨𝐂" => o + leafCount incl + 1 + leafCount one + leafCount tm + 2
local notation "𝐨𝟐" => o + leafCount incl + 1 + leafCount one + leafCount tm + 2 + leafCount (Cat.crossLeft ws s false Y)
local notation "𝐨𝐘" => o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
  leafCount (Cat.crossLeft ws s false Y) + leafCount two
/-- The letter of the target of the tree map at the place `g` of its target. -/
local notation "𝐅" => fun g : ℕ => lm ((((runTgt 𝐖 tm 𝐨𝐓)[g]?).map fun a => a.1).getD (0, 0))

set_option maxHeartbeats 8000000 in
/-- **The steps of the expansion of a detached tree matched in the disc**: the copies of `incl`, `one` and `two`,
the tree map by its simulation, the crossing `χ_Y` and `1_Y` on the letters of the string. -/
theorem tside_detTop (hact : ∀ t, act t 1 = 1) {o i vb oD iD vbD : ℕ} {l lD : H}
    (hcolT : Cat.colourLetter s true ∈ Cat.letters) (hcolF : Cat.colourLetter s false ∈ Cat.letters)
    (hps : ∀ q ∈ Y.reverse, q.1 < Cat.n1 ws)
    (ht : PosAt cT (detachedE Cat ws s Y incl one tm two) o i vb)
    (hd : PosAtL outP 1 cD (detTopE Cat ws s incl one two) oD iD vbD lD)
    (hJ : 𝐓 tm 𝐨𝐓 (vb + nVars incl + nVars one) (permLift (outP 𝐢𝐁) l))
    (honeS : ∀ o', runSrc 𝐖 one o' = []) (htwoS : ∀ o', (runSrc 𝐖 two o').length = 2)
    (hbI : BandsOne T code act inProgram outP X 𝐖 incl) (hbO : BandsOne T code act inProgram outP X 𝐖 one)
    (hb2 : BandsOne T code act inProgram outP X 𝐖 two)
    (hsI : ∀ f, selAfterOcc f incl = false) (hsO : ∀ f, selAfterOcc f one = false)
    (hs2 : ∀ f, selAfterOcc f two = false)
    (hlmC : ∀ x : ℕ × ℕ, U x → o ≤ x.1 → x.1 < 𝐨𝐓 → lm x = (oD + (x.1 - o), x.2))
    (hlm2 : ∀ x : ℕ × ℕ, U x → 𝐨𝟐 ≤ x.1 → x.1 < 𝐨𝐘 → lm x = (oD + 𝐋𝐢 + 𝐋𝐨 + 4 + (x.1 - 𝐨𝟐), x.2))
    (hlmCL : ∀ x : ℕ × ℕ, U x → 𝐨𝐂 ≤ x.1 → x.1 < 𝐨𝟐 →
      ∃ g, crossLeftIdx Cat ws s false Y.reverse 𝐨𝐂 x = some g ∧ lm x = 𝐅 g)
    (hlmIY : ∀ x : ℕ × ℕ, U x → 𝐨𝐘 ≤ x.1 → x.1 < 𝐨𝐘 + leafCount 𝐈𝐘 →
      ∃ g, identsLetter (portLens 𝐖 Y) (x.1 - 𝐨𝐘) x.2 = some g ∧ lm x = 𝐅 g)
    (htm : ∀ k (a : ℕ × ℕ), ((runTgt 𝐖 tm 𝐨𝐓).map Prod.fst)[k]? = some a → lm a = 𝐅 k)
    (hnoA : ¬ U (o + 𝐋𝐢, 0)) (hnoB : ¬ U (𝐨𝐓 + leafCount tm, 0)) (hnoA2 : ¬ U (𝐨𝐓 + leafCount tm + 1, 0))
    (hnoO : ∀ x ∈ (runTgt 𝐖 one (o + 𝐋𝐢 + 1)).map Prod.fst, ¬ U x) :
    𝐓 (detachedE Cat ws s Y incl one tm two) o vb l := by
  have hAl := colourPort_length (ws := ws) hcolT
  have hBl := colourPort_length (ws := ws) hcolF
  have hfCL : OccFree 𝐂𝐋 = true := occFree_crossLeftRev Cat ws s false Y.reverse
  have hfIY : OccFree 𝐈𝐘 = true := occFree_idPorts Cat ws Y
  -- places in the expansion
  have pI := ht.compL
  have pR := ht.compR
  have pM1 := pR.compL
  have pA1 := pM1.tens_l
  have pX1 := pM1.tens_r
  have pOT := pX1.tens_l
  have pO := pOT.compL
  have pB := pX1.tens_r
  have pM23 := pR.compR
  have pM2 := pM23.compL
  have pA2 := pM2.tens_l
  have pCL := pM2.tens_r
  have pM3 := pM23.compR
  have p2 := pM3.tens_l
  have pIY := pM3.tens_r
  -- places in the disc
  have dI := hd.compL
  have dO := hd.compR.compL.tens_r.tens_l
  have d2 := hd.compR.compR.tens_l.compR.tens_l
  -- the copies
  have TI : 𝐓 incl o vb l := TSideSim.copy pI dI hbI (fun x h1 h2 hu => by
    rw [hlmC x hu h1 (by omega)]) hsI
  have TO : 𝐓 one _ _ (permLift (outP 𝐢𝐁) l) := TSideSim.copy pO dO hbO (fun x h1 h2 hu => by
    simp only [leafCount_identity'] at h1 h2 ⊢
    rw [hlmC x hu (by omega) (by omega)]
    congr 1; omega) hsO
  have T2 : 𝐓 two _ _ (permLift (outP 𝐈𝐘) l) := TSideSim.copy p2 d2 hb2 (fun x h1 h2 hu => by
    simp only [leafCount_identity', leafCount] at h1 h2 ⊢
    rw [hlm2 x hu (by omega) (by omega)]
    congr 1; omega) hs2
  -- the crossing on the letters of the string
  have pCL' : PosAt cT 𝐂𝐋 𝐨𝐂 _ _ := detPosAt_congr pCL (by simp only [leafCount]; try omega)
  have hCLr : 𝐂𝐋 = PlusCatalogue.crossLeftRev Cat ws s false Y.reverse := rfl
  have TCL := TSideSim.ofStrand (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP)
    (X := X) (passes := plusPasses 𝐖) (lm := lm) (U := U) (cD := cD) (yT := yT) (yD := yD) (l := l) pCL'
    (bandsOne_of_occFree hact _ hfCL) (crossLeftIdx Cat ws s false Y.reverse 𝐨𝐂) 𝐅
    (fun x h1 h2 hu => hlmCL x hu h1 h2)
    (fun j A B k a b hj ha hb => crossLeftIdx_band hcolF Y.reverse hps _ j k A B a b hj ha hb)
    (fun st x z hs hn h1 h2 => crossLeft_leaf_strand hps pCL' hs hn h1 h2)
  have TIY := TSideSim.wireIds (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP)
    (X := X) (passes := plusPasses 𝐖) (lm := lm) (U := U) (cD := cD) (yT := yT) (yD := yD) (l := l) pIY
  -- the identities of the colour
  have TA1 := tside_identity (Cat := Cat) (ws := ws) (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP) (X := X)
    (lm := lm) (U := U) (cD := cD) (yT := yT) (yD := yD)
    (l := permLift (outP (.tensor (.comp one tm) 𝐢𝐁)) l) pA1
  have TB := tside_identity (Cat := Cat) (ws := ws) (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP) (X := X)
    (lm := lm) (U := U) (cD := cD) (yT := yT) (yD := yD) (l := l) pB
  have TA2 := tside_identity (Cat := Cat) (ws := ws) (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP) (X := X)
    (lm := lm) (U := U) (cD := cD) (yT := yT) (yD := yD) (l := permLift (outP 𝐂𝐋) l) pA2
  -- the layers
  have TOT := TSideSim.comp TO hJ (fun k a b ha hb hua hub => (hnoO a (List.mem_of_getElem? ha) hua).elim)
  have TM1 := TSideSim.tensor TA1 (TSideSim.tensor TOT TB)
  have TM2 := TSideSim.tensor TA2 (detTSide_congr TCL (by simp only [leafCount]; try omega))
  have TM3 := TSideSim.tensor T2 TIY
  have hin2 : inLen 𝐖 two = 2 := by rw [← length_runSrc 𝐖 two 0, htwoS]
  unfold detachedE
  refine TSideSim.comp TI (TSideSim.comp TM1 (TSideSim.comp TM2 TM3 ?_) ?_) ?_
  · -- the band into `two ⊗ 1_Y`
    intro k a b ha hb hua hub
    simp only [runTgt, runSrc, List.map_append, lettersAt, hAl, List.range_one, List.map_cons, List.map_nil,
      List.singleton_append] at ha hb
    rcases k with _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact (hnoA2 (by simpa only [leafCount, Nat.add_assoc] using hua)).elim
    rw [List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at ha
    obtain ⟨xa, hxa, rfl⟩ := ha
    rw [detRunTgt_congr (o' := 𝐨𝐂) (by simp only [leafCount]; try omega)] at hxa
    obtain ⟨ha1, ha2, hia⟩ := crossLeftIdx_tgt hcolF Y.reverse _ k xa hxa
    obtain ⟨ga, hga, hla⟩ := hlmCL xa.1 hua ha1 (by simpa only [hCLr] using ha2)
    rw [hia] at hga
    rcases k with _ | k
    · simp at hga
    simp only [Nat.add_one_sub_one, Option.some.injEq, if_neg (Nat.succ_ne_zero k)] at hga
    subst hga
    have hb' := hb
    rw [List.getElem?_append_right (by rw [List.length_map, length_runSrc, hin2]; omega), List.length_map,
      length_runSrc, hin2, List.getElem?_map, Option.map_eq_some_iff] at hb'
    obtain ⟨xb, hxb, rfl⟩ := hb'
    rw [detRunSrc_congr (o' := 𝐨𝐘) (by simp only [leafCount]; try omega)] at hxb
    obtain ⟨hb1, hb2', hib⟩ := idPorts_src_idx Y 𝐨𝐘 _ xb hxb
    obtain ⟨gb, hgb, hlb⟩ := hlmIY xb.1 hub hb1 hb2'
    rw [hib, Option.some.injEq] at hgb
    subst hgb
    rw [detSrcMoves_tensorR _ _ _ _ _ (by rw [hin2]; omega),
      movesPerm_srcMoves_occFree T code act inProgram outP X 𝐖 hact _ hfIY, hla, hlb]
    have : k + 1 + 1 - 2 = k := by omega
    rw [this]
    exact WireMove.refl _
  · -- the band into `(1_{A^∨} ⊗ χ_Y) ; (two ⊗ 1_Y)`
    intro k a b ha hb hua hub
    simp only [runTgt, runSrc, List.map_append, lettersAt, hAl, hBl, List.range_one, List.map_cons, List.map_nil,
      List.singleton_append] at ha hb
    rcases k with _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact (hnoA hua).elim
    rw [List.getElem?_cons_succ] at ha hb
    rw [List.getElem?_map, Option.map_eq_some_iff] at hb
    obtain ⟨xb, hxb, rfl⟩ := hb
    rw [detRunSrc_congr (o' := 𝐨𝐂) (by simp only [leafCount]; try omega)] at hxb
    obtain ⟨hb1, hb2', hib⟩ := crossLeftIdx_src hcolF Y.reverse hps _ k xb hxb
    obtain ⟨gb, hgb, hlb⟩ := hlmCL xb.1 hub hb1 (by simpa only [hCLr] using hb2')
    rw [hib] at hgb
    split_ifs at hgb
    rw [Option.some.injEq] at hgb
    subst hgb
    rw [detSrcMoves_comp, detSrcMoves_tensorR _ _ _ _ _ (by rw [← length_runSrc 𝐖 _ 0]; simp [runSrc, lettersAt, hAl]),
      movesPerm_srcMoves_occFree T code act inProgram outP X 𝐖 hact _ hfCL, hlb]
    by_cases hk : k < (runTgt 𝐖 tm 𝐨𝐓).length
    · rw [List.getElem?_append_left (by simpa [leafCount] using hk)] at ha
      have hla := htm k a (by
        rw [detRunTgt_congr (o' := 𝐨𝐓) (by simp only [leafCount]; try omega)] at ha; exact ha)
      rw [hla]
      exact WireMove.refl _
    · rw [List.getElem?_append_right (by simpa [leafCount] using hk)] at ha
      simp only [List.length_map] at ha
      obtain ⟨hlt0, hq0⟩ := List.getElem?_eq_some_iff.mp ha
      simp only [List.getElem_singleton] at hq0
      subst hq0
      exact (hnoB (by simpa only [leafCount, Nat.add_assoc] using hua)).elim
  · -- the band after `incl`
    intro k a b ha hb hua hub
    simp only [runSrc, List.map_append, lettersAt, hAl, hBl, honeS, List.range_one, List.map_cons, List.map_nil,
      List.singleton_append, List.nil_append] at hb
    rcases k with _ | _ | k
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      exact (hnoA hub).elim
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      exact (hnoB (by simpa only [leafCount, Nat.add_assoc] using hub)).elim
    · simp at hb

end SymPlGH.Paper.Section14Record
