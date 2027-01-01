module

public import SymPlGH.Paper.Section14PlusDiscRotateDec

/-!
# The letters of the caps of the closings at the disc of the root (Lemma 14.36, Lemma 14.47)

The cap `cap_p` of the expansion `x_a ; (1_{c₁} ⊗ cap_p ⊗ 1_{d₂})` of a closing `.close a n p` is read by the entries of
one letter of the closing (`closeCapEntries`): the letter `q` of the cap goes to the letter `q` of the cap of the pairing
of the disc of the closing. At a place of the disc of the closing in the disc of the root (`Record.DLinkDisc`), the
pairing stays a pairing with the same cap after the cups placed later (`DiscInnerE.pairCap_entry`), so the cap of the
pairing is a leaf `cap_p` of the written-out disc of the root, and the letter map takes the letter number `k` of the
source of the cap of the expansion to the letter number `k` of the source of that leaf (`Record.letterMapD'_closeCap`).

The caps `caps_Y` of the expansion `cups_{Y^∨} ; (1_{Y^∨} ⊗ x_a ⊗ 1_Y) ; (caps_Y ⊗ 1_{c₂ Y})` of a rotation `.rotate a k`
are read the same way (`rotCapKey`): the letter of the slot `j` of the caps goes to the cap of the letter `j` of the
nested caps of the pairing of the disc of the rotation, which stays a pairing with the same caps after the cups placed
later; so the letter map takes it to the letter `0` of the leaf of the slot `j` of the nested caps standing in the
written-out disc of the root (`Record.letterMapD'_rotateCap`).

The letters carrying turn coordinates of a part at a path of a written-out term are letters carrying turn coordinates of
the term (`turnLetters_of_compressedSub`); so the image of a letter of the cap of a closing carries a turn coordinate of
the disc of the root at the same place `k` in the turn slots of the cap (`Record.letterMapD'_closeCap_turn`). The cap of the
slot `j` of nested caps stands at the path `capSlotPath` (`capPorts_slot`), its letter `0` carrying a turn coordinate;
so the image of a letter of the caps of a rotation carries a turn coordinate of the disc of the root
(`Record.letterMapD'_rotateCap_turn`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {Δr : Disc Letter (Section14Composite.Piece P)} {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" δ:arg => flatten Cat r.program (Disc.term 𝐊 δ)
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃

section TurnsAt

variable {L' : PlanarCounting.Statement.ExactFieldPresentation} {R' : RecordDatum L'}
  (X : CompressedExpansion R'.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R'.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **The turn letters of a part at a path are turn letters of the term**: the part `u` at the path `p` of `c` carries
its turn letters, from a turn base `tb'` of its own at the leaf `compressedBase c p o`, as turn letters of `c`. -/
theorem turnLetters_of_compressedSub : ∀ (c : CExpr R'.signature) (p : List Step) (tb o : ℕ) {u : CExpr R'.signature},
    compressedSub c p = some u → ∃ tb', ∀ x k, (x, k) ∈ turnLetters X ws letterCup tabTurns u tb' (compressedBase c p o) →
      (x, k) ∈ turnLetters X ws letterCup tabTurns c tb o := by
  intro c
  induction c
  case comp f g ihf ihg =>
    intro p tb o u h
    rcases p with _ | ⟨s, p⟩
    · simp only [compressedSub, Option.some.injEq] at h
      subst h
      exact ⟨tb, fun x k hx => by simpa [compressedBase] using hx⟩
    · cases s
      · obtain ⟨tb', h'⟩ := ihf p tb o (by simpa [compressedSub] using h)
        exact ⟨tb', fun x k hx => by
          simp only [turnLetters, List.mem_append]
          exact Or.inl (h' x k (by simpa [compressedBase] using hx))⟩
      · obtain ⟨tb', h'⟩ := ihg p (tb + nTurns X ws letterCup f) (o + leafCount f) (by simpa [compressedSub] using h)
        exact ⟨tb', fun x k hx => by
          simp only [turnLetters, List.mem_append]
          exact Or.inr (h' x k (by simpa [compressedBase] using hx))⟩
      all_goals simp [compressedSub] at h
  case tensor f g ihf ihg =>
    intro p tb o u h
    rcases p with _ | ⟨s, p⟩
    · simp only [compressedSub, Option.some.injEq] at h
      subst h
      exact ⟨tb, fun x k hx => by simpa [compressedBase] using hx⟩
    · cases s
      case tens_l =>
        obtain ⟨tb', h'⟩ := ihf p tb o (by simpa [compressedSub] using h)
        exact ⟨tb', fun x k hx => by
          simp only [turnLetters, List.mem_append]
          exact Or.inl (h' x k (by simpa [compressedBase] using hx))⟩
      case tens_r =>
        obtain ⟨tb', h'⟩ := ihg p (tb + nTurns X ws letterCup f) (o + leafCount f) (by simpa [compressedSub] using h)
        exact ⟨tb', fun x k hx => by
          simp only [turnLetters, List.mem_append]
          exact Or.inr (h' x k (by simpa [compressedBase] using hx))⟩
      all_goals simp [compressedSub] at h
  all_goals
    intro p tb o u h
    rcases p with _ | ⟨s, p⟩
    · simp only [compressedSub, Option.some.injEq] at h
      subst h
      exact ⟨tb, fun x k hx => by simpa [compressedBase] using hx⟩
    · simp [compressedSub] at h

/-- **The letter number `k` of the source of a cap at a path carries a turn coordinate of the term**, at the place `k`
in the turn slots of the cap. -/
theorem turnLetters_cap_of_compressedSub {c : CExpr R'.signature} {p : List Step} {w : ℕ × Bool}
    (h : compressedSub c p = some (.cap w)) :
    ∃ tb', ∀ k (z : (ℕ × ℕ) × Bool), (runSrc ws (CExpr.cap w : CExpr R'.signature) (compressedBase c p 0))[k]? = some z →
      (z.1, tb' + k) ∈ turnLetters X ws letterCup tabTurns c 0 0 := by
  obtain ⟨tb', h'⟩ := turnLetters_of_compressedSub X ws letterCup tabTurns c p 0 0 h
  refine ⟨tb', fun k z hz => h' _ _ ?_⟩
  obtain ⟨hk, hz'⟩ := List.getElem?_eq_some_iff.mp hz
  simp only [turnLetters, List.mem_map, List.mem_range]
  exact ⟨k, hk, by rw [List.getD_eq_getElem _ _ hk, hz']⟩

/-- **The letter `0` of the source of a cap** stands at the place `m - 1` of its source, for the length `m > 0` of its
word. -/
theorem runSrc_cap_zero {n : ℕ} {S : CouponSignature n} (q : ℕ × Bool) (o : ℕ) (h : 0 < (portWordAt ws q).length) :
    (runSrc ws (CExpr.cap q : CExpr S) o)[(portWordAt ws q).length - 1]? = some ((o, 0), true) := by
  simp only [runSrc]
  rw [List.getElem?_append_left (by simp [lettersAt]; omega)]
  rw [List.getElem?_reverse (by simp [lettersAt]; omega)]
  simp only [lettersAt, List.length_map, List.length_range, List.getElem?_map]
  rw [show (portWordAt ws q).length - 1 - ((portWordAt ws q).length - 1) = 0 by omega,
    List.getElem?_range (by omega)]
  rfl

end TurnsAt

/-- **The path to the cap of the slot `i` of nested caps** (`PlusCatalogue.capPorts`). -/
def capSlotPath : List (ℕ × Bool) → ℕ → List Step
  | [], _ => []
  | [_], _ => []
  | _ :: _ :: _, 0 => [Step.compL, Step.tens_r, Step.tens_l]
  | _ :: q :: qs, i + 1 => Step.compR :: capSlotPath (q :: qs) i

/-- **The cap of the slot `i` of nested caps**: at the path `capSlotPath` stands the cap of the port `i`, at the leaf
`capSlotBase` from the first leaf. -/
theorem capPorts_slot (Cat : PlusCatalogue P) (ws : WordProgram) : ∀ (qs : List (ℕ × Bool)) (i o : ℕ), i < qs.length →
    compressedSub (Cat.capPorts ws qs) (capSlotPath qs i) = some (.cap (qs.getD i (0, false))) ∧
      compressedBase (Cat.capPorts ws qs) (capSlotPath qs i) o = o + capSlotBase Cat ws qs i
  | [], i, o, h => by simp at h
  | [p], i, o, h => by
      have : i = 0 := by simp at h; omega
      subst this
      simp [capSlotPath, PlusCatalogue.capPorts, compressedSub, compressedBase, capSlotBase]
  | p :: q :: qs, 0, o, _ => by
      simp [capSlotPath, PlusCatalogue.capPorts, compressedSub, compressedBase, capSlotBase]
  | p :: q :: qs, i + 1, o, h => by
      have ih := capPorts_slot Cat ws (q :: qs) i (o + leafCount (capSlotHead Cat ws p (q :: qs)))
        (by simp at h ⊢; omega)
      rw [capSlotHead_eq]
      simp only [capSlotPath, compressedSub, compressedBase, capSlotBase, List.getD_cons_succ]
      refine ⟨ih.1, ?_⟩
      rw [ih.2]
      omega

set_option maxHeartbeats 4000000 in
/-- **The letters of the cap of a closing go to the letters of a cap leaf of the disc of the root.** At a closing
`.close a n p` whose items split into `cd`, where `ext` gives the entries of the closing, the entries of the root are
apart and read one letter at their own letter: at a place of the disc of the closing in the disc of the root, there is a
path `PD` of the written-out disc of the root at which stands the leaf `cap_p`, and the letter number `k` of the source
of the cap of the expansion goes under the letter map to the letter number `k` of the source of that leaf. -/
theorem Record.letterMapD'_closeCap {i o a n p : ℕ} {cd : (List Item × List Item) × (List Item × List Item)}
    (he : r.exprs[i]? = some (.close a n p)) (ha : a < i)
    (hcd : ((r.exprLegs K a).bind fun la => (splitItems r.program n la.2).bind fun c =>
      (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = some cd)
    (hE : ∀ o sub, ext i o sub = Record.closeLetterEs Cat K r i o sub)
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v))
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E') :
    ∃ PD : List Step, ∀ (k : ℕ) (y : (ℕ × ℕ) × Bool),
      (runSrc 𝐖 (CExpr.cap (Cat.flatAddr r.program p, true) : CExpr P.R.signature)
        (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o))[k]? = some y →
      compressedSub 𝐜𝐃 PD = some (CExpr.cap (Cat.flatAddr r.program p, true)) ∧
      (runSrc 𝐖 (CExpr.cap (Cat.flatAddr r.program p, true) : CExpr P.R.signature)
        (compressedBase 𝐜𝐃 PD 0))[k]? = some (𝐌 y.1, y.2) := by
  obtain ⟨Δi, hΔi, hF, hh, hroot⟩ := hlink
  have hP := Record.partsAt'_close Cat K r leg cands he
  rcases hda : (Record.envParts' Cat leg cands K r i a).disc with _ | da0
  · rw [hP, hda] at hΔi; simp at hΔi
  rw [hP, hda, hcd] at hΔi
  simp only [discParts, Option.some.injEq] at hΔi
  subst hΔi
  have hEi := Record.letterEs'_close (leg := leg) (cands := cands) he ha hcd hE (o := o)
  obtain ⟨G, EG, Wp, s, τ, hw, hin, -, hEG⟩ := DiscInsE.inner hh
  have hGfam := FamDiscAt.trans' hF hw.famDiscAt
  refine ⟨Pth ++ Wp ++ [Step.compR, Step.tens_r, Step.tens_l], fun k y hy => ?_⟩
  obtain ⟨h1, h2, -⟩ := runSrc_cap_at Cat r.program _ _ 0 _ y hy
  have hm : partL [Step.compR, Step.tens_r, Step.tens_l] y.1.1 (.ext rotOneTag [y.1.2, 0, y.1.2]) ∈
      (Record.letterEs' Cat K r leg cands ext i o).1 := by
    rw [hEi]
    refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
    exact idxEntries_mem (o := Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o) (nLeaves := 1)
      (bound := (portWordAt 𝐖 (Cat.flatAddr r.program p, true)).length)
      (idx := fun x => if x.1 = Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o then
        some x.2 else none)
      (tgt := fun q => ([Step.compR, Step.tens_r, Step.tens_l], 0, q)) (x := y.1) (j := y.1.2)
      (by simp [h1]) (by rw [h1]) (by rw [h1]; omega) h2
  obtain ⟨⟨b, L', R', rfl⟩, hU⟩ := DiscInnerE.pairCap_entry (underE_of_mem hm) rfl hin
  have hsubG : compressedSub 𝐜𝐃 (Pth ++ Wp) = some (𝐅 (Disc.pairing b L' (Cat.flatW (r.program.word p)) R'
      ⟨.pairing, .cap (Cat.flatAddr r.program p, true), Cat.flatW (r.program.word p) ++
        WordNode.dualWord (Cat.flatW (r.program.word p)), []⟩)) :=
    famDiscAt_compressedSub (Cat := Cat) (r := r) hGfam
  have hrd := LetterReadAt.of_under (Δ := Δr) hGfam (fun e he => UnderE.trans (hEG e he) hroot) hU
    (b := compressedBase 𝐜𝐃 (Pth ++ Wp ++ [Step.compR, Step.tens_r, Step.tens_l]) 0)
    (by rw [compressedBase_append_at _ hsubG]; simp [partL]) rfl
  have hM := LetterReadAt.one hext hap hg (x := y.1) hrd
  refine ⟨?_, ?_⟩
  · rw [compressedSub_append_bind _ (Pth ++ Wp), hsubG]
    simp [flatten, Disc.term, compressedSub]
  · obtain ⟨-, -, h3⟩ := runSrc_cap_at Cat r.program _ _
      (compressedBase 𝐜𝐃 (Pth ++ Wp ++ [Step.compR, Step.tens_r, Step.tens_l]) 0) _ y hy
    rw [h3, hM, Nat.add_zero]

set_option maxHeartbeats 4000000 in
/-- **The letters of the caps of a rotation go to the letters of the nested caps of the pairing in the disc of the
root.** At a rotation `.rotate a k` whose target items split into `c₁` and `c₂`, where `ext` gives the entries of the
rotation, the entries of the root are apart and read one letter at their own letter: at a place of the disc of the
rotation in the disc of the root, there is a path `PD` of the written-out disc of the root at which stand the nested
caps of the pairing, and a letter of the caps of the expansion in the slot `j` goes under the letter map to the letter
`0` of the leaf of the slot `j` of those nested caps. -/
theorem Record.letterMapD'_rotateCap {i o a k : ℕ} {c₁ c₂ : List Item}
    (he : r.exprs[i]? = some (.rotate a k)) (ha : a < i)
    (hc : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some (c₁, c₂))
    (hE : ∀ o sub, ext i o sub = Record.rotateLetterEs Cat K r i o sub)
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v))
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E') :
    ∃ PD : List Step, ∀ (x : ℕ × ℕ) (j : ℕ),
      capGroupIndex (portLens 𝐖 (Cat.ports r.program c₁))
        (Record.childOff Cat K r i [Step.compR, Step.compR, Step.tens_l] o) x = some j →
      compressedSub 𝐜𝐃 PD =
        some (Cat.capPorts r.program (Section14Composite.leafPorts Cat r.program (discLetters Cat r.program c₁))) ∧
      𝐌 x = (compressedBase 𝐜𝐃 PD 0 +
        capSlotBase Cat r.program (Section14Composite.leafPorts Cat r.program (Cat.pws r.program (Cat.ports r.program c₁)))
          j, 0) := by
  obtain ⟨Δi, hΔi, hF, hh, hroot⟩ := hlink
  have hP := Record.partsAt'_rotate Cat K r leg cands he
  rcases hda : (Record.envParts' Cat leg cands K r i a).disc with _ | da0
  · rw [hP, hda] at hΔi; simp at hΔi
  rw [hP, hda, hc] at hΔi
  simp only [discParts, Option.some.injEq] at hΔi
  subst hΔi
  have hEi := Record.letterEs'_rotate (leg := leg) (cands := cands) he ha hc hE (o := o)
  simp only at hEi
  obtain ⟨G, EG, Wp, s, τ, hw, hin, -, hEG⟩ := DiscInsE.inner hh
  have hGfam := FamDiscAt.trans' hF hw.famDiscAt
  have hLG : ∀ e ∈ EG, UnderE (Pth ++ Wp) e 𝐄 := fun e he => UnderE.trans (hEG e he) hroot
  refine ⟨Pth ++ Wp ++ [Step.compR, Step.tens_r, Step.tens_l], fun x j hx => ?_⟩
  obtain ⟨hlo, hhi, -⟩ := capGroupIndex_bounds Cat r.program hx
  have hx2 := capGroupIndex_lt_sum hx
  have hm : partL (rotCapKey Cat r.program
        (Section14Composite.leafPorts Cat r.program (Cat.pws r.program (Cat.ports r.program c₁))) j).1 x.1
      (.ext rotOneTag [x.2, (rotCapKey Cat r.program
        (Section14Composite.leafPorts Cat r.program (Cat.pws r.program (Cat.ports r.program c₁))) j).2.1,
        (rotCapKey Cat r.program
          (Section14Composite.leafPorts Cat r.program (Cat.pws r.program (Cat.ports r.program c₁))) j).2.2]) ∈
      (Record.letterEs' Cat K r leg cands ext i o).1 := by
    rw [hEi]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    exact idxEntries_mem hx hlo hhi (by omega)
  obtain ⟨⟨b, L', R', rfl⟩, hU⟩ := DiscInnerE.pairCap_entry (underE_of_mem hm) rfl hin
  have hsubG := famDiscAt_compressedSub (Cat := Cat) (r := r) hGfam
  have hrd := LetterReadAt.of_under (Δ := Δr) hGfam hLG hU
    (b := compressedBase 𝐜𝐃 (Pth ++ Wp ++ [Step.compR, Step.tens_r, Step.tens_l]) 0)
    (by rw [compressedBase_append_at _ hsubG]; simp [partL, rotCapKey]) rfl
  simp only [rotCapKey] at hrd
  refine ⟨?_, LetterReadAt.one hext hap hg hrd⟩
  rw [compressedSub_append_bind _ (Pth ++ Wp), hsubG]
  simp [flatten, Disc.term, compressedSub]

/-- **The image of a letter of the cap of a closing carries a turn coordinate of the disc of the root**: as
`Record.letterMapD'_closeCap`, the image under the letter map of the letter number `k` of the source of the cap of the
expansion carries a turn coordinate of the written-out disc of the root, at the place `k` in the turn slots of the cap
leaf there. -/
theorem Record.letterMapD'_closeCap_turn (X : CompressedExpansion P.R.signature)
    (letterCup : ∀ a : Letter, OExpr P.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) {i o a n p : ℕ}
    {cd : (List Item × List Item) × (List Item × List Item)}
    (he : r.exprs[i]? = some (.close a n p)) (ha : a < i)
    (hcd : ((r.exprLegs K a).bind fun la => (splitItems r.program n la.2).bind fun c =>
      (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = some cd)
    (hE : ∀ o sub, ext i o sub = Record.closeLetterEs Cat K r i o sub)
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v))
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E') (k : ℕ) (y : (ℕ × ℕ) × Bool)
    (hy : (runSrc 𝐖 (CExpr.cap (Cat.flatAddr r.program p, true) : CExpr P.R.signature)
        (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_l] o))[k]? = some y) :
    ∃ tb', (𝐌 y.1, tb' + k) ∈ turnLetters X 𝐖 letterCup tabTurns 𝐜𝐃 0 0 := by
  obtain ⟨PD, hPD⟩ := Record.letterMapD'_closeCap he ha hcd hE hext hap hg hlink
  obtain ⟨hsub, hk⟩ := hPD k y hy
  obtain ⟨tb', h⟩ := turnLetters_cap_of_compressedSub X 𝐖 letterCup tabTurns hsub
  exact ⟨tb', h k _ hk⟩

/-- **The image of a letter of the caps of a rotation carries a turn coordinate of the disc of the root**: as
`Record.letterMapD'_rotateCap`, where the port of the slot `j` has a nonempty word, the image under the letter map of a
letter of the caps of the expansion in the slot `j` carries a turn coordinate of the written-out disc of the root. -/
theorem Record.letterMapD'_rotateCap_turn (X : CompressedExpansion P.R.signature)
    (letterCup : ∀ a : Letter, OExpr P.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) {i o a k : ℕ} {c₁ c₂ : List Item}
    (he : r.exprs[i]? = some (.rotate a k)) (ha : a < i)
    (hc : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some (c₁, c₂))
    (hE : ∀ o sub, ext i o sub = Record.rotateLetterEs Cat K r i o sub)
    (hext : ∀ b oT tag args x y, extMap b oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hg : ∀ b o p u v, extMap b o rotOneTag [p, u, v] (o, p) = some (b + u, v))
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E') (x : ℕ × ℕ) (j : ℕ)
    (hx : capGroupIndex (portLens 𝐖 (Cat.ports r.program c₁))
      (Record.childOff Cat K r i [Step.compR, Step.compR, Step.tens_l] o) x = some j)
    (hlen : 0 < (portWordAt 𝐖 ((Section14Composite.leafPorts Cat r.program
      (Cat.pws r.program (Cat.ports r.program c₁))).getD j (0, false))).length) :
    ∃ tb', (𝐌 x, tb') ∈ turnLetters X 𝐖 letterCup tabTurns 𝐜𝐃 0 0 := by
  obtain ⟨PD, hPD⟩ := Record.letterMapD'_rotateCap he ha hc hE hext hap hg hlink
  obtain ⟨hsub, hM⟩ := hPD x j hx
  obtain ⟨-, -, hj⟩ := capGroupIndex_bounds Cat r.program hx
  have hjl : j < (Section14Composite.leafPorts Cat r.program (Cat.pws r.program (Cat.ports r.program c₁))).length := by
    rw [length_leafPorts_pws]; exact hj
  obtain ⟨hs1, hs2⟩ := capPorts_slot Cat r.program _ j (compressedBase 𝐜𝐃 PD 0) hjl
  have hsub' : compressedSub 𝐜𝐃 (PD ++ capSlotPath (Section14Composite.leafPorts Cat r.program
      (Cat.pws r.program (Cat.ports r.program c₁))) j) = some (.cap ((Section14Composite.leafPorts Cat r.program
        (Cat.pws r.program (Cat.ports r.program c₁))).getD j (0, false))) := by
    rw [compressedSub_append_bind, hsub]; exact hs1
  obtain ⟨tb', h⟩ := turnLetters_cap_of_compressedSub X 𝐖 letterCup tabTurns hsub'
  refine ⟨tb' + ((portWordAt 𝐖 ((Section14Composite.leafPorts Cat r.program
      (Cat.pws r.program (Cat.ports r.program c₁))).getD j (0, false))).length - 1), ?_⟩
  have h0 := runSrc_cap_zero 𝐖 (S := P.R.signature) _ (compressedBase 𝐜𝐃 (PD ++ capSlotPath (Section14Composite.leafPorts
    Cat r.program (Cat.pws r.program (Cat.ports r.program c₁))) j) 0) hlen
  have h' := h _ _ h0
  rw [compressedBase_append_at _ hsub] at h'
  simp only [discLetters] at h'
  rw [hs2] at h'
  rw [hM]
  exact h'

end SymPlGH.Paper.Section14Record
