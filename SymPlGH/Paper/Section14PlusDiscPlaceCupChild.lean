module

public import SymPlGH.Paper.Section14PlusDiscCupRead
public import SymPlGH.Paper.Section14PlusDiscFamilySurfRead
public import SymPlGH.Paper.Section14PlusDiscNodeChildExact
public import SymPlGH.Paper.Section14PlusDiscNodeTyping
public import SymPlGH.Paper.Section14PlusRootSimFacts
public import SymPlGH.Paper.Section14CompositeInsertBlocks

/-!
# The letters of a cup placed in a front, read at the target of the disc (Section 14.10, Lemma 14.47)

The expansion of a cup placed in a front is `x_a ; g` with `g = 1_{c₁} ⊗ (cup ⊗ 1_{c₂})`, and its disc is the disc of
the node `a` with the cups of the blocks placed at the end of `c₁`. The output permutation of `x_a` is that of `g`: the
front of the disc of the node is that of the disc of `a` with the nested cups inserted, whose letters are followed by
their duals (`Record.placeCup_out`). At every place of the disc in the disc of the root, the letters of the identities
of `c₁` and `c₂` in the source and the target of `g` are read at the target of the written-out disc through the entries
of the target of the disc (`letterMapD'_front_ins`), and the letters of the cup through the entries of its blocks
(`Record.placeCup_cupLetters`). Together these are the letters of `g` read at the target of the disc
(`Record.placeCup_child`).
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
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}
  {dimE : ℕ → ℕ} {wk : ℕ → Word} {m₀ : ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐰" => WireMove T code act 𝐈 𝐎 P.X (𝐖) passes 1 (𝐜𝐃) yD
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1
local notation "𝐗𝐬" => cupBlocks Cat r.program p (Record.gapPlan Cat K r)
local notation "𝐧𝐃" => (discLetters Cat r.program c.1).length
local notation "𝐠" => CExpr.tensor (Cat.idPorts r.program (Cat.ports r.program c.1))
  (.tensor (.cup (Cat.flatAddr r.program p, false)) (Cat.idPorts r.program (Cat.ports r.program c.2)))

/-- A letter joined to itself by the empty chain, of move `1`. -/
theorem wireMove_refl' (z : ℕ × ℕ) : 𝐰 z z 1 := ⟨[], rfl, rfl⟩

/-- **The disc of a cup placed in a front** is the disc of its node with the cups of the blocks placed at the end of
the first part of the split. -/
theorem Record.partsAt'_placeCup_disc {i p a n : ℕ} (he : r.exprs[i]? = some (.placeCup p a n)) (ha : a < i)
    {c : List Item × List Item} (hc : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c)
    {da : Disc Letter (Section14Composite.Piece P)} (hda : (Record.partsAt' Cat leg cands K r a).disc = some da) :
    (Record.envParts' Cat leg cands K r i a).disc = some da ∧
      (Record.partsAt' Cat leg cands K r i).disc = some (da.insertCups 𝐊 𝐧𝐃 𝐗𝐬) := by
  have hA : (Record.envParts' Cat leg cands K r i a).disc = some da := by
    simpa [Record.envParts', ha] using hda
  refine ⟨hA, ?_⟩
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [partsAt'_eq_env Cat leg cands K r i hi, he',
    nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
  simp only [nodeParts, hc, hA, Option.map_some]

/-- **The output permutation of the node of a cup placed in a front** is that of the identities and the cup after it:
the front of the disc of the cup placed is that of the disc of the node with the nested cups of the blocks inserted. -/
theorem Record.placeCup_out (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {i o p a n : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.placeCup p a n))
    {c : List Item × List Item} (hc : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c)
    (hx : Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) 𝐠)
    {da : Disc Letter (Section14Composite.Piece P)} (hda : (Record.partsAt' Cat leg cands K r a).disc = some da)
    (hva : da.Valid 𝐊) (hpa : da.Placeable 𝐊 𝐧𝐃) (hna : 𝐧𝐃 ≤ (Disc.front 𝐊 da).length)
    (hX : ∀ X ∈ 𝐗𝐬, ∀ w ∈ X, ¬ (𝐊).colour w) :
    𝐎 (Record.xAt Cat K r a) = 𝐎 𝐠 := by
  have ha := (Record.childAt Cat K r hw he WrapChild.placeCup).1
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨-, hΔi⟩ := Record.partsAt'_placeCup_disc (Cat := Cat) (leg := leg) (cands := cands) he ha hc hda
  obtain ⟨ca, hca, -⟩ := (Record.childAt Cat K r hw he WrapChild.placeCup).2
  obtain ⟨ci, hci, -⟩ := hw
  obtain ⟨-, loi, -⟩ := Record.nodeLetters_disc HD hnc hrot hS hi hci hΔi
  obtain ⟨-, loa, -⟩ := Record.nodeLetters_disc HD hnc hrot hS (by omega) hca hda
  obtain ⟨-, -, -, hfi, -, douti⟩ := (Record.partsAt'_letters HD hnc hrot hS hi).1 _ hΔi
  obtain ⟨-, -, -, hfa, -, douta⟩ := (Record.partsAt'_letters HD hnc hrot hS (by omega)).1 _ hda
  have hfront := Disc.front_insertCups da 𝐧𝐃 𝐗𝐬 hX hva hna hpa
  calc 𝐎 (Record.xAt Cat K r a) = wordPerm T.σ ((Disc.front 𝐊 da).map P.X.letterOf) := by
        simp only [outPC]; rw [loa, douta, ← hfa]
    _ = wordPerm T.σ ((Disc.front 𝐊 (da.insertCups 𝐊 𝐧𝐃 𝐗𝐬)).map P.X.letterOf) := by
        rw [hfront, show (Disc.front 𝐊 da).take 𝐧𝐃 ++ (𝐗𝐬.flatten ++ dualStr 𝐊 𝐗𝐬.flatten) ++
            (Disc.front 𝐊 da).drop 𝐧𝐃 = (Disc.front 𝐊 da).take 𝐧𝐃 ++ 𝐗𝐬.flatten ++ dualStr 𝐊 𝐗𝐬.flatten ++
            (Disc.front 𝐊 da).drop 𝐧𝐃 by simp only [List.append_assoc],
          wordPerm_capFront hσ, List.take_append_drop]
    _ = 𝐎 (Record.xAt Cat K r i) := by simp only [outPC]; rw [loi, douti, ← hfi]
    _ = 𝐎 𝐠 := by rw [hx]; rfl

/-- **The letters of the identities and the cup after the node of a cup placed in a front, read at the target of the
disc**: at every place of the disc of the cup placed in the disc of the root, the disc of its node stands at the same
place with the map of the places moved past the cups (`Record.dLink_child_placeCup_exact`); a letter at the place `k`
of the source of `g` reaches the place of `k` in the disc of the node, and a letter at the place `k` of the target of
`g` the place `σ k`, with the move `1`. -/
theorem Record.placeCup_child (HD : ValueHyps Cat dimE K wk m₀ leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    {i o p a n : ℕ} (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.placeCup p a n))
    (hp : p < r.program.length)
    (hext : ∀ base o tag args x y, extMap base o tag args x = some y → extCov o tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov)) (hact : ∀ t, act t 1 = 1)
    (hvR : Δr.Valid 𝐊) (hdR : PartsDen Cat r.program (Δr.term 𝐊))
    (hAS : Section14Composite.AtomShapes Cat r.program (Δr.term 𝐊))
    (hpl : ∀ c da, (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c →
      (Record.partsAt' Cat leg cands K r a).disc = some da →
      da.Valid (𝐊) ∧ da.Placeable (𝐊) (discLetters Cat r.program c.1).length ∧
        (discLetters Cat r.program c.1).length ≤ (Disc.front (𝐊) da).length ∧
        ∀ Y ∈ cupBlocks Cat r.program p (Record.gapPlan Cat K r), ∀ w ∈ Y, ¬ (𝐊).colour w)
    (hlen : (portWordAt (𝐖) (Cat.flatAddr r.program p, false)).length =
      (cupBlocks Cat r.program p (Record.gapPlan Cat K r)).flatten.length)
    {c : List Item × List Item} (hc : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c)
    (hx : Record.xAt Cat K r i = .comp (Record.xAt Cat K r a) 𝐠) :
    ∀ Pth F σ E', Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E' →
      ∃ σa Ea, Record.DLinkDisc Cat K r leg cands ext Δr a o Pth F σa Ea ∧
        (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runSrc (𝐖) 𝐠 (o + leafCount (Record.xAt Cat K r a)))[k]? = some x →
          U x.1 → ∃ z, ((runTgt (𝐖) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0))[σa k]?).map Prod.fst = some z ∧
            𝐰 z (𝐌 x.1) 1) ∧
        (∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt (𝐖) 𝐠 (o + leafCount (Record.xAt Cat K r a)))[k]? = some x →
          U x.1 → ∃ z, ((runTgt (𝐖) (𝐅 F) (compressedBase (𝐜𝐃) Pth 0))[σ k]?).map Prod.fst = some z ∧
            𝐰 (𝐌 x.1) z 1) := by
  intro Pth F σ E' hlink
  have hlink₀ := hlink
  have ha := (Record.childAt Cat K r hw he WrapChild.placeCup).1
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨c', da, Ea, hc', hda, hlA⟩ := Record.dLink_child_placeCup_exact he hlink hpl
  rw [hc] at hc'; cases hc'
  obtain ⟨hva, hpa, hna, hX⟩ := hpl c da hc hda
  obtain ⟨hA, hΔi⟩ := Record.partsAt'_placeCup_disc (Cat := Cat) (leg := leg) (cands := cands) he ha hc hda
  have hoL : Record.childOff Cat K r i [Step.compL] o = o := by simp [Record.childOff, hx, compressedBase]
  have hoR1 : Record.childOff Cat K r i [Step.compR, Step.tens_l] o = o + leafCount (Record.xAt Cat K r a) := by
    simp [Record.childOff, hx, compressedBase]
  have hoR3 : Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o =
      o + leafCount (Record.xAt Cat K r a) + leafCount (Cat.idPorts r.program (Cat.ports r.program c.1)) + 1 := by
    simp [Record.childOff, hx, compressedBase, leafCount]
  -- the two entries of the target of the disc beside the cup
  have hmem : ∀ e ∈ [partL [] (Record.childOff Cat K r i [Step.compR, Step.tens_l] o)
        (.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.1)) 0 0 none),
      partL [] (Record.childOff Cat K r i [Step.compR, Step.tens_r, Step.tens_r] o)
        (.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.2))
          (𝐧𝐃 + 2 * (Cat.flatW (r.program.word p)).length) 0 none)],
      e ∈ (Record.letterEs' Cat K r leg cands ext i o).1 := by
    intro e he0
    have he' := (List.getElem?_eq_some_iff.mp he).2
    rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
    simp only [he', hc, hA]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he0
    rcases he0 with rfl | rfl <;> simp
  have he1 : (([] : List Step), ([] : Word), ([] : List Step), o + leafCount (Record.xAt Cat K r a),
      LetterPart.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.1)) 0 0 none) ∈
      (Record.letterEs' Cat K r leg cands ext i o).1 := by
    have := hmem _ (List.mem_cons_self ..); rwa [hoR1] at this
  have he2 : (([] : List Step), ([] : Word), ([] : List Step),
      o + leafCount (Record.xAt Cat K r a) + leafCount (Cat.idPorts r.program (Cat.ports r.program c.1)) + 1,
      LetterPart.front (portLens (Cat.plusProgram r.program) (Cat.ports r.program c.2))
        (𝐧𝐃 + 2 * (Cat.flatW (r.program.word p)).length) 0 none) ∈
      (Record.letterEs' Cat K r leg cands ext i o).1 := by
    have := hmem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); rwa [hoR3] at this
  obtain ⟨Δi', hΔi', hF, hins, hL⟩ := hlink
  rw [hΔi] at hΔi'; cases hΔi'
  -- lengths
  have hfl : (Cat.flatW (r.program.word p)).length = 𝐗𝐬.flatten.length := by
    rw [← hlen, portWordAt_flatAddr_false Cat r.program hp]
  have hl1 := runTgt_idPorts_length_pws Cat r.program (Cat.ports r.program c.1)
    (o + leafCount (Record.xAt Cat K r a))
  rw [show Cat.pws r.program (Cat.ports r.program c.1) = discLetters Cat r.program c.1 from rfl] at hl1
  have hs1 : (runSrc (𝐖) (Cat.idPorts r.program (Cat.ports r.program c.1))
      (o + leafCount (Record.xAt Cat K r a))).length = 𝐧𝐃 := by
    rw [runSrc_idPortsR]; exact hl1
  have hw₀ := hw
  obtain ⟨ci, hci, -⟩ := hw
  have hlenT := (Record.nodeLetters_disc HD hnc hrot hS hi hci hΔi).2.2 o
  rw [Disc.len_front_insertCups da 𝐧𝐃 𝐗𝐬 hX hva hna hpa, hx] at hlenT
  simp only [runTgt, List.length_append] at hlenT
  rw [hl1] at hlenT
  have hcl : ∀ o', (runTgt (𝐖) (.cup (Cat.flatAddr r.program p, false) : CExpr P.R.signature) o').length =
      2 * (portWordAt (𝐖) (Cat.flatAddr r.program p, false)).length := by
    intro o'; simp [runTgt, lettersAt]; omega
  simp only [length_lettersAt, List.length_reverse] at hlenT
  have hfrontI : (Disc.front 𝐊 (da.insertCups 𝐊 𝐧𝐃 𝐗𝐬)).length =
      (Disc.front 𝐊 da).length + 2 * 𝐗𝐬.flatten.length :=
    Disc.len_front_insertCups da 𝐧𝐃 𝐗𝐬 hX hva hna hpa
  refine ⟨σ ∘ insShift 𝐧𝐃 (2 * 𝐗𝐬.flatten.length), Ea, hoL ▸ hlA, ?_, ?_⟩
  · -- the source of `g`: the identities of the two parts
    intro k x hk _
    simp only [runSrc, List.nil_append] at hk
    by_cases hkA : k < 𝐧𝐃
    · rw [List.getElem?_append_left (by omega)] at hk
      obtain ⟨h1, h2⟩ := identsLetter_src Cat r.program _ _ k x hk
      have hr := letterMapD'_front_ins (g := extMap) hext hap hvR hdR hF hins hL he1 h1 h2 (by simp [winOK])
        (by rw [hfrontI]; omega)
      refine ⟨𝐌 x.1, ?_, wireMove_refl' _⟩
      simpa [insShift, hkA] using hr
    · rw [List.getElem?_append_right (by omega), hs1] at hk
      obtain ⟨h1, h2⟩ := identsLetter_src Cat r.program _ _ _ x hk
      have hkB := (List.getElem?_eq_some_iff.mp hk).1
      rw [runSrc_idPortsR, runTgt_idPorts_length_pws] at hkB
      simp only [runTgt_idPorts_length_pws] at hlenT
      have hr := letterMapD'_front_ins (g := extMap) hext hap hvR hdR hF hins hL he2
        (by simpa [leafCount] using h1) (by simpa [leafCount] using h2) (by simp [winOK])
        (by rw [hfrontI]; omega)
      refine ⟨𝐌 x.1, ?_, wireMove_refl' _⟩
      have hidx : insShift 𝐧𝐃 (2 * 𝐗𝐬.flatten.length) k =
          𝐧𝐃 + 2 * (Cat.flatW (r.program.word p)).length + (k - 𝐧𝐃) := by
        simp only [insShift, hkA, ↓reduceIte]; omega
      simp only [Function.comp, hidx]; exact hr
  · -- the target of `g`: the identities of the two parts and the cup
    intro k x hk _
    have hk0 := hk
    simp only [runTgt] at hk
    simp only [runTgt_idPorts_length_pws] at hlenT
    by_cases hkA : k < 𝐧𝐃
    · rw [List.getElem?_append_left (by omega)] at hk
      obtain ⟨h1, h2⟩ := identsLetter_tgt Cat r.program _ _ k x hk
      have hr := letterMapD'_front_ins (g := extMap) hext hap hvR hdR hF hins hL he1 h1 h2 (by simp [winOK])
        (by rw [hfrontI]; omega)
      exact ⟨𝐌 x.1, by simpa using hr, wireMove_refl' _⟩
    · by_cases hkC : k < 𝐧𝐃 + 2 * (portWordAt (𝐖) (Cat.flatAddr r.program p, false)).length
      · exact Record.placeCup_cupLetters he hw₀ hext hap hact hdR hAS hpl hlen hc hlink₀ k x hk0 (by omega) hkC
      · rw [List.getElem?_append_right (by omega), hl1, List.getElem?_append_right (by simp [lettersAt]; omega)]
          at hk
        simp only [List.length_append, length_lettersAt, List.length_reverse] at hk
        have hkB := (List.getElem?_eq_some_iff.mp hk).1
        rw [runTgt_idPorts_length_pws] at hkB
        obtain ⟨h1, h2⟩ := identsLetter_tgt Cat r.program _ _ _ x hk
        have hr := letterMapD'_front_ins (g := extMap) hext hap hvR hdR hF hins hL he2
          (by simpa [leafCount] using h1) (by simpa [leafCount] using h2) (by simp [winOK])
          (by rw [hfrontI]; omega)
        refine ⟨𝐌 x.1, ?_, wireMove_refl' _⟩
        rwa [show 𝐧𝐃 + 2 * (Cat.flatW (r.program.word p)).length + (k - 𝐧𝐃 -
          ((portWordAt (𝐖) (Cat.flatAddr r.program p, false)).length +
            (portWordAt (𝐖) (Cat.flatAddr r.program p, false)).length)) = k by omega] at hr

end SymPlGH.Paper.Section14Record
