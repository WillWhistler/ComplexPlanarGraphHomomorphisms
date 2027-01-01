module

public import SymPlGH.Paper.Section14PlusCrossWrapWires
public import SymPlGH.Paper.Section14PlusDiscFamilyWireChi

/-!
# The letters of the string at the read cups and read caps of the crossings of a wrap (Section 14.10, Lemma 14.47)

The crossings `χ` of a crossing wrap by the string of a port `q` pass the string past the colour wires of the port,
each colour from the left as the crossing of the dual string bent along the read cup and the read cap of the string
(`PlusCatalogue.crossRight`). The letter `u` of the string enters `χ` after the colour wires of the port and reaches the
letter `u` of the read cup and of the read cap of every such crossing with no move: for a string crossing the branch
(`chiTerm`, the loop and the branch passing it; `wire_chiTerm_capCup`) and for the wraps of a rotation (`rotChi`, the
colours of the sides present passing it; `wire_rotChi_capCup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws₀ : WordProgram} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws₀
local notation "𝐰" => WireMove T code act inProgram outP X 𝐖 (plusPasses 𝐖) ρ c y

/-- The crossing of a colour from the left of one port has no occurrence. -/
theorem occless_crossRight_one (s c0 : Bool) (q : ℕ × Bool) : Occless (Cat.crossRight ws₀ s c0 [q]) := by
  simp [Occless, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv,
    PlusCatalogue.idPorts, PlusCatalogue.crossProgram]

/-- The letters of the source of the crossing of a colour from the left of one port: the colour, then the port. -/
theorem runSrc_crossRight_one (s c0 : Bool) (q : ℕ × Bool) (hcol : Cat.colourLetter s c0 ∈ Cat.letters) (o : ℕ)
    {u : ℕ} (hu : u < (portWordAt 𝐖 q).length) :
    ((runSrc 𝐖 (Cat.crossRight ws₀ s c0 [q]) o).map Prod.fst)[1 + u]? = some (o + 2, u) := by
  simp only [runSrc, lettersAt, leafCount, PlusCatalogue.crossRight, PlusCatalogue.crossRight1,
    PlusCatalogue.crossPinv, colourPort_length hcol, List.map_append, List.map_map, List.nil_append,
    List.append_assoc]
  rw [idx_range_app, idx_range_app_left _ hu]
  rfl

/-- The letters of the target of the crossing of a colour from the left of one port: the port, then the colour. -/
theorem runTgt_crossRight_one (s c0 : Bool) (q : ℕ × Bool) (o : ℕ) {u : ℕ} (hu : u < (portWordAt 𝐖 q).length) :
    ((runTgt 𝐖 (Cat.crossRight ws₀ s c0 [q]) o).map Prod.fst)[u]? = some (o + 10, u) := by
  simp only [runTgt, lettersAt, leafCount, PlusCatalogue.crossRight, PlusCatalogue.crossRight1,
    PlusCatalogue.crossPinv, PlusCatalogue.crossProgram, PlusCatalogue.idPorts, List.map_append, List.map_map,
    Nat.zero_add]
  rw [idx_range_app_left _ hu]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The letter `u` of the string at the read cups and read caps of a string crossing the branch** (`chiTerm`): it
enters at the place `3 + u` (the leaf `o + 4`), and reaches the letter `u` of the cap (leaf `o + 10`) and of the cup
(leaf `o + 2`) of the crossing of the loop, and of the cap (leaf `o + 23`) and the cup (leaf `o + 15`) of the
crossing of the branch, with no move. -/
theorem wire_chiTerm_capCup (hact : ∀ t, act t 1 = 1) {s : Bool} {q : ℕ × Bool} (hq : q.1 < Cat.n1 ws₀)
    {o i vb : ℕ} {l : H} (hpos : PosAtL outP ρ c (flatten Cat ws₀ (chiTerm Cat ws₀ s [q])) o i vb l) {u : ℕ}
    (hu : u < (portWordAt 𝐖 q).length) :
    ((runSrc 𝐖 (flatten Cat ws₀ (chiTerm Cat ws₀ s [q])) o).map Prod.fst)[3 + u]? = some (o + 4, u) ∧
      𝐰 (o + 4, u) (o + 10, u) 1 ∧ 𝐰 (o + 4, u) (o + 2, u) 1 ∧
      𝐰 (o + 4, u) (o + 23, u) 1 ∧ 𝐰 (o + 4, u) (o + 15, u) 1 := by
  have hcol := Cat.colourLetter_mem s false
  have hcolT := Cat.colourLetter_mem s true
  have hX : (Section14Composite.crossPiece Cat ws₀ s [q]).expr = Cat.crossRight ws₀ s false [q] := rfl
  have hXD : (Section14Composite.crossDualPiece Cat ws₀ s [q]).expr = crossDualExpr Cat ws₀ s [q] := rfl
  simp only [chiTerm, flatten, hX, hXD] at hpos ⊢
  have hlen2 : leafCount (Cat.idPorts ws₀
      (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s true, Cat.colourLetter s false])) = 2 := by
    simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, leafCount]
  have hlen1 : leafCount (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s true])) = 1 := by
    simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, leafCount]
  have hlenCR : leafCount (Cat.crossRight ws₀ s false [q]) = 12 := by
    simp [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.idPorts,
      PlusCatalogue.crossProgram, leafCount]
  have hs2 : (runSrc 𝐖 (Cat.idPorts ws₀
      (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s true, Cat.colourLetter s false])) o).length = 2 := by
    simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, runSrc, lettersAt, portWordAt,
      Cat.word_leafAddr ws₀ _ hcol, Cat.word_leafAddr ws₀ _ hcolT]
  have ht2 : (runTgt 𝐖 (Cat.idPorts ws₀
      (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s true, Cat.colourLetter s false])) o).length = 2 := by
    simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, runTgt, lettersAt, portWordAt,
      Cat.word_leafAddr ws₀ _ hcol, Cat.word_leafAddr ws₀ _ hcolT]
  have hs1 (t : ℕ) : (runSrc 𝐖 (Cat.idPorts ws₀
      (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s true])) t).length = 1 := by
    simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, runSrc, lettersAt, portWordAt,
      Cat.word_leafAddr ws₀ _ hcolT]
  have h1 := hpos.compL.tens_r
  rw [hlen2] at h1
  obtain ⟨c1, c1'⟩ := wire_crossRightOne_capCup (T := T) (code := code) (inProgram := inProgram) (X := X) (y := y) hact hq hcol h1 hu
  have t1 := wire_crossRightOne (T := T) (code := code) (inProgram := inProgram) (X := X) (y := y) hact hq hcol h1 hu
  have h2 := hpos.compR.compL.tens_r.tens_l
  simp only [leafCount, hlen2, hlenCR, hlen1] at h2
  obtain ⟨c2, c2'⟩ := wire_crossRightOne_capCup (T := T) (code := code) (inProgram := inProgram) (X := X) (y := y) hact hq hcol h2 hu
  -- the band from the crossing of the loop to that of the branch
  have hb := hpos.wireBands (T := T) (code := code) (act := act) (inProgram := inProgram) (X := X) (ws := 𝐖) (passes := plusPasses 𝐖) (y := y)
  have ha : ((runTgt 𝐖 (.tensor (Cat.idPorts ws₀
      (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s true, Cat.colourLetter s false]))
        (Cat.crossRight ws₀ s false [q])) o).map Prod.fst)[2 + u]? = some (o + 2 + 10, u) := by
    simp only [runTgt, List.map_append]
    rw [List.getElem?_append_right (by simp [ht2]), List.length_map, ht2, Nat.add_sub_cancel_left, hlen2]
    exact runTgt_crossRight_one s false q (o + 2) hu
  have hb' : ((runSrc 𝐖 (.comp (.tensor (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀
      [Cat.colourLetter s true])) (.tensor (Cat.crossRight ws₀ s false [q]) (Cat.idPorts ws₀
        (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s false])))) (.tensor (crossDualExpr Cat ws₀ s [q])
          (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s false, Cat.colourLetter s false]))))
      (o + leafCount (.tensor (Cat.idPorts ws₀
        (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s true, Cat.colourLetter s false]))
          (Cat.crossRight ws₀ s false [q])))).map Prod.fst)[2 + u]? = some (o + 15 + 2, u) := by
    have hcr := runSrc_crossRight_one (Cat := Cat) (ws₀ := ws₀) s false q hcol (o + 15) hu
    have hlt := (List.getElem?_eq_some_iff.mp hcr).1
    simp only [runSrc, List.map_append]
    rw [List.getElem?_append_right (by rw [List.length_map, hs1]; omega), List.length_map, hs1,
      show 2 + u - 1 = 1 + u by omega, List.getElem?_append_left (by simpa [leafCount, hlen2, hlenCR, hlen1] using hlt)]
    simpa [leafCount, hlen2, hlenCR, hlen1] using hcr
  have hw := hb.here ha hb'
  have hm : movesPerm (srcMoves T code act inProgram outP X 𝐖 l (.comp (.tensor (Cat.idPorts ws₀
      (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s true])) (.tensor (Cat.crossRight ws₀ s false [q])
        (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s false]))))
          (.tensor (crossDualExpr Cat ws₀ s [q]) (Cat.idPorts ws₀
            (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s false, Cat.colourLetter s false]))))
      (vb + nVars (.tensor (Cat.idPorts ws₀
        (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s true, Cat.colourLetter s false]))
          (Cat.crossRight ws₀ s false [q]))) y (2 + u)) = 1 := by
    show movesPerm (srcMoves T code act inProgram outP X 𝐖 l (.tensor (Cat.idPorts ws₀
      (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s true])) (.tensor (Cat.crossRight ws₀ s false [q])
        (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s false])))) _ y (2 + u)) = 1
    have hin1 : inLen 𝐖 (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s true])) = 1 := by
      rw [← length_runSrc 𝐖 _ 0, hs1]
    have hcr := runSrc_crossRight_one (Cat := Cat) (ws₀ := ws₀) s false q hcol 0 hu
    have hlt := (List.getElem?_eq_some_iff.mp hcr).1
    rw [List.length_map, length_runSrc] at hlt
    rw [srcMoves_tensor_right l _ _ _ y (by omega), hin1, show 2 + u - 1 = 1 + u by omega]
    exact movesPerm_srcMoves_tensor_occless_one 𝐖 hact l (occless_crossRight_one s false q)
      (occless_idPorts Cat ws₀ _) _ y hlt
  rw [hm] at hw
  try simp only [leafCount, hlen2, hlenCR] at c2 c2'
  refine ⟨?_, c1, c1', ?_, ?_⟩
  · have := runSrc_crossRight_one (Cat := Cat) (ws₀ := ws₀) s false q hcol (o + 2) hu
    have hlt := (List.getElem?_eq_some_iff.mp this).1
    simp only [runSrc, List.map_append]
    rw [List.getElem?_append_right (by rw [List.length_map, hs2]; omega), List.length_map, hs2,
      show 3 + u - 2 = 1 + u by omega, hlen2]
    exact this
  · have := (t1.trans hw).trans c2
    simpa only [mul_one] using this
  · have := (t1.trans hw).trans c2'
    simpa only [mul_one] using this

/-- **The cups and caps of a string crossing the branch** (`chiTerm`): besides those of the colour, the cup and the cap
of the port in the crossing of the loop (leaves `o + 2`, `o + 10`) and in that of the branch (leaves `o + 15`,
`o + 23`). -/
theorem leaves_chiTerm_cupCap {s : Bool} {q : ℕ × Bool} {o o' : ℕ} {qq : ℕ × Bool}
    (h : (o', CExpr.cup qq) ∈ leavesFrom (flatten Cat ws₀ (chiTerm Cat ws₀ s [q])) o ∨
      (o', CExpr.cap qq) ∈ leavesFrom (flatten Cat ws₀ (chiTerm Cat ws₀ s [q])) o) :
    qq = Cat.colourPort ws₀ s false ∨ (qq = q ∧ (o' = o + 2 ∨ o' = o + 10 ∨ o' = o + 15 ∨ o' = o + 23)) := by
  have hX : (Section14Composite.crossPiece Cat ws₀ s [q]).expr = Cat.crossRight ws₀ s false [q] := rfl
  have hXD : (Section14Composite.crossDualPiece Cat ws₀ s [q]).expr = crossDualExpr Cat ws₀ s [q] := rfl
  simp only [chiTerm, flatten, hX, hXD] at h
  simp [leavesFrom, leafCount, Section14Composite.leafPorts, PlusCatalogue.idPorts, PlusCatalogue.crossRight,
    PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.crossProgram, crossDualExpr,
    PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1] at h
  rcases h with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    first | exact Or.inl rfl | exact Or.inr ⟨rfl, by omega⟩

/-- The identities of a list of ports have no cup and no cap. -/
theorem cupCap_not_mem_idPorts : ∀ (ps : List (ℕ × Bool)) (o o' : ℕ) (qq : ℕ × Bool),
    (o', CExpr.cup qq) ∉ leavesFrom (Cat.idPorts ws₀ ps) o ∧ (o', CExpr.cap qq) ∉ leavesFrom (Cat.idPorts ws₀ ps) o
  | [], _, _, _ => by simp [PlusCatalogue.idPorts, leavesFrom]
  | [_], _, _, _ => by simp [PlusCatalogue.idPorts, leavesFrom]
  | _ :: p' :: ps, o, o', qq => by
      have ih := cupCap_not_mem_idPorts (p' :: ps) (o + 1) o' qq
      simp only [PlusCatalogue.idPorts, leavesFrom, leafCount, List.mem_append, List.mem_singleton, Prod.mk.injEq,
        reduceCtorEq, and_false, false_or] at ih ⊢
      exact ih

/-- **The cups and caps of the crossings of the colour wires of a side** (`sideChi`): besides those of the colour, the
cup and the cap of the port (leaves `o + 1`, `o + 9`) when the side is present. -/
theorem leaves_sideChi_cupCap {q : ℕ × Bool} {side : Option (RotSide P)} {o o' : ℕ} {qq : ℕ × Bool}
    (h : (o', CExpr.cup qq) ∈ leavesFrom (flatten Cat ws₀ (sideChi Cat ws₀ q side)) o ∨
      (o', CExpr.cap qq) ∈ leavesFrom (flatten Cat ws₀ (sideChi Cat ws₀ q side)) o) :
    (∃ s', qq = Cat.colourPort ws₀ s' false) ∨ (qq = q ∧ side.isSome ∧ (o' = o + 1 ∨ o' = o + 9)) := by
  cases side with
  | none =>
      simp only [sideChi, flatten] at h
      have := cupCap_not_mem_idPorts (Cat := Cat) (ws₀ := ws₀) (Section14Composite.leafPorts Cat ws₀ (Cat.pws ws₀ [q])) o o' qq
      rcases h with h | h
      · exact absurd h this.1
      · exact absurd h this.2
  | some sp =>
      have hX : (Section14Composite.crossPiece Cat ws₀ sp.side [q]).expr = Cat.crossRight ws₀ sp.side false [q] := rfl
      have hXD : (Section14Composite.crossDualPiece Cat ws₀ sp.side [q]).expr = crossDualExpr Cat ws₀ sp.side [q] :=
        rfl
      simp only [sideChi, flatten, hX, hXD] at h
      simp [leavesFrom, leafCount, Section14Composite.leafPorts, PlusCatalogue.idPorts, PlusCatalogue.crossRight,
        PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.crossProgram, crossDualExpr,
        PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1] at h
      rcases h with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨rfl, rfl, by omega⟩

set_option maxHeartbeats 4000000 in
/-- **The letter `u` of the port at the read cup and the read cap of the crossings of a side** (`sideChi` of a present
side): it enters at the place `2 + u` (the leaf `o + 3`) and reaches the letter `u` of the cap (leaf `o + 9`) and of
the cup (leaf `o + 1`) with no move. -/
theorem wire_sideChi_capCup (hact : ∀ t, act t 1 = 1) {q : ℕ × Bool} (hq : q.1 < Cat.n1 ws₀) {sp : RotSide P}
    {o i vb : ℕ} {l : H} (hpos : PosAtL outP ρ c (flatten Cat ws₀ (sideChi Cat ws₀ q (some sp))) o i vb l) {u : ℕ}
    (hu : u < (portWordAt 𝐖 q).length) :
    ((runSrc 𝐖 (flatten Cat ws₀ (sideChi Cat ws₀ q (some sp))) o).map Prod.fst)[2 + u]? = some (o + 3, u) ∧
      𝐰 (o + 3, u) (o + 9, u) 1 ∧ 𝐰 (o + 3, u) (o + 1, u) 1 := by
  have hcol := Cat.colourLetter_mem sp.side false
  have hcolT := Cat.colourLetter_mem sp.side true
  have hX : (Section14Composite.crossPiece Cat ws₀ sp.side [q]).expr = Cat.crossRight ws₀ sp.side false [q] := rfl
  have hXD : (Section14Composite.crossDualPiece Cat ws₀ sp.side [q]).expr = crossDualExpr Cat ws₀ sp.side [q] := rfl
  simp only [sideChi, flatten, hX, hXD] at hpos ⊢
  have hlen1 : leafCount (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter sp.side true])) =
      1 := by simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, leafCount]
  have hs1 (t : ℕ) : (runSrc 𝐖 (Cat.idPorts ws₀
      (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter sp.side true])) t).length = 1 := by
    simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, runSrc, lettersAt, portWordAt,
      Cat.word_leafAddr ws₀ _ hcolT]
  have h1 := hpos.compL.tens_r
  rw [hlen1] at h1
  obtain ⟨c1, c1'⟩ := wire_crossRightOne_capCup (T := T) (code := code) (inProgram := inProgram) (X := X) (y := y)
    hact hq hcol h1 hu
  refine ⟨?_, c1, c1'⟩
  have := runSrc_crossRight_one (Cat := Cat) (ws₀ := ws₀) sp.side false q hcol (o + 1) hu
  simp only [runSrc, List.map_append]
  rw [List.getElem?_append_right (by rw [List.length_map, hs1]; omega), List.length_map, hs1,
    show 2 + u - 1 = 1 + u by omega, hlen1]
  exact this

/-- The identities of the colour wires of a side have one letter per colour. -/
theorem length_runSrc_sideColours (side : Option (RotSide P)) (t : ℕ) :
    (runSrc 𝐖 (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ (rotSideColours Cat side))) t).length =
      (rotSideColours Cat side).length := by
  cases side with
  | none => simp [rotSideColours, Section14Composite.leafPorts, PlusCatalogue.idPorts, runSrc, lettersAt,
      portWordAt, Cat.word_emptyAddr ws₀]
  | some sp =>
      simp [rotSideColours, colourPair, Section14Composite.leafPorts, PlusCatalogue.idPorts, runSrc, lettersAt,
        portWordAt, Cat.word_leafAddr ws₀ _ (Cat.colourLetter_mem sp.side true),
        Cat.word_leafAddr ws₀ _ (Cat.colourLetter_mem sp.side false)]

/-- The identities of the colour wires of a side have one letter per colour at their target. -/
theorem length_runTgt_sideColours (side : Option (RotSide P)) (t : ℕ) :
    (runTgt 𝐖 (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ (rotSideColours Cat side))) t).length =
      (rotSideColours Cat side).length := by
  rw [← rotPos_ends]; exact length_runSrc_sideColours side t

set_option maxHeartbeats 8000000 in
/-- **The letter `u` of the port at the read cups and read caps of the crossings of a wrap of a rotation**
(`rotChi`): it enters after the colour wires of the two sides, and reaches the letter `u` of the cup and of the cap
of the port in the crossings of every side present, with no move. -/
theorem wire_rotChi_capCup (hact : ∀ t, act t 1 = 1) {q : ℕ × Bool} (hq : q.1 < Cat.n1 ws₀)
    (hlist : Cat.Listed (Cat.pws ws₀ [q])) {oR oL : Option (RotSide P)} {o i vb : ℕ} {l : H}
    (hpos : PosAtL outP ρ c (flatten Cat ws₀ (rotChi Cat ws₀ oR oL q)) o i vb l) {u : ℕ}
    (hu : u < (portWordAt 𝐖 q).length) :
    ∃ S, ((runSrc 𝐖 (flatten Cat ws₀ (rotChi Cat ws₀ oR oL q)) o).map Prod.fst)[
        (rotSideColours Cat oR ++ rotSideColours Cat oL).length + u]? = some S ∧
      ∀ o' qq, ((o', CExpr.cup qq) ∈ leavesFrom (flatten Cat ws₀ (rotChi Cat ws₀ oR oL q)) o ∨
          (o', CExpr.cap qq) ∈ leavesFrom (flatten Cat ws₀ (rotChi Cat ws₀ oR oL q)) o) →
        (∀ s', qq ≠ Cat.colourPort ws₀ s' false) → qq = q ∧ 𝐰 S (o', u) 1 := by
  simp only [rotChi, flatten] at hpos ⊢
  have hposL := hpos.compL.tens_r
  have hposR := hpos.compR.tens_l
  have hsl := wireSlice_sideChi (T := T) (code := code) (inProgram := inProgram) (X := X) (y := y) hact hq hlist
    hposL
  have hn : (portWordAt 𝐖 q).length = (portWordAt (Cat.plusProgram ws₀) q).length := rfl
  obtain ⟨a, b, ha, hb, hab⟩ := hsl u hu
  have hsrc : ((runSrc 𝐖 (.comp (.tensor (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀
      (rotSideColours Cat oR))) (flatten Cat ws₀ (sideChi Cat ws₀ q oL))) (.tensor (flatten Cat ws₀ (sideChi Cat ws₀ q oR))
        (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ (rotSideColours Cat oL))))) o).map Prod.fst)[
        (rotSideColours Cat oR ++ rotSideColours Cat oL).length + u]? = some a := by
    simp only [runSrc, List.map_append]
    rw [List.getElem?_append_right (by rw [List.length_map, length_runSrc_sideColours]; simp; omega),
      List.length_map, length_runSrc_sideColours, List.length_append,
      show (rotSideColours Cat oR).length + (rotSideColours Cat oL).length + u - (rotSideColours Cat oR).length =
        (rotSideColours Cat oL).length + u by omega]
    exact ha
  refine ⟨a, hsrc, fun o' qq hmem hnc => ?_⟩
  simp only [leavesFrom, List.mem_append] at hmem
  have hI := cupCap_not_mem_idPorts (Cat := Cat) (ws₀ := ws₀)
  have caseL : (o', CExpr.cup qq) ∈ leavesFrom (flatten Cat ws₀ (sideChi Cat ws₀ q oL))
        (o + leafCount (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ (rotSideColours Cat oR)))) ∨
      (o', CExpr.cap qq) ∈ leavesFrom (flatten Cat ws₀ (sideChi Cat ws₀ q oL))
        (o + leafCount (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ (rotSideColours Cat oR)))) →
      qq = q ∧ 𝐰 a (o', u) 1 := fun h => by
    rcases leaves_sideChi_cupCap h with ⟨s', rfl⟩ | ⟨hqq, hsome, ho'⟩
    · exact absurd rfl (hnc s')
    · cases oL with
      | none => simp at hsome
      | some sp =>
          obtain ⟨hs, c1, c1'⟩ := wire_sideChi_capCup (T := T) (code := code) (inProgram := inProgram) (X := X)
            (y := y) hact hq hposL hu
          have : a = (o + leafCount (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ (rotSideColours Cat oR))) + 3,
              u) := by
            have h2 : (rotSideColours Cat (some sp)).length = 2 := rfl
            rw [h2] at ha; rw [ha] at hs; exact Option.some.inj hs
          subst this
          refine ⟨hqq, ?_⟩
          rcases ho' with rfl | rfl
          · exact c1'
          · exact c1
  have caseR : (o', CExpr.cup qq) ∈ leavesFrom (flatten Cat ws₀ (sideChi Cat ws₀ q oR))
        (o + leafCount (.tensor (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ (rotSideColours Cat oR)))
          (flatten Cat ws₀ (sideChi Cat ws₀ q oL)))) ∨
      (o', CExpr.cap qq) ∈ leavesFrom (flatten Cat ws₀ (sideChi Cat ws₀ q oR))
        (o + leafCount (.tensor (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ (rotSideColours Cat oR)))
          (flatten Cat ws₀ (sideChi Cat ws₀ q oL)))) →
      qq = q ∧ 𝐰 a (o', u) 1 := fun h => by
    rcases leaves_sideChi_cupCap h with ⟨s', rfl⟩ | ⟨hqq, hsome, ho'⟩
    · exact absurd rfl (hnc s')
    · cases oR with
      | none => simp at hsome
      | some sp =>
          obtain ⟨hs, c1, c1'⟩ := wire_sideChi_capCup (T := T) (code := code) (inProgram := inProgram) (X := X)
            (y := y) hact hq hposR hu
          have hfree : OccFree (.tensor (flatten Cat ws₀ (sideChi Cat ws₀ q (some sp)))
              (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ (rotSideColours Cat oL)))) = true := by
            show (OccFree (flatten Cat ws₀ (sideChi Cat ws₀ q (some sp))) && _) = true
            rw [rotPos_idFree]
            rfl
          have ht : ((runTgt 𝐖 (.tensor (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀
              (rotSideColours Cat (some sp)))) (flatten Cat ws₀ (sideChi Cat ws₀ q oL))) o).map Prod.fst)[2 + u]? =
              some b := by
            simp only [runTgt, List.map_append]
            rw [List.getElem?_append_right (by rw [List.length_map, length_runTgt_sideColours]; simp [rotSideColours,
              colourPair]), List.length_map, length_runTgt_sideColours]
            simpa [rotSideColours, colourPair] using hb
          have hs' : ((runSrc 𝐖 (.tensor (flatten Cat ws₀ (sideChi Cat ws₀ q (some sp)))
              (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ (rotSideColours Cat oL))))
              (o + leafCount (.tensor (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀
                (rotSideColours Cat (some sp)))) (flatten Cat ws₀ (sideChi Cat ws₀ q oL))))).map Prod.fst)[2 + u]? =
              some (o + leafCount (.tensor (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀
                (rotSideColours Cat (some sp)))) (flatten Cat ws₀ (sideChi Cat ws₀ q oL))) + 3, u) := by
            simp only [runSrc, List.map_append]
            rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp hs).1)]
            exact hs
          have hband := (hpos.wireBands (T := T) (code := code) (act := act) (inProgram := inProgram) (X := X)
            (ws := 𝐖) (passes := plusPasses 𝐖) (y := y)).free hact hfree ht hs'
          refine ⟨hqq, ?_⟩
          rcases ho' with rfl | rfl
          · simpa only [mul_one] using (hab.trans hband).trans c1'
          · simpa only [mul_one] using (hab.trans hband).trans c1
  rcases hmem with ((h | h) | (h | h)) | ((h | h) | (h | h))
  · exact absurd h (hI _ _ _ _).1
  · exact caseL (Or.inl h)
  · exact caseR (Or.inl h)
  · exact absurd h (hI _ _ _ _).1
  · exact absurd h (hI _ _ _ _).2
  · exact caseL (Or.inr h)
  · exact caseR (Or.inr h)
  · exact absurd h (hI _ _ _ _).2

end SymPlGH.Paper.Section14Record
