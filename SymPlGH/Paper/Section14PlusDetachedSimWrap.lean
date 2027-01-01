module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotWrapLeft
public import SymPlGH.Paper.Section14PlusDiscFamilyRotWrapRight
public import SymPlGH.Paper.Section14PlusDiscFamilyWireChi
public import SymPlGH.Paper.Section14PlusDiscFamilyBandIds
public import SymPlGH.Paper.Section14CompositeDetachedDisc
public import SymPlGH.Paper.Section14PlusDiscRotTgt
public import SymPlGH.Paper.Section14PlusNarrowLocal

/-!
# The letters of a string crossing the branch, in the disc of a detached tree (Section 14.10, Lemma 14.47)

In the disc of a subtree a block `X` of a string crossing the branch is a wrap (C2) whose crossings `chiTerm` carry the
letters of `X` from the place `3 + u` of their source (after the port `A^∨ A A`) to the place `u` of their target, with
no move (`wireSlice_chiTerm`). So the letter `j` of the cup of the wrap reaches the letter `j` of the left identity of
the wrap with the move of the arm of that identity (`detWrap_left`), and the letter `|X| - 1 - j` of the right identity
with no move (`detWrap_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {ρ : H} {c : CExpr P.R.signature} {y : List (Fin d)}
  {s : Bool} {q : ℕ × Bool} {o i vb : ℕ} {l : H}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐰" => WireMove T code act inProgram outP X 𝐖 (plusPasses 𝐖) ρ c y
local notation "𝐒" => WireSlice T code act inProgram outP X 𝐖 (plusPasses 𝐖) ρ c y
local notation "𝐧" => (portWordAt 𝐖 q).length

/-- The identities of the leaves of a listed string read one letter per leaf. -/
theorem detIds_tgt_at : ∀ (w : Word), Cat.Listed w → ∀ (a j : ℕ), j < w.length →
    ((runTgt 𝐖 (Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)) a).map Prod.fst)[j]? = some (a + j, 0)
  | [], _, _, _, hj => by simp at hj
  | [b], h, a, j, hj => by
      have hb : b ∈ Cat.letters := h b (by simp)
      obtain rfl : j = 0 := by simpa using hj
      simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, runTgt, lettersAt, portWordAt, Cat.word_leafAddr ws b hb]
  | b :: b' :: w, h, a, j, hj => by
      have hb : b ∈ Cat.letters := h b (by simp)
      have hrest : Cat.Listed (b' :: w) := fun x hx => h x (List.mem_cons_of_mem _ hx)
      have e : Section14Composite.leafPorts Cat ws (b :: b' :: w) = (Cat.leafAddr ws b, false) :: Section14Composite.leafPorts Cat ws (b' :: w) := rfl
      rw [e]
      change ((runTgt 𝐖 (.tensor (.identity (Cat.leafAddr ws b, false))
        (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (b' :: w)))) a).map Prod.fst)[j]? = _
      simp only [runTgt, List.map_append, lettersAt, portWordAt, Bool.false_eq_true, ↓reduceIte,
        Cat.word_leafAddr ws b hb, List.length_singleton, List.range_one, List.map_cons, List.map_nil,
        List.singleton_append, leafCount]
      cases j with
      | zero => simp
      | succ j =>
          simp only [List.getElem?_cons_succ]
          rw [detIds_tgt_at (b' :: w) hrest (a + 1) j (by simp at hj ⊢; omega)]
          simp only [Option.some.injEq, Prod.mk.injEq, and_true]
          omega

theorem detIds_listed_length {w : Word} (hl : Cat.Listed w) (a : ℕ) :
    (runTgt 𝐖 (Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)) a).length = w.length :=
  bandIds_tgt Cat ws w hl a

theorem detIds_src_length {w : Word} (hl : Cat.Listed w) (a : ℕ) :
    (runSrc 𝐖 (Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)) a).length = w.length := by
  rw [rotPos_ends]; exact bandIds_tgt Cat ws w hl a

theorem detListed_detPort (s : Bool) : Cat.Listed (detPort Cat s) := by
  intro a h
  simp only [detPort, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact Cat.colourLetter_mem _ _

theorem listed_colAA (s : Bool) : Cat.Listed [Cat.colourLetter s false, Cat.colourLetter s false] := by
  intro a h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact Cat.colourLetter_mem _ _

theorem listed_colour1 (s c0 : Bool) : Cat.Listed [Cat.colourLetter s c0] := by
  intro a h
  rw [List.mem_singleton.mp h]; exact Cat.colourLetter_mem _ _

/-- **The letters of a block through the crossings of a wrap of the disc of a subtree**: from the place `3 + u` of
the source to the place `u` of the target, with no move. -/
theorem wireSlice_chiTerm (hact : ∀ t, act t 1 = 1) (hq : q.1 < Cat.n1 ws)
    (hpos : PosAtL outP ρ c (flatten Cat ws (chiTerm Cat ws s [q])) o i vb l) :
    𝐒 (flatten Cat ws (chiTerm Cat ws s [q])) o 3 0 𝐧 := by
  simp only [chiTerm, flatten, Section14Composite.crossPiece, crossDualPiece] at hpos ⊢
  refine WireSlice.comp (r := 2) ?_ ?_ hpos.wireBands hact rfl
  · refine WireSlice.tensor_right
      (wireSlice_crossRightOne hact hq (Cat.colourLetter_mem s false) hpos.compL.tens_r) ?_ ?_
    · rw [detIds_src_length (listed_colourTwo s)]; rfl
    · rw [detIds_listed_length (listed_colourTwo s)]; rfl
  · refine WireSlice.comp (r := 1) ?_ ?_ hpos.compR.wireBands hact rfl
    · refine WireSlice.tensor_right (p := 1) (q := 0) ?_ ?_ ?_
      · exact (wireSlice_crossRightOne hact hq (Cat.colourLetter_mem s false)
          hpos.compR.compL.tens_r.tens_l).tensor_left _
      · rw [detIds_src_length (listed_colour1 s true)]; rfl
      · rw [detIds_listed_length (listed_colour1 s true)]; rfl
    · exact (wireSlice_crossDualExpr hact hq hpos.compR.compR.tens_l).tensor_left _

local notation "𝐗" => Cat.pws ws [q]
local notation "𝐤" => plusKinds Cat ws
local notation "𝐢₀" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (detPort Cat s))
local notation "𝐜𝐮" => Cat.cupPorts ws (Section14Composite.leafPorts Cat ws 𝐗)
local notation "𝐜𝐡" => flatten Cat ws (chiTerm Cat ws s [q])
local notation "𝐢₁" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws 𝐗)
local notation "𝐢₂" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (dualStr 𝐤 𝐗))

/-- The term of a wrap of the disc of a subtree, written out. -/
theorem detFlatten_crossWrap (D : Disc Letter (Section14Composite.Piece P)) :
    flatten Cat ws ((crossWrap Cat ws s [q] D).term 𝐤) =
      .comp (.tensor 𝐢₀ 𝐜𝐮) (.comp (.tensor 𝐜𝐡 𝐢₂) (.tensor 𝐢₁ (.tensor (flatten Cat ws (D.term 𝐤)) 𝐢₂))) := rfl

theorem chiTerm_occFree : OccFree 𝐜𝐡 = true := rfl

theorem chiTerm_src_length (hq : q.1 < Cat.n1 ws) (o : ℕ) : (runSrc 𝐖 𝐜𝐡 o).length = 3 + 𝐧 := by
  simp only [chiTerm, flatten, runSrc, List.length_append, detIds_src_length (listed_colourTwo s),
    Section14Composite.crossPiece, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv,
    lettersAt, List.length_map, List.length_range, List.length_reverse, colourPort_length (Cat.colourLetter_mem s false),
    List.length_nil, List.length_cons, runSrc_idPorts_nil]
  omega

theorem chiTerm_tgt_length (hq : q.1 < Cat.n1 ws) (o : ℕ) : (runTgt 𝐖 𝐜𝐡 o).length = 𝐧 + 3 := by
  simp only [chiTerm, flatten, runTgt, List.length_append, detIds_listed_length (listed_colourTwo s),
    crossDualPiece, crossDualExpr, PlusCatalogue.idPorts, lettersAt, List.length_map, List.length_range,
    colourPort_length (Cat.colourLetter_mem s true), List.length_nil, List.length_cons, List.length_reverse,
    detIds_listed_length (listed_colAA s), PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1,
    PlusCatalogue.crossProgram, runTgt_idPorts_nil, List.reverse_singleton, catAddr_port_length hq]
  omega

theorem pws_single_length : 𝐗.length = 𝐧 := by simp [PlusCatalogue.pws]

theorem leafPorts_length (w : Word) : (Section14Composite.leafPorts Cat ws w).length = w.length := by
  simp [Section14Composite.leafPorts]

theorem dualStr_length (w : Word) : (dualStr 𝐤 w).length = w.length := by simp [dualStr]

/-- **The letter `j` of the cup of a wrap reaches the letter `j` of its left identity** with the move of the arm of
that identity beside the inner disc and the right identity. -/
theorem detWrap_left (hact : ∀ t, act t 1 = 1) (hq : q.1 < Cat.n1 ws) (hX : Cat.Listed 𝐗)
    {D : Disc Letter (Section14Composite.Piece P)}
    (hpos : PosAtL outP ρ c (flatten Cat ws ((crossWrap Cat ws s [q] D).term 𝐤)) o i vb l)
    {j : ℕ} (hj : j < 𝐧) :
    𝐰 (o + 3 + 2 * j, 0)
      (o + leafCount (CExpr.tensor 𝐢₀ 𝐜𝐮) + leafCount (CExpr.tensor 𝐜𝐡 𝐢₂) + j, 0)
      (armMove T code act inProgram outP X 𝐖 𝐢₁ (.tensor (flatten Cat ws (D.term 𝐤)) 𝐢₂) l y
        (vb + nVars (CExpr.tensor 𝐢₀ 𝐜𝐮) + nVars (CExpr.tensor 𝐜𝐡 𝐢₂)) j) := by
  rw [detFlatten_crossWrap] at hpos
  have hj' : j < (Section14Composite.leafPorts Cat ws 𝐗).length := by
    rw [leafPorts_length, pws_single_length]; exact hj
  obtain ⟨v, hv, hw⟩ := WireBands.rotWrapLeft (Cat := Cat) (ws := ws) hpos.wireBands hact
    (bandIds_single Cat ws 𝐗 hX) (detIds_listed_length (detListed_detPort s) o)
    (IsIdTree.idPorts Cat ws _) (IsIdTree.idPorts Cat ws _) chiTerm_occFree
    (by rw [leafPorts_length, pws_single_length]; exact wireSlice_chiTerm (T := T) (code := code) (inProgram := inProgram) (X := X) (y := y) hact hq hpos.compR.compL.tens_l)
    (by rw [bandIds_inLen Cat ws 𝐗 hX, leafPorts_length]) hj'
  rw [detIds_tgt_at 𝐗 hX _ j (by rw [pws_single_length]; exact hj), Option.some.injEq] at hv
  subst hv
  have h3 : leafCount 𝐢₀ = 3 := by
    simp [detPort, Section14Composite.leafPorts, PlusCatalogue.idPorts, leafCount]
  rw [h3] at hw
  exact hw

/-- **The letter `j` of the cup of a wrap reaches the letter `|X| - 1 - j` of its right identity**, with no move. -/
theorem detWrap_right (hact : ∀ t, act t 1 = 1) (hq : q.1 < Cat.n1 ws) (hX : Cat.Listed 𝐗)
    {D : Disc Letter (Section14Composite.Piece P)}
    (hpos : PosAtL outP ρ c (flatten Cat ws ((crossWrap Cat ws s [q] D).term 𝐤)) o i vb l)
    (hD : inLen 𝐖 (flatten Cat ws (D.term 𝐤)) = 3) {j : ℕ} (hj : j < 𝐧) :
    𝐰 (o + 3 + 2 * j, 0)
      (o + leafCount (CExpr.tensor 𝐢₀ 𝐜𝐮) + leafCount (CExpr.tensor 𝐜𝐡 𝐢₂) + leafCount 𝐢₁ +
        leafCount (flatten Cat ws (D.term 𝐤)) + (𝐧 - 1 - j), 0) 1 := by
  rw [detFlatten_crossWrap] at hpos
  have hj' : j < (Section14Composite.leafPorts Cat ws 𝐗).length := by
    rw [leafPorts_length, pws_single_length]; exact hj
  have hXd : Cat.Listed (dualStr 𝐤 𝐗) := by
    rw [dualStr_eq]; exact PlusCatalogue.listed_dual.mpr hX
  obtain ⟨v, hv, hw⟩ := WireBands.rotWrapRight (Cat := Cat) (ws := ws) hpos.wireBands hact
    (bandIds_single Cat ws 𝐗 hX) (detIds_listed_length (detListed_detPort s) o)
    (IsIdTree.idPorts Cat ws _) (IsIdTree.idPorts Cat ws _) chiTerm_occFree
    (by rw [chiTerm_src_length hq, leafPorts_length, pws_single_length]; rfl)
    (by rw [chiTerm_tgt_length hq, leafPorts_length, pws_single_length]; rfl)
    (by rw [bandIds_inLen Cat ws 𝐗 hX, leafPorts_length])
    (by rw [bandIds_inLen Cat ws _ hXd, leafPorts_length, dualStr_length])
    hD hj'
  rw [leafPorts_length, pws_single_length] at hv
  rw [detIds_tgt_at _ hXd _ _ (by rw [dualStr_length, pws_single_length]; omega), Option.some.injEq] at hv
  subst hv
  have h3 : leafCount 𝐢₀ = 3 := by
    simp [detPort, Section14Composite.leafPorts, PlusCatalogue.idPorts, leafCount]
  rw [h3] at hw
  exact hw

end SymPlGH.Paper.Section14Record
