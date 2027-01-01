module

public import SymPlGH.Paper.Section14PlusCrossKeptReads
public import SymPlGH.Paper.Section14PlusCrossChiWires

/-!
# The strands of the kept readers of the crossings of a crossing wrap (Lemma 14.51)

With the readers of the colour letters replaced, the crossings `χ` of a crossing wrap by the string of a port `q`
keep the readers of the read cup and of the read cap of the string in each crossing of a colour from its left: their
strands, in order, are the letters `Y Y^∨` of the cup and `Y^∨ Y` of the cap, one pair after another
(`keptStrands_chiTerm`, `keptStrands_rotChi`); the readers read the numbers of the positions of the string in the
order `crossReadsPat` (`crossReadsPat_of_blocks`). The nested cups of a string keep the two readers of the cup of each
letter, at the leaf `2 k` of the letter `k` (`keptStrands_cupPorts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

/-! ## The order of the numbers read -/

/-- The strands of the letters of the read cup and of the read cap of a string of `n` letters. -/
def crossBlock (n : ℕ) : List ℕ := (List.range (2 * n)).map (cupStrand n) ++ (List.range (2 * n)).map (capStrand n)

theorem length_crossBlock (n : ℕ) : (crossBlock n).length = 4 * n := by
  simp [crossBlock]; omega

/-- **One pair of a read cup and a read cap reads the numbers in the order `crossReadsPat`.** -/
theorem crossBlock_pat (n : ℕ) (ns : ℕ → ℕ) {m : ℕ} (hm : m < 4 * n) :
    ns ((crossBlock n).getD m 0) = crossReadsPat n ns m := by
  have hmod : m % (4 * n) = m := Nat.mod_eq_of_lt hm
  unfold crossReadsPat crossBlock
  rw [hmod]
  by_cases h1 : m < 2 * n
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range, cupStrand]
    split_ifs <;> first | rfl | (congr 1; omega) | omega
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range, capStrand]
    split_ifs <;> first | rfl | (congr 1; omega) | omega

/-- **Pairs of read cups and read caps, one after another, read the numbers in the order `crossReadsPat`.** -/
theorem crossReadsPat_of_blocks (n : ℕ) (ns : ℕ → ℕ) :
    ∀ (k m : ℕ), m < 4 * n * k → ns (((List.replicate k (crossBlock n)).flatten).getD m 0) = crossReadsPat n ns m
  | 0, m, hm => by simp at hm
  | k + 1, m, hm => by
      rw [List.replicate_succ, List.flatten_cons]
      by_cases h : m < 4 * n
      · rw [List.getD_append _ _ _ _ (by rw [length_crossBlock]; exact h)]
        exact crossBlock_pat n ns h
      · rw [List.getD_append_right _ _ _ _ (by rw [length_crossBlock]; omega), length_crossBlock]
        rw [crossReadsPat_of_blocks n ns k (m - 4 * n) (by rw [Nat.mul_succ] at hm; omega)]
        unfold crossReadsPat
        rw [show m % (4 * n) = (m - 4 * n) % (4 * n) by
          conv_lhs => rw [show m = (m - 4 * n) + 4 * n by omega]
          exact Nat.add_mod_right _ _]

/-! ## The strands kept in the crossings -/

section Shapes

variable {P : PlusData} (Cat : PlusCatalogue P) (ws₀ : WordProgram) (lo : Letter → Fin P.R.letters)
  (Pk : Fin P.R.letters → Bool)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws₀
local notation "𝐊" => keptStrands (S := P.R.signature) 𝐖 lo Pk

/-- The strands of the letters of the read cup of a string at the leaf `L`. -/
def cupStrandsAt (m L : ℕ) : List (ℕ × ℕ) := (List.range (2 * m)).map fun k => (L, cupStrand m k)

/-- The strands of the letters of the read cap of a string at the leaf `L`. -/
def capStrandsAt (m L : ℕ) : List (ℕ × ℕ) := (List.range (2 * m)).map fun k => (L, capStrand m k)

@[simp] theorem keptStrands_comp' (f g : CExpr P.R.signature) (o : ℕ) :
    𝐊 (CExpr.comp f g) o = 𝐊 f o ++ 𝐊 g (o + leafCount f) := rfl

@[simp] theorem keptStrands_tensor' (f g : CExpr P.R.signature) (o : ℕ) :
    𝐊 (CExpr.tensor f g) o = 𝐊 f o ++ 𝐊 g (o + leafCount f) := rfl

@[simp] theorem keptStrands_identity' (w : ℕ × Bool) (o : ℕ) : 𝐊 (CExpr.identity w) o = [] := rfl

@[simp] theorem keptStrands_table' (l : ℕ) (a b : ℕ × Bool) (o : ℕ) : 𝐊 (CExpr.table l a b) o = [] := rfl

theorem keptStrands_idPorts : ∀ (ps : List (ℕ × Bool)) (o : ℕ), 𝐊 (Cat.idPorts ws₀ ps) o = []
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: p' :: ps, o => by
      simp only [PlusCatalogue.idPorts, keptStrands, List.nil_append]
      exact keptStrands_idPorts (p' :: ps) _

variable {Cat ws₀ lo Pk}

variable (hPc : ∀ s c, Pk (lo (Cat.colourLetter s c)) = true)

include hPc in
theorem keptStrands_cup_colour (s c : Bool) (o : ℕ) :
    𝐊 (CExpr.cup (Cat.colourPort ws₀ s c)) o = [] ∧ 𝐊 (CExpr.cap (Cat.colourPort ws₀ s c)) o = [] := by
  have hw : portWordAt 𝐖 (Cat.colourPort ws₀ s c) = [Cat.colourLetter s c] := by
    simp [PlusCatalogue.colourPort, portWordAt, Cat.word_leafAddr ws₀ _ (Cat.colourLetter_mem s c)]
  have hall : (portWordAt 𝐖 (Cat.colourPort ws₀ s c) ++ WordNode.dualWord (portWordAt 𝐖 (Cat.colourPort ws₀ s c))).all
      (fun a => !Pk (lo a)) = false := by
    rw [hw]
    simp [hPc]
  constructor
  · simp only [keptStrands, hall]; rfl
  · simp only [keptStrands, hall]; rfl

variable {q : ℕ × Bool}
  (hPq : (portWordAt 𝐖 q ++ WordNode.dualWord (portWordAt 𝐖 q)).all (fun a => !Pk (lo a)) = true)

include hPq in
/-- **The crossing of a colour from the left of one port keeps its read cup and its read cap.** -/
theorem keptStrands_crossRight_one (s c : Bool) (o : ℕ) :
    𝐊 (Cat.crossRight ws₀ s c [q]) o =
      cupStrandsAt (portWordAt 𝐖 q).length o ++ capStrandsAt (portWordAt 𝐖 q).length (o + 8) := by
  simp [keptStrands, PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv,
    PlusCatalogue.crossProgram, PlusCatalogue.idPorts, hPq, leafCount, cupStrandsAt, capStrandsAt]

include hPc in
/-- **The dual colour passing one port keeps no reader.** -/
theorem keptStrands_crossDualExpr (s : Bool) (o : ℕ) : 𝐊 (crossDualExpr Cat ws₀ s [q]) o = [] := by
  have h1 := keptStrands_cup_colour (ws₀ := ws₀) hPc s false
  simp only [crossDualExpr, PlusCatalogue.crossLeft, PlusCatalogue.crossLeftRev, PlusCatalogue.crossLeft1,
    PlusCatalogue.crossProgram, PlusCatalogue.idPorts, List.reverse_cons, List.reverse_nil, List.nil_append,
    keptStrands_comp', keptStrands_tensor', keptStrands_identity', keptStrands_table', (h1 _).1, (h1 _).2,
    keptStrands_idPorts, List.append_nil]

include hPc hPq in
/-- **A string crossing the branch keeps the read cups and read caps of the crossings of the loop and the branch.** -/
theorem keptStrands_chiTerm (s : Bool) (o : ℕ) :
    𝐊 (flatten Cat ws₀ (chiTerm Cat ws₀ s [q])) o =
      (cupStrandsAt (portWordAt 𝐖 q).length (o + 2) ++ capStrandsAt (portWordAt 𝐖 q).length (o + 10)) ++
        (cupStrandsAt (portWordAt 𝐖 q).length (o + 15) ++ capStrandsAt (portWordAt 𝐖 q).length (o + 23)) := by
  have hX : (Section14Composite.crossPiece Cat ws₀ s [q]).expr = Cat.crossRight ws₀ s false [q] := rfl
  have hXD : (Section14Composite.crossDualPiece Cat ws₀ s [q]).expr = crossDualExpr Cat ws₀ s [q] := rfl
  have hlen2 : leafCount (Cat.idPorts ws₀
      (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s true, Cat.colourLetter s false])) = 2 := by
    simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, leafCount]
  have hlen1 : leafCount (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀ [Cat.colourLetter s true])) = 1 := by
    simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, leafCount]
  have hlenCR : leafCount (Cat.crossRight ws₀ s false [q]) = 12 := by
    simp [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.idPorts,
      PlusCatalogue.crossProgram, leafCount]
  simp only [chiTerm, flatten, hX, hXD, keptStrands, keptStrands_idPorts, keptStrands_crossRight_one hPq,
    keptStrands_crossDualExpr hPc, leafCount, hlen2, hlen1, hlenCR, List.nil_append, List.append_nil]

include hPc hPq in
/-- **The crossings of the colour wires of a side keep the read cup and the read cap of the crossing of the colour
when the side is present.** -/
theorem keptStrands_sideChi (side : Option (RotSide P)) (o : ℕ) :
    𝐊 (flatten Cat ws₀ (sideChi Cat ws₀ q side)) o = match side with
      | none => []
      | some _ => cupStrandsAt (portWordAt 𝐖 q).length (o + 1) ++ capStrandsAt (portWordAt 𝐖 q).length (o + 9) := by
  cases side with
  | none => simp only [sideChi, flatten]; exact keptStrands_idPorts Cat ws₀ lo Pk _ o
  | some sp =>
      have hX : (Section14Composite.crossPiece Cat ws₀ sp.side [q]).expr = Cat.crossRight ws₀ sp.side false [q] := rfl
      have hXD : (Section14Composite.crossDualPiece Cat ws₀ sp.side [q]).expr = crossDualExpr Cat ws₀ sp.side [q] :=
        rfl
      have hlen1 : leafCount (Cat.idPorts ws₀ (Section14Composite.leafPorts Cat ws₀
          [Cat.colourLetter sp.side true])) = 1 := by
        simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, leafCount]
      simp only [sideChi, flatten, hX, hXD, keptStrands, keptStrands_idPorts, keptStrands_crossRight_one hPq,
        keptStrands_crossDualExpr hPc, leafCount, hlen1, List.nil_append, List.append_nil]

include hPc hPq in
/-- **The crossings of a wrap of a rotation keep the read cups and read caps of the crossings of the sides
present**, the left side first. -/
theorem keptStrands_rotChi (oR oL : Option (RotSide P)) (o : ℕ) :
    (𝐊 (flatten Cat ws₀ (rotChi Cat ws₀ oR oL q)) o).map Prod.snd =
      (List.replicate ((if oL.isSome then 1 else 0) + (if oR.isSome then 1 else 0))
        (crossBlock (portWordAt 𝐖 q).length)).flatten := by
  simp only [rotChi, flatten, keptStrands_tensor', keptStrands_comp', keptStrands_idPorts, List.nil_append,
    List.append_nil, keptStrands_sideChi hPc hPq]
  cases oL <;> cases oR <;>
    simp [cupStrandsAt, capStrandsAt, crossBlock, List.replicate_succ, Function.comp_def]

include hPc hPq in
/-- **A string crossing the branch keeps two pairs of a read cup and a read cap.** -/
theorem keptStrands_chiTerm_snd (s : Bool) (o : ℕ) :
    (𝐊 (flatten Cat ws₀ (chiTerm Cat ws₀ s [q])) o).map Prod.snd =
      (List.replicate 2 (crossBlock (portWordAt 𝐖 q).length)).flatten := by
  rw [keptStrands_chiTerm hPc hPq]
  simp [cupStrandsAt, capStrandsAt, crossBlock, List.replicate_succ, Function.comp_def]

omit hPc in
/-- **The nested cups of a string of letters keep the two readers of the cup of each letter**, at the leaf `2 k` of
the letter `k`. -/
theorem keptStrands_cupPorts : ∀ (ps : List (ℕ × Bool)),
    (∀ p ∈ ps, (portWordAt 𝐖 p).length = 1 ∧
      (portWordAt 𝐖 p ++ WordNode.dualWord (portWordAt 𝐖 p)).all (fun a => !Pk (lo a)) = true) →
    ∀ o, (𝐊 (Cat.cupPorts ws₀ ps) o).length = 2 * ps.length ∧
      ∀ m < 2 * ps.length, (𝐊 (Cat.cupPorts ws₀ ps) o).getD m (0, 0) = (o + 2 * (m / 2), 0)
  | [], _, o => ⟨rfl, fun m hm => by simp at hm⟩
  | [p], h, o => by
      obtain ⟨h1, h2⟩ := h p (List.mem_singleton_self p)
      have hk : 𝐊 (Cat.cupPorts ws₀ [p]) o = [(o, 0), (o, 0)] := by
        simp only [PlusCatalogue.cupPorts, keptStrands, h2, ite_true, h1]
        simp [cupStrand, List.range_succ]
      rw [hk]
      refine ⟨rfl, fun m hm => ?_⟩
      have : m = 0 ∨ m = 1 := by simp at hm; omega
      rcases this with rfl | rfl <;> rfl
  | p :: p' :: ps, h, o => by
      obtain ⟨h1, h2⟩ := h p (List.mem_cons_self ..)
      obtain ⟨ihl, ihm⟩ := keptStrands_cupPorts (p' :: ps) (fun a ha => h a (List.mem_cons_of_mem _ ha)) (o + 2)
      have hk : 𝐊 (Cat.cupPorts ws₀ (p :: p' :: ps)) o =
          [(o, 0), (o, 0)] ++ 𝐊 (Cat.cupPorts ws₀ (p' :: ps)) (o + 2) := by
        simp only [PlusCatalogue.cupPorts, keptStrands_comp', keptStrands_tensor', keptStrands_identity',
          List.nil_append, List.append_nil, leafCount]
        simp only [keptStrands, h2, ite_true, h1]
        simp [cupStrand, List.range_succ]
      rw [hk]
      refine ⟨by simp [ihl]; omega, fun m hm => ?_⟩
      by_cases hm2 : m < 2
      · rw [List.getD_append _ _ _ _ (by simpa using hm2)]
        have : m = 0 ∨ m = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      · rw [List.getD_append_right _ _ _ _ (by simp; omega), show m - [(o, 0), (o, 0)].length = m - 2 from rfl,
          ihm (m - 2) (by simp at hm ⊢; omega)]
        congr 1
        omega

end Shapes

/-- **Kept strands of blocks read the numbers in the order `crossReadsPat`.** -/
theorem crossReadsPat_of_kept {n : ℕ} (ns : ℕ → ℕ) (k : ℕ) (kept : List (ℕ × ℕ))
    (hk : kept.map Prod.snd = (List.replicate k (crossBlock n)).flatten) {m : ℕ} (hm : m < kept.length) :
    ns ((kept.getD m (0, 0)).2) = crossReadsPat n ns m := by
  have hlen : kept.length = 4 * n * k := by
    have := congrArg List.length hk
    simp only [List.length_map, List.length_flatten, List.map_replicate, length_crossBlock, List.sum_replicate,
      smul_eq_mul] at this
    rw [this]; ring
  rw [← crossReadsPat_of_blocks n ns k m (by omega), ← hk, List.getD_eq_getElem _ _ hm,
    List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map]

end SymPlGH.Paper.Section14Record
