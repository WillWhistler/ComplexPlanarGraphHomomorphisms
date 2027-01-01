module

public import SymPlGH.Paper.Section14PlusDetachedSimCopy
public import SymPlGH.Paper.Section14PlusDetachedLetterImg
public import SymPlGH.Paper.Section14PlusDiscChiWire

/-!
# Parts matched strand by strand (Section 14.10, Lemma 14.47)

A part whose bands carry no move is matched in the second text when the letter map is constant along the strands of
the part: a function `sf` of the letters of the part, equal at the two ends of every band and of every crossing or
reader step inside the part, and the letter map depending on the letter through `sf` only (`TSideSim.ofStrand`).

For the crossing of a colour letter from the left of one port (`PlusCatalogue.crossRight`), the strand of a letter is
the letter of the port it carries (`crossRightStrand`): it is kept along the bands (`crossRight_band_strand`) and
along the crossing of the table (`crossRight_cross_strand`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section14Composite

section Strand

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD e : CExpr R₀.signature} {yT yD : List (Fin d)} {o i vb : ℕ} {l : H}

/-- **A part matched strand by strand**: its bands carry no move, the letter map is constant along the strands `sf`
of its letters of `U`, and the bands and the steps at the leaves of the part keep the strand. -/
theorem TSideSim.ofStrand (ht : PosAt cT e o i vb) (hone : BandsOne T code act inProgram outP X ws e)
    (sf : ℕ × ℕ → Option ℕ) (F : ℕ → ℕ × ℕ)
    (hlm : ∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + leafCount e → U x → ∃ u, sf x = some u ∧ lm x = F u)
    (hband : ∀ (j : ℕ) (A B : List (ℕ × ℕ)) (k : ℕ) (a b : ℕ × ℕ), (compPairs ws e o)[j]? = some (A, B) →
      A[k]? = some a → B[k]? = some b → sf a = sf b)
    (hleaf : ∀ (st : FlowStep) (x z : ℕ × ℕ), StepJoins ws passes cT st x z → (∀ j k, st ≠ .band j k) →
      o ≤ x.1 → x.1 < o + leafCount e → sf x = sf z ∧ o ≤ z.1 ∧ z.1 < o + leafCount e) :
    TSideSim T code act inProgram outP X ws passes lm U cT cD yT yD e o vb l where
  bands j A B k a b hj ha hb hua hub := by
    rw [hone l vb yT j k]
    have hab := hband j A B k a b hj ha hb
    obtain ⟨hA, hB⟩ := compPairs_bound ws e o (List.mem_of_getElem? hj)
    have ha' := hA a (List.mem_of_getElem? ha)
    have hb' := hB b (List.mem_of_getElem? hb)
    have hlo : ∀ x ∈ A ++ B, o ≤ x.1 := by
      intro x hx
      rw [compPairs_offset, List.getElem?_map, Option.map_eq_some_iff] at hj
      obtain ⟨⟨A₀, B₀⟩, -, hAB⟩ := hj
      simp only [Prod.mk.injEq] at hAB
      obtain ⟨rfl, rfl⟩ := hAB
      rcases List.mem_append.mp hx with hx | hx <;>
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        simp [shiftL]
    obtain ⟨u, hu, hlu⟩ := hlm a (hlo a (List.mem_append_left _ (List.mem_of_getElem? ha))) ha' hua
    obtain ⟨u', hu', hlu'⟩ := hlm b (hlo b (List.mem_append_right _ (List.mem_of_getElem? hb))) hb' hub
    rw [hab, hu'] at hu
    cases Option.some.inj hu
    rw [hlu, hlu']
    exact WireMove.refl _
  leaves st x z hs hn hlo hhi hux huz := by
    obtain ⟨hxz, hzlo, hzhi⟩ := hleaf st x z hs hn hlo hhi
    obtain ⟨u, hu, hlu⟩ := hlm x hlo hhi hux
    obtain ⟨u', hu', hlu'⟩ := hlm z hzlo hzhi huz
    rw [hxz, hu'] at hu
    cases Option.some.inj hu
    rw [hlu, hlu']
    exact WireMove.refl _

end Strand

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

section CrossRight

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws

theorem dtLet_fst (o m : ℕ) (b : Bool) : (lettersAt o m b).map Prod.fst = (List.range m).map fun j => (o, j) := by
  simp [lettersAt, Function.comp_def]

theorem dtLet_rev_fst (o m : ℕ) (b : Bool) :
    (lettersAt o m b).reverse.map Prod.fst = ((List.range m).map fun j => (o, j)).reverse := by
  rw [List.map_reverse]; congr 1; simp [lettersAt, Function.comp_def]

theorem dtRange_get {α : Type} (f : ℕ → α) (m k : ℕ) :
    ((List.range m).map f)[k]? = if k < m then some (f k) else none := by
  split_ifs with h
  · simp [h]
  · simp only [List.getElem?_map, List.getElem?_range', Option.map_eq_none_iff]
    exact List.getElem?_eq_none (by simp; omega)

theorem dtRange_get_rev {α : Type} (f : ℕ → α) (m k : ℕ) :
    ((List.range m).map f).reverse[k]? = if k < m then some (f (m - 1 - k)) else none := by
  split_ifs with h
  · rw [List.getElem?_reverse (by simpa using h)]; simp [show m - 1 - k < m by omega]
  · exact List.getElem?_eq_none (by simp; omega)

set_option maxHeartbeats 4000000 in
/-- **The bands of `crossRight` of one port keep the strand.** -/
theorem crossRight_band_strand {s c0 : Bool} {q : ℕ × Bool} (hq : q.1 < Cat.n1 ws)
    (hcol : Cat.colourLetter s c0 ∈ Cat.letters) (o j k : ℕ) (A B : List (ℕ × ℕ)) (a b : ℕ × ℕ)
    (hj : (compPairs 𝐖 (Cat.crossRight ws s c0 [q]) o)[j]? = some (A, B)) (ha : A[k]? = some a)
    (hb : B[k]? = some b) :
    crossRightStrand (portWordAt 𝐖 q).length o a = crossRightStrand (portWordAt 𝐖 q).length o b := by
  obtain ⟨n, hn⟩ : ∃ n, n = (portWordAt 𝐖 q).length := ⟨_, rfl⟩
  have hsl : (portWordAt 𝐖 (Cat.catAddr ws q.1 (!q.2) s c0 true, false)).length = n + 1 := by
    rw [hn]; exact catAddr_port_length hq s c0 true
  have htl : (portWordAt 𝐖 (Cat.catAddr ws q.1 (!q.2) s c0 false, false)).length = n + 1 := by
    rw [hn]; exact catAddr_port_length hq s c0 false
  have hcl := colourPort_length (ws := ws) hcol
  rw [← hn]
  simp only [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.idPorts,
    compPairs, runTgt, runSrc, leafCount, List.map_append, dtLet_fst, dtLet_rev_fst, PlusCatalogue.crossProgram,
    hsl, htl, hcl, ← hn, List.append_nil, List.nil_append, List.map_map, Function.comp_def] at hj
  rcases j with _ | _ | _ | j
  · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    simp only [List.getElem?_append, dtRange_get, dtRange_get_rev, List.length_append, List.length_map,
      List.length_range, List.length_reverse, portWordAt, Cat.word_emptyAddr ws, List.length_nil, List.range_zero,
      List.map_nil] at ha hb
    split_ifs at ha hb
    all_goals (cases ha <;> cases hb)
    all_goals (simp only [crossRightStrand]; split_ifs <;>
      first | rfl | (exfalso; omega) | (congr 1; omega))
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    simp only [List.getElem?_append, dtRange_get, dtRange_get_rev, List.length_append, List.length_map,
      List.length_range, List.length_reverse] at ha hb
    split_ifs at ha hb
    all_goals (cases ha <;> cases hb)
    all_goals (simp only [crossRightStrand]; split_ifs <;>
      first | rfl | (exfalso; omega) | (congr 1; omega))
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    simp only [List.getElem?_append, dtRange_get, dtRange_get_rev, List.length_append, List.length_map,
      List.length_range, List.length_reverse] at ha hb
    split_ifs at ha hb
    all_goals (cases ha <;> cases hb)
    all_goals (simp only [crossRightStrand]; split_ifs <;>
      first | rfl | (exfalso; omega) | (congr 1; omega))
  · simp at hj

theorem crossRight_occFree (s c0 : Bool) (q : ℕ × Bool) : OccFree (Cat.crossRight ws s c0 [q]) = true := rfl

/-- **The crossing table of `crossRight` of one port keeps the strand**: the steps at the leaves of `crossRight` are
the crossings at its table, from the letter `j - 1` of the source to the letter `j` of the target, on one strand. -/
theorem crossRight_leaf_strand {s c0 : Bool} {q : ℕ × Bool} (hq : q.1 < Cat.n1 ws) (hcol : Cat.colourLetter s c0 ∈ Cat.letters)
    {cT : CExpr P.R.signature} {o i vb : ℕ} (ht : PosAt cT (Cat.crossRight ws s c0 [q]) o i vb)
    {st : FlowStep} {x z : ℕ × ℕ}
    (hs : StepJoins 𝐖 (plusPasses 𝐖) cT st x z) (hn : ∀ j k, st ≠ .band j k)
    (hlo : o ≤ x.1) (hhi : x.1 < o + leafCount (Cat.crossRight ws s c0 [q])) :
    crossRightStrand (portWordAt 𝐖 q).length o x = crossRightStrand (portWordAt 𝐖 q).length o z ∧
      o ≤ z.1 ∧ z.1 < o + leafCount (Cat.crossRight ws s c0 [q]) := by
  have hsl : (portWordAt 𝐖 (Cat.catAddr ws q.1 (!q.2) s c0 true, false)).length = (portWordAt 𝐖 q).length + 1 :=
    catAddr_port_length hq s c0 true
  have htl : (portWordAt 𝐖 (Cat.catAddr ws q.1 (!q.2) s c0 false, false)).length = (portWordAt 𝐖 q).length + 1 :=
    catAddr_port_length hq s c0 false
  have hleaves : leavesFrom (Cat.crossRight ws s c0 [q]) o =
      [(o, .cup q), (o + 1, .identity (Cat.colourPort ws s c0)), (o + 2, .identity q), (o + 3, .identity q),
        (o + 4, Cat.crossProgram ws s c0 (q.1, !q.2)), (o + 5, .identity q), (o + 6, .identity q),
        (o + 7, .identity (Cat.colourPort ws s c0)), (o + 8, .cap q), (o + 9, .identity (Cat.emptyAddr ws, false)),
        (o + 10, .identity q), (o + 11, .identity (Cat.colourPort ws s c0))] := by
    simp [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.idPorts,
      leavesFrom, leafCount, PlusCatalogue.crossProgram]
  have hlc : leafCount (Cat.crossRight ws s c0 [q]) = 12 := by
    simp [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.idPorts,
      leafCount, PlusCatalogue.crossProgram]
  cases st with
  | band j k => exact (hn j k rfl).elim
  | cross o' j =>
      obtain ⟨l, sp, tp, he, hj, ⟨hj0, hcont⟩, rfl, rfl⟩ := hs
      have he' := ht.leaf_of_range he hlo hhi
      rw [hleaves] at he'
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he'
      rcases he' with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨rfl, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
        ⟨-, h⟩ | ⟨-, h⟩ <;> try cases h
      rw [htl] at hj
      rw [hsl] at hcont ⊢
      refine ⟨?_, by simp, by rw [hlc]; simp⟩
      simp only [hcont, crossRightStrand]
      split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)
  | read o' =>
      obtain ⟨⟨a, ha | ha⟩, rfl, rfl⟩ := hs
      · have he' := ht.leaf_of_range ha hlo hhi
        rw [hleaves] at he'
        simp [PlusCatalogue.crossProgram] at he'
      · have he' := ht.leaf_of_range (freeSelects_sub _ _ _ ha) hlo hhi
        rw [hleaves] at he'
        simp [PlusCatalogue.crossProgram] at he'

end CrossRight

end SymPlGH.Paper.Section14Record
