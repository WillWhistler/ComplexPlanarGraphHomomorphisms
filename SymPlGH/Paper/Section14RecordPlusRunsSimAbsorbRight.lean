module

public import SymPlGH.Paper.Section14RecordPlusRunsSim
public import SymPlGH.Paper.Section14RecordPlusRunsFormComp
public import SymPlGH.Paper.Section14RecordPlusRunsSimOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseChainMaps

/-!
# An identity layer after an expression, absorbed by the runs (Lemma 14.39, the stored forms)

An expression followed by an identity layer, `B ; I`, is simulated by `B` (`RunSim.absorbR`, `LiftC.absorbR`): a letter
of `B` goes to itself, a letter of `I` to the letter at its place in the target of `B`. This is the mirror of
`RunSim.absorb`, which absorbs a layer before `B`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section AbsorbR

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

/-- The image of a letter of `B ; I`: a letter of `I` goes to the letter at its place in the target of `B`. -/
def absorbBackR (B I : CExpr S) (W : WordProgram) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 < leafCount B then x
  else ((runTgt W B 0).map Prod.fst).getD (((runSrc W I 0).map Prod.fst).idxOf (unshiftL (leafCount B) x)) (0, 0)

variable {B I : CExpr S} (hIs : runSrc W I 0 = runTgt W I 0) (hIj : ∀ o x y φ, ¬ RunJoins W I o x y φ)
  (hIl : ∀ x, LetterAt W I 0 x → x ∈ (runSrc W I 0).map Prod.fst)
  (hInd : ((runSrc W I 0).map Prod.fst).Nodup) (hlen : (runTgt W B 0).length = (runSrc W I 0).length)

include hInd hlen in
theorem absorbBackR_src {k : ℕ} {y : ℕ × ℕ} {b : Bool} (hy : (runSrc W I 0)[k]? = some (y, b)) :
    ∃ x a, (runTgt W B 0)[k]? = some (x, a) ∧ absorbBackR B I W (shiftL (leafCount B) y) = x := by
  have hk : k < (runSrc W I 0).length := by
    by_contra hn; rw [List.getElem?_eq_none (by omega)] at hy; cases hy
  obtain ⟨⟨x, a⟩, hx⟩ : ∃ xa, (runTgt W B 0)[k]? = some xa := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  refine ⟨x, a, hx, ?_⟩
  have hyk : ((runSrc W I 0).map Prod.fst)[k]? = some y := by rw [List.getElem?_map, hy]; rfl
  have hidx : ((runSrc W I 0).map Prod.fst).idxOf y = k := by
    have hk' : k < ((runSrc W I 0).map Prod.fst).length := by simpa using hk
    rw [List.getElem?_eq_getElem hk', Option.some.injEq] at hyk
    rw [← hyk]; exact List.Nodup.idxOf_getElem hInd k hk'
  simp only [absorbBackR, shiftL, show ¬ y.1 + leafCount B < leafCount B from by omega, ↓reduceIte, unshiftL,
    Nat.add_sub_cancel, hidx, List.getD_eq_getElem?_getD, List.getElem?_map, hx, Option.map_some, Option.getD_some]

include hIs hIj hIl hInd hlen

theorem absorbR_srcI {x : ℕ × ℕ} (hl : leafCount B ≤ x.1) (hx : LJ W (.comp B I) x) :
    ∃ (k : ℕ) (b : Bool), (runSrc W I 0)[k]? = some (unshiftL (leafCount B) x, b) := by
  rcases (lj_comp0 B I x).mp hx with ⟨h, -⟩ | ⟨-, hx | ⟨y, hj | hj⟩⟩
  · omega
  · obtain ⟨vb, hvb, he⟩ := List.mem_map.mp (hIl _ hx)
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hvb
    exact ⟨k, vb.2, by rw [hk, ← he]⟩
  · obtain ⟨φ, hj⟩ := hj; exact absurd hj (hIj 0 _ _ φ)
  · obtain ⟨φ, hj⟩ := hj; exact absurd hj (hIj 0 _ _ φ)

theorem absorbR_link {x : ℕ × ℕ} (hx : LetterAt W (.comp B I) 0 x) :
    LinkedAt W (.comp B I) 0 x (absorbBackR B I W x) := by
  by_cases hl : x.1 < leafCount B
  · simp only [absorbBackR, hl, ↓reduceIte]; exact Relation.EqvGen.refl _
  · obtain ⟨k, b, hk⟩ := absorbR_srcI hIs hIj hIl hInd hlen (not_lt.mp hl) (.inl hx)
    obtain ⟨y, a, hy, he⟩ := absorbBackR_src hInd hlen hk
    rw [shiftL_unshiftL (not_lt.mp hl)] at he
    rw [he]
    have := linkedAt_comp_zip0 (W := W) (f := B) (g := I) hy hk
    rw [shiftL_unshiftL (not_lt.mp hl)] at this
    exact Relation.EqvGen.symm _ _ this

/-- **An identity layer after `B` is absorbed**: `B ; I` simulates `B`, a letter of `I` going to the letter at its
place in the target of `B`. -/
theorem RunSim.absorbR : RunSim W (.comp B I) B (absorbBackR B I W) (fun _ => False) (fun _ => False) := by
  refine ⟨fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun x hx _ => ⟨?_, id⟩, fun x hx _ => ⟨?_, id⟩,
    fun x y hj _ => ?_, ⟨id, fun c d hj _ => ?_, fun x hx _ => ?_⟩, ?_, ?_⟩
  · by_cases hl : x.1 < leafCount B
    · rcases (runLetter_comp0 W B I x).mp hx with ⟨-, h⟩ | ⟨h, -⟩
      · simp only [absorbBackR, hl, ↓reduceIte]; exact h
      · omega
    · obtain ⟨k, b, hk⟩ := absorbR_srcI hIs hIj hIl hInd hlen (not_lt.mp hl) (.inl hx)
      obtain ⟨y, a, hy, he⟩ := absorbBackR_src hInd hlen hk
      rw [shiftL_unshiftL (not_lt.mp hl)] at he
      rw [he]; exact runTgt_letter (ws := W) B 0 _ (List.mem_of_getElem? hy)
  · by_cases hl : x.1 < leafCount B
    · rcases (lj_comp0 B I x).mp hx with ⟨-, h⟩ | ⟨h, -⟩
      · simp only [absorbBackR, hl, ↓reduceIte]; exact h
      · omega
    · obtain ⟨k, b, hk⟩ := absorbR_srcI hIs hIj hIl hInd hlen (not_lt.mp hl) hx
      obtain ⟨y, a, hy, he⟩ := absorbBackR_src hInd hlen hk
      rw [shiftL_unshiftL (not_lt.mp hl)] at he
      rw [he]; exact .inl (runTgt_letter (ws := W) B 0 _ (List.mem_of_getElem? hy))
  · rcases joinsAt_comp0 B I hj with ⟨hx, hy, hj⟩ | ⟨-, -, ⟨φ, hj⟩⟩ | ⟨k, a, b, y₀, hxk, hyk, rfl⟩
    · simp only [absorbBackR, hx, hy, ↓reduceIte]
      exact Relation.EqvGen.rel _ _ hj
    · exact absurd hj (hIj 0 _ _ φ)
    · obtain ⟨x', a', hx', he⟩ := absorbBackR_src hInd hlen hyk
      rw [hxk] at hx'; cases hx'
      rw [he]
      have hxl : x.1 < leafCount B := by
        have := letterAt_range (runTgt_letter (ws := W) B 0 _ (List.mem_of_getElem? hxk)); simpa using this.2
      simp only [absorbBackR, hxl, ↓reduceIte]
      exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ (joinsAt_comp_left0 hj)
  · exact absorbR_link hIs hIj hIl hInd hlen hx
  · have hk : keepP (fun _ : ℕ × ℕ => False) = fun _ => true := by funext vb; simp [keepP]
    show ((runSrc W B 0).filter _).map _ = ((runSrc W B 0).filter _).map _
    simp only [hk, List.filter_true]
    apply List.map_congr_left
    intro vb hvb
    have hl : vb.1.1 < leafCount B := by
      have := letterAt_range (runSrc_letter (ws := W) B 0 _ hvb); simpa using this.2
    simp only [absorbBackR, hl, ↓reduceIte]
  · have hk : keepP (fun _ : ℕ × ℕ => False) = fun _ => true := by funext vb; simp [keepP]
    show ((runTgt W I (0 + leafCount B)).filter _).map _ = ((runTgt W B 0).filter _).map _
    rw [hk, List.filter_true, List.filter_true, runTgt_zero_add, ← hIs]
    apply List.ext_getElem (by simpa using hlen.symm)
    intro k h₁ h₂
    have hy : (runSrc W I 0)[k]? = some ((runSrc W I 0)[k]'(by simpa using h₁)) := List.getElem?_eq_getElem _
    obtain ⟨x, a, hx, he⟩ := absorbBackR_src hInd hlen hy
    simp only [List.getElem_map, shiftLB]
    simp only [List.get_eq_getElem] at he
    rw [he]
    rw [List.getElem?_eq_getElem (by simpa using h₂), Option.some.injEq] at hx
    rw [hx]

theorem LiftC.absorbR : LiftC (W := W) (.comp B I) B (absorbBackR B I W) (fun _ => False) (fun _ => False) := by
  refine ⟨id, fun c d hj' _ => Relation.EqvGen.rel _ _ (joinsAt_comp_left0 hj'),
    fun x hx _ => absorbR_link hIs hIj hIl hInd hlen hx, fun y hy _ => ⟨?_, id⟩⟩
  have hl := lj_range hy
  exact (lj_comp0 B I _).mpr (.inl ⟨hl, hy⟩)

end AbsorbR

/-! ## The occurrences -/

section OccR

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram} {B I : CExpr S} {addr : ℕ → ℕ} {GO GB : ℕ → Prop}

/-- The block of `B` for a block of `B ; I`: its own block in `B`, or the block `pk` of a block of `I`. -/
def absorbBR (B : CExpr S) (pk : ℕ → OccBlock → OccBlock) (q : ℕ) (β : OccBlock) : OccBlock :=
  if β.leaf < leafCount B then β else pk q (unshiftB (leafCount B) β)

/-- **An identity layer after `B` is absorbed by the occurrences**, when every occurrence of the layer stands at the
places of the target of `B` of an occurrence `pk` of `B`, and every occurrence of `B` at places of its target at the
places of the source and of the target of the layer of an occurrence of the layer. -/
theorem OccSim.absorbR (hInd : ((runSrc W I 0).map Prod.fst).Nodup)
    (hlen : (runTgt W B 0).length = (runSrc W I 0).length) (pk : ℕ → OccBlock → OccBlock)
    (hpk : ∀ q, (GO q ∨ GB q) → ∀ β, OccAt W I (addr q) β → OccAt W B (addr q) (pk q β) ∧
      ∀ p < (W.word (addr q)).length, ∃ (k : ℕ) (a b : Bool),
        (runTgt W B 0)[k]? = some (blockLetter W (addr q) (pk q β) p, a) ∧
        (runSrc W I 0)[k]? = some (blockLetter W (addr q) β p, b))
    (hBI : ∀ q, GB q → 0 < (W.word (addr q)).length → ∀ β (ks : ℕ → ℕ), OccAt W B (addr q) β →
      (∀ p < (W.word (addr q)).length, ((runTgt W B 0).map Prod.fst)[ks p]? = some (blockLetter W (addr q) β p)) →
      ∃ D, OccAt W I (addr q) D ∧ ∀ p < (W.word (addr q)).length, ∃ a b : Bool,
        (runSrc W I 0)[ks p]? = some (blockLetter W (addr q) D p, a) ∧
        (runTgt W I 0)[ks p]? = some (blockLetter W (addr q) D p, b)) :
    OccSim W (.comp B I) B (absorbBackR B I W) (fun _ => False) (fun _ => False) addr GO GB (absorbBR B pk)
      (fun _ => id) := by
  refine ⟨fun q hq p x hx => ?_, fun _ _ _ _ _ => id, fun q hq β hβ => ?_, fun q hq β β' h1 h2 h3 => ?_,
    fun q hq β hβ => ?_, fun q hq hp0 β ks hβ hks => ?_, fun q hq hp0 β ks hβ hks => ?_⟩
  · refine ⟨id, ?_⟩
    rcases occLetter_comp0 hx with ⟨hl, hx⟩ | ⟨hl, hx⟩
    · refine ⟨x, hx, ?_⟩
      simp only [absorbBackR, hl, ↓reduceIte]; exact Relation.EqvGen.refl _
    · obtain ⟨hp, β, hβ, he⟩ := (occLetter_iff W _ _ p _).mp hx
      obtain ⟨hpkO, hpkL⟩ := hpk q (.inl hq) β hβ
      obtain ⟨k, a, b, hk1, hk2⟩ := hpkL p hp
      rw [← he] at hk2
      obtain ⟨y, a', hy, hb⟩ := absorbBackR_src hInd hlen hk2
      rw [shiftL_unshiftL hl] at hb
      rw [hk1] at hy
      simp only [Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, -⟩ := hy
      exact ⟨_, (occLetter_iff W _ _ p _).mpr ⟨hp, _, hpkO, rfl⟩, by rw [hb]; exact Relation.EqvGen.refl _⟩
  · unfold absorbBR
    split_ifs with hl
    · exact occAt_comp_lt hβ hl
    · exact (hpk q (.inr hq) _ (occAt_comp_ge hβ (not_lt.mp hl))).1
  · exact Relation.EqvGen.rel _ _ ⟨occAt_comp_left0 h1, occAt_comp_left0 h2, chainStep_comp_left (W := W) I h3⟩
  · unfold absorbBR
    split_ifs with hl
    · exact Relation.EqvGen.refl _
    · have hβI := occAt_comp_ge hβ (not_lt.mp hl)
      obtain ⟨hpkO, hpkL⟩ := hpk q (.inr hq) _ hβI
      have hc := chainStep_comp_band B I hpkL
      rw [shiftB_unshiftB (not_lt.mp hl)] at hc
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨occAt_comp_left0 hpkO, hβ, hc⟩)
  · rw [tgtN_false] at hks
    obtain ⟨D, hD, hDk⟩ := hBI q hq hp0 β ks hβ hks
    refine ⟨shiftB (leafCount B) D, occAt_comp_right0 hD, fun p hp => ?_, ?_⟩
    · have e := tgtN_comp0 (W := W) B I (fun _ => False) (fun _ => False)
      rw [newC_false] at e
      obtain ⟨a, b, -, hb⟩ := hDk p hp
      rw [e, tgtN_false, blockLetter_shift]
      exact getElem?_map_shiftL_of (by rw [List.getElem?_map, hb]; rfl)
    · refine Relation.EqvGen.rel _ _ ⟨occAt_comp_left0 hβ, occAt_comp_right0 hD,
        chainStep_comp_band B I fun p hp => ?_⟩
      obtain ⟨a, b, ha, -⟩ := hDk p hp
      obtain ⟨b', hb'⟩ := getElem?_map_fst_pair (hks p hp)
      exact ⟨ks p, b', a, hb', ha⟩
  · refine ⟨β, occAt_comp_left0 hβ, fun p hp => ?_, Relation.EqvGen.refl _⟩
    have e := srcN_comp0 (W := W) B I (fun _ => False) (fun _ => False)
    rw [newC_false] at e
    rw [e]; exact hks p hp

end OccR

end SymPlGH.Paper.Section14Record
