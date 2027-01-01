module

public import SymPlGH.Paper.Section14RecordPlusRunsFormGather

/-!
# The runs of new letters through a prefix of wire paths

An expression `T ; R` whose first part `T` carries its new letters along paths (no markers; every new letter on the
run of a letter of the source, read forwards; every letter of the source on the run of one new letter of the target;
distinct places of the source, or of the target, on distinct runs) before an expression `R` whose runs of new letters
have two end points and one start (`RunsShape`), the new letters of the source of `R` being read forwards and distinct,
has runs of new letters with two end points and one start (`RunsShape.prefix`): a path of `T` continues the run of `R`
from the place of the source at its end, the place of the source of `T` replacing that of `R`; the runs of `R` away
from its source stay.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Prefix

variable {P : PlusData} {W : WordProgram} {T R : CExpr P.R.signature} {NT NR : ℕ × ℕ → Prop} {st : ℕ → Bool}

/-- Two places of the source of `R` on one run of new letters are equal, when the new letters of the source are read
forwards and distinct. -/
theorem srcIdx_unique (hR : RunsShape W R NR st) (hNR : ∀ x y, JoinsAt W R 0 x y → (NR x ↔ NR y))
    (hRf : ∀ vb ∈ runSrc W R 0, NR vb.1 → vb.2 = false)
    (hRnd : ∀ (k k' : ℕ) (x : ℕ × ℕ) (a a' : Bool), (runSrc W R 0)[k]? = some (x, a) →
      (runSrc W R 0)[k']? = some (x, a') → NR x → k = k')
    {k k' : ℕ} {y y' : ℕ × ℕ} {b b' : Bool} (hk : (runSrc W R 0)[k]? = some (y, b))
    (hk' : (runSrc W R 0)[k']? = some (y', b')) (hN : NR y) (hl : LinkedAt W R 0 y y') : k = k' := by
  by_contra hne
  have hN' : NR y' := (eqvGen_closed_iff hNR hl).mp hN
  have hyL : LetterAt W R 0 y := runSrc_letter (ws := W) R 0 _ (List.mem_of_getElem? hk)
  obtain ⟨a, c, hac, ha, hc, hla, hlc, hu⟩ := hR.ends y hyL hN
  have vk : (RunEndPt.src k).Valid W R := (List.getElem?_eq_some_iff.mp hk).1
  have vk' : (RunEndPt.src k').Valid W R := (List.getElem?_eq_some_iff.mp hk').1
  have lk : (RunEndPt.src k).letter W R = y := by
    simp only [RunEndPt.letter, List.getD_eq_getElem?_getD, hk, Option.getD_some]
  have lk' : (RunEndPt.src k').letter W R = y' := by
    simp only [RunEndPt.letter, List.getD_eq_getElem?_getD, hk', Option.getD_some]
  have e1 := hu (.src k) vk (by rw [lk]; exact Relation.EqvGen.refl _)
  have e2 := hu (.src k') vk' (by rw [lk']; exact hl)
  -- no marker on the run, so both places are starts
  have nomk : ∀ e ∈ markers R, ¬ LinkedAt W R 0 y (e.1, 0) := by
    intro e he hle
    have key : ∀ z, (z = a ∨ z = c) → ∃ j, z = .src j := by
      intro z hz
      rcases e1 with h1 | h1 <;> rcases e2 with h2 | h2
      · exact absurd (RunEndPt.src.inj (h1.trans h2.symm)) hne
      · rcases hz with rfl | rfl
        · exact ⟨k, h1.symm⟩
        · exact ⟨k', h2.symm⟩
      · rcases hz with rfl | rfl
        · exact ⟨k', h2.symm⟩
        · exact ⟨k, h1.symm⟩
      · exact absurd (RunEndPt.src.inj (h1.trans h2.symm)) hne
    obtain ⟨j, hj⟩ := key _ (hu (.marker e.1) ⟨e, he, rfl⟩ hle)
    cases hj
  have hb : b = false := hRf _ (List.mem_of_getElem? hk) hN
  have hb' : b' = false := hRf _ (List.mem_of_getElem? hk') hN'
  subst hb hb'
  obtain ⟨a₀, -, hu₀⟩ := hR.start y hyL hN
  have s1 := hu₀ y ⟨.inr ⟨List.mem_of_getElem? hk, fun e he _ hle => nomk e he hle⟩, Relation.EqvGen.refl _⟩
  have s2 := hu₀ y' ⟨.inr ⟨List.mem_of_getElem? hk', fun e he _ hle => nomk e he (hl.trans' hle)⟩, hl⟩
  have hyy : y = y' := s1.trans s2.symm
  subst hyy
  exact hne (hRnd k k' y false false hk hk' hN)

theorem pat_at (hpat : (runTgt W T 0).map (keepP NT) = (runSrc W R 0).map (keepP NR)) {k : ℕ} {x : ℕ × ℕ}
    {a : Bool} (hk : (runTgt W T 0)[k]? = some (x, a)) :
    ∃ y b, (runSrc W R 0)[k]? = some (y, b) ∧ (NT x ↔ NR y) := by
  have e := congrArg (fun l => l[k]?) hpat
  simp only [List.getElem?_map, hk, Option.map_some] at e
  cases h : (runSrc W R 0)[k]? with
  | none => rw [h] at e; cases e
  | some vb =>
    rw [h] at e
    refine ⟨vb.1, vb.2, rfl, ?_⟩
    simpa [keepP] using e

theorem pat_at' (hpat : (runTgt W T 0).map (keepP NT) = (runSrc W R 0).map (keepP NR)) {k : ℕ} {y : ℕ × ℕ}
    {b : Bool} (hk : (runSrc W R 0)[k]? = some (y, b)) :
    ∃ x a, (runTgt W T 0)[k]? = some (x, a) ∧ (NT x ↔ NR y) := by
  have e := congrArg (fun l => l[k]?) hpat
  simp only [List.getElem?_map, hk, Option.map_some] at e
  cases h : (runTgt W T 0)[k]? with
  | none => rw [h] at e; cases e
  | some vb =>
    rw [h] at e
    refine ⟨vb.1, vb.2, rfl, ?_⟩
    simpa [keepP] using e

theorem tgt_lt_of {k : ℕ} {x : ℕ × ℕ} {a : Bool} (hk : (runTgt W T 0)[k]? = some (x, a)) : x.1 < leafCount T := by
  have := letterAt_range (runTgt_letter (ws := W) T 0 _ (List.mem_of_getElem? hk)); simpa using this.2

theorem src_lt_of {k : ℕ} {x : ℕ × ℕ} {a : Bool} (hk : (runSrc W T 0)[k]? = some (x, a)) : x.1 < leafCount T := by
  have := letterAt_range (runSrc_letter (ws := W) T 0 _ (List.mem_of_getElem? hk)); simpa using this.2

/-- **The run of a path of `T` through `T ; R`**: the letters on the run of `T` from the source letter `u`, and those
of `R` on the run of `R` from the place `k` of its source at the end of the path. -/
theorem linked_path_iff (hR : RunsShape W R NR st) (hNR : ∀ x y, JoinsAt W R 0 x y → (NR x ↔ NR y))
    (hNT : ∀ x y, JoinsAt W T 0 x y → (NT x ↔ NT y))
    (hpat : (runTgt W T 0).map (keepP NT) = (runSrc W R 0).map (keepP NR))
    (hT4 : ∀ (k k' : ℕ) (x x' : ℕ × ℕ) (a a' : Bool), (runTgt W T 0)[k]? = some (x, a) →
      (runTgt W T 0)[k']? = some (x', a') → NT x → NT x' → LinkedAt W T 0 x x' → k = k')
    (hRf : ∀ vb ∈ runSrc W R 0, NR vb.1 → vb.2 = false)
    (hRnd : ∀ (k k' : ℕ) (x : ℕ × ℕ) (a a' : Bool), (runSrc W R 0)[k]? = some (x, a) →
      (runSrc W R 0)[k']? = some (x, a') → NR x → k = k')
    {u x y : ℕ × ℕ} {k : ℕ} {a b : Bool} (hu : NT u) (hux : LinkedAt W T 0 u x) (hk : (runTgt W T 0)[k]? = some (x, a))
    (hky : (runSrc W R 0)[k]? = some (y, b)) {w : ℕ × ℕ} :
    LinkedAt W (.comp T R) 0 u w ↔ (w.1 < leafCount T ∧ LinkedAt W T 0 u w) ∨
      (leafCount T ≤ w.1 ∧ LinkedAt W R 0 y (unshiftL (leafCount T) w)) := by
  have hxN : NT x := (eqvGen_closed_iff hNT hux).mp hu
  have hyN : NR y := by obtain ⟨y', b', h, e⟩ := pat_at hpat hk; rw [hky] at h; cases h; exact e.mp hxN
  have hul : u.1 < leafCount T := by
    have := (eqvGen_closed_iff (T := fun z : ℕ × ℕ => z.1 < leafCount T) (fun a' b' h => by
      have := joinsAt_range (ws := W) T 0 h; constructor <;> intro <;> omega) hux).mpr (tgt_lt_of hk)
    exact this
  have zip : LinkedAt W (.comp T R) 0 x (shiftL (leafCount T) y) := linkedAt_comp_zip0 hk hky
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (eqvGen_closed (fun w => (w.1 < leafCount T ∧ LinkedAt W T 0 u w) ∨
      (leafCount T ≤ w.1 ∧ LinkedAt W R 0 y (unshiftL (leafCount T) w))) ?_ ?_ h).mp (.inl ⟨hul, Relation.EqvGen.refl _⟩)
    · intro c d hcd hc
      rcases joinsAt_comp0 T R hcd with ⟨h1, h2, hj⟩ | ⟨h1, h2, hj⟩ | ⟨k', α, β, y₀, hx', hy', rfl⟩
      · rcases hc with ⟨-, hc⟩ | ⟨hc, -⟩
        · exact .inl ⟨h2, hc.trans' (Relation.EqvGen.rel _ _ hj)⟩
        · omega
      · rcases hc with ⟨hc, -⟩ | ⟨-, hc⟩
        · omega
        · exact .inr ⟨h2, hc.trans' (Relation.EqvGen.rel _ _ hj)⟩
      · rcases hc with ⟨-, hc⟩ | ⟨hc, -⟩
        · have hcN : NT c := (eqvGen_closed_iff hNT hc).mp hu
          have hkk := hT4 k k' x c a α hk hx' hxN hcN (hux.symm'.trans' hc)
          subst hkk
          rw [hky] at hy'; cases hy'
          exact .inr ⟨by simp [shiftL], by rw [unshiftL_shiftL]; exact Relation.EqvGen.refl _⟩
        · have := tgt_lt_of hx'; omega
    · intro c d hcd hd
      rcases joinsAt_comp0 T R hcd with ⟨h1, h2, hj⟩ | ⟨h1, h2, hj⟩ | ⟨k', α, β, y₀, hx', hy', rfl⟩
      · rcases hd with ⟨-, hd⟩ | ⟨hd, -⟩
        · exact .inl ⟨h1, hd.trans' (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj))⟩
        · omega
      · rcases hd with ⟨hd, -⟩ | ⟨-, hd⟩
        · omega
        · exact .inr ⟨h1, hd.trans' (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj))⟩
      · rcases hd with ⟨hd, -⟩ | ⟨-, hd⟩
        · simp [shiftL] at hd
        · rw [unshiftL_shiftL] at hd
          have hkk := srcIdx_unique hR hNR hRf hRnd hky hy' hyN hd
          subst hkk
          rw [hk] at hx'; cases hx'
          exact .inl ⟨tgt_lt_of hk, hux⟩
  · rcases h with ⟨-, h⟩ | ⟨hw, h⟩
    · exact h.comp_left
    · have := linkedAt_comp_right0 (f := T) h
      rw [shiftL_unshiftL hw] at this
      exact (hux.comp_left (g := R)).trans' (zip.trans' this)

/-- **A run of `R` away from its source stays in `R`.** -/
theorem linked_inner_iff {y₀ : ℕ × ℕ}
    (hno : ∀ (k : ℕ) (y : ℕ × ℕ) (b : Bool), (runSrc W R 0)[k]? = some (y, b) → ¬ LinkedAt W R 0 y₀ y) {w : ℕ × ℕ} :
    LinkedAt W (.comp T R) 0 (shiftL (leafCount T) y₀) w ↔
      leafCount T ≤ w.1 ∧ LinkedAt W R 0 y₀ (unshiftL (leafCount T) w) := by
  refine ⟨fun h => ?_, fun ⟨hw, h⟩ => ?_⟩
  · refine (eqvGen_closed (fun w => leafCount T ≤ w.1 ∧ LinkedAt W R 0 y₀ (unshiftL (leafCount T) w)) ?_ ?_ h).mp
      ⟨by simp [shiftL], by rw [unshiftL_shiftL]; exact Relation.EqvGen.refl _⟩
    · intro c d hcd ⟨hc, hc'⟩
      rcases joinsAt_comp0 T R hcd with ⟨h1, -, -⟩ | ⟨-, h2, hj⟩ | ⟨k', α, β, y', hx', -, rfl⟩
      · omega
      · exact ⟨h2, hc'.trans' (Relation.EqvGen.rel _ _ hj)⟩
      · have := tgt_lt_of hx'; omega
    · intro c d hcd ⟨hd, hd'⟩
      rcases joinsAt_comp0 T R hcd with ⟨-, h2, -⟩ | ⟨h1, -, hj⟩ | ⟨k', α, β, y', -, hy', rfl⟩
      · omega
      · exact ⟨h1, hd'.trans' (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj))⟩
      · rw [unshiftL_shiftL] at hd'
        exact absurd hd' (hno k' y' β hy')
  · have := linkedAt_comp_right0 (f := T) h
    rwa [shiftL_unshiftL hw] at this

end Prefix

section PrefixShape

variable {P : PlusData} {W : WordProgram} {T R : CExpr P.R.signature} {NT NR : ℕ × ℕ → Prop} {st : ℕ → Bool}

theorem srcLetter_of_getElem {E : CExpr P.R.signature} {k : ℕ} {y : ℕ × ℕ} {b : Bool}
    (hk : (runSrc W E 0)[k]? = some (y, b)) : (RunEndPt.src k).letter W E = y := by
  simp only [RunEndPt.letter, List.getD_eq_getElem?_getD, hk, Option.getD_some]

/-- **The runs of new letters through a prefix of wire paths** (see the head of the file). -/
theorem RunsShape.prefix (hR : RunsShape W R NR st) (hNR : ∀ x y, JoinsAt W R 0 x y → (NR x ↔ NR y))
    (hNT : ∀ x y, JoinsAt W T 0 x y → (NT x ↔ NT y))
    (hpat : (runTgt W T 0).map (keepP NT) = (runSrc W R 0).map (keepP NR)) (hTm : markers T = [])
    (hTs : ∀ vb ∈ runSrc W T 0, vb.2 = false) (hTsN : ∀ vb ∈ runSrc W T 0, NT vb.1)
    (hT1 : ∀ x, LetterAt W T 0 x → NT x → ∃ vb ∈ runSrc W T 0, NT vb.1 ∧ LinkedAt W T 0 x vb.1)
    (hT2 : ∀ vb ∈ runSrc W T 0, NT vb.1 → ∃ vb' ∈ runTgt W T 0, NT vb'.1 ∧ LinkedAt W T 0 vb.1 vb'.1)
    (hT3 : ∀ (k k' : ℕ) (x x' : ℕ × ℕ) (a a' : Bool), (runSrc W T 0)[k]? = some (x, a) →
      (runSrc W T 0)[k']? = some (x', a') → NT x → NT x' → LinkedAt W T 0 x x' → k = k')
    (hT4 : ∀ (k k' : ℕ) (x x' : ℕ × ℕ) (a a' : Bool), (runTgt W T 0)[k]? = some (x, a) →
      (runTgt W T 0)[k']? = some (x', a') → NT x → NT x' → LinkedAt W T 0 x x' → k = k')
    (hRf : ∀ vb ∈ runSrc W R 0, NR vb.1 → vb.2 = false)
    (hRnd : ∀ (k k' : ℕ) (x : ℕ × ℕ) (a a' : Bool), (runSrc W R 0)[k]? = some (x, a) →
      (runSrc W R 0)[k']? = some (x, a') → NR x → k = k') :
    RunsShape W (.comp T R) (newC (leafCount T) NT NR) st := by
  have mkE : ∀ {e : ℕ × ℕ × (ℕ × Bool)}, e ∈ markers (CExpr.comp T R) → ∃ e' ∈ markers R, e = (e'.1 + (leafCount T), e'.2) :=
    fun he => by
      rcases mem_markers_comp.mp he with h | h
      · rw [hTm] at h; cases h
      · exact h
  have mkE' : ∀ {e' : ℕ × ℕ × (ℕ × Bool)}, e' ∈ markers R → (e'.1 + (leafCount T), e'.2) ∈ markers (CExpr.comp T R) :=
    fun he => mem_markers_comp.mpr (.inr ⟨_, he, rfl⟩)
  have srcLt : ∀ {a : ℕ × ℕ} {b : Bool}, (a, b) ∈ runSrc W T 0 → a.1 < (leafCount T) := fun h => by
    have := letterAt_range (runSrc_letter (ws := W) T 0 _ h); simpa using this.2
  -- the other end of a run of `R` from a place of its source is a marker
  have otherMk : ∀ {k : ℕ} {y : ℕ × ℕ} {b : Bool}, (runSrc W R 0)[k]? = some (y, b) → NR y →
      ∀ z : RunEndPt, z.Valid W R → LinkedAt W R 0 y (z.letter W R) → z ≠ .src k → ∃ e ∈ markers R, z = .marker e.1 := by
    intro k y b hk hN z hz hlz hne
    rcases z with o | k''
    · obtain ⟨e, he, rfl⟩ := hz; exact ⟨e, he, rfl⟩
    · exfalso
      have hk'' : k'' < (runSrc W R 0).length := hz
      obtain ⟨⟨y'', b''⟩, h''⟩ : ∃ vb, (runSrc W R 0)[k'']? = some vb := ⟨_, List.getElem?_eq_getElem hk''⟩
      rw [srcLetter_of_getElem h''] at hlz
      exact hne (by rw [srcIdx_unique hR hNR hRf hRnd hk h'' hN hlz])
  -- the runs through a path of `T`
  have pathRun : ∀ vb ∈ runSrc W T 0, EndsAt W (.comp T R) vb.1 ∧ StartAt W (.comp T R) st vb.1 := by
    intro vb hvb
    have huN := hTsN vb hvb
    obtain ⟨vb', hvb', hvN, hl⟩ := hT2 vb hvb huN
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hvb'
    obtain ⟨y, b, hky, hiff⟩ := pat_at hpat hk
    have hyN := hiff.mp hvN
    have L1 := fun {w : ℕ × ℕ} => linked_path_iff (w := w) hR hNR hNT hpat hT4 hRf hRnd huN hl hk hky
    have hyL : LetterAt W R 0 y := runSrc_letter (ws := W) R 0 _ (List.mem_of_getElem? hky)
    obtain ⟨s, hs⟩ := List.getElem?_of_mem hvb
    have hsv : (RunEndPt.src s).Valid W (.comp T R) := (List.getElem?_eq_some_iff.mp hs).1
    have hsl : (RunEndPt.src s).letter W (.comp T R) = vb.1 := srcLetter_of_getElem (E := .comp T R) hs
    obtain ⟨a, c, hac, ha, hc, hla, hlc, hu⟩ := hR.ends y hyL hyN
    have vk : (RunEndPt.src k).Valid W R := (List.getElem?_eq_some_iff.mp hky).1
    have hzz : ∃ z : RunEndPt, z ≠ .src k ∧ z.Valid W R ∧ LinkedAt W R 0 y (z.letter W R) ∧
        ∀ c' : RunEndPt, c'.Valid W R → LinkedAt W R 0 y (c'.letter W R) → c' = .src k ∨ c' = z := by
      rcases hu (.src k) vk (by rw [srcLetter_of_getElem hky]; exact Relation.EqvGen.refl _) with h | h
      · subst h; exact ⟨c, fun h => hac h.symm, hc, hlc, hu⟩
      · subst h; exact ⟨a, hac, ha, hla, fun c' h1 h2 => (hu c' h1 h2).symm⟩
    obtain ⟨z, hzne, hzv, hzl, hzu⟩ := hzz
    obtain ⟨e, he, rfl⟩ := otherMk hky hyN z hzv hzl hzne
    refine ⟨⟨.src s, .marker (e.1 + (leafCount T)), by simp, hsv, ⟨_, mkE' he, rfl⟩, by rw [hsl]; exact Relation.EqvGen.refl _,
      L1.mpr (.inr ⟨by simp [RunEndPt.letter], by simpa [RunEndPt.letter, unshiftL] using hzl⟩), fun c' hc' hlc' => ?_⟩, ?_⟩
    · rcases c' with o' | s'
      · obtain ⟨e₁, he₁, rfl⟩ := hc'
        obtain ⟨e₂, he₂, rfl⟩ := mkE he₁
        rcases L1.mp hlc' with ⟨h, -⟩ | ⟨-, h⟩
        · simp [RunEndPt.letter] at h
        · simp only [RunEndPt.letter, unshiftL, Nat.add_sub_cancel] at h
          rcases hzu (.marker e₂.1) ⟨e₂, he₂, rfl⟩ h with h' | h'
          · cases h'
          · simp only [RunEndPt.marker.injEq] at h'; right; simp [h']
      · have hs' : s' < (runSrc W T 0).length := hc'
        obtain ⟨⟨x', a'⟩, h'⟩ : ∃ vb, (runSrc W T 0)[s']? = some vb := ⟨_, List.getElem?_eq_getElem hs'⟩
        rw [srcLetter_of_getElem (E := .comp T R) h'] at hlc'
        rcases L1.mp hlc' with ⟨-, h⟩ | ⟨h, -⟩
        · left
          have := hT3 s s' vb.1 x' vb.2 a' hs h' huN (hTsN _ (List.mem_of_getElem? h')) h
          rw [this]
        · have := srcLt (List.mem_of_getElem? h'); omega
    · by_cases hm : ∃ e₁ ∈ markers R, st e₁.2.1 = true ∧ LinkedAt W R 0 y (e₁.1, 0)
      · obtain ⟨e₁, he₁, hs₁, hl₁⟩ := hm
        obtain ⟨a₀, -, hu₀⟩ := hR.start y hyL hyN
        have h₀ := hu₀ (e₁.1, 0) ⟨.inl ⟨e₁, he₁, rfl, hs₁⟩, hl₁⟩
        refine ⟨(e₁.1 + (leafCount T), 0), ⟨.inl ⟨(e₁.1 + (leafCount T), e₁.2), mkE' he₁, rfl, hs₁⟩,
          L1.mpr (.inr ⟨by simp, by simpa [unshiftL] using hl₁⟩)⟩, fun a' ⟨ha', hla'⟩ => ?_⟩
        rcases ha' with ⟨e₂, he₂, rfl, hs₂⟩ | ⟨hsrc, hno⟩
        · obtain ⟨e₃, he₃, rfl⟩ := mkE he₂
          rcases L1.mp hla' with ⟨h, -⟩ | ⟨-, h⟩
          · simp at h
          · simp only [unshiftL, Nat.add_sub_cancel] at h
            have := hu₀ (e₃.1, 0) ⟨.inl ⟨e₃, he₃, rfl, hs₂⟩, h⟩
            rw [← h₀] at this
            simp only [Prod.mk.injEq] at this
            simp [this.1]
        · exact absurd (hla'.symm'.trans' (L1.mpr (.inr ⟨by simp, by simpa [unshiftL] using hl₁⟩)))
            (hno (e₁.1 + (leafCount T), e₁.2) (mkE' he₁) hs₁)
      · have hvbF : (vb.1, false) ∈ runSrc W (.comp T R) 0 := by
          have := hTs vb hvb; rw [← this]; exact hvb
        refine ⟨vb.1, ⟨.inr ⟨hvbF, fun e₂ he₂ hs₂ hle => ?_⟩, Relation.EqvGen.refl _⟩, fun a' ⟨ha', hla'⟩ => ?_⟩
        · obtain ⟨e₃, he₃, rfl⟩ := mkE he₂
          rcases L1.mp hle with ⟨h, -⟩ | ⟨-, h⟩
          · simp at h
          · exact hm ⟨e₃, he₃, hs₂, by simpa [unshiftL] using h⟩
        · rcases ha' with ⟨e₂, he₂, rfl, hs₂⟩ | ⟨hsrc, -⟩
          · obtain ⟨e₃, he₃, rfl⟩ := mkE he₂
            rcases L1.mp hla' with ⟨h, -⟩ | ⟨-, h⟩
            · simp at h
            · exact absurd ⟨e₃, he₃, hs₂, by simpa [unshiftL] using h⟩ hm
          · obtain ⟨s', hs'⟩ := List.getElem?_of_mem (show (a', false) ∈ runSrc W T 0 from hsrc)
            rcases L1.mp hla' with ⟨-, h⟩ | ⟨h, -⟩
            · have := hT3 s s' vb.1 a' vb.2 false hs hs' huN (hTsN _ hsrc) h
              subst this
              rw [hs] at hs'; simp only [Option.some.injEq] at hs'
              rw [hs']
            · have := srcLt hsrc; omega
  -- the runs of `R` away from its source
  have innerRun : ∀ y₀, LetterAt W R 0 y₀ → NR y₀ →
      (∀ (k : ℕ) (y : ℕ × ℕ) (b : Bool), (runSrc W R 0)[k]? = some (y, b) → ¬ LinkedAt W R 0 y₀ y) →
      EndsAt W (.comp T R) (shiftL (leafCount T) y₀) ∧ StartAt W (.comp T R) st (shiftL (leafCount T) y₀) := by
    intro y₀ hy hN hno
    have L2 := fun {w : ℕ × ℕ} => linked_inner_iff (T := T) (w := w) hno
    have notSrc : ∀ z : RunEndPt, z.Valid W R → LinkedAt W R 0 y₀ (z.letter W R) → ∃ e ∈ markers R, z = .marker e.1 := by
      intro z hz hlz
      rcases z with o | k
      · obtain ⟨e, he, rfl⟩ := hz; exact ⟨e, he, rfl⟩
      · have hk : k < (runSrc W R 0).length := hz
        obtain ⟨⟨y', b'⟩, h'⟩ : ∃ vb, (runSrc W R 0)[k]? = some vb := ⟨_, List.getElem?_eq_getElem hk⟩
        rw [srcLetter_of_getElem h'] at hlz
        exact absurd hlz (hno k y' b' h')
    obtain ⟨a, c, hac, ha, hc, hla, hlc, hu⟩ := hR.ends y₀ hy hN
    obtain ⟨e₁, he₁, rfl⟩ := notSrc a ha hla
    obtain ⟨e₂, he₂, rfl⟩ := notSrc c hc hlc
    refine ⟨⟨.marker (e₁.1 + (leafCount T)), .marker (e₂.1 + (leafCount T)), fun h => hac (by simp only [RunEndPt.marker.injEq] at h ⊢; omega),
      ⟨_, mkE' he₁, rfl⟩, ⟨_, mkE' he₂, rfl⟩, L2.mpr ⟨by simp [RunEndPt.letter], by simpa [RunEndPt.letter, unshiftL] using hla⟩,
      L2.mpr ⟨by simp [RunEndPt.letter], by simpa [RunEndPt.letter, unshiftL] using hlc⟩, fun c' hc' hlc' => ?_⟩, ?_⟩
    · rcases c' with o' | s'
      · obtain ⟨e₃, he₃, rfl⟩ := hc'
        obtain ⟨e₄, he₄, rfl⟩ := mkE he₃
        obtain ⟨-, h⟩ := L2.mp hlc'
        simp only [RunEndPt.letter, unshiftL, Nat.add_sub_cancel] at h
        rcases hu (.marker e₄.1) ⟨e₄, he₄, rfl⟩ h with h' | h' <;>
          simp only [RunEndPt.marker.injEq] at h' <;> simp [h']
      · have hs' : s' < (runSrc W T 0).length := hc'
        obtain ⟨⟨x', a'⟩, h'⟩ : ∃ vb, (runSrc W T 0)[s']? = some vb := ⟨_, List.getElem?_eq_getElem hs'⟩
        rw [srcLetter_of_getElem (E := .comp T R) h'] at hlc'
        have := (L2.mp hlc').1
        have := srcLt (List.mem_of_getElem? h'); omega
    · obtain ⟨a₀, ⟨ha₀, hla₀⟩, hu₀⟩ := hR.start y₀ hy hN
      rcases ha₀ with ⟨e, he, rfl, hs⟩ | ⟨hsrc, -⟩
      · refine ⟨(e.1 + (leafCount T), 0), ⟨.inl ⟨(e.1 + (leafCount T), e.2), mkE' he, rfl, hs⟩,
          L2.mpr ⟨by simp, by simpa [unshiftL] using hla₀⟩⟩, fun a' ⟨ha', hla'⟩ => ?_⟩
        rcases ha' with ⟨e₂, he₂, rfl, hs₂⟩ | ⟨hsrc', -⟩
        · obtain ⟨e₃, he₃, rfl⟩ := mkE he₂
          obtain ⟨-, h⟩ := L2.mp hla'
          simp only [unshiftL, Nat.add_sub_cancel] at h
          have := hu₀ (e₃.1, 0) ⟨.inl ⟨e₃, he₃, rfl, hs₂⟩, h⟩
          simp only [Prod.mk.injEq] at this
          simp [this.1]
        · have := (L2.mp hla').1
          have := srcLt (show (a', false) ∈ runSrc W T 0 from hsrc'); omega
      · obtain ⟨k, hk⟩ := List.getElem?_of_mem hsrc
        exact absurd hla₀ (hno k a₀ false hk)
  refine ⟨fun x hx hn => ?_, fun x hx hn => ?_⟩ <;>
  · rcases (runLetter_comp0 W T R x).mp hx with ⟨hl, hxT⟩ | ⟨hl, hxR⟩
    · rw [newC_lt hl] at hn
      obtain ⟨vb, hvb, -, hlx⟩ := hT1 x hxT hn
      first
        | exact (pathRun vb hvb).1.of_linked hlx.comp_left
        | exact (pathRun vb hvb).2.of_linked hlx.comp_left
    · have e : shiftL (leafCount T) (x.1 - (leafCount T), x.2) = x := shiftL_unshiftL hl
      rw [← e, newC_shift] at hn
      by_cases hk : ∃ (k : ℕ) (y : ℕ × ℕ) (b : Bool), (runSrc W R 0)[k]? = some (y, b) ∧
          LinkedAt W R 0 (x.1 - (leafCount T), x.2) y
      · obtain ⟨k, y, b, hky, hl'⟩ := hk
        have hyN : NR y := (eqvGen_closed_iff hNR hl').mp hn
        obtain ⟨x', a', hk', hiff⟩ := pat_at' hpat hky
        have hx'N := hiff.mpr hyN
        obtain ⟨vb, hvb, -, hlx'⟩ := hT1 x' (runTgt_letter (ws := W) T 0 _ (List.mem_of_getElem? hk')) hx'N
        have link : LinkedAt W (.comp T R) 0 x vb.1 := by
          have h1 := linkedAt_comp_right0 (f := T) hl'
          rw [e] at h1
          exact h1.trans' ((linkedAt_comp_zip0 hk' hky).symm'.trans' hlx'.comp_left)
        first
          | exact (pathRun vb hvb).1.of_linked link
          | exact (pathRun vb hvb).2.of_linked link
      · push Not at hk
        have := innerRun (x.1 - (leafCount T), x.2) hxR hn (fun k y b h => hk k y b h)
        rw [e] at this
        first
          | exact this.1
          | exact this.2

end PrefixShape

end SymPlGH.Paper.Section14Record
