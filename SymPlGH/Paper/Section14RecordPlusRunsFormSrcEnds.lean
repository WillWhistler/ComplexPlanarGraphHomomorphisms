module

public import SymPlGH.Paper.Section14RecordPlusRunsGatherStarts
public import SymPlGH.Paper.Section14RecordPlusRunsFormStepsAt
public import SymPlGH.Paper.Section14RecordPlusRunsFormSrcLetters

/-!
# The ends of the runs through the source of a map of a stored form (Lemma 14.39, the stored forms)

Let `m` be the map of a stored form, with the items `sa` at its source, and `E` its expansion with markers at a record
`R`. Then (`Record.FormSrcEnds`):

* every marker on the run of `E` through the place `k` of its source starts exactly when the letter `a` at the place
  `k` of the string of `sa` is read as its dual and is no colour letter, and its leg is auxiliary exactly when `a` is
  no colour letter;
* no run of `E` joins two places of its source.

Both hold whenever the runs of `m` against a node are known (`FormRunsX`, `Record.formSrcEnds_of_formRunsX`), hence
for every map with the runs of a stored form (`Record.formSrcEnds_of_formAtX`). The second clause: a run of the
displacement letters has two end points and one start, and the places of the source carry distinct letters, all read
forwards; a run through two places would have them as its two ends and two starts, or a third end at a starting
marker. The first clause: the run through the place `k` meets the source only at `k`, meets no letter of the target,
and has the marker as its only other end; by the balance of the expansion with markers (`flow_balance`) for the
orientation and for the orientation of the colour letters, the value of the marker is the weight of `a` with the sign
`-`, so the wire leaves its local tensor at the leg exactly when `a` is read as its dual, and the leg is auxiliary
exactly when `a` is no colour letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable (Cat K) in
/-- **The ends of the runs through the source of the map `m`** (see the head of the file): with the items `sa` at
its source, a marker on the run through the place `k` starts exactly when the letter `a` at the place `k` of the
string of `sa` is read as its dual and is no colour letter, and its leg is auxiliary exactly when `a` is no colour
letter; no run joins two places of the source. -/
def Record.FormSrcEnds (R : Record) (m : ℕ) : Prop :=
  ∀ sa ta, R.exprLegs K m = some (sa, ta) →
    (∀ (k : ℕ) (y : ℕ × ℕ) (b : Bool) (a : Letter),
      (runSrc (Cat.plusProgram R.program) (Record.nodeTagged Cat K R m) 0)[k]? = some (y, b) →
      (Cat.flatW (itemsWord R.program sa))[k]? = some a →
      ∀ e ∈ markers (Record.nodeTagged Cat K R m),
        ExprLinked (Cat.plusProgram R.program) (Record.nodeTagged Cat K R m) y (e.1, 0) →
        (Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true ↔
          a.2 = true ∧ Cat.isColour a = false) ∧
        Record.markerAux Cat K R e = !Cat.isColour a) ∧
    (∀ (k k' : ℕ) (y y' : ℕ × ℕ) (b b' : Bool),
      (runSrc (Cat.plusProgram R.program) (Record.nodeTagged Cat K R m) 0)[k]? = some (y, b) →
      (runSrc (Cat.plusProgram R.program) (Record.nodeTagged Cat K R m) 0)[k']? = some (y', b') →
      ExprLinked (Cat.plusProgram R.program) (Record.nodeTagged Cat K R m) y y' → k = k')

/-- The weight of a list of letters with one place in `C`. -/
theorem slotSum_single {n : ℕ} {C : ℕ × ℕ → Prop} {wt : Fin n → ℤ} {y : ℕ × ℕ} {b : Bool} {w : Fin n}
    (hCy : C y) : ∀ {L : List ((ℕ × ℕ) × Bool)} {W : List (Fin n)} {k : ℕ}, L.length = W.length →
    L[k]? = some (y, b) → W[k]? = some w → (∀ j z c, L[j]? = some (z, c) → C z → j = k) →
    slotSum C wt L W = wt w
  | [], _, _, _, hk, _, _ => by simp at hk
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
  | p :: L, w₀ :: W, 0, hl, hk, hw, hu => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hw
      subst hk hw
      rw [slotSum_cons, if_pos hCy, slotSum_eq_zero _ (fun q hq hCq => ?_)]
      · ring
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hq
      have := hu (j + 1) q.1 q.2 (by simpa using hj) hCq
      omega
  | p :: L, w₀ :: W, k + 1, hl, hk, hw, hu => by
      simp only [List.getElem?_cons_succ] at hk hw
      have hp : ¬ C p.1 := fun h => by
        have := hu 0 p.1 p.2 (by simp) h
        omega
      rw [slotSum_cons, if_neg hp, slotSum_single hCy (by simpa using hl) hk hw
        (fun j z c hj hz => by have := hu (j + 1) z c (by simpa using hj) hz; omega)]
      ring

/-- **The ends of the runs through the source of a map with known runs** (see the head of the file): at a record
whose nodes have their expansions, over a catalogue that tells the letters of the datum apart and whose transports
keep the colour letters, the runs of the expansion of `m` against any expression give `Record.FormSrcEnds`. -/
theorem Record.formSrcEnds_of_formRunsX (hinj : Cat.LettersApart) (htr : Cat.TransColour) {R : Record}
    (hE : Record.ExpOK Cat K R) {m : ℕ} {sa ta : List Item} (hlm : R.exprLegs K m = some (sa, ta))
    {Ec : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ} {bB bF : ℕ → OccBlock → OccBlock}
    {NM NC : ℕ × ℕ → Prop} (X : FormRunsX Cat K R (Record.nodeTagged Cat K R m) Ec back fwd bB bF NM NC) :
    Record.FormSrcEnds Cat K R m := by
  intro sa' ta' hlm'
  rw [hlm] at hlm'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hlm')
  set W := Cat.plusProgram R.program with hW
  set E := Record.nodeTagged Cat K R m with hEdef
  -- the places of the source carry distinct letters, all read forwards, and are displacement letters
  have hnd : ((runSrc W E 0).map Prod.fst).Nodup := srcNodup_of_noCap W E 0 (Record.srcNoCap_nodeTagged K R m)
  have hinjk : ∀ {k k' : ℕ} {y : ℕ × ℕ} {b b' : Bool}, (runSrc W E 0)[k]? = some (y, b) →
      (runSrc W E 0)[k']? = some (y, b') → k = k' := by
    intro k k' y b b' hk hk'
    have e1 : ((runSrc W E 0).map Prod.fst)[k]? = some y := by rw [List.getElem?_map, hk]; rfl
    have e2 : ((runSrc W E 0).map Prod.fst)[k']? = some y := by rw [List.getElem?_map, hk']; rfl
    obtain ⟨hi', h1⟩ := List.getElem?_eq_some_iff.mp e1
    obtain ⟨hj', h2⟩ := List.getElem?_eq_some_iff.mp e2
    exact (List.Nodup.getElem_inj_iff hnd).mp (h1.trans h2.symm)
  have hflag : ∀ {k : ℕ} {y : ℕ × ℕ} {b : Bool}, (runSrc W E 0)[k]? = some (y, b) → b = false := by
    intro k y b hk
    cases b with
    | false => rfl
    | true =>
        obtain ⟨k', hne, b', hb'⟩ := runSrc_true_dup W E 0 k y hk
        exact absurd (hinjk hb' hk) hne
  have hnew : ∀ {k : ℕ} {y : ℕ × ℕ} {b : Bool}, (runSrc W E 0)[k]? = some (y, b) → NM y :=
    fun hk => X.newSrc _ ⟨_, List.mem_of_getElem? hk⟩
  have hlet : ∀ {k : ℕ} {y : ℕ × ℕ} {b : Bool}, (runSrc W E 0)[k]? = some (y, b) → RunLetter W E y :=
    fun hk => runSrc_letter (ws := W) E 0 _ (List.mem_of_getElem? hk)
  have hlen : ∀ {k : ℕ} {y : ℕ × ℕ} {b : Bool}, (runSrc W E 0)[k]? = some (y, b) → k < (runSrc W E 0).length :=
    fun hk => (List.getElem?_eq_some_iff.mp hk).1
  have hpt : ∀ {k : ℕ} {y : ℕ × ℕ} {b : Bool}, (runSrc W E 0)[k]? = some (y, b) →
      RunEndPt.letter W E (.src k) = y := by
    intro k y b hk
    simp [RunEndPt.letter, List.getD_eq_getElem?_getD, hk]
  -- three end points on one run are too many
  have three : ∀ {x : ℕ × ℕ} (p₁ p₂ p₃ : RunEndPt), RunLetter W E x → NM x → p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      p₁.Valid W E → p₂.Valid W E → p₃.Valid W E → RunLinked W E x (p₁.letter W E) →
      RunLinked W E x (p₂.letter W E) → RunLinked W E x (p₃.letter W E) → False := by
    intro x p₁ p₂ p₃ hx hN d12 d13 d23 v1 v2 v3 l1 l2 l3
    obtain ⟨p, q, -, -, -, -, -, honly⟩ := X.newRuns x hx hN
    rcases honly p₁ v1 l1 with h1 | h1 <;> rcases honly p₂ v2 l2 with h2 | h2 <;>
      rcases honly p₃ v3 l3 with h3 | h3 <;>
      first | exact d12 (h1.trans h2.symm) | exact d13 (h1.trans h3.symm) | exact d23 (h2.trans h3.symm)
  -- no run joins two places of the source
  have cl2 : ∀ (k k' : ℕ) (y y' : ℕ × ℕ) (b b' : Bool), (runSrc W E 0)[k]? = some (y, b) →
      (runSrc W E 0)[k']? = some (y', b') → RunLinked W E y y' → k = k' := by
    intro k k' y y' b b' hk hk' hl
    by_contra hne
    by_cases hm : ∃ e ∈ markers E,
        Record.runStarts Cat K R (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true ∧
          RunLinked W E y (e.1, 0)
    · obtain ⟨e, he, -, hle⟩ := hm
      refine three (.src k) (.src k') (.marker e.1) (hlet hk) (hnew hk) (by simp [hne]) (by simp) (by simp)
        (hlen hk) (hlen hk') ⟨e, he, rfl⟩ ?_ ?_ hle
      · rw [hpt hk]; exact Relation.EqvGen.refl _
      · rw [hpt hk']; exact hl
    · obtain ⟨a, -, hu⟩ := X.newStart y (hlet hk) (hnew hk)
      have s1 : SrcStart W E (fun c => Record.runStarts Cat K R (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2)
          y := by
        refine ⟨by rw [← hflag hk]; exact List.mem_of_getElem? hk, fun e he hs hle => hm ⟨e, he, hs, hle⟩⟩
      have s2 : SrcStart W E (fun c => Record.runStarts Cat K R (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2)
          y' := by
        refine ⟨by rw [← hflag hk']; exact List.mem_of_getElem? hk', fun e he hs hle => hm ⟨e, he, hs, ?_⟩⟩
        exact Relation.EqvGen.trans _ _ _ hl hle
      have u1 := hu y ⟨.inr s1, Relation.EqvGen.refl _⟩
      have u2 := hu y' ⟨.inr s2, hl⟩
      have hyy : y' = y := u2.trans u1.symm
      subst hyy
      exact hne (hinjk hk hk')
  refine ⟨?_, cl2⟩
  intro k y b a hk ha e he hle
  -- the record facts
  have hmlt : m < R.exprs.length := by
    by_contra hc
    have h' := hlm
    simp only [Record.exprLegs] at h'
    rw [List.getD_eq_default _ _ (by rw [length_legsFrom_ports]; simp; omega)] at h'
    cases h'
  have hB : Blk Cat R.program (recQ Cat K R) E := by
    have hall := blk_plusFrom htr R hE.cov (R.exprLegs K) 0 [] R.exprs rfl rfl (fun c hc => absurd hc List.not_mem_nil)
    have p' := hE.plusAt hlm
    unfold Record.plusAt at p'
    have hj : m < (PlusCatalogue.plusFrom Cat R.program (Cat.legTag R.program) K (R.exprLegs K) 0 [] R.exprs).length := by
      rw [plusFrom_length]; simp; omega
    rw [List.getD_eq_getElem _ _ hj] at p'
    exact hall _ (List.getElem_mem hj) _ p'
  have hleg : ∀ i j o a, a ∈ Cat.letters → CExpr.Typed P.X (Cat.plusProgram R.program) (Cat.idLeg R.program i j o a)
      [P.X.letterOf a] [P.X.letterOf a] := fun i j o a ha =>
    typed_congr (typed_identity _) (by simp [portW, portWordAt, Cat.word_leafAddr R.program a ha])
      (by simp [portW, portWordAt, Cat.word_leafAddr R.program a ha])
  obtain ⟨c', hc', hT⟩ := PlusCatalogue.typed_fold R K (Cat.idLeg R.program) hleg hE.listed hE.old hE.typed R.exprs
    [] [] 0 rfl rfl rfl hE.cov (fun j la h => by simp at h) m (sa, ta) hlm
  have hrel := forall₂_getD (plusFrom_legRel Cat R.program (leg₁ := Cat.legTag R.program) (leg₂ := Cat.idLeg R.program) K
    (R.exprLegs K) R.exprs 0 List.Forall₂.nil) m
  have p' := hE.plusAt hlm
  unfold Record.plusAt at p'
  rw [p', hc'] at hrel
  have hL : LegRel (LegPair (Cat.legTag R.program) (Cat.idLeg R.program)) E c' := by
    cases hrel with
    | some h => exact h
  -- the letter at the place `k`
  obtain ⟨s₂, t₂, hl₂, -, -, hin⟩ := hE.typed m hmlt
  rw [hlm] at hl₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl₂)
  have hIW : Cat.IW R.program sa = (Cat.flatW (itemsWord R.program sa)).map P.X.letterOf :=
    PlusCatalogue.iw_of_words (Cat := Cat) (ws := R.program) sa (fun it hit => hin it (List.mem_append_left _ hit))
  have hwk : (Cat.IW R.program sa)[k]? = some (P.X.letterOf a) := by rw [hIW, List.getElem?_map, ha]; rfl
  have hal : a ∈ Cat.letters := flatW_listed' (itemsWord R.program sa) a (List.mem_of_getElem? ha)
  -- the run through the place `k`
  set C : ℕ × ℕ → Prop := fun z => RunLinked W E y z with hCdef
  have hC : ∀ x' y' φ, RunJoins W E 0 x' y' φ → (C x' ↔ C y') := fun x' y' φ h =>
    ⟨fun h1 => Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ ⟨φ, h⟩),
      fun h2 => Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, h⟩))⟩
  obtain ⟨i, j, off, a', u, v, hQ, hlu, ha', hleaf, hcode⟩ := blk_marker hB he
  have honly : ∀ (wt : Fin P.R.letters → ℤ), ∀ p ∈ tagEnds Cat K R wt E 0, C p.1 → p.1 = (e.1, 0) := by
    intro wt p hp hCp
    obtain ⟨e', he', hpe⟩ := blk_ends_mem hB wt hp
    rw [hpe] at hCp ⊢
    by_cases h1 : e'.1 = e.1
    · rw [h1]
    · exfalso
      refine three (.src k) (.marker e.1) (.marker e'.1) (hlet hk) (hnew hk) (by simp) (by simp)
        (by simp; exact fun h => h1 h.symm) (hlen hk) ⟨e, he, rfl⟩ ⟨e', he', rfl⟩ ?_ hle hCp
      rw [hpt hk]; exact Relation.EqvGen.refl _
  have bal : ∀ wt, WeightOK Cat wt → -wt (P.X.letterOf a) = markerVal Cat K R wt (legCode i j off) := by
    intro wt hw
    obtain ⟨hls, -, h⟩ := flow_balance (C := C) hw hE.listed hB hL hT hC
    rw [slotSum_eq_zero _ (fun p hp hCp => X.newTgtM p hp (X.newClosedM _ _ hCp (hnew hk))),
      slotSum_single (C := C) (Relation.EqvGen.refl y) hls hk hwk
        (fun j' z c hj' hz => (cl2 k j' y z b c hk hj' hz).symm),
      endSum_single (blk_ends_nodup hB wt) (blk_ends_of_leaf wt (y := (e.1, 0)) hleaf rfl) (honly wt) hle] at h
    linarith
  have e1 := bal _ (weightOK_orient hinj)
  have e2 := bal _ (weightOK_colourOrient hinj)
  rw [markerVal_orient hinj hQ hlu ha', orientW_letter hinj hal] at e1
  rw [markerVal_colourOrient hinj hQ hlu ha'] at e2
  simp only [colourOrientW] at e2
  rw [orientW_letter hinj hal, colourW_letter hinj hal] at e2
  unfold Record.markerAux
  rw [hcode, legOfCode_legCode]
  unfold Record.runStarts
  generalize Record.legLeaving Cat K R i j off = L at e1 e2 ⊢
  generalize Record.legAux Cat K R i j off = A at e1 e2 ⊢
  generalize a.2 = s at e1 e2 ⊢
  generalize Cat.isColour a = c at e1 e2 ⊢
  cases L <;> cases A <;> cases s <;> cases c <;> simp at e1 e2 ⊢

/-- **The ends of the runs through the source of a map with the runs of a stored form.** -/
theorem Record.formSrcEnds_of_formAtX (hinj : Cat.LettersApart) (htr : Cat.TransColour) {R : Record}
    (hE : Record.ExpOK Cat K R) {m c : ℕ} (H : Record.FormAtX Cat K R m c) : Record.FormSrcEnds Cat K R m := by
  obtain ⟨⟨sa, ta, hlm, -⟩, back, fwd, bB, bF, NM, NC, X⟩ := H
  exact Record.formSrcEnds_of_formRunsX hinj htr hE hlm X

end SymPlGH.Paper.Section14Record
