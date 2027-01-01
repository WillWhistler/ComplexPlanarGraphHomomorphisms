module

public import SymPlGH.Evaluation.Summation.Labelling

/-!
# Correctness of the labelling program

See Section 12. On one context, suppose the comparison program
is, on supported tuples, the kernel of a classifier `cls` into `Fin r`
which is a congruence for the Mal'tsev operation, and the context carries
a common-prefix frame of the preserved support. Then the labels printed by
`labelProgram` have the same kernel as `cls`, and they form a label
congruence, which is the input of the quotient programs
(`quotientRepresentativesProgram_exact`, `quotientFibreProgram_exact`).
-/

@[expose] public section

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured

noncomputable section

variable {C : Type} (bits : BitEncoding C) {d : ℕ}
variable (same : Program (C × (List (Fin d) × List (Fin d))) Bool
  (prodBitEncoding bits (prodBitEncoding (wordBits d) (wordBits d))) boolBitEncoding)
variable {n r : ℕ} (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)

/-- Read a word as a tuple of the given arity. -/
def toTuple (w : List (Fin d)) : Fin n → Fin d := fun i => w.getD i fallback

/-- Converting `List.ofFn a` back to a tuple recovers `a`. -/
theorem toTuple_ofFn (a : Fin n → Fin d) : toTuple fallback (List.ofFn a) = a := by
  funext i
  simp [toTuple]

/-- The hypotheses of the labelling lemma at one context. -/
structure LabelHypotheses (c : C) (seeds : List (List (Fin d))) (support : (Fin n → Fin d) → Prop)
    (cls : (Fin n → Fin d) → Fin r) : Prop where
  malTsev : IsMalTsev operation
  frame : MalTsevFrame support (fun a => List.ofFn a ∈ seeds)
  wellFormed : ∀ row ∈ seeds, ∃ a : Fin n → Fin d, List.ofFn a = row
  preserves : PreservesRelation operation support
  congruent : LabelCongruence operation support cls
  compare : ∀ a b, support a → support b →
    (same.run (c, (List.ofFn a, List.ofFn b)) = true ↔ cls a = cls b)

/-- The index of the first `true` in a mapped list. -/
theorem idxOf_true_map {β Q : Type} [DecidableEq Q] (L : List β) (f : β → Bool) (g : β → Q) (q : Q)
    (h : ∀ y ∈ L, (f y = true ↔ g y = q)) : (L.map f).idxOf true = (L.map g).idxOf q := by
  induction L with
  | nil => rfl
  | cons y L ih =>
      simp only [List.map_cons, List.idxOf_cons]
      have hy := h y (by simp)
      rw [ih (fun z hz => h z (by simp [hz]))]
      by_cases fy : f y = true
      · have gy := hy.mp fy
        simp [fy, gy]
      · have gy : ¬ g y = q := fun e => fy (hy.mpr e)
        simp [fy, gy]

namespace LabelHypotheses

variable {bits same fallback operation}
variable {c : C} {seeds : List (List (Fin d))} {support : (Fin n → Fin d) → Prop}
  {cls : (Fin n → Fin d) → Fin r}
variable (hyp : LabelHypotheses bits same operation c seeds support cls)

/-- Words of supported tuples. -/
def Good (support : (Fin n → Fin d) → Prop) (w : List (Fin d)) : Prop :=
  ∃ a, support a ∧ List.ofFn a = w

/-- The class of a word. -/
def key (fallback : Fin d) (cls : (Fin n → Fin d) → Fin r) (w : List (Fin d)) : Fin r :=
  cls (toTuple fallback w)

include hyp in
/-- The equivalence test is correct on good words. -/
theorem spec_words (u v : List (Fin d)) (hu : Good support u) (hv : Good support v) :
    same.run (c, (u, v)) = true ↔ key fallback cls u = key fallback cls v := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  simp only [key, toTuple_ofFn]
  exact hyp.compare a b ha hb

/-- The invariant of the representative lists. -/
def Inv (support : (Fin n → Fin d) → Prop) (fallback : Fin d) (cls : (Fin n → Fin d) → Fin r)
    (L : List (List (Fin d))) : Prop :=
  (∀ w ∈ L, Good support w) ∧ (L.map (key fallback cls)).Nodup

/-- The classes present in a list. -/
def classes (fallback : Fin d) (cls : (Fin n → Fin d) → Fin r) (L : List (List (Fin d))) :
    Finset (Fin r) :=
  (L.map (key fallback cls)).toFinset

/-- A list satisfying the invariant has at most `r` words. -/
theorem length_le_of_inv {L : List (List (Fin d))} (inv : Inv support fallback cls L) :
    L.length ≤ r := by
  have := inv.2.length_le_card
  simpa using this

include hyp in
/-- Scanning good words gives a list satisfying the invariant. -/
theorem scan_spec (xs : List (List (Fin d))) (all : ∀ x ∈ xs, Good support x) :
    Inv support fallback cls (scanFirst (fun y x => same.run (c, (y, x))) xs) ∧
      classes fallback cls (scanFirst (fun y x => same.run (c, (y, x))) xs) = classes fallback cls xs := by
  obtain ⟨sub, nodup, cover⟩ := scanFirst_spec (fun y x => same.run (c, (y, x))) (key fallback cls)
    (Good support) (fun u v hu hv => hyp.spec_words u v hu hv) xs all
  refine ⟨⟨fun w hw => all w (sub w hw), nodup⟩, ?_⟩
  ext q
  simp only [classes, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, sub y hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, same⟩ := cover x hx
    exact ⟨y, hy, same⟩

/-- Membership in the triple words. -/
theorem mem_tripleWords {L : List (List (Fin d))} {w : List (Fin d)} :
    w ∈ tripleWords fallback operation L ↔ ∃ u ∈ L, ∃ v ∈ L, ∃ x ∈ L,
      (malTsevPointwiseProgram d fallback operation).run ((u, v), x) = w := by
  unfold tripleWords
  constructor
  · intro h
    obtain ⟨⟨⟨u, v⟩, x⟩, hmem, rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨u', v'⟩, hpair, hx⟩ := List.mem_flatMap.mp hmem
    obtain ⟨x', hx', heq⟩ := List.mem_map.mp hx
    obtain ⟨u'', hu'', hv⟩ := List.mem_flatMap.mp hpair
    obtain ⟨v'', hv'', heq'⟩ := List.mem_map.mp hv
    simp only [Prod.mk.injEq] at heq heq'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
    obtain ⟨rfl, rfl⟩ := heq'
    exact ⟨u'', hu'', v'', hv'', x', hx', rfl⟩
  · rintro ⟨u, hu, v, hv, x, hx, rfl⟩
    exact List.mem_map.mpr ⟨((u, v), x), List.mem_flatMap.mpr ⟨(u, v),
      List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩, List.mem_map.mpr ⟨x, hx, rfl⟩⟩, rfl⟩

include hyp in
/-- The triple words of good words represent the operation on the quotient. -/
theorem triple_spec {L : List (List (Fin d))} (all : ∀ w ∈ L, Good support w)
    (quotient : Fin r → Fin r → Fin r → Fin r)
    (hom : ∀ a b e, support a → support b → support e →
      cls (tupleTernaryOperation operation a b e) = quotient (cls a) (cls b) (cls e)) :
    (∀ w ∈ tripleWords fallback operation L, Good support w) ∧
      classes fallback cls (tripleWords fallback operation L) =
        ((classes fallback cls L).product ((classes fallback cls L).product (classes fallback cls L))).image
          (fun t => quotient t.1 t.2.1 t.2.2) := by
  have read : ∀ u ∈ L, ∀ v ∈ L, ∀ x ∈ L,
      Good support ((malTsevPointwiseProgram d fallback operation).run ((u, v), x)) ∧
        key fallback cls ((malTsevPointwiseProgram d fallback operation).run ((u, v), x)) =
          quotient (key fallback cls u) (key fallback cls v) (key fallback cls x) := by
    intro u hu v hv x hx
    obtain ⟨a, ha, rfl⟩ := all u hu
    obtain ⟨b, hb, rfl⟩ := all v hv
    obtain ⟨e, he, rfl⟩ := all x hx
    rw [malTsevPointwiseProgram_ofFn fallback operation a b e]
    refine ⟨⟨_, hyp.preserves a b e ha hb he, rfl⟩, ?_⟩
    simp only [key, toTuple_ofFn]
    exact hom a b e ha hb he
  refine ⟨?_, ?_⟩
  · intro w hw
    obtain ⟨u, hu, v, hv, x, hx, rfl⟩ := mem_tripleWords.mp hw
    exact (read u hu v hv x hx).1
  · ext q
    simp only [classes, List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.product_eq_sprod,
      Finset.mem_product]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨u, hu, v, hv, x, hx, rfl⟩ := mem_tripleWords.mp hw
      exact ⟨(key fallback cls u, key fallback cls v, key fallback cls x),
        ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, ⟨x, hx, rfl⟩⟩, (read u hu v hv x hx).2.symm⟩
    · rintro ⟨⟨_, _, _⟩, ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, ⟨x, hx, rfl⟩⟩, rfl⟩
      exact ⟨_, mem_tripleWords.mpr ⟨u, hu, v, hv, x, hx, rfl⟩,
        (read u hu v hv x hx).2⟩

include hyp in
/-- A round preserves the invariant. -/
theorem round_spec {L : List (List (Fin d))} (inv : Inv support fallback cls L)
    (quotient : Fin r → Fin r → Fin r → Fin r)
    (hom : ∀ a b e, support a → support b → support e →
      cls (tupleTernaryOperation operation a b e) = quotient (cls a) (cls b) (cls e)) :
    Inv support fallback cls (roundWords bits same r fallback operation c L) ∧
      classes fallback cls (roundWords bits same r fallback operation c L) =
        ternaryLabelRound quotient (classes fallback cls L) := by
  obtain ⟨goodTriples, triplesClasses⟩ := hyp.triple_spec inv.1 quotient hom
  have all : ∀ x ∈ L ++ tripleWords fallback operation L, Good support x := by
    intro x hx
    rcases List.mem_append.mp hx with old | new
    · exact inv.1 x old
    · exact goodTriples x new
  obtain ⟨scanInv, scanClasses⟩ := hyp.scan_spec (fallback := fallback) _ all
  have short := length_le_of_inv scanInv
  unfold roundWords
  rw [List.take_of_length_le short]
  refine ⟨scanInv, ?_⟩
  rw [scanClasses, ternaryLabelRound, ← triplesClasses]
  simp only [classes, List.map_append, List.toFinset_append]

include hyp in
/-- The start words satisfy the invariant and meet every class of the seeds. -/
theorem start_spec :
    Inv support fallback cls (startWords bits same r c seeds) ∧
      ∀ q, q ∈ classes fallback cls (startWords bits same r c seeds) ↔
        ∃ a, List.ofFn a ∈ seeds ∧ cls a = q := by
  have all : ∀ x ∈ seeds, Good support x := by
    intro x hx
    obtain ⟨a, rfl⟩ := hyp.wellFormed x hx
    exact ⟨a, hyp.frame.subset a hx, rfl⟩
  obtain ⟨scanInv, scanClasses⟩ := hyp.scan_spec (fallback := fallback) seeds all
  have short := length_le_of_inv scanInv
  unfold startWords
  rw [List.take_of_length_le short]
  refine ⟨scanInv, fun q => ?_⟩
  rw [scanClasses]
  simp only [classes, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, rfl⟩ := hyp.wellFormed w hw
    exact ⟨a, hw, by simp [key, toTuple_ofFn]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ha, by simp [key, toTuple_ofFn]⟩

include hyp in
/-- After enough rounds the representatives meet every class. -/
theorem final_spec (quotient : Fin r → Fin r → Fin r → Fin r)
    (hom : ∀ a b e, support a → support b → support e →
      cls (tupleTernaryOperation operation a b e) = quotient (cls a) (cls b) (cls e)) :
    Inv support fallback cls
        ((roundWords bits same r fallback operation c)^[r] (startWords bits same r c seeds)) ∧
      ∀ a, support a → cls a ∈ classes fallback cls
        ((roundWords bits same r fallback operation c)^[r] (startWords bits same r c seeds)) := by
  obtain ⟨startInv, startClasses⟩ := hyp.start_spec (fallback := fallback) (r := r)
  have rounds : ∀ k, Inv support fallback cls
        ((roundWords bits same r fallback operation c)^[k] (startWords bits same r c seeds)) ∧
      classes fallback cls
        ((roundWords bits same r fallback operation c)^[k] (startWords bits same r c seeds)) =
        ternaryLabelRounds quotient (classes fallback cls (startWords bits same r c seeds)) k := by
    intro k
    induction k with
    | zero => exact ⟨startInv, rfl⟩
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨inv, cl⟩ := hyp.round_spec ih.1 quotient hom
        exact ⟨inv, cl.trans (by rw [ih.2]; rfl)⟩
  refine ⟨(rounds r).1, fun a ha => ?_⟩
  rw [(rounds r).2]
  have closure := mem_ternaryLabelRounds_card_iff quotient
    (classes fallback cls (startWords bits same r c seeds)) (cls a)
  rw [Fintype.card_fin] at closure
  rw [closure]
  have seedsSame : (fun i => i ∈ classes fallback cls (startWords bits same r c seeds)) =
      fun j => ∃ a, List.ofFn a ∈ seeds ∧ cls a = j := funext fun j => propext (startClasses j)
  rw [seedsSame]
  exact (hyp.frame.label_closure_iff operation hyp.malTsev hyp.preserves cls quotient hom (cls a)).mpr
    ⟨a, ha, rfl⟩

end LabelHypotheses

/-- **Labelling lemma** (Lemma 12.4). On supported tuples the
printed labels have the kernel of the classifier. -/
theorem labelProgram_eq_iff (positive : 0 < r) (seedsProgram : Program C (List (List (Fin d))) bits (wordsBits d))
    {c : C} {support : (Fin n → Fin d) → Prop} {cls : (Fin n → Fin d) → Fin r}
    (hyp : LabelHypotheses bits same operation c (seedsProgram.run c) support cls)
    (a b : Fin n → Fin d) (ha : support a) (hb : support b) :
    (labelProgram bits same r positive fallback operation seedsProgram).run (c, List.ofFn a) =
        (labelProgram bits same r positive fallback operation seedsProgram).run (c, List.ofFn b) ↔
      cls a = cls b := by
  classical
  obtain ⟨quotient, _, hom⟩ := hyp.congruent.exists_operation hyp.malTsev
  obtain ⟨inv, present⟩ := hyp.final_spec (fallback := fallback) quotient hom
  set final := (roundWords bits same r fallback operation c)^[r]
    (startWords bits same r c (seedsProgram.run c)) with finalDef
  have reps : (representativesProgram bits same r fallback operation seedsProgram).run c = final :=
    representativesProgram_run bits same r fallback operation seedsProgram c
  have value : ∀ e, support e →
      ((labelProgram bits same r positive fallback operation seedsProgram).run (c, List.ofFn e)).val =
        (final.map (LabelHypotheses.key fallback cls)).idxOf (cls e) := by
    intro e he
    have member : cls e ∈ final.map (LabelHypotheses.key fallback cls) := by
      have := present e he
      simpa [LabelHypotheses.classes] using this
    have index : (final.map (fun y => same.run (c, (y, List.ofFn e)))).idxOf true =
        (final.map (LabelHypotheses.key fallback cls)).idxOf (cls e) := by
      apply idxOf_true_map
      intro y hy
      have := hyp.spec_words (fallback := fallback) y (List.ofFn e) (inv.1 y hy) ⟨e, he, rfl⟩
      rw [this]
      simp [LabelHypotheses.key, toTuple_ofFn]
    have lt : (final.map (LabelHypotheses.key fallback cls)).idxOf (cls e) < r :=
      (List.idxOf_lt_length_of_mem member).trans_le
        (by simpa using LabelHypotheses.length_le_of_inv inv)
    rw [labelProgram_run, reps, index, toFinProgram_run r positive _ lt]
  rw [Fin.ext_iff, value a ha, value b hb]
  exact List.idxOf_inj (by simpa [LabelHypotheses.classes] using present a ha)

/-- The printed labels are a label congruence for the operation, the
input of the quotient and fibre programs. -/
theorem labelProgram_congruence (positive : 0 < r)
    (seedsProgram : Program C (List (List (Fin d))) bits (wordsBits d))
    {c : C} {support : (Fin n → Fin d) → Prop} {cls : (Fin n → Fin d) → Fin r}
    (hyp : LabelHypotheses bits same operation c (seedsProgram.run c) support cls) :
    LabelCongruence operation support
      (fun a => (labelProgram bits same r positive fallback operation seedsProgram).run (c, List.ofFn a)) := by
  intro a b e a' b' e' ha hb he ha' hb' he' sa sb se
  have iff := labelProgram_eq_iff bits same fallback operation positive seedsProgram hyp
  refine (iff _ _ (hyp.preserves a b e ha hb he) (hyp.preserves a' b' e' ha' hb' he')).mpr ?_
  exact hyp.congruent a b e a' b' e' ha hb he ha' hb' he'
    ((iff a a' ha ha').mp sa) ((iff b b' hb hb').mp sb) ((iff e e' he he').mp se)

end

end SymPlGH.Evaluation.Summation
