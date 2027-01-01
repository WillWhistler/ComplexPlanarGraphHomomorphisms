module

public import SymPlGH.Paper.RealHadamard.PrefixSumsReadingProgram
public import SymPlGH.Paper.Witnesses.PrefixPolytime
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# A direct pairing of the free `H` sum through prefix sums

Section 49: the prefix sums in reverse elimination order are efficient, so the
prefix lemma (Section 48) gives a direct pairing. The input is a graph code (vertex count in
unary, edge list) with shores, plane with the shores proper and all degrees even. The reading
order is the greedy run; each colour is read as `q + 1` binary digits. The imbalance program
evaluates the reading imbalance at every node (`readAt_eq`), so `prefixDirectPairing` applies
(`freeSumDirectPairing`); its witnesses are the colourings, with their signs
(`mem_freeSumWitnesses`).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Witnesses
open PlanarCounting.Statement SymPlGH.Paper.Example

noncomputable section

abbrev N_prefixSumsDirect := natBitEncoding
abbrev B_prefixSumsDirect := boolBitEncoding
abbrev Z_prefixSumsDirect := intBitEncoding
abbrev PrefixSumsDirect.U := unaryNatBitEncoding
open PrefixSumsDirect
abbrev PrefixSumsDirect.L {α : Type} (e : BitEncoding α) := listBitEncoding e
abbrev PrefixSumsDirect.P {α β : Type} (a : BitEncoding α) (b : BitEncoding β) := prodBitEncoding a b
abbrev PrefixSumsDirect.EL := L (P N_prefixSumsDirect N_prefixSumsDirect)

/-- A coded input: vertex count, edge list, shores. -/
abbrev CoreInput := (ℕ × List (ℕ × ℕ)) × List Bool

/-- The graph code of an input. -/
abbrev CoreInput.code (x : CoreInput) : GraphCode := ⟨x.1.1, x.1.2⟩

/-- The shore of a vertex. -/
def CoreInput.side (x : CoreInput) (v : Fin x.1.1) : Bool := x.2.getD v.val false

/-- A good input: a valid graph code with one shore per vertex, plane, with proper shores and
all degrees even. -/
def CoreInput.Good (x : CoreInput) : Prop :=
  ∃ hg : (CoreInput.code x).Valid, x.2.length = x.1.1 ∧
    ((CoreInput.code x).toGraph hg).IsPlane ∧
    ((CoreInput.code x).toGraph hg).ProperSide (CoreInput.side x) ∧
    ∀ v, Even (degree ((CoreInput.code x).toGraph hg) v)

/-- The admissible inputs: the good ones and the empty input. -/
abbrev Admissible := {x : CoreInput // CoreInput.Good x ∨ x = ((0, []), [])}

instance : Inhabited Admissible := ⟨⟨((0, []), []), Or.inr rfl⟩⟩

/-- The encoding of admissible inputs. -/
abbrev admissibleBits : BitEncoding Admissible :=
  BitEncoding.restrict (P (P U EL) (L B_prefixSumsDirect)) fun x => CoreInput.Good x ∨ x = ((0, []), [])

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

/-- The imbalance program on coded inputs: the greedy run, then the reading value. -/
def rawImbalanceProgram (hH : IsRealHadamard H) :
    Program (CoreInput × List Bool) ℤ (P (P (P U EL) (L B_prefixSumsDirect)) (L B_prefixSumsDirect)) Z_prefixSumsDirect := by
  let IE := P (P (P U EL) (L B_prefixSumsDirect)) (L B_prefixSumsDirect)
  let x : Program _ CoreInput IE (P (P U EL) (L B_prefixSumsDirect)) := projectFirst _ _
  let u : Program _ (List Bool) IE (L B_prefixSumsDirect) := projectSecond _ _
  let ne := (projectFirst (P U EL) (L B_prefixSumsDirect)).comp x
  let edges := (projectSecond U EL).comp ne
  let sides := (projectSecond (P U EL) (L B_prefixSumsDirect)).comp x
  let codes := greedyRunProgram.comp ne
  exact (readingValueProgram (q + 1) hH).comp ((edges.fanout sides).fanout (codes.fanout u))

theorem rawImbalanceProgram_run (hH : IsRealHadamard H) (x : CoreInput) (u : List Bool) :
    (rawImbalanceProgram hH).run (x, u) =
      readingValue H x.1.2 x.2 (greedyRun x.1.1 x.1.2) (q + 1) u := by
  obtain ⟨⟨n, e⟩, s⟩ := x
  simp [rawImbalanceProgram]

/-- The prefix imbalance program on admissible inputs. -/
def imbalanceProgram (hH : IsRealHadamard H) :
    Program (Admissible × List Bool) ℤ (P admissibleBits (L B_prefixSumsDirect)) Z_prefixSumsDirect :=
  (rawImbalanceProgram hH).restrictFirstInput
    (predicate := fun x => CoreInput.Good x ∨ x = ((0, []), []))

/-- The depth of the reading tree, in unary: `q + 1` levels per vertex. -/
def depthProgram (q : ℕ) : Program Admissible (List Unit) admissibleBits levelBits := by
  let IE := P (P U EL) (L B_prefixSumsDirect)
  let markers := unaryMarkers.comp ((projectFirst U EL).comp (projectFirst (P U EL) (L B_prefixSumsDirect)))
  let raw : Program CoreInput (List Unit) IE levelBits :=
    (flattenFramedList unitBitEncoding).comp
      ((mapFramedList (constant unitBitEncoding (L unitBitEncoding)
        (List.replicate (q + 1) ()))).comp markers)
  exact raw.restrictInput (predicate := fun x => CoreInput.Good x ∨ x = ((0, []), []))

theorem depthProgram_length (x : Admissible) :
    ((depthProgram q).run x).length = x.val.1.1 * (q + 1) := by
  simp [depthProgram, unaryMarkers]

theorem q_le_two_pow (q : ℕ) : q ≤ 2 ^ (q + 1) :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ q))

theorem side_ofFn (x : CoreInput) (hlen : x.2.length = x.1.1) :
    List.ofFn (CoreInput.side x) = x.2 := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp [CoreInput.side, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- On a good input the imbalance program computes the reading imbalance, in the order of the
greedy run, at every node of the reading tree. -/
theorem readAt_eq (hH : IsRealHadamard H) (hq0 : 0 < q) (x : CoreInput) (hx : CoreInput.Good x) :
    ∃ (hg : (CoreInput.code x).Valid) (ss : List (EulerStep (Fin x.1.1) (Fin x.1.2.length))),
      greedyRun x.1.1 x.1.2 = ss.map EulerStep.code ∧
      FlatState.LegalRun ((CoreInput.code x).toGraph hg) FlatState.initial ss ∧
      (FlatState.initial.run ss : FlatState _ _).alive = ∅ ∧
      ∀ u : List Bool, u.length ≤ x.1.1 * (q + 1) →
        (rawImbalanceProgram hH).run (x, u) =
          readingImbalance (freeWeight ((CoreInput.code x).toGraph hg) H (CoreInput.side x))
            (q + 1) (readingOrder ss) u := by
  obtain ⟨hg, hlen, hp, hs, he⟩ := hx
  obtain ⟨ss, hcode, hss, halive⟩ := greedyRun_spec (g := (CoreInput.code x)) (hg := hg)
  have hfull := halive (CoreInput.side x) hp hs he
  refine ⟨hg, ss, hcode, hss, hfull, fun u hu => ?_⟩
  rw [rawImbalanceProgram_run]
  have := readingValue_eq (g := (CoreInput.code x)) (hg := hg) hH hs hss hfull (Nat.succ_pos q)
    (q_le_two_pow q) hq0 u hu
  rw [show greedyRun x.1.1 x.1.2 = ss.map EulerStep.code from hcode, ← side_ofFn x hlen]
  exact this

theorem imbalance_additive (hH : IsRealHadamard H) (hq0 : 0 < q) (x : Admissible) :
    Additive (readAt (imbalanceProgram hH) x) ((depthProgram q).run x).length := by
  rw [depthProgram_length]
  rcases x.2 with hx | hx
  · obtain ⟨hg, ss, -, hss, hfull, heq⟩ := readAt_eq hH hq0 x.val hx
    have hlen : (readingOrder ss).length = x.val.1.1 :=
      readingOrder_length (g := (CoreInput.code x.val)) hss hfull
    intro u hu
    have h1 := heq u (by omega)
    have h2 := heq (u ++ [false]) (by simp; omega)
    have h3 := heq (u ++ [true]) (by simp; omega)
    simp only [readAt, imbalanceProgram, Program.restrictFirstInput_run]
    rw [h1, h2, h3]
    exact readingImbalance_additive _ _ _ u (by rw [hlen]; exact hu)
  · intro u hu
    rw [hx] at hu
    simp at hu

/-- **A direct pairing of the free `H` sum** (Sections 48 and 49): on
admissible inputs, polynomial-time partner, rank and unrank maps for the leaf witnesses of the
reading imbalance in reverse elimination order. -/
def freeSumDirectPairing (hH : IsRealHadamard H) (hq0 : 0 < q) :
    DirectPairing admissibleBits witnessBits
      (prefixWitnesses (imbalanceProgram hH) (depthProgram q) true)
      (prefixWitnesses (imbalanceProgram hH) (depthProgram q) false) :=
  prefixDirectPairing (imbalanceProgram hH) (depthProgram q) (imbalance_additive hH hq0)

/-- **The witnesses of the pairing are the colourings.** On a good input, the positive
(negative) witnesses are the codes of the colourings with free weight `1` (`-1`), each with rank
zero. -/
theorem mem_freeSumWitnesses (hH : IsRealHadamard H) (hq0 : 0 < q) (x : Admissible)
    (hx : CoreInput.Good x.val) :
    ∃ (hg : (CoreInput.code x.val).Valid)
      (ss : List (EulerStep (Fin x.val.1.1) (Fin x.val.1.2.length))),
      greedyRun x.val.1.1 x.val.1.2 = ss.map EulerStep.code ∧
      ∀ (pos : Bool) (w : List Bool × ℕ),
        w ∈ prefixWitnesses (imbalanceProgram hH) (depthProgram q) pos x ↔
          ∃ a, w = (colouringDigits (q + 1) (readingOrder ss) a, 0) ∧
            freeWeight ((CoreInput.code x.val).toGraph hg) H (CoreInput.side x.val) a =
                if pos then 1 else -1 := by
  obtain ⟨hg, ss, hcode, hss, hfull, heq⟩ := readAt_eq hH hq0 x.val hx
  have hlen : (readingOrder ss).length = x.val.1.1 :=
    readingOrder_length (g := (CoreInput.code x.val)) hss hfull
  have hall := mem_readingOrder hss hfull
  refine ⟨hg, ss, hcode, fun pos w => ?_⟩
  rw [prefixWitnesses, mem_leafWitnesses, depthProgram_length]
  have hpair := (freeSum_pairing hH ((CoreInput.code x.val).toGraph hg) (CoreInput.side x.val)
      (q_le_two_pow q) hall).1
  constructor
  · rintro ⟨hw, hs⟩
    have hwl : w.1.length = x.val.1.1 * (q + 1) := hw.1
    have hf : readAt (imbalanceProgram hH) x w.1 =
        readingImbalance (freeWeight ((CoreInput.code x.val).toGraph hg) H (CoreInput.side x.val))
            (q + 1)
          (readingOrder ss) w.1 := heq w.1 (by omega)
    have hw' : IsWitness (readingImbalance (freeWeight ((CoreInput.code x.val).toGraph hg) H
        (CoreInput.side x.val))
        (q + 1) (readingOrder ss)) ((readingOrder ss).length * (q + 1)) w := by
      rw [hlen]
      exact ⟨hw.1, by rw [← hf]; exact hw.2⟩
    obtain ⟨a, rfl⟩ := (hpair w).mp hw'
    refine ⟨a, rfl, ?_⟩
    rw [hf, readingImbalance_code _ (q_le_two_pow q) hall] at hs
    have h1 := natAbs_freeWeight hH ((CoreInput.code x.val).toGraph hg) (CoreInput.side x.val) a
    cases pos <;> simp at hs ⊢ <;> omega
  · rintro ⟨a, rfl, ha⟩
    have hf : readAt (imbalanceProgram hH) x (colouringDigits (q + 1) (readingOrder ss) a) =
        freeWeight ((CoreInput.code x.val).toGraph hg) H (CoreInput.side x.val) a := by
      rw [show readAt (imbalanceProgram hH) x (colouringDigits (q + 1) (readingOrder ss) a) =
        readingImbalance (freeWeight ((CoreInput.code x.val).toGraph hg) H (CoreInput.side x.val))
            (q + 1)
          (readingOrder ss) (colouringDigits (q + 1) (readingOrder ss) a) from
        heq _ (by rw [length_colouringDigits, hlen]),
        readingImbalance_code _ (q_le_two_pow q) hall]
    refine ⟨⟨by rw [length_colouringDigits, hlen], ?_⟩, ?_⟩
    · rw [hf, ha]
      cases pos <;> simp
    · rw [hf, ha]
      cases pos <;> simp

end

end SymPlGH.Paper.RealHadamard
