module

public import SymPlGH.Paper.Section14PlusDiscPrograms

/-!
# The pieces of a disc of Rule 1 and the chain of its stations (Lemma 14.50, in the proof of Lemma 14.36)

The value of a disc (C1) at a station is a nonzero multiple of the map `Λ_𝐥` of its local labels `𝐥` at the values of
the discs inside, each at its station; the stations are found from the right: the station of the last disc is fixed by
`𝐥`, and the station of every other disc is found from the left block of the disc to its right, which the direction of
its value gives (the space `𝓜` in which the value lies). So the set of the tuples at which the value does not vanish is
the union, over the local labels `𝐥` and the directions `κ` of the discs inside with `Λ_𝐥(dir κ) ≠ 0`, of the tuples
with the local labels `𝐥` at which every disc inside has the direction of `κ` at the station read off `κ`
(`c1Given_iff`, `c1Given_pieces`). The direction of the value is computed from the codes of all the candidate discs
inside, at all stations, by the same chain (`chainLine`, `c1Step`).

* `chainSt`, `chainCodes`, `chainLine`: the chain of the stations read off the codes, the codes at the stations, and
  the code of the line of `Λ_𝐥` at their directions;
* `st_eq_chainSt`: the stations of the discs are those of the chain where the values inside do not vanish;
* `c1Step`: **where the value does not vanish, the values inside at their stations do not vanish and the value is a
  nonzero multiple of the direction of the line computed by the chain**;
* `c1Given_iff`, `c1Given_pieces`: **the set of the nonzero values is the union of the pieces**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

attribute [local instance] Classical.propDecidable

section Chain

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {r : ℕ} [NeZero r] (dir : Fin r → V)
  {B : Type} (blk : V → Option B) {Λs : Type} (start : Λs → B) (step : Λs → ℕ → Option B → B) {k : ℕ}
  (Fm : Λs → (Fin k → Fin r) → MultilinearMap (RingHom.id K) (fun _ : Fin k => V) V)

/-- **The chain of the stations read off the codes** `cs` of the candidate discs inside at all stations: the station
of the last disc is fixed by the local labels; the station of the next disc is found from the left block of the
direction of the code of the disc at its station. -/
def chainSt (l : Λs) (cs : Fin k → B → Fin r) : ℕ → B
  | 0 => start l
  | i + 1 => step l i (if h : i < k then blk (dir (cs ⟨i, h⟩ (chainSt l cs i))) else none)

/-- The codes of the discs inside at the stations of the chain. -/
def chainCodes (l : Λs) (cs : Fin k → B → Fin r) (j : Fin k) : Fin r :=
  cs j (chainSt dir blk start step l cs j)

variable (K) in
/-- **The code of the line of the value computed by the chain**: the code of the line of `Λ_𝐥` at the directions of
the codes at the stations of the chain. -/
def chainLine (l : Λs) (cs : Fin k → B → Fin r) : Fin r :=
  dirCode K dir (Fm l (chainCodes dir blk start step l cs) fun j => dir (chainCodes dir blk start step l cs j))


/-- **The pieces of a disc of Rule 1**: for every good `(𝐥, κ)` (with `Λ_𝐥(dir κ) ≠ 0`), the index of the relation of
the local labels `𝐥` and the indices of the relations of the directions `κ j` of the discs inside at the stations of
the chain. -/
def c1Pieces [Fintype Λs] (idxL : Λs → ℕ) (idxD : Fin k → B → Fin r → ℕ) : List (List ℕ × List ℕ) :=
  (((Finset.univ : Finset (Λs × (Fin k → Fin r))).toList.filter fun p => decide ((Fm p.1 p.2 fun j => dir (p.2 j)) ≠ 0)).map
    fun p => ([], idxL p.1 :: List.ofFn fun j => idxD j (chainSt dir blk start step p.1 (fun j _ => p.2 j) j) (p.2 j)))

omit [NeZero r] in
theorem mem_c1Pieces [Fintype Λs] (idxL : Λs → ℕ) (idxD : Fin k → B → Fin r → ℕ) (pc : List ℕ × List ℕ) :
    pc ∈ c1Pieces dir blk start step Fm idxL idxD ↔ ∃ (l : Λs) (κ : Fin k → Fin r), (Fm l κ fun j => dir (κ j)) ≠ 0 ∧
      pc = ([], idxL l :: List.ofFn fun j => idxD j (chainSt dir blk start step l (fun j _ => κ j) j) (κ j)) := by
  simp only [c1Pieces, List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
    decide_eq_true_eq, Prod.exists]
  exact ⟨fun ⟨l, κ, h, e⟩ => ⟨l, κ, h, e.symm⟩, fun ⟨l, κ, h, e⟩ => ⟨l, κ, h, e.symm⟩⟩

omit [NeZero r] in
theorem c1Pieces_fst [Fintype Λs] (idxL : Λs → ℕ) (idxD : Fin k → B → Fin r → ℕ) :
    ∀ pc ∈ c1Pieces dir blk start step Fm idxL idxD, pc.1 = [] := by
  intro pc h
  obtain ⟨_, _, _, rfl⟩ := (mem_c1Pieces dir blk start step Fm idxL idxD pc).mp h
  rfl

variable {Z : Type} (dom : Z → Prop) (val : Z → V) (loc : Z → Λs) (valJ : Fin k → B → Z → V)
  (codeJ : Fin k → B → Z → Fin r) (om : Z → Fin k → B → Option B) (st : Z → ℕ → B)

omit [AddCommGroup V] [NeZero r] in
/-- The chain of the stations at codes that do not depend on the stations. -/
theorem chainSt_const (l : Λs) (κ : Fin k → Fin r) (i : ℕ) (h : i < k) :
    chainSt dir blk start step l (fun j _ => κ j) (i + 1) = step l i (blk (dir (κ ⟨i, h⟩))) := by
  simp only [chainSt, h, dite_true]

omit [NeZero r] in
/-- **The stations of the discs are those of the chain of the codes** where the values of the discs inside at their
stations do not vanish: at the codes `κ` of the discs at their stations. -/
theorem st_eq_chainSt (hst0 : ∀ z, st z 0 = start (loc z))
    (hstS : ∀ z i (h : i < k), st z (i + 1) = step (loc z) i (om z ⟨i, h⟩ (st z i)))
    (hom : ∀ z, dom z → ∀ j b (a : K) w, valJ j b z ≠ 0 → a ≠ 0 → valJ j b z = a • w → blk w = om z j b)
    (hcode : ∀ z, dom z → ∀ j b, valJ j b z ≠ 0 → ∃ c : K, c ≠ 0 ∧ valJ j b z = c • dir (codeJ j b z))
    {z : Z} (hz : dom z) (κ : Fin k → Fin r)
    (hv : ∀ j : Fin k, valJ j (st z j) z ≠ 0 ∧ codeJ j (st z j) z = κ j) :
    ∀ i, i ≤ k → st z i = chainSt dir blk start step (loc z) (fun j _ => κ j) i
  | 0, _ => hst0 z
  | i + 1, hi => by
      have h : i < k := hi
      rw [hstS z i h, chainSt_const dir blk start step _ κ i h]
      obtain ⟨hne, hk⟩ := hv ⟨i, h⟩
      obtain ⟨c, hc, he⟩ := hcode z hz ⟨i, h⟩ _ hne
      rw [← hom z hz ⟨i, h⟩ _ c _ hne hc he, hk]

omit [NeZero r] in
/-- The stations of the discs are those of the chain of the codes at the stations of the chain, where the values there
do not vanish and have those codes. -/
theorem st_eq_chainSt_of_chain (hst0 : ∀ z, st z 0 = start (loc z))
    (hstS : ∀ z i (h : i < k), st z (i + 1) = step (loc z) i (om z ⟨i, h⟩ (st z i)))
    (hom : ∀ z, dom z → ∀ j b (a : K) w, valJ j b z ≠ 0 → a ≠ 0 → valJ j b z = a • w → blk w = om z j b)
    (hcode : ∀ z, dom z → ∀ j b, valJ j b z ≠ 0 → ∃ c : K, c ≠ 0 ∧ valJ j b z = c • dir (codeJ j b z))
    {z : Z} (hz : dom z) (κ : Fin k → Fin r)
    (hv : ∀ j : Fin k, valJ j (chainSt dir blk start step (loc z) (fun j _ => κ j) j) z ≠ 0 ∧
      codeJ j (chainSt dir blk start step (loc z) (fun j _ => κ j) j) z = κ j) :
    ∀ i, i ≤ k → st z i = chainSt dir blk start step (loc z) (fun j _ => κ j) i
  | 0, _ => hst0 z
  | i + 1, hi => by
      have h : i < k := hi
      have ih := st_eq_chainSt_of_chain hst0 hstS hom hcode hz κ hv i (Nat.le_of_lt h)
      rw [hstS z i h, chainSt_const dir blk start step _ κ i h, ih]
      obtain ⟨hne, hk⟩ := hv ⟨i, h⟩
      obtain ⟨c, hc, he⟩ := hcode z hz ⟨i, h⟩ _ hne
      rw [← hom z hz ⟨i, h⟩ _ c _ hne hc he, hk]

omit [NeZero r] in
/-- The stations of the discs are those of the chain of the codes of the candidate discs at all stations, where the
values of the discs inside at their stations do not vanish. -/
theorem st_eq_chainSt_codes (hst0 : ∀ z, st z 0 = start (loc z))
    (hstS : ∀ z i (h : i < k), st z (i + 1) = step (loc z) i (om z ⟨i, h⟩ (st z i)))
    (hom : ∀ z, dom z → ∀ j b (a : K) w, valJ j b z ≠ 0 → a ≠ 0 → valJ j b z = a • w → blk w = om z j b)
    (hcode : ∀ z, dom z → ∀ j b, valJ j b z ≠ 0 → ∃ c : K, c ≠ 0 ∧ valJ j b z = c • dir (codeJ j b z))
    {z : Z} (hz : dom z) (hJ : ∀ j : Fin k, valJ j (st z j) z ≠ 0) :
    ∀ i, i ≤ k → st z i = chainSt dir blk start step (loc z) (fun j b => codeJ j b z) i
  | 0, _ => hst0 z
  | i + 1, hi => by
      have h : i < k := hi
      have ih := st_eq_chainSt_codes hst0 hstS hom hcode hz hJ i (Nat.le_of_lt h)
      rw [hstS z i h]
      simp only [chainSt, h, dite_true]
      rw [← ih]
      obtain ⟨c, hc, he⟩ := hcode z hz ⟨i, h⟩ _ (hJ ⟨i, h⟩)
      rw [← hom z hz ⟨i, h⟩ _ c _ (hJ ⟨i, h⟩) hc he]

omit [NeZero r] in
/-- A multilinear map at arguments one of which vanishes vanishes. -/
theorem multilinear_args_ne_zero {f : MultilinearMap (RingHom.id K) (fun _ : Fin k => V) V} {x : Fin k → V}
    (h : f x ≠ 0) (j : Fin k) : x j ≠ 0 := fun h0 => h (f.map_coord_zero j h0)

omit [NeZero r] in
/-- A multilinear map at nonzero multiples of arguments is the product of the scalars times the map. -/
theorem multilinear_smul_args (f : MultilinearMap (RingHom.id K) (fun _ : Fin k => V) V) (x y : Fin k → V)
    (c : Fin k → K) (h : ∀ j, x j = c j • y j) : f x = (∏ j, c j) • f y := by
  rw [show x = fun j => c j • y j from funext h, MultilinearMap.map_smul_univ]
  rfl

theorem prod_ne_zero_of {c : Fin k → K} (hc : ∀ j, c j ≠ 0) : (∏ j, c j) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => hc j

/-- **The step of the recursion of the codes at a disc of Rule 1**: where the value does not vanish, the values inside
at their stations do not vanish, and the value is a nonzero multiple of the direction of the line computed by the chain
from the codes of the candidate discs inside at all stations. -/
theorem c1Step
    (hval : ∀ z, dom z → (∀ j : Fin k, valJ j (st z j) z ≠ 0) →
      ∃ a : K, a ≠ 0 ∧ val z = a • Fm (loc z) (fun j => codeJ j (st z j) z) fun j => valJ j (st z j) z)
    (hzero : ∀ z, dom z → (∃ j : Fin k, valJ j (st z j) z = 0) → val z = 0)
    (hst0 : ∀ z, st z 0 = start (loc z))
    (hstS : ∀ z i (h : i < k), st z (i + 1) = step (loc z) i (om z ⟨i, h⟩ (st z i)))
    (hom : ∀ z, dom z → ∀ j b (a : K) w, valJ j b z ≠ 0 → a ≠ 0 → valJ j b z = a • w → blk w = om z j b)
    (hcode : ∀ z, dom z → ∀ j b, valJ j b z ≠ 0 → ∃ c : K, c ≠ 0 ∧ valJ j b z = c • dir (codeJ j b z))
    (hrange : ∀ z, dom z → lineDir K (val z) ∈ Set.range dir) {z : Z} (hz : dom z) (hne : val z ≠ 0) :
    (∀ j : Fin k, valJ j (st z j) z ≠ 0) ∧
      ∃ c : K, c ≠ 0 ∧ val z = c • dir (chainLine K dir blk start step Fm (loc z) fun j b => codeJ j b z) := by
  have hJ : ∀ j : Fin k, valJ j (st z j) z ≠ 0 := fun j h0 => hne (hzero z hz ⟨j, h0⟩)
  refine ⟨hJ, ?_⟩
  obtain ⟨a, ha, hv⟩ := hval z hz hJ
  have hst := st_eq_chainSt_codes dir blk start step dom loc valJ codeJ om st hst0 hstS hom hcode hz hJ
  choose c hc hcv using fun j => hcode z hz j _ (hJ j)
  have hcodes : chainCodes dir blk start step (loc z) (fun j b => codeJ j b z) = fun j => codeJ j (st z j) z := by
    funext j
    simp only [chainCodes, ← hst j (Nat.le_of_lt j.isLt)]
  set X := Fm (loc z) (fun j => codeJ j (st z j) z) fun j => dir (codeJ j (st z j) z) with hX
  have e : Fm (loc z) (fun j => codeJ j (st z j) z) (fun j => valJ j (st z j) z) = (∏ j, c j) • X :=
    multilinear_smul_args _ _ _ c hcv
  have hp := prod_ne_zero_of hc
  have hval' : val z = (a * ∏ j, c j) • X := by rw [hv, e, smul_smul]
  have hl : lineDir K X ∈ Set.range dir := by
    have := hrange z hz
    rwa [hval', show lineDir K ((a * ∏ j, c j) • X) = lineDir K X from
      (lineDir_eq_iff _ _).mpr (projectiveRay_smul_nonzero K _ (mul_ne_zero ha hp) X)] at this
  obtain ⟨c', hc', hX'⟩ := eq_smul_dir_dirCode (K := K) (dir := dir) hl
  refine ⟨(a * ∏ j, c j) * c', mul_ne_zero (mul_ne_zero ha hp) hc', ?_⟩
  have hline : chainLine K dir blk start step Fm (loc z) (fun j b => codeJ j b z) = dirCode K dir X := by
    unfold chainLine
    rw [hcodes]
  rw [hline]
  calc val z = (a * ∏ j, c j) • X := hval'
    _ = (a * ∏ j, c j) • c' • dir (dirCode K dir X) := by rw [← hX']
    _ = _ := by rw [smul_smul]

omit [NeZero r] in
/-- **The set of the nonzero values of a disc of Rule 1 is the union of its pieces**: the tuples of the domain with
local labels `𝐥` at which every disc inside, at the station read off the directions `κ` by the chain, does not vanish
and has the direction `κ`, over the good `(𝐥, κ)`: `Λ_𝐥(dir κ) ≠ 0`. -/
theorem c1Given_iff
    (hval : ∀ z, dom z → (∀ j : Fin k, valJ j (st z j) z ≠ 0) →
      ∃ a : K, a ≠ 0 ∧ val z = a • Fm (loc z) (fun j => codeJ j (st z j) z) fun j => valJ j (st z j) z)
    (hzero : ∀ z, dom z → (∃ j : Fin k, valJ j (st z j) z = 0) → val z = 0)
    (hst0 : ∀ z, st z 0 = start (loc z))
    (hstS : ∀ z i (h : i < k), st z (i + 1) = step (loc z) i (om z ⟨i, h⟩ (st z i)))
    (hom : ∀ z, dom z → ∀ j b (a : K) w, valJ j b z ≠ 0 → a ≠ 0 → valJ j b z = a • w → blk w = om z j b)
    (hcode : ∀ z, dom z → ∀ j b, valJ j b z ≠ 0 → ∃ c : K, c ≠ 0 ∧ valJ j b z = c • dir (codeJ j b z)) (z : Z) :
    (dom z ∧ val z ≠ 0) ↔ dom z ∧ ∃ (l : Λs) (κ : Fin k → Fin r), (Fm l κ fun j => dir (κ j)) ≠ 0 ∧ loc z = l ∧
      ∀ j : Fin k, valJ j (chainSt dir blk start step l (fun j _ => κ j) j) z ≠ 0 ∧
        codeJ j (chainSt dir blk start step l (fun j _ => κ j) j) z = κ j := by
  constructor
  · rintro ⟨hz, hne⟩
    have hJ : ∀ j : Fin k, valJ j (st z j) z ≠ 0 := fun j h0 => hne (hzero z hz ⟨j, h0⟩)
    obtain ⟨a, ha, hv⟩ := hval z hz hJ
    set κ : Fin k → Fin r := fun j => codeJ j (st z j) z
    have hst := st_eq_chainSt dir blk start step dom loc valJ codeJ om st hst0 hstS hom hcode hz κ
      (fun j => ⟨hJ j, rfl⟩)
    choose c hc hcv using fun j => hcode z hz j _ (hJ j)
    refine ⟨hz, loc z, κ, ?_, rfl, fun j => ?_⟩
    · have e := multilinear_smul_args (Fm (loc z) κ) _ (fun j => dir (κ j)) c hcv
      intro h0
      exact hne (by rw [hv, e, h0, smul_zero, smul_zero])
    · rw [← hst j (Nat.le_of_lt j.isLt)]
      exact ⟨hJ j, rfl⟩
  · rintro ⟨hz, l, κ, hgood, rfl, hv⟩
    refine ⟨hz, ?_⟩
    have hst := st_eq_chainSt_of_chain dir blk start step dom loc valJ codeJ om st hst0 hstS hom hcode hz κ hv
    have hv' : ∀ j : Fin k, valJ j (st z j) z ≠ 0 ∧ codeJ j (st z j) z = κ j := fun j => by
      rw [hst j (Nat.le_of_lt j.isLt)]; exact hv j
    choose c hc hcv using fun j => hcode z hz j _ (hv' j).1
    obtain ⟨a, ha, hval'⟩ := hval z hz fun j => (hv' j).1
    have hκ : (fun j => codeJ j (st z j) z) = κ := funext fun j => (hv' j).2
    have e := multilinear_smul_args (Fm (loc z) κ) (fun j => valJ j (st z j) z) (fun j => dir (κ j)) c
      (fun j => by rw [hcv j, (hv' j).2])
    rw [hval', hκ, e, smul_smul]
    exact smul_ne_zero (mul_ne_zero ha (prod_ne_zero_of hc)) hgood

omit [NeZero r] in
/-- **The pieces of a disc of Rule 1 as lists of indices** (the fact `hgiven` of the list of the fold): when the
relation `Rl (idxL 𝐥)` is the set of the tuples of the domain with local labels `𝐥` and the relation `Rl (idxD j b κ)`
the set of the tuples of the domain at which the disc `j` at the station `b` does not vanish and has the direction `κ`
(at the stations of the good pieces),
the set of the nonzero values is the union of the pieces, one for every good `(𝐥, κ)`. -/
theorem c1Given_pieces [Fintype Λs] [DecidableEq Λs]
    (hval : ∀ z, dom z → (∀ j : Fin k, valJ j (st z j) z ≠ 0) →
      ∃ a : K, a ≠ 0 ∧ val z = a • Fm (loc z) (fun j => codeJ j (st z j) z) fun j => valJ j (st z j) z)
    (hzero : ∀ z, dom z → (∃ j : Fin k, valJ j (st z j) z = 0) → val z = 0)
    (hst0 : ∀ z, st z 0 = start (loc z))
    (hstS : ∀ z i (h : i < k), st z (i + 1) = step (loc z) i (om z ⟨i, h⟩ (st z i)))
    (hom : ∀ z, dom z → ∀ j b (a : K) w, valJ j b z ≠ 0 → a ≠ 0 → valJ j b z = a • w → blk w = om z j b)
    (hcode : ∀ z, dom z → ∀ j b, valJ j b z ≠ 0 → ∃ c : K, c ≠ 0 ∧ valJ j b z = c • dir (codeJ j b z))
    (Rl : ℕ → Z → Prop) (idxL : Λs → ℕ) (idxD : Fin k → B → Fin r → ℕ)
    (hL : ∀ l z, Rl (idxL l) z ↔ dom z ∧ loc z = l)
    (hD : ∀ (l : Λs) (κ : Fin k → Fin r), (Fm l κ fun j => dir (κ j)) ≠ 0 → ∀ j z,
      Rl (idxD j (chainSt dir blk start step l (fun j _ => κ j) j) (κ j)) z ↔
        dom z ∧ valJ j (chainSt dir blk start step l (fun j _ => κ j) j) z ≠ 0 ∧
          codeJ j (chainSt dir blk start step l (fun j _ => κ j) j) z = κ j) (z : Z) :
    (dom z ∧ val z ≠ 0) ↔ dom z ∧ ∃ pc ∈ c1Pieces dir blk start step Fm idxL idxD, ∀ j ∈ pc.2, Rl j z := by
  rw [c1Given_iff dir blk start step Fm dom val loc valJ codeJ om st hval hzero hst0 hstS hom hcode z]
  refine and_congr_right fun hz => ⟨?_, ?_⟩
  · rintro ⟨l, κ, hgood, hl, hv⟩
    refine ⟨_, (mem_c1Pieces dir blk start step Fm idxL idxD _).mpr ⟨l, κ, hgood, rfl⟩, fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (hL l z).mpr ⟨hz, hl⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
      exact (hD l κ hgood i z).mpr ⟨hz, hv i⟩
  · rintro ⟨pc, hpc, hall⟩
    obtain ⟨l, κ, hgood, rfl⟩ := (mem_c1Pieces dir blk start step Fm idxL idxD _).mp hpc
    refine ⟨l, κ, hgood, ((hL l z).mp (hall _ List.mem_cons_self)).2, fun i => ?_⟩
    have := (hD l κ hgood i z).mp (hall _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
    exact this.2

end Chain

end SymPlGH.Paper.Section14Record
