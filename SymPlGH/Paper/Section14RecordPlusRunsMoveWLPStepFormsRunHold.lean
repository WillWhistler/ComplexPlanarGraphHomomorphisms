module

public import SymPlGH.Paper.Section14RecordPlusRunsFormBaseVector
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFormsRunSame
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTargets

/-!
# The runs of a map whose source legs end at markers, applied to a base vector (Lemma 14.11, (B5);
Lemma 14.39, the stored forms)

A map `D` whose source letters, one for each leg `j`, each lie on a run of three letters `(o + j, 0)`, `(o + j, 1)`,
`(o + n + 1, j)` that ends at the marker of the leg `j` (`holdCls`), with no target letter and no occurrence on these
runs, applied to a base vector `G`, is the node `G ; D`, and `D` is its map: the displacement letters of the map are
the letters of these runs (`holdNew`), those of the node the letters of `G` and those of the map moved past it, and
every other letter, join, marker and occurrence of `D` stands at its place moved past `G`
(`formRunsX_holdVector`). This is the shape of the map of the emitted vector, the gathering map of the other wire
beside the cup of the exposed wire (`holdShape_cupLeft`, `holdShape_cupRight`): with the cup on the left, the legs are
moved by one leaf (`o = 1`); with the cup on the right, they are not (`o = 0`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The letters of the run of the source leg `j`** of a map whose legs start at the leaf `o`, with `n` legs: the
two letters of the marker of the leg and the input `j` of the local tensor at the leaf `o + n + 1`. -/
def holdCls (o n j : ℕ) (x : ℕ × ℕ) : Prop := x = (o + j, 0) ∨ x = (o + j, 1) ∨ x = (o + n + 1, j)

/-- The displacement letters of the map. -/
def holdNew (o n : ℕ) (x : ℕ × ℕ) : Prop := ∃ j < n, holdCls o n j x

/-- The displacement letters of the node: the letters of the base vector (its `L` leaves) and those of the map moved
past it. -/
def holdNewC (L o n : ℕ) (x : ℕ × ℕ) : Prop := x.1 < L ∨ (L ≤ x.1 ∧ holdNew o n (unshiftL L x))

/-- **The shape of a map whose source legs end at markers** (see the head of the file). -/
structure HoldShape (W : WordProgram) (r : Record) (D : CExpr P.R.signature) (o n : ℕ) : Prop where
  src : runSrc W D 0 = (List.range n).map (fun j => ((o + j, 0), false))
  linked : ∀ j < n, ∀ x y, LinkedAt W D 0 x y → (holdCls o n j x ↔ holdCls o n j y)
  toSrc : ∀ j < n, ∀ x, holdCls o n j x → LinkedAt W D 0 x (o + j, 0)
  markerNe : ∀ e ∈ markers D, e.1 ≠ o + n + 1
  marker : ∀ j < n, ∃ e ∈ markers D, e.1 = o + j
  tgtNot : ∀ vb ∈ runTgt W D 0, ∀ j < n, ¬ holdCls o n j vb.1
  occNot : ∀ q < r.program.length, ∀ p x, OccLetter W D (Cat.flatAddr r.program q) p x → ∀ j < n, ¬ holdCls o n j x

section Vector

variable {r : Record} (i' : ℕ) (k' : Fin P.R.signature.coupons) (v' : Word) (D : CExpr P.R.signature) (o n : ℕ)

/-- **The runs of a map whose source legs end at markers, applied to a base vector, follow those of the node** (see
the head of the file). -/
theorem formRunsX_holdVector (hD : HoldShape (Cat := Cat) (Cat.plusProgram r.program) r D o n)
    (hv'L : ∀ a ∈ v', a ∈ Cat.letters)
    (hpos : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q →
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length)
    (hsh : Record.NoShOcc Cat K r (.comp (baseVecE (Cat := Cat) (r := r) i' k' v') D)) :
    FormRunsX Cat K r D (.comp (baseVecE (Cat := Cat) (r := r) i' k' v') D)
      (shiftL (leafCount (baseVecE (Cat := Cat) (r := r) i' k' v')))
      (unshiftL (leafCount (baseVecE (Cat := Cat) (r := r) i' k' v')))
      (fun _ B => shiftB (leafCount (baseVecE (Cat := Cat) (r := r) i' k' v')) B)
      (fun _ B => unshiftB (leafCount (baseVecE (Cat := Cat) (r := r) i' k' v')) B)
      (holdNew o n) (holdNewC (leafCount (baseVecE (Cat := Cat) (r := r) i' k' v')) o n) := by
  set W := Cat.plusProgram r.program with hW
  set G := baseVecE (Cat := Cat) (r := r) i' k' v' with hG
  set L := leafCount G with hL
  have hS := hD.src
  have linkD : ∀ {j : ℕ}, j < n → ∀ {x y : ℕ × ℕ}, LinkedAt W D 0 x y → (holdCls o n j x ↔ holdCls o n j y) :=
    fun hj _ _ h => hD.linked _ hj _ _ h
  have newD : ∀ {x y : ℕ × ℕ}, LinkedAt W D 0 x y → (holdNew o n x ↔ holdNew o n y) := by
    intro x y h
    unfold holdNew
    exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, (linkD hj h).mp hx⟩, fun ⟨j, hj, hy⟩ => ⟨j, hj, (linkD hj h).mpr hy⟩⟩
  have toSrc : ∀ {j : ℕ}, j < n → ∀ {x : ℕ × ℕ}, holdCls o n j x → LinkedAt W D 0 x (o + j, 0) :=
    fun hj _ hx => hD.toSrc _ hj _ hx
  have notTgt : ∀ vb ∈ runTgt W D 0, ¬ holdNew o n vb.1 := by
    rintro vb hvb ⟨j, hj, h⟩; exact hD.tgtNot vb hvb j hj h
  have tgtE : runTgt W (.comp G D) 0 = (runTgt W D 0).map (shiftLB L) := by
    show runTgt W D (0 + L) = _; rw [runTgt_zero_add]
  have srcIdx : ∀ {kk : ℕ} {y : ℕ × ℕ} {b : Bool}, (runSrc W D 0)[kk]? = some (y, b) → kk < n ∧ y = (o + kk, 0) := by
    intro kk y b h
    rw [hS] at h
    obtain ⟨hk, h⟩ := getElem?_map_range h
    simp only [Prod.mk.injEq] at h
    exact ⟨hk, h.1⟩
  have srcMem : ∀ {y : ℕ × ℕ} {b : Bool}, (y, b) ∈ runSrc W D 0 → ∃ m < n, y = (o + m, 0) := by
    intro y b h
    rw [hS] at h
    obtain ⟨m, hm, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    exact ⟨m, List.mem_range.mp hm, he.1.symm⟩
  have srcLetter : ∀ {j : ℕ}, j < n → RunEndPt.letter W D (.src j) = (o + j, 0) := by
    intro j hj
    show ((runSrc W D 0).getD j ((0, 0), false)).1 = _
    rw [hS, List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
  have gLt : ∀ {kk : ℕ} {x : ℕ × ℕ} {a : Bool}, (runTgt W G 0)[kk]? = some (x, a) → x.1 < L := by
    intro kk x a h
    have := letterAt_range (runTgt_letter (ws := W) G 0 _ (List.mem_of_getElem? h))
    simpa using this.2
  -- the joins of the node keep its displacement letters
  have joinC : ∀ x y, JoinsAt W (.comp G D) 0 x y → (holdNewC L o n x ↔ holdNewC L o n y) := by
    intro x y h
    rcases joinsAt_comp0 G D h with ⟨hx, hy, -⟩ | ⟨hx, hy, h⟩ | ⟨kk, a, b, y₀, hx, hy, rfl⟩
    · exact iff_of_true (.inl hx) (.inl hy)
    · have := newD (Relation.EqvGen.rel _ _ h)
      unfold holdNewC
      constructor
      · rintro (h | ⟨-, h⟩)
        · omega
        · exact .inr ⟨hy, this.mp h⟩
      · rintro (h | ⟨-, h⟩)
        · omega
        · exact .inr ⟨hx, this.mpr h⟩
    · obtain ⟨hk, rfl⟩ := srcIdx hy
      refine iff_of_true (.inl (gLt hx)) (.inr ⟨by simp only [shiftL]; omega, ?_⟩)
      rw [unshiftL_shiftL]; exact ⟨kk, hk, .inl rfl⟩
  have linkC : ∀ {x y}, LinkedAt W (.comp G D) 0 x y → (holdNewC L o n x ↔ holdNewC L o n y) :=
    fun h => eqvGen_closed_iff joinC h
  -- the letter of a marker in a displacement class is the source letter of the class
  have mkCls : ∀ {j : ℕ}, j < n → ∀ {e : ℕ × ℕ × (ℕ × Bool)}, e ∈ markers D → holdCls o n j (e.1, 0) → e.1 = o + j := by
    intro j hj e he hcl
    have := hD.markerNe e he
    rcases hcl with h' | h' | h' <;> simp only [Prod.mk.injEq] at h' <;> omega
  have srcCls : ∀ {j m : ℕ}, j < n → m < n → holdCls o n j (o + m, 0) → m = j := by
    intro j m hj hm hcl
    rcases hcl with h' | h' | h' <;> simp only [Prod.mk.injEq] at h' <;> omega
  -- the end points of a displacement run of the map
  have endCls : ∀ {j : ℕ}, j < n → ∀ {c : RunEndPt}, c.Valid W D → holdCls o n j (c.letter W D) →
      c = .marker (o + j) ∨ c = .src j := by
    intro j hj c hc hcl
    rcases c with oo | kk
    · obtain ⟨e, he, rfl⟩ := hc
      exact .inl (by rw [mkCls hj he hcl])
    · have hk : kk < n := by
        have : kk < (runSrc W D 0).length := hc
        rw [hS] at this; simpa using this
      rw [srcLetter hk] at hcl
      exact .inr (by rw [srcCls hj hk hcl])
  have hfa : ∀ q, q < r.program.length → Cat.flatAddr r.program q < Cat.n0 r.program :=
    fun q hq => Cat.flatAddr_lt r.program q hq
  have gB : ∀ q, q < r.program.length → 0 < (W.word (Cat.flatAddr r.program q)).length → ∀ {B : OccBlock},
      OccAt W (.comp G D) (Cat.flatAddr r.program q) B →
        L ≤ B.leaf ∧ OccAt W D (Cat.flatAddr r.program q) (unshiftB L B) := by
    intro q hq hp B h
    rcases occAt_comp0' h with ⟨-, h⟩ | h
    · exact absurd h (wrapOcc_noOcc hp (hfa q hq) i' 0 k' [] v' (by simp) hv'L B)
    · exact h
  refine ⟨fun x y h hx => (newD h).mp hx, fun x y h hx => (linkC h).mp hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- newSrc
    rintro x ⟨b, hb⟩
    obtain ⟨m, hm, rfl⟩ := srcMem hb
    exact ⟨m, hm, .inl rfl⟩
  · -- newTgtM
    exact notTgt
  · -- newTgtC
    intro vb h
    rw [tgtE] at h
    obtain ⟨vb₀, h0, rfl⟩ := List.mem_map.mp h
    rintro (h | ⟨-, h⟩)
    · simp only [shiftLB, shiftL] at h; omega
    · rw [show (shiftLB L vb₀).1 = shiftL L vb₀.1 from rfl, unshiftL_shiftL] at h
      exact notTgt _ h0 h
  · -- newRuns
    rintro x - ⟨j, hj, hx⟩
    obtain ⟨e, he, he1⟩ := hD.marker j hj
    refine ⟨.marker (o + j), .src j, by simp, ⟨e, he, he1⟩,
      (by show j < (runSrc W D 0).length; rw [hS]; simpa using hj), toSrc hj hx, ?_,
      fun c hc hl => endCls hj hc ((linkD hj hl).mp hx)⟩
    rw [srcLetter hj]; exact toSrc hj hx
  · -- newStart
    rintro x - ⟨j, hj, hx⟩
    refine existsUnique_srcStart_of
      (st := fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) ?_
    refine ⟨(o + j, 0), ⟨.inr (by rw [hS]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), toSrc hj hx⟩, ?_⟩
    rintro a ⟨hc, hl⟩
    have ha := (linkD hj hl).mp hx
    rcases hc with ⟨e, he, rfl, -⟩ | hsrc
    · rw [mkCls hj he ha]
    · obtain ⟨m, hm, rfl⟩ := srcMem hsrc
      rw [srcCls hj hm ha]
  · -- letter
    intro x hx hn
    refine ⟨letterAt_comp.mpr (.inr ?_), ?_⟩
    · rw [Nat.zero_add]; exact (letterAt_offset W D L x).mpr hx
    · rintro (h | ⟨-, h⟩)
      · simp only [shiftL] at h; omega
      · rw [unshiftL_shiftL] at h; exact hn h
  · -- join
    intro a b φ h hn
    rcases joinsAt_comp0 G D ⟨φ, h⟩ with ⟨ha, -, -⟩ | ⟨-, -, h⟩ | ⟨kk, _, _, _, hx, -, -⟩
    · exact absurd (.inl ha) hn
    · exact Relation.EqvGen.rel _ _ h
    · exact absurd (.inl (gLt hx)) hn
  · -- join'
    exact fun a b φ h _ => linkedAt_comp_right0 (Relation.EqvGen.rel _ _ ⟨φ, h⟩)
  · -- bf
    intro x _ _
    rw [unshiftL_shiftL]; exact Relation.EqvGen.refl _
  · -- tgt
    rw [tgtE, List.map_map]; rfl
  · -- tgtFwd
    exact fun vb _ => unshiftL_shiftL _ _
  · -- marker
    intro e he _
    refine ⟨(e.1 + L, e.2), ?_, rfl, ?_, rfl, rfl, rfl⟩
    · exact mem_markers_comp.mpr (.inr ⟨e, he, rfl⟩)
    · simp only [unshiftL, Prod.mk.injEq, and_true]; omega
  · -- marker'
    intro e₀ he hn
    rcases mem_markers_comp.mp he with he | ⟨e, he', rfl⟩
    · exact absurd (.inl (markers_lt he)) hn
    · refine ⟨e, he', fun h => hn (.inr ⟨by simp only; omega, ?_⟩), rfl, ?_⟩
      · have e1 : unshiftL L (e.1 + leafCount G, 0) = (e.1, 0) := by
          simp only [unshiftL, Prod.mk.injEq, and_true]; omega
        rw [e1]; exact h
      · simp only [unshiftL, Prod.mk.injEq, and_true]; omega
  · -- occ
    intro q p x hq _ h
    exact ⟨fun ⟨j, hj, hc⟩ => hD.occNot q hq.1 p x h j hj hc, _, occLetter_comp_right0 h, Relation.EqvGen.refl _⟩
  · -- sharedNoOcc
    exact fun q p x hq h => hsh q hq p _ (occLetter_comp_right0 h)
  · -- block
    exact fun q _ _ B h => occAt_comp_right0 h
  · -- step
    intro q hq hs B B' hB hB' hst
    have hp := hpos q hq hs
    rcases chainStep_comp0_cases G D hp hst with ⟨h1, -, -⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
    · exact absurd (gB q hq hp hB).1 (by omega)
    · exact Relation.EqvGen.rel _ _ ⟨(gB q hq hp hB).2, (gB q hq hp hB').2, h⟩
    · obtain ⟨kk, a, b, hx, -⟩ := h 0 hp
      have := gLt hx
      rw [blockLetter_fst] at this
      exact absurd (gB q hq hp hB).1 (by omega)
  · -- backFwd
    intro q _ _ B _
    rw [unshiftB_shiftB]; exact Relation.EqvGen.refl _
  · -- tgtBlock
    intro q hq hs B ks hB hks
    have hp := hpos q hq hs
    obtain ⟨hl, hB'⟩ := gB q hq hp hB
    refine ⟨unshiftB L B, hB', fun p hp' => ?_, Relation.EqvGen.refl _⟩
    obtain ⟨a, ha⟩ := hks p hp'
    rw [tgtE, List.getElem?_map] at ha
    cases hk : (runTgt W D 0)[ks p]? with
    | none => rw [hk] at ha; cases ha
    | some vb =>
      rw [hk] at ha
      simp only [Option.map_some, Option.some.injEq, shiftLB, Prod.mk.injEq] at ha
      refine ⟨a, ?_⟩
      rw [blockLetter_unshift, ← ha.1, unshiftL_shiftL, ← ha.2]

end Vector

/-! ## The shape of a map with a first part whose source legs end at markers -/

section Prefix

variable {r : Record} {W : WordProgram}

theorem holdCls_le {o n j : ℕ} (hj : j < n) {x : ℕ × ℕ} (h : holdCls o n j x) : x.1 ≤ o + n + 1 := by
  rcases h with rfl | rfl | rfl <;> simp only <;> omega

/-- **A map whose first part has the shape has the shape.** -/
theorem HoldShape.of_prefix {Pf Y : CExpr P.R.signature} {o n : ℕ}
    (hsrc : runSrc W Pf 0 = (List.range n).map (fun j => ((o + j, 0), false)))
    (hjoin : ∀ j < n, ∀ x y, JoinsAt W Pf 0 x y → (holdCls o n j x ↔ holdCls o n j y))
    (hto : ∀ j < n, ∀ x, holdCls o n j x → LinkedAt W Pf 0 x (o + j, 0))
    (hmkNe : ∀ e ∈ markers Pf, e.1 ≠ o + n + 1) (hmk : ∀ j < n, ∃ e ∈ markers Pf, e.1 = o + j)
    (htgt : ∀ vb ∈ runTgt W Pf 0, ∀ j < n, ¬ holdCls o n j vb.1) (hlen : o + n + 2 ≤ leafCount Pf)
    (hocc : ∀ q < r.program.length, ∀ p x, OccLetter W Pf (Cat.flatAddr r.program q) p x →
      ∀ j < n, ¬ holdCls o n j x) :
    HoldShape (Cat := Cat) W r (.comp Pf Y) o n := by
  have far : ∀ j < n, ∀ x : ℕ × ℕ, leafCount Pf ≤ x.1 → ¬ holdCls o n j x := fun j hj x hx h => by
    have := holdCls_le hj h; omega
  refine ⟨hsrc, fun j hj x y h => ?_, fun j hj x hx => LinkedAt.comp_left (hto j hj x hx), ?_, ?_, ?_, ?_⟩
  · refine eqvGen_closed_iff (fun a b hab => ?_) h
    rcases joinsAt_comp0 Pf Y hab with ⟨-, -, h⟩ | ⟨ha, hb, -⟩ | ⟨kk, a', b', y₀, ha, -, rfl⟩
    · exact hjoin j hj a b h
    · exact iff_of_false (far j hj a ha) (far j hj b hb)
    · exact iff_of_false (htgt _ (List.mem_of_getElem? ha) j hj) (far j hj _ (by simp [shiftL]))
  · intro e he
    rcases mem_markers_comp.mp he with he | ⟨e', -, rfl⟩
    · exact hmkNe e he
    · simp only; omega
  · intro j hj
    obtain ⟨e, he, h⟩ := hmk j hj
    exact ⟨e, mem_markers_comp.mpr (.inl he), h⟩
  · intro vb hvb j hj
    rw [runTgt_comp0] at hvb
    obtain ⟨vb₀, -, rfl⟩ := List.mem_map.mp hvb
    exact far j hj _ (by simp [shiftLB, shiftL])
  · intro q hq p x hx j hj
    rcases occLetter_comp0 hx with ⟨-, h⟩ | ⟨hl, -⟩
    · exact hocc q hq p x h j hj
    · exact far j hj x hl

end Prefix

theorem holdCls_zero {n j : ℕ} {x : ℕ × ℕ} : holdCls 0 n j x ↔ baseCls n j x := by
  simp [holdCls, baseCls]

theorem holdCls_shift {o n j : ℕ} {x : ℕ × ℕ} : holdCls o n j (shiftL o x) ↔ baseCls n j x := by
  obtain ⟨a, b⟩ := x
  simp only [holdCls, baseCls, shiftL, Prod.mk.injEq]
  omega

section Gather

variable {r : Record} (i : ℕ) (k : Fin P.R.signature.coupons) (u v : Word)
  (hE : portWordAt (Cat.plusProgram r.program) (Cat.emptyAddr r.program, false) = [])
  (hu : ∀ a ∈ u, (portWordAt (Cat.plusProgram r.program) (Cat.leafAddr r.program a, true)).length = 1)
  (hin : (P.R.signature.input k).length = u.length)
include hE hu hin

/-- The local tensor with its markers. -/
abbrev holdW : CExpr P.R.signature := Cat.wrapOcc r.program (Cat.legTag r.program i 0) k u v

/-- The joins inside the local tensor keep the classes of the legs. -/
theorem holdW_joins {j : ℕ} (hj : j < u.length) {x y : ℕ × ℕ}
    (h : JoinsAt (Cat.plusProgram r.program) (holdW (Cat := Cat) (r := r) i k u v) 0 x y) :
    baseCls u.length j x ↔ baseCls u.length j y := by
  obtain ⟨φ, h⟩ := h
  exact baseCls_joins (Cat := Cat) (r := r) i k u v (holdW (Cat := Cat) (r := r) i k u v) hE hu hin hj
    ⟨φ, Or.inl h⟩

/-- Every letter of the class of a leg lies on the run of its source letter, inside the local tensor. -/
theorem holdW_toSrc {j : ℕ} (hj : j < u.length) {x : ℕ × ℕ} (hx : baseCls u.length j x) :
    LinkedAt (Cat.plusProgram r.program) (holdW (Cat := Cat) (r := r) i k u v) 0 x (j, 0) := by
  set W := Cat.plusProgram r.program
  set A₀ := markersOn Cat r.program i 0 u with hA₀
  set A₁ := markersOn Cat r.program i u.length v with hA₁
  have hI : holdW (Cat := Cat) (r := r) i k u v = .comp A₀ (.comp (.occ k) A₁) := rfl
  have l0 : leafCount A₀ = u.length + 1 := leafCount_markersOn i 0 u
  obtain ⟨-, -, -, -, h5⟩ := markersOn_facts i hE u hu 0 0
  have m01 : LinkedAt W (holdW (Cat := Cat) (r := r) i k u v) 0 (j, 0) (j, 1) := by
    have := h5 j hj
    simp only [Nat.zero_add] at this
    rw [hI]; exact LinkedAt.comp_left this
  have hT0 : runTgt W A₀ 0 = (List.range u.length).map (fun j => ((0 + j, 1), false)) :=
    runTgt_markersOn i hE u hu 0 0
  have j1 : LinkedAt W (holdW (Cat := Cat) (r := r) i k u v) 0 (j, 1) (u.length + 1, j) := by
    rw [hI]
    refine Relation.EqvGen.rel _ _ ⟨false, Or.inr (Or.inr ⟨j, false, false, ?_, ?_, rfl⟩)⟩
    · rw [hT0]; simp [hj]
    · show (lettersAt _ _ _)[j]? = _
      rw [hin, Nat.zero_add, l0]; simp [lettersAt, hj]
  rcases hx with rfl | rfl | rfl
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.symm _ _ m01
  · exact Relation.EqvGen.symm _ _ (m01.trans _ _ _ j1)

/-- The source of the local tensor. -/
theorem holdW_src : runSrc (Cat.plusProgram r.program) (holdW (Cat := Cat) (r := r) i k u v) 0 =
    (List.range u.length).map (fun j => ((j, 0), false)) :=
  runSrc_baseMapE (Cat := Cat) (r := r) i k u v (holdW (Cat := Cat) (r := r) i k u v) hE hu

omit hin in
/-- The markers of the local tensor: one on each source leg, none at the tensor. -/
theorem holdW_markers :
    (∀ e ∈ markers (holdW (Cat := Cat) (r := r) i k u v), e.1 ≠ u.length + 1) ∧
      ∀ j < u.length, ∃ e ∈ markers (holdW (Cat := Cat) (r := r) i k u v), e.1 = j := by
  refine ⟨fun e he => ?_, fun j hj => ?_⟩
  · rcases markers_baseMapE_ne (Cat := Cat) (r := r) i k u v (holdW (Cat := Cat) (r := r) i k u v)
      (mem_markers_comp.mpr (.inl he)) with h | h <;> omega
  · obtain ⟨e, he, h⟩ := exists_markers_baseMapE (Cat := Cat) (r := r) i k u v
      (holdW (Cat := Cat) (r := r) i k u v) hj
    rcases mem_markers_comp.mp he with he | ⟨e', -, rfl⟩
    · exact ⟨e, he, h⟩
    · have := leafCount_wrapOcc_ge (Cat := Cat) (r := r) i k u v; simp only at h; omega

omit hin in
/-- The targets of the local tensor stand past its source legs and the tensor. -/
theorem holdW_tgt : ∀ vb ∈ runTgt (Cat.plusProgram r.program) (holdW (Cat := Cat) (r := r) i k u v) 0,
    u.length + 2 ≤ vb.1.1 := by
  intro vb hvb
  have hI : holdW (Cat := Cat) (r := r) i k u v =
      .comp (markersOn Cat r.program i 0 u) (.comp (.occ k) (markersOn Cat r.program i u.length v)) := rfl
  have l0 : leafCount (markersOn Cat r.program i 0 u) = u.length + 1 := leafCount_markersOn i 0 u
  rw [hI] at hvb
  simp only [runTgt] at hvb
  rw [runTgt_offset] at hvb
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hvb
  simp only [shiftLB, shiftL, leafCount, l0]
  omega

end Gather

/-! ## The map of the emitted vector -/

section Emitted

variable {r : Record} (i : ℕ) (k : Fin P.R.signature.coupons) (u v : Word) (X : ℕ × Bool) (Y : CExpr P.R.signature)
  (hE : portWordAt (Cat.plusProgram r.program) (Cat.emptyAddr r.program, false) = [])
  (hu : ∀ a ∈ u, (portWordAt (Cat.plusProgram r.program) (Cat.leafAddr r.program a, true)).length = 1)
  (hin : (P.R.signature.input k).length = u.length)
  (huL : ∀ a ∈ u, a ∈ Cat.letters) (hvL : ∀ a ∈ v, a ∈ Cat.letters)
include hE hu hin huL hvL

theorem holdW_noOcc {q : ℕ} (hq : q < r.program.length) {p : ℕ} {x : ℕ × ℕ} :
    ¬ OccLetter (Cat.plusProgram r.program) (holdW (Cat := Cat) (r := r) i k u v) (Cat.flatAddr r.program q) p x := by
  intro h
  obtain ⟨hp, B, hB, -⟩ := (occLetter_iff _ _ _ p x).mp h
  exact wrapOcc_noOcc (Nat.lt_of_le_of_lt (Nat.zero_le _) hp) (Cat.flatAddr_lt r.program q hq) i 0 k u v huL hvL B hB

/-- **The map with the cup on the left of the local tensor has the shape**, its legs moved by one leaf. -/
theorem holdShape_cupLeft :
    HoldShape (Cat := Cat) (Cat.plusProgram r.program) r
      (.comp (.tensor (.cup X) (holdW (Cat := Cat) (r := r) i k u v)) Y) 1 u.length := by
  have l1 : leafCount (CExpr.cup (S := P.R.signature) X) = 1 := rfl
  have hge : u.length + 2 ≤ leafCount (holdW (Cat := Cat) (r := r) i k u v) :=
    leafCount_wrapOcc_ge (Cat := Cat) (r := r) i k u v
  have unsh : ∀ x : ℕ × ℕ, 1 ≤ x.1 → x = shiftL 1 (unshiftL 1 x) := fun x hx => (shiftL_unshiftL hx).symm
  refine HoldShape.of_prefix ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [runSrc_tensor0, l1, holdW_src (Cat := Cat) (r := r) i k u v hE hu hin]
    simp only [runSrc, List.nil_append, List.map_map]
    apply List.map_congr_left
    intro j _
    simp [shiftLB, shiftL, Nat.add_comm]
  · intro j hj x y h
    rcases joinsAt_tensor0 _ _ h with ⟨-, -, ⟨φ, h⟩⟩ | ⟨hx, hy, h⟩
    · simp [RunJoins] at h
    · rw [l1] at hx hy h
      rw [unsh x hx, unsh y hy, holdCls_shift, holdCls_shift]
      exact holdW_joins (Cat := Cat) (r := r) i k u v hE hu hin hj h
  · intro j hj x hx
    have hx1 : 1 ≤ x.1 := by rcases hx with rfl | rfl | rfl <;> simp only <;> omega
    rw [unsh x hx1, holdCls_shift] at hx
    have := linkedAt_tensor_right0 (f := CExpr.cup (S := P.R.signature) X) (holdW_toSrc (Cat := Cat) (r := r) i k u v hE hu hin hj hx)
    rw [l1, ← unsh x hx1] at this
    simpa [shiftL, Nat.add_comm] using this
  · intro e he
    rw [markers_tensor] at he
    rcases List.mem_append.mp he with he | he
    · simp [markers, leavesFrom] at he
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      have := (holdW_markers (Cat := Cat) (r := r) i k u v hE hu).1 e' he'
      rw [l1]; omega
  · intro j hj
    obtain ⟨e, he, h⟩ := (holdW_markers (Cat := Cat) (r := r) i k u v hE hu).2 j hj
    refine ⟨(e.1 + 1, e.2), ?_, by omega⟩
    rw [markers_tensor]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, by rw [l1]⟩)
  · intro vb hvb j hj hc
    rcases List.mem_append.mp (show vb ∈ runTgt (Cat.plusProgram r.program) (.cup X) 0 ++
        runTgt (Cat.plusProgram r.program) (holdW (Cat := Cat) (r := r) i k u v) (0 + leafCount (CExpr.cup (S := P.R.signature) X))
        from hvb) with hvb | hvb
    · have := letterAt_range (runTgt_letter (ws := Cat.plusProgram r.program) _ 0 vb hvb)
      simp only [l1] at this
      rcases hc with h | h | h <;> rw [h] at this <;> simp only at this <;> omega
    · rw [runTgt_offset (ws := Cat.plusProgram r.program) _ (0 + leafCount _)] at hvb
      obtain ⟨vb₀, h0, rfl⟩ := List.mem_map.mp hvb
      have := holdW_tgt (Cat := Cat) (r := r) i k u v hE hu vb₀ h0
      have hl := holdCls_le hj hc
      simp only [shiftLB, shiftL, l1] at hl
      omega
  · show _ ≤ leafCount (CExpr.cup (S := P.R.signature) X) + leafCount (holdW (Cat := Cat) (r := r) i k u v)
    rw [l1]; omega
  · intro q hq p x hx j hj hc
    rcases occLetter_tensor0 (W := Cat.plusProgram r.program) hx with ⟨hl, -⟩ | ⟨-, h⟩
    · rw [l1] at hl
      rcases hc with rfl | rfl | rfl <;> simp only at hl <;> omega
    · exact holdW_noOcc (Cat := Cat) (r := r) i k u v hE hu hin huL hvL hq h

/-- **The map with the cup on the right of the local tensor has the shape.** -/
theorem holdShape_cupRight :
    HoldShape (Cat := Cat) (Cat.plusProgram r.program) r
      (.comp (.tensor (holdW (Cat := Cat) (r := r) i k u v) (.cup X)) Y) 0 u.length := by
  have hge : u.length + 2 ≤ leafCount (holdW (Cat := Cat) (r := r) i k u v) :=
    leafCount_wrapOcc_ge (Cat := Cat) (r := r) i k u v
  refine HoldShape.of_prefix ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [runSrc_tensor0, holdW_src (Cat := Cat) (r := r) i k u v hE hu hin]
    simp [runSrc]
  · intro j hj x y h
    rcases joinsAt_tensor0 _ _ h with ⟨-, -, h⟩ | ⟨-, -, ⟨φ, h⟩⟩
    · rw [holdCls_zero, holdCls_zero]
      exact holdW_joins (Cat := Cat) (r := r) i k u v hE hu hin hj h
    · simp [RunJoins] at h
  · intro j hj x hx
    rw [holdCls_zero] at hx
    simpa using LinkedAt.tensor_left (g := CExpr.cup (S := P.R.signature) X) (holdW_toSrc (Cat := Cat) (r := r) i k u v hE hu hin hj hx)
  · intro e he
    rw [markers_tensor] at he
    rcases List.mem_append.mp he with he | he
    · have := (holdW_markers (Cat := Cat) (r := r) i k u v hE hu).1 e he;  omega
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      simp [markers, leavesFrom] at he'
  · intro j hj
    obtain ⟨e, he, h⟩ := (holdW_markers (Cat := Cat) (r := r) i k u v hE hu).2 j hj
    exact ⟨e, by rw [markers_tensor]; exact List.mem_append_left _ he, by omega⟩
  · intro vb hvb j hj hc
    have hl := holdCls_le hj hc
    rcases List.mem_append.mp (show vb ∈ runTgt (Cat.plusProgram r.program) (holdW (Cat := Cat) (r := r) i k u v) 0 ++
        runTgt (Cat.plusProgram r.program) (.cup X) (0 + leafCount (holdW (Cat := Cat) (r := r) i k u v))
        from hvb) with hvb | hvb
    · have := holdW_tgt (Cat := Cat) (r := r) i k u v hE hu vb hvb; omega
    · have := letterAt_range (runTgt_letter (ws := Cat.plusProgram r.program) _ _ vb hvb)
      omega
  · show _ ≤ leafCount (holdW (Cat := Cat) (r := r) i k u v) + leafCount (CExpr.cup (S := P.R.signature) X)
    omega
  · intro q hq p x hx j hj hc
    rcases occLetter_tensor0 (W := Cat.plusProgram r.program) hx with ⟨-, h⟩ | ⟨hl, -⟩
    · exact holdW_noOcc (Cat := Cat) (r := r) i k u v hE hu hin huL hvL hq h
    · have := holdCls_le hj hc; omega

end Emitted

end SymPlGH.Paper.Section14Record
