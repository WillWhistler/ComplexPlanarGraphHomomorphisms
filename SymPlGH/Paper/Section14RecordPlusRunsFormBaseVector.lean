module

public import SymPlGH.Paper.Section14RecordPlusRunsFormStepsAt
public import SymPlGH.Paper.Section14RecordPlusRunsFormGatherBox
public import SymPlGH.Paper.Section14RecordPlusRunsTgtCover

/-!
# The runs of a map applied to a base vector (Lemma 14.22, Lemma 14.39, the stored forms)

A map `D` whose expansion starts with a local tensor with a marker on each leg (`PlusCatalogue.wrapOcc`), its source
legs the source of `D`, applied to a base vector `G` (a local tensor with no source and a marker on each leg of its
target) is the node `G ; D` of a box, and `D` is its map. The displacement letters of the map are the letters of the
source markers of its first local tensor and the inputs of the tensor (`baseNew`), one run for each source leg, with
its two ends the source place and the marker of the leg and its start the source place; those of the node are the
letters of the base vector and the displacement letters of `D` moved past it. Every other letter of `D` stands at its
place moved past `G`, and so do its joins, markers and occurrences: the runs of the map follow those of the node
(`formRunsX_baseVector`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The markers on a word, letter by letter -/

theorem runJoins_markersOn_eq {ws : WordProgram} (i : ℕ) : ∀ (v : Word),
    (∀ a ∈ v, (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1) →
    ∀ (off o : ℕ) {x y : ℕ × ℕ} {φ : Bool}, RunJoins (Cat.plusProgram ws) (markersOn Cat ws i off v) o x y φ →
      ∃ j < v.length, x = (o + j, 1) ∧ y = (o + j, 0)
  | [], _, off, o, x, y, φ, h => by simp [markersOn, PlusCatalogue.readsAt, RunJoins] at h
  | a :: v, hv, off, o, x, y, φ, h => by
      rw [markersOn_cons] at h
      rcases h with h | h
      · simp only [PlusCatalogue.legTag, RunJoins] at h
        obtain ⟨j, hj, rfl, rfl, -⟩ := h
        have h1 : (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1 := hv a (by simp)
        have : j = 0 := by omega
        subst this
        exact ⟨0, by simp, by simp [h1], by simp [tableCont]⟩
      · obtain ⟨j, hj, rfl, rfl⟩ := runJoins_markersOn_eq i v (fun b hb => hv b (List.mem_cons_of_mem _ hb)) (off + 1)
          _ h
        refine ⟨j + 1, by simp; omega, ?_, ?_⟩ <;>
          simp only [show leafCount (Cat.legTag ws i 0 off a) = 1 from rfl, Prod.mk.injEq, and_true] <;> omega

/-! ## The displacement letters of the map -/

/-- **The displacement letters of the map**: the letters `(j, 0)`, `(j, 1)` of the source marker `j` and the input `j`
of the first local tensor, for `j < n`, the tensor at the leaf `n + 1`. -/
def baseCls (n j : ℕ) (x : ℕ × ℕ) : Prop := x = (j, 0) ∨ x = (j, 1) ∨ x = (n + 1, j)

/-- The displacement letters of the map, `n` the length of its source. -/
def baseNew (n : ℕ) (x : ℕ × ℕ) : Prop := ∃ j < n, baseCls n j x

/-- The displacement letters of the node: the letters of the base vector (its `L` leaves) and those of the map moved
past it. -/
def baseNewC (L n : ℕ) (x : ℕ × ℕ) : Prop := x.1 < L ∨ (L ≤ x.1 ∧ baseNew n (unshiftL L x))

section Box

variable {r : Record} (i i' : ℕ) (k k' : Fin P.R.signature.coupons) (u v v' : Word) (Y : CExpr P.R.signature)
  (hE : portWordAt (Cat.plusProgram r.program) (Cat.emptyAddr r.program, false) = [])
  (hu : ∀ a ∈ u, (portWordAt (Cat.plusProgram r.program) (Cat.leafAddr r.program a, true)).length = 1)
  (hv' : ∀ a ∈ v', (portWordAt (Cat.plusProgram r.program) (Cat.leafAddr r.program a, true)).length = 1)
  (hin : (P.R.signature.input k).length = u.length)

/-- The map: the local tensor `k` from `u` to `v` with its markers, then `Y`. -/
abbrev baseMapE : CExpr P.R.signature := .comp (Cat.wrapOcc r.program (Cat.legTag r.program i 0) k u v) Y

/-- The base vector: the local tensor `k'` from no letters to `v'` with its markers. -/
abbrev baseVecE : CExpr P.R.signature := Cat.wrapOcc r.program (Cat.legTag r.program i' 0) k' [] v'

include hE hu hin in
/-- **The joins of the map keep the displacement class of each source leg.** -/
theorem baseCls_joins {j : ℕ} (hj : j < u.length) {x y : ℕ × ℕ}
    (h : JoinsAt (Cat.plusProgram r.program) (baseMapE (Cat := Cat) (r := r) i k u v Y) 0 x y) :
    baseCls u.length j x ↔ baseCls u.length j y := by
  set W := Cat.plusProgram r.program
  set A₀ := markersOn Cat r.program i 0 u with hA₀
  set A₁ := markersOn Cat r.program i u.length v with hA₁
  set nu := u.length with hnu
  have hI : Cat.wrapOcc r.program (Cat.legTag r.program i 0) k u v = .comp A₀ (.comp (.occ k) A₁) := rfl
  have l0 : leafCount A₀ = nu + 1 := leafCount_markersOn i 0 u
  have lI : leafCount (Cat.wrapOcc r.program (Cat.legTag r.program i 0) k u v) = nu + 2 + (v.length + 1) := by
    have l1 : leafCount A₁ = v.length + 1 := leafCount_markersOn i _ v
    rw [hI]; simp only [leafCount, l0, l1]; omega
  have hT0 : runTgt W A₀ 0 = (List.range nu).map (fun j => ((0 + j, 1), false)) := runTgt_markersOn i hE u hu 0 0
  have hSo : runSrc W (.comp (.occ k) A₁) (0 + leafCount A₀) =
      (List.range nu).map (fun j => ((0 + leafCount A₀, j), false)) := by
    show lettersAt _ _ _ = _; rw [hin]; rfl
  have hTo : runTgt W (CExpr.occ (S := P.R.signature) k) (0 + leafCount A₀) =
      (List.range (P.R.signature.output k).length).map (fun j => ((0 + leafCount A₀, nu + j), false)) := by
    show (List.range (P.R.signature.output k).length).map _ = _; rw [hin]
  have far : ∀ z : ℕ × ℕ, nu + 2 ≤ z.1 → ¬ baseCls nu j z := by
    rintro z hz (rfl | rfl | rfl) <;> simp at hz <;> omega
  rcases joinsAt_comp0 _ Y h with ⟨hx, hy, h⟩ | ⟨hx, hy, -⟩ | ⟨kk, a, b, y₀, hx, -, rfl⟩
  · rw [hI] at h
    obtain ⟨φ, h⟩ := h
    rcases h with h | h | ⟨kk, a, b, hx', hy', -⟩
    · obtain ⟨j', hj', rfl, rfl⟩ := runJoins_markersOn_eq i u hu 0 0 h
      simp only [baseCls, Prod.mk.injEq, Nat.zero_add]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all <;> omega
    · rcases h with h | h | ⟨kk, a, b, hx', hy', -⟩
      · cases h
      · have := (joinsAt_range (ws := W) A₁ _ ⟨φ, h⟩)
        simp only [leafCount, l0] at this
        exact iff_of_false (far x (by omega)) (far y (by omega))
      · rw [hTo] at hx'
        obtain ⟨hk, hx'⟩ := getElem?_map_range hx'
        have hy1 := letterAt_range (runSrc_letter (ws := W) A₁ _ _ (List.mem_of_getElem? hy'))
        simp only [leafCount, l0] at hy1
        simp only [Prod.mk.injEq] at hx'
        refine iff_of_false ?_ (far y (by omega))
        rintro (h | h | h) <;> simp_all <;> omega
    · rw [hT0] at hx'
      obtain ⟨hk, hx'⟩ := getElem?_map_range hx'
      rw [hSo] at hy'
      obtain ⟨-, hy'⟩ := getElem?_map_range hy'
      simp only [Prod.mk.injEq] at hx' hy'
      have ex : x = (kk, 1) := by ext <;> simp [hx'.1]
      have ey : y = (nu + 1, kk) := by ext <;> simp [hy'.1, l0]
      rw [ex, ey]
      simp only [baseCls, Prod.mk.injEq]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all <;> omega
  · exact iff_of_false (far x (by omega)) (far y (by omega))
  · have hx1 := letterAt_range (runTgt_letter (ws := W) _ 0 _ (List.mem_of_getElem? hx))
    rw [hI] at hx1
    have hx2 : leafCount A₀ + 1 ≤ x.1 := by
      have := List.mem_of_getElem? hx
      rw [hI] at this
      have h' := letterAt_range (runTgt_letter (ws := W) A₁ _ _ this)
      simp only [leafCount] at h'; omega
    rw [l0] at hx2
    exact iff_of_false (far x (by omega)) (far _ (by simp [shiftL, lI]; omega))

include hE hu hin in
theorem baseCls_linked {j : ℕ} (hj : j < u.length) {x y : ℕ × ℕ}
    (h : LinkedAt (Cat.plusProgram r.program) (baseMapE (Cat := Cat) (r := r) i k u v Y) 0 x y) :
    baseCls u.length j x ↔ baseCls u.length j y :=
  eqvGen_closed_iff (fun a b hab => baseCls_joins i k u v Y hE hu hin hj hab) h

include hE hu hin in
theorem baseNew_linked {x y : ℕ × ℕ}
    (h : LinkedAt (Cat.plusProgram r.program) (baseMapE (Cat := Cat) (r := r) i k u v Y) 0 x y) :
    baseNew u.length x ↔ baseNew u.length y := by
  unfold baseNew
  exact ⟨fun ⟨j, hj, hx⟩ => ⟨j, hj, (baseCls_linked i k u v Y hE hu hin hj h).mp hx⟩,
    fun ⟨j, hj, hy⟩ => ⟨j, hj, (baseCls_linked i k u v Y hE hu hin hj h).mpr hy⟩⟩

include hE hu in
theorem runSrc_baseMapE :
    runSrc (Cat.plusProgram r.program) (baseMapE (Cat := Cat) (r := r) i k u v Y) 0 =
      (List.range u.length).map (fun j => ((j, 0), false)) := by
  show runSrc _ (markersOn Cat r.program i 0 u) 0 = _
  rw [runSrc_markersOn i hE u hu 0 0]; simp

theorem leafCount_wrapOcc_ge :
    u.length + 2 ≤ leafCount (Cat.wrapOcc r.program (Cat.legTag r.program i 0) k u v) := by
  show u.length + 2 ≤ leafCount (markersOn Cat r.program i 0 u) + (1 + leafCount (markersOn Cat r.program i u.length v))
  rw [leafCount_markersOn, leafCount_markersOn]; omega

theorem markers_baseMapE_ne {e : ℕ × ℕ × (ℕ × Bool)}
    (he : e ∈ markers (baseMapE (Cat := Cat) (r := r) i k u v Y)) : e.1 < u.length ∨ u.length + 2 ≤ e.1 := by
  rcases mem_markers_comp.mp he with he | ⟨e', -, rfl⟩
  · have hI : Cat.wrapOcc r.program (Cat.legTag r.program i 0) k u v =
        .comp (markersOn Cat r.program i 0 u) (.comp (.occ k) (markersOn Cat r.program i u.length v)) := rfl
    rw [hI] at he
    rcases mem_markers_comp.mp he with he | ⟨e', he', rfl⟩
    · obtain ⟨j, hj, h1, -⟩ := mem_markers_markersOn i u 0 he
      exact .inl (by omega)
    · rcases mem_markers_comp.mp he' with he' | ⟨e'', -, rfl⟩
      · simp [markers, leavesFrom] at he'
      · right; simp only [leafCount_markersOn, show leafCount (CExpr.occ (S := P.R.signature) k) = 1 from rfl]; omega
  · right; have := leafCount_wrapOcc_ge (Cat := Cat) (r := r) i k u v; simp only; omega

theorem exists_markers_baseMapE {j : ℕ} (hj : j < u.length) :
    ∃ e ∈ markers (baseMapE (Cat := Cat) (r := r) i k u v Y), e.1 = j := by
  obtain ⟨e, he, h1, -⟩ := exists_markers_markersOn (Cat := Cat) (ws := r.program) i u 0 hj
  refine ⟨e, mem_markers_comp.mpr (.inl ?_), h1⟩
  show e ∈ markers (.comp (markersOn Cat r.program i 0 u) _)
  exact mem_markers_comp.mpr (.inl he)

include hE hu hin in
/-- Every displacement letter of the map lies on the run of the source letter of its leg. -/
theorem baseCls_linked_src {j : ℕ} (hj : j < u.length) {x : ℕ × ℕ} (hx : baseCls u.length j x) :
    LinkedAt (Cat.plusProgram r.program) (baseMapE (Cat := Cat) (r := r) i k u v Y) 0 x (j, 0) := by
  set W := Cat.plusProgram r.program
  set A₀ := markersOn Cat r.program i 0 u with hA₀
  set A₁ := markersOn Cat r.program i u.length v with hA₁
  have hI : Cat.wrapOcc r.program (Cat.legTag r.program i 0) k u v = .comp A₀ (.comp (.occ k) A₁) := rfl
  have l0 : leafCount A₀ = u.length + 1 := leafCount_markersOn i 0 u
  obtain ⟨-, -, -, -, h5⟩ := markersOn_facts i hE u hu 0 0
  have m01 : LinkedAt W (baseMapE (Cat := Cat) (r := r) i k u v Y) 0 (j, 0) (j, 1) := by
    have := h5 j hj
    simp only [Nat.zero_add] at this
    exact LinkedAt.comp_left (by rw [hI]; exact LinkedAt.comp_left this)
  have hT0 : runTgt W A₀ 0 = (List.range u.length).map (fun j => ((0 + j, 1), false)) :=
    runTgt_markersOn i hE u hu 0 0
  have j1 : LinkedAt W (baseMapE (Cat := Cat) (r := r) i k u v Y) 0 (j, 1) (u.length + 1, j) := by
    refine LinkedAt.comp_left ?_
    rw [hI]
    refine Relation.EqvGen.rel _ _ ⟨false, Or.inr (Or.inr ⟨j, false, false, ?_, ?_, rfl⟩)⟩
    · rw [hT0]; simp [hj]
    · show (lettersAt _ _ _)[j]? = _
      rw [hin, Nat.zero_add, l0]; simp [lettersAt, hj]
  rcases hx with rfl | rfl | rfl
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.symm _ _ m01
  · exact Relation.EqvGen.symm _ _ (m01.trans _ _ _ j1)

include hE hu hin in
/-- **The runs of a map applied to a base vector follow those of the node** (see the head of the file). -/
theorem formRunsX_baseVector (huL : ∀ a ∈ u, a ∈ Cat.letters) (hvL : ∀ a ∈ v, a ∈ Cat.letters)
    (hv'L : ∀ a ∈ v', a ∈ Cat.letters)
    (hpos : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q →
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length)
    (hsh : Record.NoShOcc Cat K r (.comp (baseVecE (Cat := Cat) (r := r) i' k' v') (baseMapE (Cat := Cat) (r := r) i k u v Y))) :
    FormRunsX Cat K r (baseMapE (Cat := Cat) (r := r) i k u v Y)
      (.comp (baseVecE (Cat := Cat) (r := r) i' k' v') (baseMapE (Cat := Cat) (r := r) i k u v Y))
      (shiftL (leafCount (baseVecE (Cat := Cat) (r := r) i' k' v')))
      (unshiftL (leafCount (baseVecE (Cat := Cat) (r := r) i' k' v')))
      (fun _ B => shiftB (leafCount (baseVecE (Cat := Cat) (r := r) i' k' v')) B)
      (fun _ B => unshiftB (leafCount (baseVecE (Cat := Cat) (r := r) i' k' v')) B)
      (baseNew u.length) (baseNewC (leafCount (baseVecE (Cat := Cat) (r := r) i' k' v')) u.length) := by
  set W := Cat.plusProgram r.program with hW
  set D := baseMapE (Cat := Cat) (r := r) i k u v Y with hD
  set G := baseVecE (Cat := Cat) (r := r) i' k' v' with hG
  set L := leafCount G with hL
  set nu := u.length with hnu
  have hLG : leafCount G = L := rfl
  have lI : nu + 2 ≤ leafCount (Cat.wrapOcc r.program (Cat.legTag r.program i 0) k u v) :=
    leafCount_wrapOcc_ge (Cat := Cat) (r := r) i k u v
  have hS : runSrc W D 0 = (List.range nu).map (fun j => ((j, 0), false)) :=
    runSrc_baseMapE (Cat := Cat) (r := r) i k u v Y hE hu
  have mkD : ∀ {e : ℕ × ℕ × (ℕ × Bool)}, e ∈ markers D → e.1 < nu ∨ nu + 2 ≤ e.1 :=
    fun he => markers_baseMapE_ne (Cat := Cat) (r := r) i k u v Y he
  have linkD : ∀ {j : ℕ}, j < nu → ∀ {x y : ℕ × ℕ}, LinkedAt W D 0 x y → (baseCls nu j x ↔ baseCls nu j y) :=
    fun hj _ _ h => baseCls_linked i k u v Y hE hu hin hj h
  have newD : ∀ {x y : ℕ × ℕ}, LinkedAt W D 0 x y → (baseNew nu x ↔ baseNew nu y) :=
    fun h => baseNew_linked i k u v Y hE hu hin h
  have toSrc : ∀ {j : ℕ}, j < nu → ∀ {x : ℕ × ℕ}, baseCls nu j x → LinkedAt W D 0 x (j, 0) :=
    fun hj _ hx => baseCls_linked_src i k u v Y hE hu hin hj hx
  have far : ∀ z : ℕ × ℕ, nu + 2 ≤ z.1 → ¬ baseNew nu z := by
    rintro z hz ⟨j, hj, h⟩
    rcases h with rfl | rfl | rfl <;> simp only at hz <;> omega
  have tgtD : ∀ vb ∈ runTgt W D 0, nu + 2 ≤ vb.1.1 := by
    intro vb hvb
    have := letterAt_range (runTgt_letter (ws := W) Y _ vb hvb)
    omega
  have tgtE : runTgt W (.comp G D) 0 = (runTgt W D 0).map (shiftLB L) := by
    show runTgt W D (0 + L) = _; rw [runTgt_zero_add]
  have srcIdx : ∀ {kk : ℕ} {y : ℕ × ℕ} {b : Bool}, (runSrc W D 0)[kk]? = some (y, b) → kk < nu ∧ y = (kk, 0) := by
    intro kk y b h
    rw [hS] at h
    obtain ⟨hk, h⟩ := getElem?_map_range h
    simp only [Prod.mk.injEq] at h
    exact ⟨hk, h.1⟩
  have srcMem : ∀ {y : ℕ × ℕ} {b : Bool}, (y, b) ∈ runSrc W D 0 → ∃ m < nu, y = (m, 0) := by
    intro y b h
    rw [hS] at h
    obtain ⟨m, hm, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    exact ⟨m, List.mem_range.mp hm, he.1.symm⟩
  have srcLetter : ∀ {j : ℕ}, j < nu → RunEndPt.letter W D (.src j) = (j, 0) := by
    intro j hj
    show ((runSrc W D 0).getD j ((0, 0), false)).1 = _
    rw [hS, List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
  have gLt : ∀ {kk : ℕ} {x : ℕ × ℕ} {a : Bool}, (runTgt W G 0)[kk]? = some (x, a) → x.1 < L := by
    intro kk x a h
    have := letterAt_range (runTgt_letter (ws := W) G 0 _ (List.mem_of_getElem? h))
    simpa using this.2
  -- the joins of the node keep its displacement letters
  have joinC : ∀ x y, JoinsAt W (.comp G D) 0 x y → (baseNewC L nu x ↔ baseNewC L nu y) := by
    intro x y h
    rcases joinsAt_comp0 G D h with ⟨hx, hy, -⟩ | ⟨hx, hy, h⟩ | ⟨kk, a, b, y₀, hx, hy, rfl⟩
    · exact iff_of_true (.inl hx) (.inl hy)
    · have := newD (Relation.EqvGen.rel _ _ h)
      unfold baseNewC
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
  have linkC : ∀ {x y}, LinkedAt W (.comp G D) 0 x y → (baseNewC L nu x ↔ baseNewC L nu y) :=
    fun h => eqvGen_closed_iff joinC h
  -- the letter of a marker in a displacement class is the source letter of the class
  have mkCls : ∀ {j : ℕ}, j < nu → ∀ {e : ℕ × ℕ × (ℕ × Bool)}, e ∈ markers D → baseCls nu j (e.1, 0) → e.1 = j := by
    intro j hj e he hcl
    rcases mkD he with h | h <;> rcases hcl with h' | h' | h' <;> simp only [Prod.mk.injEq] at h' <;> omega
  have srcCls : ∀ {j m : ℕ}, j < nu → m < nu → baseCls nu j (m, 0) → m = j := by
    intro j m hj hm hcl
    rcases hcl with h' | h' | h' <;> simp only [Prod.mk.injEq] at h' <;> omega
  -- the end points of a displacement run of the map
  have endCls : ∀ {j : ℕ}, j < nu → ∀ {c : RunEndPt}, c.Valid W D → baseCls nu j (c.letter W D) →
      c = .marker j ∨ c = .src j := by
    intro j hj c hc hcl
    rcases c with o | kk
    · obtain ⟨e, he, rfl⟩ := hc
      exact .inl (by rw [mkCls hj he hcl])
    · have hk : kk < nu := by
        have : kk < (runSrc W D 0).length := hc
        rw [hS] at this; simpa using this
      rw [srcLetter hk] at hcl
      exact .inr (by rw [srcCls hj hk hcl])
  have hfa : ∀ q, q < r.program.length → Cat.flatAddr r.program q < Cat.n0 r.program :=
    fun q hq => Cat.flatAddr_lt r.program q hq
  have occD : ∀ q p x, q < r.program.length → OccLetter W D (Cat.flatAddr r.program q) p x → nu + 2 ≤ x.1 := by
    intro q p x hq h
    rcases occLetter_comp0 h with ⟨-, h⟩ | ⟨hl, -⟩
    · obtain ⟨hp, B, hB, -⟩ := (occLetter_iff W _ _ p x).mp h
      exact absurd hB (wrapOcc_noOcc (Nat.lt_of_le_of_lt (Nat.zero_le _) hp) (hfa q hq) i 0 k u v huL hvL B)
    · omega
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
    exact fun vb h => far _ (tgtD vb h)
  · -- newTgtC
    intro vb h
    rw [tgtE] at h
    obtain ⟨vb₀, h0, rfl⟩ := List.mem_map.mp h
    rintro (h | ⟨-, h⟩)
    · simp only [shiftLB, shiftL] at h; omega
    · rw [show (shiftLB L vb₀).1 = shiftL L vb₀.1 from rfl, unshiftL_shiftL] at h
      exact far _ (tgtD _ h0) h
  · -- newRuns
    rintro x - ⟨j, hj, hx⟩
    refine ⟨.marker j, .src j, by simp, exists_markers_baseMapE (Cat := Cat) (r := r) i k u v Y hj,
      (by show j < (runSrc W D 0).length; rw [hS]; simpa using hj), toSrc hj hx, ?_,
      fun c hc hl => endCls hj hc ((linkD hj hl).mp hx)⟩
    rw [srcLetter hj]; exact toSrc hj hx
  · -- newStart
    rintro x - ⟨j, hj, hx⟩
    refine existsUnique_srcStart_of
      (st := fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) ?_
    refine ⟨(j, 0), ⟨.inr (by rw [hS]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), toSrc hj hx⟩, ?_⟩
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
    exact ⟨far x (occD q p x hq.1 h), _, occLetter_comp_right0 h, Relation.EqvGen.refl _⟩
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

end Box

/-! ## The box of a closed tree on records -/

section Record

variable {R : Record}

theorem plusAt_fixed_at {j t : ℕ} {s g : List ℕ} {k : Fin P.R.signature.coupons}
    (he : R.exprs[j]? = some (.fixed t s g))
    (hk : Cat.fixed t (legWord R.program s) (legWord R.program g) = some k) :
    Record.plusAt Cat (Cat.legTag R.program) K R j = some (Cat.wrapOcc R.program (Cat.legTag R.program j 0) k
      (Cat.flatW (legWord R.program s)) (Cat.flatW (legWord R.program g))) := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  rw [plusAt_eq Cat _ K R j hj, hej]
  simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, hk, Option.map_some]

theorem plusAt_fixed_shape {j t : ℕ} {s g : List ℕ} (he : R.exprs[j]? = some (.fixed t s g)) {X : CExpr P.R.signature}
    (hX : Record.plusAt Cat (Cat.legTag R.program) K R j = some X) :
    ∃ k, Cat.fixed t (legWord R.program s) (legWord R.program g) = some k ∧
      X = Cat.wrapOcc R.program (Cat.legTag R.program j 0) k
        (Cat.flatW (legWord R.program s)) (Cat.flatW (legWord R.program g)) := by
  cases hk : Cat.fixed t (legWord R.program s) (legWord R.program g) with
  | none =>
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
    rw [plusAt_eq Cat _ K R j hj, hej] at hX
    simp [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, hk] at hX
  | some k =>
    rw [plusAt_fixed_at he hk] at hX
    exact ⟨k, rfl, (Option.some.inj hX).symm⟩

/-- **The expansion of a detached tree starts with the inclusion of its wire**, a local tensor with its markers. -/
theorem plusAt_detached_shape {j w : ℕ} {t : RTree} (he : R.exprs[j]? = some (.detached t w)) {X : CExpr P.R.signature}
    (hX : Record.plusAt Cat (Cat.legTag R.program) K R j = some X) :
    ∃ m k Y, (K.detached t R.program w).src = [m] ∧ Cat.inclusion (Cat.side m) m = some k ∧
      X = .comp (Cat.wrapOcc R.program (Cat.legTag R.program j 0) k (Cat.wl m)
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false]) Y := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  rw [plusAt_eq Cat _ K R j hj, hej] at hX
  simp only [PlusCatalogue.nodePlus] at hX
  split at hX
  · rename_i m hm
    simp only [PlusCatalogue.occAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hX
    obtain ⟨incl, ⟨k, hk, rfl⟩, one, -, tm, -, two, -, l, -, rfl⟩ := hX
    exact ⟨m, k, _, hm, hk, rfl⟩
  · cases hX

theorem portWordAt_leafAddr_true_length (ws : WordProgram) {a : Letter} (ha : a ∈ Cat.letters) :
    (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, true)).length = 1 := by
  simp [portWordAt, Cat.word_leafAddr ws a ha, length_dualWord']

/-- **The box of a closed tree keeps the runs of its map against its node**: the base vector of the wire at `n`,
the detached tree at `n + 1`, its fixed scalar at `n + 2` (the map) and the map applied to the base vector at
`n + 3` (the node). -/
theorem formAtX_box (hE : Record.ExpOK Cat K R) {n tag w pw c : ℕ} {t : RTree}
    (e0 : R.exprs[n]? = some (.fixed tag [] [pw])) (e1 : R.exprs[n + 1]? = some (.detached t w))
    (e2 : R.exprs[n + 2]? = some (.scalar c (n + 1))) (e3 : R.exprs[n + 3]? = some (.apply (n + 2) n))
    (hpos : ∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length)
    (hsh : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (n + 3))) :
    Record.FormAtX Cat K R (n + 2) (n + 3) := by
  obtain ⟨hj0, -⟩ := List.getElem?_eq_some_iff.mp e0
  obtain ⟨hj1, -⟩ := List.getElem?_eq_some_iff.mp e1
  obtain ⟨s1, t1, hl1, -⟩ := hE.typed (n + 1) hj1
  have hl0 : R.exprLegs K n = some ([], [Item.node pw false]) := by
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp e0
    rw [exprLegs_eq K R n hj, hej]; rfl
  obtain ⟨hl2, hp2⟩ := plusAt_scalar_sl Cat K e2 (by omega)
  rw [hl1] at hl2
  have hx0 := hE.plusAt hl0
  have hx1 := hE.plusAt hl1
  obtain ⟨hl3, hp3⟩ := plusAt_apply_sl Cat K hE.typed e3 (by omega) (by omega) hx0 (hp2.trans hx1) hl0 hl2
  refine ⟨⟨s1, t1, hl2, hl3⟩, ?_⟩
  obtain ⟨k', hk', eG⟩ := plusAt_fixed_shape e0 hx0
  obtain ⟨m, k, Y, hsrc, hk, eD⟩ := plusAt_detached_shape e1 hx1
  have e2' : Record.nodeTagged Cat K R (n + 2) = Record.nodeTagged Cat K R (n + 1) := by
    unfold Record.nodeTagged; unfold Record.plusAt at hp2; rw [hp2]
  have e3' := nodeTagged_eq_of_plusAt hp3
  rw [e2']
  rw [e3']
  rw [e3'] at hsh
  have hD := (Cat.inclusion_words _ _ k hk).1
  have hlet : ∀ a ∈ Cat.flatW (legWord R.program [pw]), a ∈ Cat.letters := by
    intro a ha
    obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp ha
    exact Cat.wl_listed b a hb
  rw [eG, eD]
  rw [eG, eD] at hsh
  have hnil : Cat.flatW (legWord R.program []) = [] := rfl
  rw [hnil] at hsh ⊢
  exact ⟨_, _, _, _, _, _, formRunsX_baseVector (r := R) (n + 1) n k k' (Cat.wl m)
    [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] (Cat.flatW (legWord R.program [pw])) Y
    (by rw [portWordAt, if_neg (by simp), Cat.word_emptyAddr])
    (fun a ha => portWordAt_leafAddr_true_length R.program (Cat.wl_listed m a ha))
    (by rw [hD, List.length_map])
    (fun a ha => Cat.wl_listed m a ha)
    (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · simp only [PlusCatalogue.colourLetter, ↓reduceIte]; exact (Cat.colour_mem _).2
      · simp only [PlusCatalogue.colourLetter]; exact (Cat.colour_mem _).1)
    hlet hpos hsh⟩

/-! ## Expressions without letters -/

/-- **Two expressions without letters, markers and occurrences** have runs that follow each other trivially. -/
theorem formRunsX_letterless {r : Record} {A B : CExpr P.R.signature}
    (hA : ∀ x, ¬ LetterAt (Cat.plusProgram r.program) A 0 x) (hB : ∀ x, ¬ LetterAt (Cat.plusProgram r.program) B 0 x)
    (hmA : markers A = []) (hmB : markers B = [])
    (hoA : ∀ q < r.program.length, ∀ B', 0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length →
      ¬ OccAt (Cat.plusProgram r.program) A (Cat.flatAddr r.program q) B')
    (hoB : ∀ q < r.program.length, ∀ B', 0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length →
      ¬ OccAt (Cat.plusProgram r.program) B (Cat.flatAddr r.program q) B')
    (hpos : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q →
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length) :
    FormRunsX Cat K r A B id id (fun _ β => β) (fun _ β => β) (fun _ => False) (fun _ => False) := by
  set W := Cat.plusProgram r.program
  have tA : runTgt W A 0 = [] := List.eq_nil_iff_forall_not_mem.mpr fun vb h => hA _ (runTgt_letter A 0 vb h)
  have tB : runTgt W B 0 = [] := List.eq_nil_iff_forall_not_mem.mpr fun vb h => hB _ (runTgt_letter B 0 vb h)
  have occ : ∀ {c : CExpr P.R.signature}, (∀ q < r.program.length, ∀ B', 0 < (W.word (Cat.flatAddr r.program q)).length →
      ¬ OccAt W c (Cat.flatAddr r.program q) B') →
      ∀ q, q < r.program.length → ∀ p x, ¬ OccLetter W c (Cat.flatAddr r.program q) p x := by
    intro c h q hq p x hx
    obtain ⟨hp, β, hβ, -⟩ := (occLetter_iff W _ _ p x).mp hx
    exact h q hq β (by omega) hβ
  have shLt : ∀ q, Record.SharedLeaf K r q → q < r.program.length := by
    rintro q ⟨⟨c, o, hco, -⟩, -⟩
    by_contra hn
    rw [List.getD_eq_default _ _ (by omega)] at hco; cases hco
  refine ⟨fun _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun x ⟨b, h⟩ => hA _ (runSrc_letter A 0 _ h),
    fun _ _ h => h, fun _ _ h => h, fun _ _ h => h.elim, fun _ _ h => h.elim, fun x h _ => absurd h (hA x),
    fun a b φ h _ => absurd (joinsAt_fst_letter W B 0 ⟨φ, h⟩) (hB a),
    fun a b φ h _ => absurd (joinsAt_fst_letter W A 0 ⟨φ, h⟩) (hA a), fun x h _ => absurd h (hA x),
    ?_, ?_, ?_, ?_, fun q p x hq _ h => absurd h (occ hoA q hq.1 p x),
    fun q p x hs h => occ hoA q (shLt q hs) p x h, fun q hq hs β h => absurd h (hoA q hq β (hpos q hq hs)),
    fun q hq hs β _ h => absurd h (hoB q hq β (hpos q hq hs)), fun q hq hs β h => absurd h (hoA q hq β (hpos q hq hs)),
    fun q hq hs β _ h => absurd h (hoB q hq β (hpos q hq hs))⟩
  · rw [tA, tB]; rfl
  · intro vb h; rw [tA] at h; cases h
  · intro e h; rw [hmA] at h; cases h
  · intro e h; rw [hmB] at h; cases h

/-- A local tensor between empty words, with its markers, has no letters, markers or occurrences. -/
theorem wrapOcc_nil_facts (ws : WordProgram) (j : ℕ) {k : Fin P.R.signature.coupons}
    (hin : P.R.signature.input k = []) (hout : P.R.signature.output k = []) :
    (∀ x, ¬ LetterAt (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws j 0) k [] []) 0 x) ∧
      markers (Cat.wrapOcc ws (Cat.legTag ws j 0) k [] []) = [] ∧
      ∀ Q B', 0 < ((Cat.plusProgram ws).word Q).length → Q < Cat.n0 ws →
        ¬ OccAt (Cat.plusProgram ws) (Cat.wrapOcc ws (Cat.legTag ws j 0) k [] []) Q B' := by
  refine ⟨fun x hx => ?_, rfl, fun Q B' hQ hQn => wrapOcc_noOcc hQ hQn j 0 k [] [] (by simp) (by simp) B'⟩
  obtain ⟨e, he, -, hx⟩ := hx
  have hE : (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)) = [] := by
    rw [portWordAt, if_neg (by simp), Cat.word_emptyAddr]
  simp only [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, leavesFrom, List.mem_append, List.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;>
    simp [runSrc, runTgt, lettersAt, hE, hin, hout] at hx

/-- **The box of a closed tree whose normal form has no legs** keeps the runs of its map against its node: the
number `1` at `n` and `n + 2`, their fixed scalars at `n + 1` (the map) and `n + 3` (the node). -/
theorem formAtX_unitBox (hE : Record.ExpOK Cat K R) {n tag c c' : ℕ}
    (e0 : R.exprs[n]? = some (.fixed tag [] [])) (e1 : R.exprs[n + 1]? = some (.scalar c n))
    (e2 : R.exprs[n + 2]? = some (.fixed tag [] [])) (e3 : R.exprs[n + 3]? = some (.scalar c' (n + 2)))
    (hpos : ∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length) :
    Record.FormAtX Cat K R (n + 1) (n + 3) := by
  have hl : ∀ {j}, R.exprs[j]? = some (.fixed tag [] []) → R.exprLegs K j = some ([], []) := by
    intro j h
    obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp h
    rw [exprLegs_eq K R j hj, hej]; rfl
  obtain ⟨hl1, hp1⟩ := plusAt_scalar_sl Cat K e1 (by omega)
  obtain ⟨hl3, hp3⟩ := plusAt_scalar_sl Cat K e3 (by omega)
  rw [hl e0] at hl1
  rw [hl e2] at hl3
  refine ⟨⟨[], [], hl1, hl3⟩, ?_⟩
  obtain ⟨k, hk, eA⟩ := plusAt_fixed_shape e0 (hE.plusAt (hl e0))
  obtain ⟨k₂, hk₂, eB⟩ := plusAt_fixed_shape e2 (hE.plusAt (hl e2))
  rw [hk] at hk₂; cases hk₂
  have e1' : Record.nodeTagged Cat K R (n + 1) = Record.nodeTagged Cat K R n := by
    unfold Record.nodeTagged; unfold Record.plusAt at hp1; rw [hp1]
  have e3' : Record.nodeTagged Cat K R (n + 3) = Record.nodeTagged Cat K R (n + 2) := by
    unfold Record.nodeTagged; unfold Record.plusAt at hp3; rw [hp3]
  rw [e1', e3', eA, eB]
  have hw := Cat.fixed_words _ _ _ k hk
  have hin : P.R.signature.input k = [] := by rw [hw.1]; rfl
  have hout : P.R.signature.output k = [] := by rw [hw.2]; rfl
  obtain ⟨hA1, hA2, hA3⟩ := wrapOcc_nil_facts (Cat := Cat) R.program n hin hout
  obtain ⟨hB1, hB2, hB3⟩ := wrapOcc_nil_facts (Cat := Cat) R.program (n + 2) hin hout
  exact ⟨_, _, _, _, _, _, formRunsX_letterless hA1 hB1 hA2 hB2
    (fun q hq B' hQ => hA3 _ B' hQ (Cat.flatAddr_lt R.program q hq))
    (fun q hq B' hQ => hB3 _ B' hQ (Cat.flatAddr_lt R.program q hq)) hpos⟩

end Record

end SymPlGH.Paper.Section14Record
