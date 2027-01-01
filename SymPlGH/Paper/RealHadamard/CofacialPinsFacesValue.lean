module

public import SymPlGH.Paper.RealHadamard.CofacialPinsFacesRows
public import SymPlGH.Paper.RealHadamard.CofacialPinsFacesProgram

@[expose] public section

noncomputable section

/-!
# The evaluation with pins on several faces is the pinned value

A sector of `k` faces is a list of `8k` group totals, one for each face, shore and
prescribed label in the order of `groupKeys k`. A label word satisfies the label
rows and the group rows of a sector exactly when its labelling is a solution whose
list of group totals is the sector. The solutions of one sector form an affine set
on which the phase has degree two, so the value of the sector system is the sum of
`(-1)` to the phase over the sector. Every solution has exactly one list of group
totals, so the sum over all sectors is the solution sum, and the evaluator with
`k` faces returns the pinned value of the twinned double of the twist, on the code
with the faces of the pins forgotten (Section 49).
-/

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Problem.GraphMatrix
open SymPlGH.Algorithm.Pfaffian SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured

/-! ### The list of sectors -/

/-- The sectors of length `m` are exactly the lists of `m` pairs of bits. -/
theorem mem_sectorList_iff : ∀ (m : ℕ) (s : List (Bool × Bool)), s ∈ sectorList m ↔ s.length = m
  | 0, s => by simp [sectorList, List.length_eq_zero_iff]
  | m + 1, s => by
    simp only [sectorList, List.mem_flatMap, List.mem_map, mem_sectorList_iff m]
    constructor
    · rintro ⟨rest, hrest, t, -, rfl⟩
      simp [hrest]
    · intro h
      cases s with
      | nil => simp at h
      | cons t rest =>
        exact ⟨rest, by simpa using h, t, by rcases t with ⟨_ | _, _ | _⟩ <;> simp, rfl⟩

/-- No sector is listed twice. -/
theorem sectorList_nodup : ∀ m : ℕ, (sectorList m).Nodup
  | 0 => List.nodup_singleton _
  | m + 1 => by
    rw [sectorList, List.nodup_flatMap]
    refine ⟨fun rest _ => ?_, (sectorList_nodup m).pairwise_of_forall_ne fun a _ b _ hab => ?_⟩
    · rw [List.nodup_map_iff fun x y h => (List.cons.inj h).1]
      decide
    · intro x hx hy
      simp only [List.mem_map] at hx hy
      obtain ⟨t, -, rfl⟩ := hx
      obtain ⟨t', -, h⟩ := hy
      exact hab (List.cons.inj h).2.symm

/-! ### The group keys -/

theorem length_groupKeys (k : ℕ) : (groupKeys k).length = 8 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [groupKeys, List.range_succ, List.flatMap_append, List.length_append, ← groupKeys, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_map,
      List.length_cons, List.length_nil, List.append_nil]
    ring

theorem mem_groupKeys_iff (k j : ℕ) (b : Bool) (l : Bool × Bool) :
    (j, b, l) ∈ groupKeys k ↔ j < k := by
  simp only [groupKeys, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', b', -, l', -, rfl, rfl, rfl⟩
    exact hj'
  · intro hj
    exact ⟨j, hj, b, by cases b <;> simp, l, by rcases l with ⟨_ | _, _ | _⟩ <;> simp, rfl, rfl,
        rfl⟩

/-! ### The list of group totals of a labelling -/

section Totals

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {k : ℕ}

/-- The group total at a numeric key (zero for a face index out of range). -/
def numericGroupTotal (G : MultiGraph V E) (P : Finset V) (f : V → Fin k) (shore : V → Bool)
    (κx : V → ZMod 2 × ZMod 2) (ℓ : V → ZMod 2 × ZMod 2) (key : ℕ × Bool × (Bool × Bool)) :
    ZMod 2 × ZMod 2 :=
  if h : key.1 < k then groupTotal G P f shore κx (⟨key.1, h⟩, key.2.1, bitsToF2 key.2.2) ℓ else 0

/-- The sector of a labelling: its group totals in the order of `groupKeys k`. -/
def sectorOf (G : MultiGraph V E) (P : Finset V) (f : V → Fin k) (shore : V → Bool)
    (κx : V → ZMod 2 × ZMod 2) (ℓ : V → ZMod 2 × ZMod 2) : List (Bool × Bool) :=
  (groupKeys k).map fun key => f2ToBits (numericGroupTotal G P f shore κx ℓ key)

omit [Fintype V] in
theorem length_sectorOf (G : MultiGraph V E) (P : Finset V) (f : V → Fin k) (shore : V → Bool)
    (κx ℓ : V → ZMod 2 × ZMod 2) : (sectorOf G P f shore κx ℓ).length = 8 * k := by
  rw [sectorOf, List.length_map, length_groupKeys]

theorem f2ToBits_injective : Function.Injective f2ToBits := fun x y h => by
  rw [← bitsToF2_f2ToBits x, h, bitsToF2_f2ToBits]

omit [Fintype V] in
/-- Two labellings have the same sector exactly when all their group totals agree. -/
theorem sectorOf_eq_iff {G : MultiGraph V E} {P : Finset V} {f : V → Fin k} {shore : V → Bool}
    {κx : V → ZMod 2 × ZMod 2} (ℓ ℓ' : V → ZMod 2 × ZMod 2) :
    sectorOf G P f shore κx ℓ = sectorOf G P f shore κx ℓ' ↔
      ∀ key : GroupKey (Fin k), groupTotal G P f shore κx key ℓ =
          groupTotal G P f shore κx key ℓ' := by
  unfold sectorOf
  rw [List.map_inj_left]
  constructor
  · rintro h ⟨j, b, x⟩
    have hmem : (j.val, b, f2ToBits x) ∈ groupKeys k := (mem_groupKeys_iff _ _ _ _).mpr j.isLt
    have h1 := f2ToBits_injective (h _ hmem)
    simpa [numericGroupTotal, j.isLt, bitsToF2_f2ToBits] using h1
  · rintro h ⟨j, b, l⟩ hmem
    have hj : j < k := (mem_groupKeys_iff _ _ _ _).mp hmem
    simp only [numericGroupTotal, hj, dite_true]
    rw [h]

/-- The labellings of a sector: the solutions whose list of group totals is it. -/
def listSector (G : MultiGraph V E) (P : Finset V) (f : V → Fin k) (shore : V → Bool)
    (κx : V → ZMod 2 × ZMod 2) (sector : List (Bool × Bool)) : Set (V → ZMod 2 × ZMod 2) :=
  {ℓ | ℓ ∈ solutionSet G P κx ∧ sectorOf G P f shore κx ℓ = sector}

omit [Fintype V] in
theorem mem_listSector_iff {G : MultiGraph V E} {P : Finset V} {f : V → Fin k} {shore : V → Bool}
    {κx : V → ZMod 2 × ZMod 2} {sector : List (Bool × Bool)} {s : V → ZMod 2 × ZMod 2}
    (hs : s ∈ listSector G P f shore κx sector) (ℓ : V → ZMod 2 × ZMod 2) :
    ℓ ∈ listSector G P f shore κx sector ↔
      ℓ ∈ sectorSet G P f shore κx fun key => groupTotal G P f shore κx key s := by
  change (ℓ ∈ solutionSet G P κx ∧ sectorOf G P f shore κx ℓ = sector) ↔
    ℓ ∈ solutionSet G P κx ∧ ∀ key, groupTotal G P f shore κx key ℓ =
        groupTotal G P f shore κx key s
  rw [← hs.2, sectorOf_eq_iff]

omit [Fintype V] in
theorem mem_sectorSet_self {G : MultiGraph V E} {P : Finset V} {f : V → Fin k} {shore : V → Bool}
    {κx : V → ZMod 2 × ZMod 2} {sector : List (Bool × Bool)} {s : V → ZMod 2 × ZMod 2}
    (hs : s ∈ listSector G P f shore κx sector) :
    s ∈ sectorSet G P f shore κx fun key => groupTotal G P f shore κx key s :=
  ⟨hs.1, fun _ => rfl⟩

omit [Fintype V] in
/-- The labellings of a sector differ by the sector directions. -/
theorem listSector_direction {G : MultiGraph V E} {P : Finset V} {f : V → Fin k} {shore : V → Bool}
    {κx : V → ZMod 2 × ZMod 2} {sector : List (Bool × Bool)} :
    ∀ s ∈ listSector G P f shore κx sector, ∀ ℓ,
      ℓ ∈ listSector G P f shore κx sector ↔ ℓ - s ∈ sectorDirectionSpace G P f shore κx :=
  fun _ hs ℓ => (mem_listSector_iff hs ℓ).trans (mem_sectorSet_iff (mem_sectorSet_self hs) ℓ)

/-- Every solution lies in exactly one sector, so the sum over the sectors of the
sums over their labellings is the sum over the solutions. -/
theorem sum_sectorList_listSector (G : MultiGraph V E) (P : Finset V) (f : V → Fin k)
    (shore : V → Bool) (κx : V → ZMod 2 × ZMod 2) (x : (V → ZMod 2 × ZMod 2) → ℤ) :
    ((sectorList (8 * k)).map fun sector => ∑ ℓ : V → ZMod 2 × ZMod 2,
        @ite _ (ℓ ∈ listSector G P f shore κx sector) (Classical.propDecidable _) (x ℓ) 0).sum =
      ∑ ℓ : V → ZMod 2 × ZMod 2,
        @ite _ (ℓ ∈ solutionSet G P κx) (Classical.propDecidable _) (x ℓ) 0 := by
  classical
  rw [← List.sum_toFinset _ (sectorList_nodup _), Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  change ∑ sector ∈ (sectorList (8 * k)).toFinset,
      @ite _ (ℓ ∈ solutionSet G P κx ∧ sectorOf G P f shore κx ℓ = sector)
        (Classical.propDecidable _) (x ℓ) 0 = _
  by_cases hsol : ℓ ∈ solutionSet G P κx
  · have hmem : sectorOf G P f shore κx ℓ ∈ (sectorList (8 * k)).toFinset := by
      rw [List.mem_toFinset, mem_sectorList_iff]
      exact length_sectorOf G P f shore κx ℓ
    simp only [hsol, true_and]
    rw [Finset.sum_ite_eq _ _ (fun _ => x ℓ), ite_eq_left hmem]
    simp
  · simp only [hsol, false_and, ite_false, Finset.sum_const_zero]

end Totals

/-! ### The rows of a sector system -/

theorem foldl_rowXor_length {α : Type} (R : α → List Bool) (m : ℕ) :
    ∀ (L : List α) (init : List Bool), init.length = m → (∀ v ∈ L, (R v).length = m) →
      (L.foldl (fun acc v => boolRowXor acc (R v)) init).length = m
  | [], _, h, _ => h
  | v :: L, init, h, hR => foldl_rowXor_length R m L _
      (by simp [boolRowXor, h, hR v (List.mem_cons_self ..)])
      (fun u hu => hR u (List.mem_cons_of_mem _ hu))

theorem groupRow_length (n : ℕ) (edges : List (ℕ × ℕ)) (table : List (Option ℕ))
    (key : ℕ × Bool × (Bool × Bool)) (c target : Bool) :
    (groupRow n (adjacencyRows n edges) table key c target).1.length = 2 * n := by
  unfold groupRow
  refine foldl_rowXor_length _ _ _ _ (by simp) fun v hv => ?_
  have hvn : v < n := List.mem_range.mp (List.mem_of_mem_filter hv)
  unfold blockRow
  split <;> rw [List.length_append, List.length_replicate, adjacencyRows_getD_length edges hvn] <;>
      omega

/-- Every row of a sector system has width `2n`. -/
theorem sectorRows_width (k n : ℕ) (edges pins : List (ℕ × ℕ)) (sector : List (Bool × Bool)) :
    ∀ row ∈ labelRows n edges (pinTable n (colourPins pins)) ++
        groupRows k n edges (pinTable n pins) sector, row.1.length = 2 * n := by
  intro row hrow
  rcases List.mem_append.mp hrow with h | h
  · exact length_of_mem_labelRows n edges _ row h
  · simp only [groupRows, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨e, -, rfl | rfl⟩ := h <;> exact groupRow_length _ _ _ _ _ _

/-- A list of values matches a list of keys under `g` entrywise exactly when it is
the image of the keys. -/
theorem forall_mem_zip_iff_eq_map {α β : Type} (g : α → β) :
    ∀ (keys : List α) (values : List β), values.length = keys.length →
      ((∀ e ∈ keys.zip values, e.2 = g e.1) ↔ values = keys.map g)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: keys, y :: values, h => by
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, List.map_cons, List.cons.injEq]
    rw [forall_mem_zip_iff_eq_map g keys values (by simpa using h)]

theorem bits_pair_iff (t : Bool × Bool) (g : ZMod 2 × ZMod 2) :
    (boolToF2 t.1 = g.1 ∧ boolToF2 t.2 = g.2) ↔ t = f2ToBits g := by
  constructor
  · intro h
    rw [← f2ToBits_bitsToF2 t]
    exact congrArg f2ToBits (Prod.ext h.1 h.2)
  · rintro rfl
    exact ⟨congrArg Prod.fst (bitsToF2_f2ToBits g), congrArg Prod.snd (bitsToF2_f2ToBits g)⟩

variable {k : ℕ}

/-- **The group rows of a sector hold exactly when the sector is the list of group
totals of the labelling.** -/
theorem groupRows_satisfied_iff (hk : 0 < k) (source : PinnedGraphCode (64 * k))
    (hnodup : (source.pins.map Prod.fst).Nodup)
    (a : Fin (2 * source.val.1.val.variableCount) → Bool) (sector : List (Bool × Bool))
    (hlen : sector.length = 8 * k) :
    (∀ row ∈ groupRows k source.val.1.val.variableCount (codeEdges source)
        (pinTable source.val.1.val.variableCount source.val.2) sector,
        BoolParityRow.Satisfied row (List.ofFn a)) ↔
      sector = sectorOf (codeGraph (colourOnlyCode source).val.1)
          (pinnedSet (colourOnlyCode source))
        (pinFace hk source) (fun v => (pinColours (colourOnlyCode source) v).1)
        (pinLabelBits twistDecode (pinColours (colourOnlyCode source))) (labelOfWord a) := by
  have h1 : (∀ row ∈ groupRows k source.val.1.val.variableCount (codeEdges source)
      (pinTable source.val.1.val.variableCount source.val.2) sector,
      BoolParityRow.Satisfied row (List.ofFn a)) ↔
      ∀ e ∈ (groupKeys k).zip sector,
        BoolParityRow.Satisfied (groupRow source.val.1.val.variableCount
            (adjacencyRows source.val.1.val.variableCount (codeEdges source))
            (pinTable source.val.1.val.variableCount source.val.2) e.1 false e.2.1) (List.ofFn a) ∧
          BoolParityRow.Satisfied (groupRow source.val.1.val.variableCount
              (adjacencyRows source.val.1.val.variableCount (codeEdges source))
            (pinTable source.val.1.val.variableCount source.val.2) e.1 true e.2.2)
                (List.ofFn a) := by
    simp only [groupRows, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h e he
      exact ⟨h _ ⟨e, he, Or.inl rfl⟩, h _ ⟨e, he, Or.inr rfl⟩⟩
    · rintro h row ⟨e, he, rfl | rfl⟩
      exacts [(h e he).1, (h e he).2]
  rw [h1]
  unfold sectorOf
  rw [← forall_mem_zip_iff_eq_map _ (groupKeys k) sector (by rw [hlen, length_groupKeys])]
  refine forall₂_congr fun e he => ?_
  obtain ⟨⟨j, b, l⟩, t⟩ := e
  have hj : j < k := (mem_groupKeys_iff _ _ _ _).mp (List.of_mem_zip he).1
  rw [groupRow_satisfied_iff hk source hnodup a j hj b l false t.1,
    groupRow_satisfied_iff hk source hnodup a j hj b l true t.2]
  simp only [Bool.false_eq_true, ite_false, ite_true, numericGroupTotal, hj, dite_true]
  exact bits_pair_iff t _

/-! ### The value of the evaluator -/

/-- **The value of a sector system is the sum over the sector.** Under the promise
and with a proper shore assignment agreeing with the pins, the value of the system
of a sector of `8k` group totals is the sum of `(-1)` to the phase over the
solutions with these group totals. -/
theorem sectorSystemValue_eq (hk : 0 < k) (source : PinnedGraphCode (64 * k))
    (h : FacesPromise hk source)
    {side : Fin source.val.1.val.variableCount → Bool}
    (hside : (codeGraph (colourOnlyCode source).val.1).ProperSide side)
    (hshore : ∀ v ∈ pinnedSet (colourOnlyCode source), side v =
        (pinColours (colourOnlyCode source) v).1)
    (sector : List (Bool × Bool)) (hlen : sector.length = 8 * k) :
    sectorSystemValue k source.val.1.val.variableCount (codeEdges source) source.val.2 sector =
      ∑ ℓ : Fin source.val.1.val.variableCount → ZMod 2 × ZMod 2,
        @ite _ (ℓ ∈ listSector (codeGraph (colourOnlyCode source).val.1)
            (pinnedSet (colourOnlyCode source))
            (pinFace hk source) (fun v => (pinColours (colourOnlyCode source) v).1)
            (pinLabelBits twistDecode (pinColours (colourOnlyCode source))) sector)
          (Classical.propDecidable _)
          (bitSign ℤ (pinPhase (codeGraph (colourOnlyCode source).val.1)
              (pinnedSet (colourOnlyCode source))
            (pinIndexBits twistDecode (pinColours (colourOnlyCode source))) ℓ)) 0 := by
  classical
  have hnodup := colourOnlyCode_nodup source h.1
  have hP : pinnedSet (colourOnlyCode source) = pinnedSet source :=
    Finset.ext (colourOnlyCode_pinnedSet source)
  have hplane : (faceApexGraph (codeGraph (colourOnlyCode source).val.1)
      (pinnedSet (colourOnlyCode source))
      (pinFace hk source)).IsPlane := by
    rw [hP]
    exact h.2
  refine rowsSystemValue_eq (sectorRows_width k _ _ _ sector) (fun a => ?_) listSector_direction
    (fun s hs => thirdDifferences_pinPhase_sector _ hplane hside hshore _ _ (mem_sectorSet_self hs))
    (fun w hw => phaseAt_list (source := colourOnlyCode source) hnodup hw)
  rw [List.forall_mem_append, groupRows_satisfied_iff hk source h.1 a sector hlen]
  exact and_congr (labelRows_satisfied_iff (colourOnlyCode source) hnodup a) eq_comm

/-- **The evaluator with `k` faces returns the pinned value.** On every input whose
vertices are pinned at most once and whose face apex graph is plane, the numeric
evaluator with `k` faces returns the pinned value of the twinned double of the
twist on the code with the faces of the pins forgotten. -/
theorem facesEvaluateNumeric_eq (hk : 0 < k) (source : PinnedGraphCode (64 * k))
    (h : FacesPromise hk source) :
    facesEvaluateNumeric k source.val.1.val.variableCount (codeEdges source) source.val.2 =
      pinnedGraphValue twistDoubleTable (colourOnlyCode source) := by
  classical
  have hnodup := colourOnlyCode_nodup source h.1
  have e1 : shoreSolutionCount source.val.1.val.variableCount (codeEdges source)
      (colourPins source.val.2) =
      shoreCount (codeGraph (colourOnlyCode source).val.1) (pinnedSet (colourOnlyCode source))
        (fun v => (twistColour (pinState (by norm_num) (colourOnlyCode source) v)).1) :=
    shoreSolutionCount_eq (source := colourOnlyCode source) hnodup
  have e2 : twinFactorValue source.val.1.val.variableCount (codeEdges source)
      (pinTable source.val.1.val.variableCount (colourPins source.val.2)) =
      twinFactor (codeGraph (colourOnlyCode source).val.1) (pinnedSet (colourOnlyCode source))
        (fun v => (pinColours (colourOnlyCode source) v).2.2) :=
    twinFactorValue_eq (source := colourOnlyCode source) hnodup
  have e3 : freeVertexCount (pinTable source.val.1.val.variableCount (colourPins source.val.2)) =
      (pinnedSet (colourOnlyCode source))ᶜ.card :=
    freeVertexCount_eq (source := colourOnlyCode source) hnodup
  rw [pinnedGraphValue_twistDoubleTable _ hnodup,
    pinnedPartitionFunction_eq_solutionSum (dec := twistDecode) twist16_eq_bitSign]
  unfold facesEvaluateNumeric
  rw [e1, e2, e3]
  by_cases hc : shoreCount (codeGraph (colourOnlyCode source).val.1)
      (pinnedSet (colourOnlyCode source))
      (fun v => (twistColour (pinState (by norm_num) (colourOnlyCode source) v)).1) = 0
  · simp only [hc, Nat.cast_zero, zero_mul]
  obtain ⟨side, hside⟩ := Finset.card_ne_zero.mp hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hside
  have hsum : ((sectorList (8 * k)).map
      (sectorSystemValue k source.val.1.val.variableCount (codeEdges source) source.val.2)).sum =
      solutionSum (codeGraph (colourOnlyCode source).val.1) (pinnedSet (colourOnlyCode source))
        (pinLabelBits twistDecode (pinColours (colourOnlyCode source)))
        (pinIndexBits twistDecode (pinColours (colourOnlyCode source))) := by
    rw [List.map_congr_left (fun sector hs => sectorSystemValue_eq hk source h hside.1 hside.2
        sector
      ((mem_sectorList_iff _ _).mp hs))]
    refine (sum_sectorList_listSector _ _ _ _ _ _).trans ?_
    unfold solutionSum
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases hl : ℓ ∈ solutionSet (codeGraph (colourOnlyCode source).val.1)
        (pinnedSet (colourOnlyCode source))
        (pinLabelBits twistDecode (pinColours (colourOnlyCode source)))
    · exact (ite_eq_left hl).trans (ite_eq_left hl).symm
    · exact (ite_eq_right hl).trans (ite_eq_right hl).symm
  rw [hsum]
  delta pinColours
  ring

/-- **Elimination with pins on several faces is polynomial-time.** For a fixed
number `k ≥ 1` of faces there is a function on pinned graph codes with `64k`
states, computed by a standard polynomial-time bit machine, that returns the
pinned value of the twinned double of the twist of order sixteen on every input
whose vertices are pinned at most once and whose pins lie on their faces (the
face apex graph is plane). A pin state `c + 64 j` prescribes the colour `c` and the
face `j`; the value is that of the code with the colours `c` alone. -/
theorem cofacialPinnedTwistFaces_polytime (k : ℕ) (hk : 0 < k) :
    ∃ evaluate : PinnedGraphCode (64 * k) → ℤ,
      PolytimeComputable (pinnedGraphCodeBitEncoding (64 * k)) intBitEncoding evaluate ∧
        ∀ source, FacesPromise hk source →
          evaluate source = pinnedGraphValue twistDoubleTable (colourOnlyCode source) :=
  ⟨_, facesEvaluate_polytime k, fun source h => facesEvaluateNumeric_eq hk source h⟩

end SymPlGH.Paper.RealHadamard
