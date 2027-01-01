module

public import SymPlGH.Complexity.Structured.MalTsevProjectedWitnessRoundKeys
public import SymPlGH.Core.MalTsevProjectedSaturation

/-!
# Projected witness keys follow finite ternary closure

For full rows and valid projection indices, one physical witness
round computes exactly one algebraic closure step on the finite set
of projected keys. This theorem connects the source-paid row machine
to the semantic projected-saturation proof.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

noncomputable def keyOperation (d : ℕ)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    List (Fin d) → List (Fin d) → List (Fin d) →
      List (Fin d) :=
  fun first second third =>
    (malTsevPointwiseProgram d default operation).run
      ((first, second), third)

def projectedKeySet {d : ℕ}
    (default : Fin d) (indices : List ℕ)
    (rows : List (List (Fin d))) : Finset (List (Fin d)) :=
  (rows.map (malTsevProjectedKey default indices)).toFinset

/-- Pointwise combination commutes with projecting complete rows.
The key-side pointwise program is independently source-paid. -/
theorem malTsevProjectedKey_pointwise_keys
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ)
    (hindices : ∀ index ∈ indices, index < n)
    (first second third : List (Fin d))
    (hfirst : first.length = n)
    (hsecond : second.length = n)
    (hthird : third.length = n) :
    malTsevProjectedKey default indices
      ((malTsevPointwiseProgram d default operation).run
        ((first, second), third)) =
      keyOperation d default operation
        (malTsevProjectedKey default indices first)
        (malTsevProjectedKey default indices second)
        (malTsevProjectedKey default indices third) := by
  rw [malTsevProjectedKey_pointwise default operation
    indices hindices first second third hfirst hsecond hthird]
  unfold keyOperation
  apply List.ext_getElem
  · simp [malTsevPointwiseProgram_length,
      malTsevProjectedKey]
  · intro position hleft hright
    have hpos : position < indices.length := by
      simpa using hleft
    simp [malTsevPointwiseProgram_run,
      malTsevProjectedKey,
      List.getElem_mapIdx,
      List.getElem_map,
      List.getElem?_eq_getElem hpos]

/-- One physical round has exactly the projected keys obtained by
one finite ternary closure step. The equality is about key sets;
the earlier soundness theorem separately certifies the full rows. -/
theorem projectedWitnessRound_keySet_eq_step
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ)
    (hindices : ∀ index ∈ indices, index < n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n) :
    projectedKeySet default indices
      (malTsevProjectedWitnessRound default operation
        indices rows) =
      SymPlGH.Core.finiteTernaryStep
        (keyOperation d default operation)
        (projectedKeySet default indices rows) := by
  ext target
  have hstep :
      target ∈ SymPlGH.Core.finiteTernaryStep
        (keyOperation d default operation)
        (projectedKeySet default indices rows) ↔
      target ∈ projectedKeySet default indices rows ∨
        ∃ first ∈ projectedKeySet default indices rows,
          ∃ second ∈ projectedKeySet default indices rows,
            ∃ third ∈ projectedKeySet default indices rows,
              keyOperation d default operation
                first second third = target := by
    simp [SymPlGH.Core.finiteTernaryStep,
      Finset.mem_image, Finset.mem_product]
    constructor
    · rintro (h | ⟨first, second, third,
          ⟨hfirst, hsecond, hthird⟩, heq⟩)
      · exact Or.inl h
      · exact Or.inr ⟨first, hfirst, second, hsecond,
          third, hthird, heq⟩
    · rintro (h | ⟨first, hfirst, second, hsecond,
          third, hthird, heq⟩)
      · exact Or.inl h
      · exact Or.inr ⟨first, second, third,
          ⟨hfirst, hsecond, hthird⟩, heq⟩
  rw [hstep]
  simp only [projectedKeySet, List.mem_toFinset]
  rw [mem_projectedWitnessRound_key_iff]
  constructor
  · rintro (hsource | ⟨first, hfirst,
      second, hsecond, third, hthird, heq⟩)
    · exact Or.inl hsource
    · right
      refine ⟨malTsevProjectedKey default indices first,
        List.mem_map.mpr ⟨first, hfirst, rfl⟩,
        malTsevProjectedKey default indices second,
        List.mem_map.mpr ⟨second, hsecond, rfl⟩,
        malTsevProjectedKey default indices third,
        List.mem_map.mpr ⟨third, hthird, rfl⟩, ?_⟩
      exact (malTsevProjectedKey_pointwise_keys default
        operation indices hindices first second third
        (hrows first hfirst) (hrows second hsecond)
        (hrows third hthird)).symm.trans heq.symm
  · rintro (hsource | ⟨keyFirst, hfirstKey,
      keySecond, hsecondKey, keyThird,
      hthirdKey, heq⟩)
    · exact Or.inl hsource
    · obtain ⟨first, hfirst, hfirstEq⟩ :=
        List.mem_map.mp hfirstKey
      obtain ⟨second, hsecond, hsecondEq⟩ :=
        List.mem_map.mp hsecondKey
      obtain ⟨third, hthird, hthirdEq⟩ :=
        List.mem_map.mp hthirdKey
      right
      refine ⟨first, hfirst, second, hsecond,
        third, hthird, ?_⟩
      rw [← hfirstEq, ← hsecondEq, ← hthirdEq] at heq
      exact heq.symm.trans
        (malTsevProjectedKey_pointwise_keys default
          operation indices hindices first second third
          (hrows first hfirst) (hrows second hsecond)
          (hrows third hthird)).symm

/-- The next round keeps the declared full assignment arity. This
allows the key-closure equation to be iterated. -/
theorem projectedWitnessRound_row_length
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ) (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (row : List (Fin d))
    (hrow : row ∈ malTsevProjectedWitnessRound
      default operation indices rows) :
    row.length = n := by
  have htyped : ∀ source ∈ rows,
      ∃ tuple : Fin n → Fin d,
        source = List.ofFn tuple ∧ True := by
    intro source hsource
    let hlen := hrows source hsource
    refine ⟨SymPlGH.Encoding.Table.entry source hlen,
      ?_, trivial⟩
    exact (SymPlGH.Encoding.Table.ofFn_entry source hlen).symm
  have hpreserves : SymPlGH.PreservesRelation operation
      (fun _ : Fin n → Fin d => True) := by
    intro _ _ _ _ _ _
    trivial
  obtain ⟨tuple, hsame, _⟩ :=
    malTsevProjectedWitnessRound_sound default operation
      (fun _ : Fin n → Fin d => True) hpreserves
        indices rows htyped row hrow
  rw [hsame]
  simp

/-- Pure finite-key recurrence matching the physical iteration. -/
noncomputable def projectedKeySteps
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    ℕ → Finset (List (Fin d)) → Finset (List (Fin d))
  | 0, keys => keys
  | fuel + 1, keys =>
      projectedKeySteps default operation fuel
        (SymPlGH.Core.finiteTernaryStep
          (keyOperation d default operation) keys)

/-- After any fixed number of physical rounds, the projected-key
set equals that many finite closure steps, with complete rows still
retained for every resulting key. -/
theorem projectedWitnessRounds_keySet_eq_steps
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ)
    (hindices : ∀ index ∈ indices, index < n)
    (fuel : ℕ) (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n) :
    projectedKeySet default indices
      (malTsevProjectedWitnessRounds default operation
        indices fuel rows) =
      projectedKeySteps default operation fuel
        (projectedKeySet default indices rows) := by
  induction fuel generalizing rows with
  | zero => rfl
  | succ fuel ih =>
      simp only [malTsevProjectedWitnessRounds,
        projectedKeySteps]
      have hnext : ∀ row ∈ malTsevProjectedWitnessRound
          default operation indices rows, row.length = n := by
        intro row hrow
        exact projectedWitnessRound_row_length default
          operation indices rows hrows row hrow
      rw [ih _ hnext,
        projectedWitnessRound_keySet_eq_step default
          operation indices hindices rows hrows]

/-- All possible fixed-arity projected keys, represented as lists
to match the physical row encoding. -/
def projectedKeyUniverse (d arity : ℕ) :
    Finset (List (Fin d)) :=
  Finset.univ.image
    (List.ofFn : (Fin arity → Fin d) → List (Fin d))

private theorem mem_projectedKeyUniverse_iff
    {d arity : ℕ} (key : List (Fin d)) :
    key ∈ projectedKeyUniverse d arity ↔
      key.length = arity := by
  constructor
  · intro hkey
    obtain ⟨tuple, _, rfl⟩ :=
      Finset.mem_image.mp hkey
    simp
  · intro hlength
    apply Finset.mem_image.mpr
    refine ⟨SymPlGH.Encoding.Table.entry key hlength,
      Finset.mem_univ _, ?_⟩
    exact SymPlGH.Encoding.Table.ofFn_entry
      key hlength

private theorem projectedKeyUniverse_card_le
    (d arity : ℕ) :
    (projectedKeyUniverse d arity).card ≤ d ^ arity := by
  calc
    (projectedKeyUniverse d arity).card ≤
        (Finset.univ : Finset (Fin arity → Fin d)).card :=
      Finset.card_image_le
    _ = d ^ arity := by simp [Fintype.card_fun]

private theorem projectedKeySet_subset_universe
    {d : ℕ} (default : Fin d)
    (indices : List ℕ)
    (rows : List (List (Fin d))) :
    projectedKeySet default indices rows ⊆
      projectedKeyUniverse d indices.length := by
  intro key hkey
  obtain ⟨row, _, rfl⟩ :=
    List.mem_map.mp (List.mem_toFinset.mp hkey)
  exact (mem_projectedKeyUniverse_iff _).mpr (by
    simp [malTsevProjectedKey])

private theorem finiteKeyStep_subset_universe
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : ℕ) (keys : Finset (List (Fin d)))
    (hkeys : keys ⊆ projectedKeyUniverse d arity) :
    SymPlGH.Core.finiteTernaryStep
      (keyOperation d default operation) keys ⊆
        projectedKeyUniverse d arity := by
  intro key hkey
  rcases Finset.mem_union.mp hkey with hsource | hgenerated
  · exact hkeys hsource
  · obtain ⟨⟨first, second, third⟩, htriple, rfl⟩ :=
      Finset.mem_image.mp hgenerated
    have hfirst : first.length = arity :=
      (mem_projectedKeyUniverse_iff _).mp
        (hkeys (Finset.mem_product.mp htriple).1)
    exact (mem_projectedKeyUniverse_iff _).mpr (by
      simp [keyOperation, malTsevPointwiseProgram_length,
        hfirst])

private theorem projectedKeySteps_eq_of_fixed
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (keys : Finset (List (Fin d)))
    (hfixed : SymPlGH.Core.finiteTernaryStep
      (keyOperation d default operation) keys = keys)
    (fuel : ℕ) :
    projectedKeySteps default operation fuel keys = keys := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
      rw [projectedKeySteps, hfixed]
      exact ih

/-- Once the fixed finite key universe has paid for every possible
strict-growth round, the key set is stable under another closure
step. This proves the termination argument for the compiled fixed
iteration, without enumerating the full CSP relation. -/
private theorem projectedKeySteps_fixed_of_fuel
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity fuel : ℕ)
    (keys : Finset (List (Fin d)))
    (hkeys : keys ⊆ projectedKeyUniverse d arity)
    (hfuel : (projectedKeyUniverse d arity).card -
      keys.card ≤ fuel) :
    SymPlGH.Core.finiteTernaryStep
      (keyOperation d default operation)
      (projectedKeySteps default operation fuel keys) =
        projectedKeySteps default operation fuel keys := by
  induction fuel generalizing keys with
  | zero =>
      change SymPlGH.Core.finiteTernaryStep
        (keyOperation d default operation) keys = keys
      by_contra hne
      have hstrict : keys ⊂ SymPlGH.Core.finiteTernaryStep
          (keyOperation d default operation) keys :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨SymPlGH.Core.subset_finiteTernaryStep
            (keyOperation d default operation) keys,
            Ne.symm hne⟩
      have hcard := Finset.card_lt_card hstrict
      have hupper := Finset.card_le_card
        (finiteKeyStep_subset_universe default operation
          arity keys hkeys)
      omega
  | succ fuel ih =>
      let step := SymPlGH.Core.finiteTernaryStep
        (keyOperation d default operation) keys
      by_cases hfixed : step = keys
      · rw [projectedKeySteps_eq_of_fixed default
          operation keys hfixed (fuel + 1)]
        exact hfixed
      · have hstrict : keys ⊂ step :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨SymPlGH.Core.subset_finiteTernaryStep
              (keyOperation d default operation) keys,
              Ne.symm hfixed⟩
        have hcard := Finset.card_lt_card hstrict
        have hstep : step ⊆ projectedKeyUniverse d arity :=
          finiteKeyStep_subset_universe default operation
            arity keys hkeys
        have hfuel' : (projectedKeyUniverse d arity).card -
            step.card ≤ fuel := by omega
        change SymPlGH.Core.finiteTernaryStep
          (keyOperation d default operation)
          (projectedKeySteps default operation fuel step) =
            projectedKeySteps default operation fuel step
        exact ih step hstep hfuel'

/-- The `d^m` physical iterations have a stable projected-key set
on inputs whose projected key length is `m`. -/
theorem projectedWitnessBounded_keySet_fixed
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ)
    (hindices : ∀ index ∈ indices, index < n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n) :
    SymPlGH.Core.finiteTernaryStep
      (keyOperation d default operation)
      (projectedKeySet default indices
        ((malTsevProjectedWitnessBoundedProgram d
          indices.length default operation).run
            (indices, rows))) =
      projectedKeySet default indices
        ((malTsevProjectedWitnessBoundedProgram d
          indices.length default operation).run
            (indices, rows)) := by
  rw [malTsevProjectedWitnessBoundedProgram_run,
    projectedWitnessRounds_keySet_eq_steps default
      operation indices hindices (d ^ indices.length)
      rows hrows]
  apply projectedKeySteps_fixed_of_fuel default operation
    indices.length (d ^ indices.length)
    (projectedKeySet default indices rows)
    (projectedKeySet_subset_universe default indices rows)
  have hcard := projectedKeyUniverse_card_le d indices.length
  omega

private theorem projectedKeySteps_seed_subset
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (fuel : ℕ) (keys : Finset (List (Fin d))) :
    keys ⊆ projectedKeySteps default operation fuel keys := by
  induction fuel generalizing keys with
  | zero => exact Finset.Subset.rfl
  | succ fuel ih =>
      change keys ⊆ projectedKeySteps default operation fuel
        (SymPlGH.Core.finiteTernaryStep
          (keyOperation d default operation) keys)
      exact Finset.Subset.trans
        (SymPlGH.Core.subset_finiteTernaryStep
          (keyOperation d default operation) keys)
        (ih _)

private theorem projectedKeySteps_sound
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (fuel : ℕ)
    (seed keys : Finset (List (Fin d)))
    (hkeys : ∀ key ∈ keys,
      SymPlGH.Core.TernaryClosure
        (keyOperation d default operation)
        (· ∈ seed) key) :
    ∀ key ∈ projectedKeySteps default operation fuel keys,
      SymPlGH.Core.TernaryClosure
        (keyOperation d default operation)
        (· ∈ seed) key := by
  induction fuel generalizing keys with
  | zero => exact hkeys
  | succ fuel ih =>
      change ∀ key ∈ projectedKeySteps default operation fuel
        (SymPlGH.Core.finiteTernaryStep
          (keyOperation d default operation) keys),
        SymPlGH.Core.TernaryClosure
          (keyOperation d default operation)
          (· ∈ seed) key
      exact ih _
        (SymPlGH.Core.finiteTernaryStep_sound
          (keyOperation d default operation)
          seed keys hkeys)

/-- The fixed-depth physical witness printer has exactly the
generated projected ternary closure, not only a stable key set.
It also retains a complete assignment row for every printed key. -/
theorem projectedWitnessBounded_key_mem_iff_closure
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ)
    (hindices : ∀ index ∈ indices, index < n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (key : List (Fin d)) :
    key ∈ projectedKeySet default indices
      ((malTsevProjectedWitnessBoundedProgram d
        indices.length default operation).run
          (indices, rows)) ↔
      SymPlGH.Core.TernaryClosure
        (keyOperation d default operation)
        (· ∈ projectedKeySet default indices rows) key := by
  let seed := projectedKeySet default indices rows
  let output := projectedKeySet default indices
    ((malTsevProjectedWitnessBoundedProgram d
      indices.length default operation).run
        (indices, rows))
  have hsteps : output = projectedKeySteps default operation
      (d ^ indices.length) seed := by
    dsimp only [output, seed]
    rw [malTsevProjectedWitnessBoundedProgram_run]
    exact projectedWitnessRounds_keySet_eq_steps default
      operation indices hindices (d ^ indices.length)
        rows hrows
  have hfixed : SymPlGH.Core.finiteTernaryStep
      (keyOperation d default operation) output = output :=
    projectedWitnessBounded_keySet_fixed default operation
      indices hindices rows hrows
  change key ∈ output ↔
    SymPlGH.Core.TernaryClosure
      (keyOperation d default operation) (· ∈ seed) key
  rw [hsteps]
  constructor
  · intro hkey
    exact projectedKeySteps_sound default operation
      (d ^ indices.length) seed seed
        (by intro source hsource; exact .of_seed hsource)
      key hkey
  · intro hclosure
    induction hclosure with
    | of_seed hseed =>
        exact projectedKeySteps_seed_subset default
          operation (d ^ indices.length) seed hseed
    | @combine first second third _ _ _
        hfirst hsecond hthird =>
        have hstep :=
          SymPlGH.Core.finiteTernaryStep_mem_of_mem
            (keyOperation d default operation) output
            (hsteps.symm ▸ hfirst)
            (hsteps.symm ▸ hsecond)
            (hsteps.symm ▸ hthird)
        rw [hfixed] at hstep
        exact hsteps ▸ hstep

/-- A physical projected-witness closure covers the projection of
every tuple in the relation generated by the supplied frame. The
statement uses the original full rows as input; the machine prints
one full witness per projected key. -/
theorem projectedWitnessBounded_covers_relation
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (frames : List (Fin n → Fin d))
    (hframe : SymPlGH.Core.MalTsevFrame relation
      (fun tuple => tuple ∈ frames))
    (indices : List ℕ)
    (hindices : ∀ index ∈ indices, index < n)
    (target : Fin n → Fin d)
    (htarget : relation target) :
    malTsevProjectedKey default indices (List.ofFn target) ∈
      ((malTsevProjectedWitnessBoundedProgram d
        indices.length default operation).run
          (indices, frames.map List.ofFn)).map
        (malTsevProjectedKey default indices) := by
  have hrows : ∀ row ∈ frames.map List.ofFn,
      row.length = n := by
    intro row hrow
    obtain ⟨tuple, _, rfl⟩ := List.mem_map.mp hrow
    simp
  let printed := projectedKeySet default indices
    ((malTsevProjectedWitnessBoundedProgram d
      indices.length default operation).run
        (indices, frames.map List.ofFn))
  have hfixed : SymPlGH.Core.finiteTernaryStep
      (keyOperation d default operation) printed = printed :=
    projectedWitnessBounded_keySet_fixed default operation
      indices hindices (frames.map List.ofFn) hrows
  have hseed : ∀ source ∈ frames,
      malTsevProjectedKey default indices (List.ofFn source) ∈
        printed := by
    intro source hsource
    apply (projectedWitnessBounded_key_mem_iff_closure
      default operation indices hindices
        (frames.map List.ofFn) hrows _).2
    apply SymPlGH.Core.TernaryClosure.of_seed
    change malTsevProjectedKey default indices
      (List.ofFn source) ∈
        ((frames.map List.ofFn).map
          (malTsevProjectedKey default indices)).toFinset
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨List.ofFn source,
      List.mem_map.mpr ⟨source, hsource, rfl⟩, rfl⟩
  have hgenerated : ∀ source,
      SymPlGH.Core.TernaryClosure
        (SymPlGH.Core.tupleTernaryOperation operation)
        (fun tuple => tuple ∈ frames) source →
      malTsevProjectedKey default indices (List.ofFn source) ∈
        printed := by
    intro source hclosure
    induction hclosure with
    | of_seed hsource => exact hseed _ hsource
    | @combine first second third _ _ _ hfirst hsecond hthird =>
        have hstep :=
          SymPlGH.Core.finiteTernaryStep_mem_of_mem
            (keyOperation d default operation) printed
              hfirst hsecond hthird
        rw [hfixed] at hstep
        have hpoint :
            (malTsevPointwiseProgram d default operation).run
              ((List.ofFn first, List.ofFn second),
                List.ofFn third) =
              List.ofFn
                (SymPlGH.Core.tupleTernaryOperation
                  operation first second third) := by
          calc
            _ = List.ofFn (fun i : Fin n =>
                  operation (first i) (second i)
                    (third i)) := by
              simpa
                [SymPlGH.Encoding.Table.entry]
                using
                  (malTsevPointwiseProgram_eq_ofFn d n
                    default operation
                    (List.ofFn first) (List.ofFn second)
                    (List.ofFn third)
                    (by simp) (by simp) (by simp))
            _ = _ := rfl
        rw [← hpoint]
        rw [malTsevProjectedKey_pointwise_keys default
          operation indices hindices
            (List.ofFn first) (List.ofFn second)
            (List.ofFn third) (by simp) (by simp) (by simp)]
        exact hstep
  have hclosure :=
    (SymPlGH.Core.malTsevFrame_closure_iff
      operation hmalTsev relation
      (fun tuple => tuple ∈ frames) hpreserves
        hframe target).2 htarget
  simpa only [printed, projectedKeySet,
    List.mem_toFinset] using hgenerated target hclosure

end SymPlGH.Complexity.Structured
