module

public import SymPlGH.Even.Direct.OrbitKeysOwnerKeys

/-!
# The keys of the letters of an owner from the values of its cut band system

Lemma 14.34 (operation 2 of the interval calculation on the doubled ends; the start of a strand is read
at its first port, or at its first letter).

The word of operation 2 with seeds on the cut band system of an owner (`ownerVals`) holds at the state of a letter of
the recipe the least number of its strand with the parity of the marks met; read through the keys of the least
coordinates, it is the key of the letter (`vw_letterKey`). An isolated interval writes the seeds of its least
coordinates (`vw_iso_seed`), which are least points of the band system, so they lie below the length of the target and
the number of letters (`vw_side`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct SymPlGH.Algorithm.Bands

/-- **The word of operation 2 with seeds on a band system of marks.** -/
def sysVals (S : System Bool) : List (ℕ × Bool) :=
  ((runRecordsF S).1.map (CRecord.map (codeV (runRecordsF S).2))).foldl (cexpandG (seedWriter seed0)) []

/-- The values of a well-formed band system satisfy the value invariant. -/
theorem sysVals_ok {S : System Bool} (hS : S.WF) :
    ValsOK S.perm S.size (seedT S.perm (S.transOf flipV) seed0) (sysVals S) :=
  seedRuns_spec hS flipV seed0

/-- The reconstruction only appends. -/
theorem foldl_cexpandG_ext {M V : Type} [Monoid M] [MulAction M V] (iw : ℕ → ℕ → Bool → M → List V) :
    ∀ (rs : List (CRecord M)) (u : List V), ∃ e, rs.foldl (cexpandG iw) u = u ++ e
  | [], u => ⟨[], by simp⟩
  | r :: rs, u => by
      obtain ⟨e, he⟩ := foldl_cexpandG_ext iw rs (cexpandG iw u r)
      exact ⟨valPartG iw u r ++ e, by rw [List.foldl_cons, he, cexpandG, List.append_assoc]⟩

/-- **An isolated interval writes the seeds of its least coordinates.** -/
theorem vw_iso_seed (recs : List (CRecord ℕ)) (fp : List (FnNode Bool)) {i w : ℕ} {ρ : Bool} {f : ℕ}
    (hi : recs[i]? = some (.iso w ρ f)) {o : ℕ} (ho : o < (if ρ then (w + 1) / 2 else w)) :
    ((recs.map (CRecord.map (codeV fp))).foldl (cexpandG (seedWriter seed0)) [])[
        (((recs.take i).map (CRecord.map (codeV fp))).foldl (cexpandG (seedWriter seed0)) []).length + o]? =
      some (seed0
        ((((recs.take i).map (CRecord.map (codeV fp))).foldl (cexpandG (seedWriter seed0)) []).length + o)) := by
  obtain ⟨hil, hri⟩ := List.getElem?_eq_some_iff.mp hi
  have hsplit : recs = recs.take i ++ CRecord.iso w ρ f :: recs.drop (i + 1) := by
    rw [← hri, ← List.drop_eq_getElem_cons hil, List.take_append_drop]
  set u := ((recs.take i).map (CRecord.map (codeV fp))).foldl (cexpandG (seedWriter seed0)) [] with hu
  have how : o < w := by split_ifs at ho <;> omega
  obtain ⟨e, he⟩ := foldl_cexpandG_ext (seedWriter seed0) ((recs.drop (i + 1)).map (CRecord.map (codeV fp)))
    (cexpandG (seedWriter seed0) u ((CRecord.iso w ρ f).map (codeV fp)))
  have hpart : (valPartG (seedWriter seed0) u ((CRecord.iso w ρ f).map (codeV fp))).length = w :=
    length_seedWriter _ _ _ _ _
  conv_lhs => rw [hsplit, List.map_append, List.foldl_append, ← hu, List.map_cons, List.foldl_cons, he]
  rw [cexpandG, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [hpart]; exact how)]
  simp only [CRecord.map, valPartG, seedWriter]
  rw [getElem?_seedWord _ _ _ _ _ how, ite_eq_right]
  rintro ⟨hρ, hlt⟩
  simp only [hρ, ↓reduceIte] at ho
  omega

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
  {ws : WordProgram} {r : SymPlGH.Record.Direct.Expr} {cuts : List (ℕ × ℕ)}

/-- **The least coordinates of every isolated interval lie below the length of the target and the number of
letters.** -/
theorem vw_side (h : AddrsIn ws r) (hr : r.CircleTyped ws listOne tsrc) (hnd : cuts.Nodup)
    (hc : CutsOK ws listOne tsrc (· ∈ cuts) r) :
    ∀ i, ∀ w ρ f, (runRecordsF (cutSys (extWords ws r) TP (extRecipe ws r) cuts)).1[i]? = some (.iso w ρ f) →
      ∀ o < (if ρ then (w + 1) / 2 else w),
        ((((runRecordsF (cutSys (extWords ws r) TP (extRecipe ws r) cuts)).1.take i).map
          (CRecord.map (codeV (runRecordsF (cutSys (extWords ws r) TP (extRecipe ws r) cuts)).2))).foldl
            (cexpandG (seedWriter seed0)) []).length + o < (r.tgtPos ws).length + (Expr.positions ws r).length := by
  intro i w ρ f hi o ho
  set S := cutSys (extWords ws r) TP (extRecipe ws r) cuts with hSdef
  obtain ⟨s1, -, -, -⟩ := cutSys_conj TP h hr hnd hc.pos
  have hV := sysVals_ok s1
  have hseed := vw_iso_seed (runRecordsF S).1 (runRecordsF S).2 hi ho
  set y := ((((runRecordsF S).1.take i).map (CRecord.map (codeV (runRecordsF S).2))).foldl
    (cexpandG (seedWriter seed0)) []).length + o with hy
  have hyS : y < S.size := by
    rw [← hV.len]
    exact (List.getElem?_eq_some_iff.mp hseed).1
  obtain ⟨μ, k, hμ, -, -, -, hvw⟩ := vw_entry s1 hV hyS
  have hμy : μ = y := by
    have e := hvw.symm.trans hseed
    simp only [Option.some.injEq, seed0, Prod.mk.injEq] at e
    exact e.1
  rw [← hμy] at hyS ⊢
  exact orbitMin_lt TP h hr hnd hc hyS hμ

variable {p : MacroState} {v : MacroVertex}

/-- **The value at the state of a letter of an owner, read through the keys of the least coordinates, is the key of the
letter** (Lemma 14.34), for keys of the least coordinates giving the key of the least letter of every strand. -/
theorem vw_letterKey (hF : SegFacts listOne tsrc p) (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr}
    (hrv : v.1 = .inr r) (h : AddrsIn p.1.1 r) (hr : r.CircleTyped p.1.1 listOne tsrc) (hnd : cuts.Nodup)
    (hc : CutsOK p.1.1 listOne tsrc (· ∈ cuts) r) (kA : ℕ → ℕ × Bool)
    (hkA : ∀ x ∈ Expr.positions p.1.1 r, kA (leastIdx listOne tsrc p.1.1 r x) = srcKey listOne tsrc p v r x)
    {x : ℕ × ℕ} (hx : x ∈ Expr.positions p.1.1 r) :
    ((sysVals (cutSys (extWords p.1.1 r) TP (extRecipe p.1.1 r) cuts)).map (keyOfVal kA))[
        Expr.stateCoord (extWords p.1.1 r) noRail (extRecipe p.1.1 r) ((x, false), false)]? =
      some ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1) := by
  set S := cutSys (extWords p.1.1 r) TP (extRecipe p.1.1 r) cuts with hSdef
  obtain ⟨s1, s2, s3, s4⟩ := cutSys_conj TP h hr hnd hc.pos
  have hV := sysVals_ok s1
  have hxR := mem_positions_ext h hx
  have hcS : Expr.stateCoord (extWords p.1.1 r) noRail (extRecipe p.1.1 r) ((x, false), false) < S.size := by
    rw [s2]
    exact Expr.stateCoord_lt (by rw [retained_noRail]; exact hxR)
  obtain ⟨μ, k, hμ, hμM, hk, -, hvw⟩ := vw_entry s1 hV hcS
  obtain ⟨hm, hlt, n, hn⟩ := isOrbMin_leastIdx TP h hr hnd hc hx
  obtain ⟨m, hm'⟩ := Orbit.symm (System.perm_on s1) hlt ⟨n, hn⟩
  have hμl : leastIdx listOne tsrc p.1.1 r x = μ :=
    eq_of_isOrbMin (System.perm_on s1) (k := m + k) hμM hμ hm (by rw [Function.iterate_add_apply, hk, hm'])
  obtain ⟨-, hcoord, -⟩ := orbitMin_ext h hr hc hx
  have hlR : leastLetter listOne tsrc p.1.1 r x ∈ Expr.positions (extWords p.1.1 r) (extRecipe p.1.1 r) :=
    Expr.positions_of_linked _ _ _ (linked_leastLetter h hx) hxR
  have hit := iterate_conj cutPartner_closed s3
  have hmem := iterate_endStep_mem (cutPartner_closed (listOne := listOne) (tsrc := tsrc) (Cut := (· ∈ cuts)))
    (s := ((leastLetter listOne tsrc p.1.1 r x, false), false)) ⟨hlR, rfl⟩ k
  have hstep : (endStep (Expr.cutPartner (extWords p.1.1 r) listOne tsrc (· ∈ cuts) (extRecipe p.1.1 r)))^[k]
      ((leastLetter listOne tsrc p.1.1 r x, false), false) = ((x, false), false) := by
    refine Expr.stateCoord_inj (by rw [retained_noRail]; exact hmem.1) (by rw [retained_noRail]; exact hxR) ?_
    rw [← hit k _ ⟨hlR, rfl⟩, hcoord, hμl, hk]
  have hpar : markPar S μ k = missParity (Expr.cutPartner (extWords p.1.1 r) listOne tsrc (· ∈ cuts)
      (extRecipe p.1.1 r)) ((leastLetter listOne tsrc p.1.1 r x, false), false) k := by
    rw [← hμl, ← hcoord]
    exact markPar_eq_missParity cutPartner_closed s3 s4 ⟨hlR, rfl⟩ k
  have hkey := letterKey_orbit hF hv hrv h hr hx hstep
  rw [List.getElem?_map, hvw, Option.map_some, hkey, hpar]
  simp only [keyOfVal, ← hμl, hkA x hx, flipKey]

end SymPlGH.Record.Direct.OrbitKeys
