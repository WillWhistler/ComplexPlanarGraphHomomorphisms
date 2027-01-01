module

public import SymPlGH.Even.Direct.Regions
public import SymPlGH.Even.Direct.White.WhiteBigonWriter
public import SymPlGH.Even.Direct.RecordInterface

/-!
# One step of a writer: replacing a region of the drawing

Lemmas 14.23 and 14.34. Every move of Lemma 14.22
rewrites the drawing region by region: it removes the nodes `R` of a region and its internal
ribbons `I`, and writes the nodes `R'` with new ribbons `fresh` (names unused in the drawing, with
their word addresses). If the region identity holds at every valid assignment of the other ribbons,
the value of the drawing changes by the scalar of the identity.

* `Macro.replaceRegion`: the rewritten drawing.
* `macroDenote_replaceRegion`: its value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The drawing with the nodes `R` replaced by `R'`, the internal ribbons `I` removed and the new
ribbons `fresh` added; the word program is kept. -/
def Macro.replaceRegion (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ)) : Macro :=
  (m.1,((m.2.1.filter fun r => decide (r.1 ∉ I)) ++ fresh,eraseAll m.2.2 R ++ R'))

/-- Looking up a key that does not occur gives nothing. -/
theorem lookup_eq_none_of_not_mem {β : Type} (l : List (ℕ × β)) (e : ℕ) (out : e ∉ l.map Prod.fst) :
    l.lookup e = none := by
  induction l with
  | nil => rfl
  | cons r rest ih =>
      obtain ⟨k,v⟩ := r
      have differ : (e == k) = false := beq_false_of_ne fun h => out (by simp [h])
      simp only [List.lookup,differ]
      exact ih fun h => out (List.mem_cons_of_mem _ h)

/-- Looking up a key of the first table in a concatenation looks in the first table. -/
theorem lookup_append_of_not_mem (l l' : List (ℕ × ℕ)) (e : ℕ) (out : e ∉ l'.map Prod.fst) :
    (l ++ l').lookup e = l.lookup e := by
  induction l with
  | nil => exact lookup_eq_none_of_not_mem l' e out
  | cons r rest ih =>
      obtain ⟨k,v⟩ := r
      by_cases same : e = k
      · subst same; simp [List.lookup]
      · have differ : (e == k) = false := beq_false_of_ne same
        simp only [List.cons_append,List.lookup,differ,ih]

/-- Looking up a key absent from the first table looks in the second. -/
theorem lookup_append_of_none (l l' : List (ℕ × ℕ)) (e : ℕ) (none : l.lookup e = none) :
    (l ++ l').lookup e = l'.lookup e := by
  rw [List.lookup_append, none, Option.none_or]

/-- In a table with distinct keys, a member is found by lookup. -/
theorem lookup_of_mem_nodup (l : List (ℕ × ℕ)) (nd : (l.map Prod.fst).Nodup) (e a : ℕ) (mem : (e,a) ∈ l) :
    l.lookup e = some a := by
  induction l with
  | nil => exact absurd mem List.not_mem_nil
  | cons r rest ih =>
      obtain ⟨k,v⟩ := r
      rcases List.mem_cons.mp mem with h | h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        simp [List.lookup]
      · have differ : e ≠ k := by
          intro hk
          subst hk
          exact (List.nodup_cons.mp nd).1 (List.mem_map.mpr ⟨(e,a),h,rfl⟩)
        have beq : (e == k) = false := beq_false_of_ne differ
        simp only [List.lookup,beq]
        exact ih (List.nodup_cons.mp nd).2 h

/-- Replacing a region keeps the ribbon words. -/
theorem macroWord_replaceRegion (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ)) (e : ℕ)
    (notI : e ∉ I) (notFresh : e ∉ fresh.map Prod.fst) :
    macroWord (m.replaceRegion R R' I fresh) e = macroWord m e := by
  unfold macroWord Macro.replaceRegion
  simp only
  rw [lookup_append_of_not_mem _ _ e notFresh,lookup_filter_of_keep _ _ e fun v => by simp [notI]]

/-- **One step of a writer** (for Lemma 14.13): if the region `R` over its internal ribbons `I`
is `λ` times the region `R'` over the new ribbons at every valid assignment of the other ribbons,
and no other node touches `I`, the drawing is `λ` times the rewritten drawing. -/
theorem macroDenote_replaceRegion {K : Type} [CommRing K] (A : Alphabet K) (m : Macro) (R R' : List MacroVertex)
    (I : List ℕ) (fresh : List (ℕ × ℕ)) (lam : K)
    (sub : R.Subperm m.2.2) (names : (m.2.1.map Prod.fst).Nodup) (inI : ∀ e ∈ I, e ∈ m.2.1.map Prod.fst)
    (ndI : I.Nodup) (freshOut : ∀ e ∈ fresh.map Prod.fst, e ∈ m.2.1.map Prod.fst → e ∈ I)
    (ndFresh : (fresh.map Prod.fst).Nodup)
    (restPorts : ∀ v ∈ eraseAll m.2.2 R, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst ∧ p.1 ∉ I)
    (restInside : ∀ v ∈ eraseAll m.2.2 R, ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length)
    (local_ : ∀ c : ℕ → List ℕ, (∀ e ∈ (m.2.1.map Prod.fst).filter (fun e => decide (e ∉ I)),
        Valid A.dim (macroWord m e) (c e)) →
      regionValue A m.1 (macroWord m) I R c =
        lam * regionValue A m.1 (macroWord (m.replaceRegion R R' I fresh)) (fresh.map Prod.fst) R' c) :
    macroDenote A m = lam * macroDenote A (m.replaceRegion R R' I fresh) := by
  set B := (m.2.1.map Prod.fst).filter (fun e => decide (e ∉ I)) with hB
  have permI : ((m.2.1.map Prod.fst).filter (fun e => !decide (e ∉ I))).Perm I := by
    refine (List.perm_ext_iff_of_nodup (names.filter _) ndI).mpr fun e => ?_
    simp only [List.mem_filter,decide_not,Bool.not_not,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨inI e h,h⟩⟩
  have oldNames : (m.2.1.map Prod.fst).Perm (B ++ I) :=
    (List.filter_append_perm _ _).symm.trans (List.Perm.append_left _ permI)
  have newNames : ((m.replaceRegion R R' I fresh).2.1.map Prod.fst).Perm (B ++ fresh.map Prod.fst) := by
    simp only [Macro.replaceRegion,List.map_append,hB,List.filter_map]
    rfl
  have oldDistinct : (B ++ I).Nodup := oldNames.nodup_iff.mp names
  have newDistinct : (B ++ fresh.map Prod.fst).Nodup := by
    refine List.nodup_append.mpr ⟨names.filter _,ndFresh,fun x hx y hy e => ?_⟩
    subst e
    have inI := freshOut x hy (List.mem_filter.mp hx).1
    have notI : x ∉ I := by simpa using (List.mem_filter.mp hx).2
    exact notI inI
  rw [macroDenote_perm_nodes A m (eraseAll m.2.2 R ++ R) (eraseAll_append_perm _ _ sub).symm]
  refine macroDenote_replace A (m.1,(m.2.1,eraseAll m.2.2 R ++ R)) (m.replaceRegion R R' I fresh) [] B I
    (fresh.map Prod.fst) (eraseAll m.2.2 R) R R' lam (List.append_nil _).symm rfl rfl oldNames newNames
    oldDistinct newDistinct ?_ ?_ restInside local_
  · intro e he
    have notI : e ∉ I := by simpa using (List.mem_filter.mp he).2
    exact macroWord_replaceRegion m R R' I fresh e notI fun h => notI (freshOut e h (List.mem_filter.mp he).1)
  · intro v hv p hp
    obtain ⟨in_names,notI⟩ := restPorts v hv p hp
    exact List.mem_filter.mpr ⟨in_names,by simpa using notI⟩

/-- In a well-formed drawing, a ribbon with both of its ports in the region `R` touches no other
node. -/
theorem eraseAll_away (m : Macro) (wf : m.WellFormed) (R : List MacroVertex) (sub : R.Subperm m.2.2) (e : ℕ)
    (two : (portList R).count e = 2) : ∀ v ∈ eraseAll m.2.2 R, e ∉ v.2.map Prod.fst := by
  intro v hv hp
  have perm := eraseAll_append_perm m.2.2 R sub
  have total : (portList m.2.2).count e = (portList (eraseAll m.2.2 R)).count e + (portList R).count e := by
    unfold portList
    rw [← (perm.flatMap_right (fun v : MacroVertex => v.2.map Prod.fst)).count_eq e]
    simp [List.count_append]
  have named : e ∈ m.ribbonNames := by
    have : e ∈ portList R := List.count_pos_iff.mp (by omega)
    obtain ⟨w,hw,hp'⟩ := List.mem_flatMap.mp this
    obtain ⟨port,hport,rfl⟩ := List.mem_map.mp hp'
    exact wf.ports w (sub.subset hw) port hport
  have twice : (portList m.2.2).count e = 2 := wf.twice e named
  have restPos : 1 ≤ (portList (eraseAll m.2.2 R)).count e :=
    one_le_count (List.mem_flatMap.mpr ⟨v,hv,hp⟩)
  omega

end SymPlGH.Record.Direct
