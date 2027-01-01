module

public import SymPlGH.Decision.Compile.Bal.Graded.Requests
public import SymPlGH.Decision.Compile.Bal.Graded.MemFormulas
public import SymPlGH.Decision.Compile.Bal.Graded.MemFormulasCode

/-!
# The queries and the slot identities that the memberships of a certificate read

Section 44.2 ("The certificate") and Table 41.format: the memberships of a certificate are taken in the spans of
the lists of Lemma 43.1 that the completion adds, at the pairs of strings of their encoding blocks, and the
generators of the plain calculus are listed among those of the whole category, at their slots or at slots with
a listed identity to them.

* `Shape.memSpaces s g`: the tested spaces of the memberships of the grading part `g`: for every membership of
  `reqList s g` and every pair of blocks of the encodings of its two letter lists from the unit, on data
  (`Prog.sencTT`, the blocks of `Shape.memT`);
* `Shape.spaceKeys`, `Shape.memQueryKeys s g`: the query keys of these spaces, `(U, B V)` for every listed map
  `b` between the two remainders and `(U, 1 V)` when the remainders agree, compared by `qHas`;
  `Shape.memQueryKeys_iff`: all keys are listed exactly when every tested space of the memberships has its
  queries (`queriesPresent`);
* `Shape.slotEqIds s`: the identities `slot k' = slot k` that `Shape.covered` may read, for a generator of the
  whole category at slot `k'` with the flat codes of a generator of the plain calculus at slot `k ≠ k'`;
  `Shape.covered_iff` and `Shape.mem_slotEqIds` say that `plainGensListed` reads these and no other identity.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal.Graded

namespace Shape

variable (s : Shape)

/-- **The tested spaces of the memberships** of a grading part, on data. -/
def memSpaces (g : GPart) : List ((ℕ × List ℕ) × (ℕ × List ℕ)) :=
  (reqList s g).flatMap fun m => (Prog.sencTT s m.1 [(0, [0], [])]).flatMap fun p =>
    (Prog.sencTT s m.2.1 [(0, [0], [])]).map fun p' => ((p.1, p.2.1), (p'.1, p'.2.1))

/-- **The query keys of a tested space**: `(U, B V)` for every listed map `b : R_i B → R_j`, and `(U, 1 V)`
when `i = j`. -/
def spaceKeys (w : (ℕ × List ℕ) × (ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  (s.bmaps.filter fun b => decide (b.1 = ocN s w.1.1) && decide (b.2.1 = ocN s w.2.1)).map
      (fun b => (w.1.2, Prog.nrm s b.2.2.1 ++ Prog.nrm s w.2.2 ++ [1])) ++
    if ocN s w.1.1 = ocN s w.2.1 then [(w.1.2, [0] ++ Prog.nrm s w.2.2 ++ [1])] else []

/-- **The query keys of the memberships** of a grading part. -/
def memQueryKeys (g : GPart) : List (List ℕ × List ℕ) := (s.memSpaces g).flatMap s.spaceKeys

theorem spaceKeys_iff (w : (ℕ × List ℕ) × (ℕ × List ℕ)) :
    (∀ k ∈ s.spaceKeys w, qHas s k.1 k.2 = true) ↔ queriesPresent s w = true := by
  unfold spaceKeys queriesPresent
  simp only [List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro h
    refine ⟨fun b hb => ?_, ?_⟩
    · by_cases hc : b.1 = ocN s w.1.1 ∧ b.2.1 = ocN s w.2.1
      · exact Or.inr (h _ (Or.inl ⟨b, ⟨hb, hc⟩, rfl⟩))
      · left; simpa using hc
    · by_cases hc : ocN s w.1.1 = ocN s w.2.1
      · exact Or.inr (h (w.1.2, [0] ++ Prog.nrm s w.2.2 ++ [1]) (Or.inr (by simp [hc])))
      · exact Or.inl hc
  · rintro ⟨h1, h2⟩ k (⟨b, ⟨hb, hc⟩, rfl⟩ | hk)
    · rcases h1 b hb with h | h
      · exact absurd hc (by simpa using h)
      · exact h
    · split_ifs at hk with hc
      · rw [List.mem_singleton.1 hk]
        rcases h2 with h | h
        · exact absurd hc h
        · exact h
      · exact absurd hk List.not_mem_nil

/-- **All query keys of the memberships are listed exactly when every tested space of the memberships has its
queries.** -/
theorem memQueryKeys_iff (g : GPart) :
    (∀ k ∈ s.memQueryKeys g, qHas s k.1 k.2 = true) ↔ ∀ w ∈ s.memSpaces g, queriesPresent s w = true := by
  unfold memQueryKeys
  simp only [List.mem_flatMap, forall_exists_index, and_imp]
  constructor
  · intro h w hw
    exact (s.spaceKeys_iff w).1 fun k hk => h k w hw hk
  · intro h k w hw hk
    exact (s.spaceKeys_iff w).2 (h w hw) k hk

/-- **The slot identities that the listing of the generators of the plain calculus may read.** -/
def slotEqIds : List (List MTok × List MTok) :=
  s.sharpItems.flatMap fun x =>
    (s.catGens.filter fun e => decide (e.1 = x.1) && decide (e.2.1 = x.2.1) && !decide (e.2.2 = x.2.2)).map
      fun e => ([(0, e.2.2, 0)], [(0, x.2.2, 0)])

theorem covered_iff (src tgt : List ℕ) (k : ℕ) :
    s.covered src tgt k = true ↔ ∃ e ∈ s.catGens, e.1 = src ∧ e.2.1 = tgt ∧
      (e.2.2 = k ∨ ([(0, e.2.2, 0)], [(0, k, 0)]) ∈ s.extra) := by
  unfold covered
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, memE]
  constructor
  · rintro ⟨e, he, ⟨h1, h2⟩, h3⟩
    refine ⟨e, he, h1, h2, h3.imp id fun h => ?_⟩
    obtain ⟨x, hx, rfl⟩ := h
    exact hx
  · rintro ⟨e, he, h1, h2, h3⟩
    exact ⟨e, he, ⟨h1, h2⟩, h3.imp id fun h => ⟨_, h, rfl⟩⟩

/-- **The identities read by the listing are slot identities of `slotEqIds`**: an identity that `covered` reads
for a generator of the plain calculus, at a generator of the whole category with another slot, is listed. -/
theorem mem_slotEqIds {x : List ℕ × List ℕ × ℕ} (hx : x ∈ s.sharpItems) {e : List ℕ × List ℕ × ℕ}
    (he : e ∈ s.catGens) (h1 : e.1 = x.1) (h2 : e.2.1 = x.2.1) (h3 : e.2.2 ≠ x.2.2) :
    ([(0, e.2.2, 0)], [(0, x.2.2, 0)]) ∈ s.slotEqIds :=
  List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simp [h1, h2, h3]⟩, rfl⟩⟩

/-- **The listing reads only the identities of `slotEqIds`**: the generators of the plain calculus are listed
exactly when each has a generator of the whole category with its flat codes, at its slot or at a slot whose
identity of `slotEqIds` is a further identity. -/
theorem plainGensListed_iff : s.plainGensListed = true ↔ ∀ x ∈ s.sharpItems, ∃ e ∈ s.catGens, e.1 = x.1 ∧
    e.2.1 = x.2.1 ∧ (e.2.2 = x.2.2 ∨ (([(0, e.2.2, 0)], [(0, x.2.2, 0)]) ∈ s.slotEqIds ∧
      ([(0, e.2.2, 0)], [(0, x.2.2, 0)]) ∈ s.extra)) := by
  unfold plainGensListed
  rw [List.all_eq_true]
  refine forall₂_congr fun x hx => ?_
  rw [s.covered_iff]
  constructor
  · rintro ⟨e, he, h1, h2, h3 | h3⟩
    · exact ⟨e, he, h1, h2, Or.inl h3⟩
    · by_cases h4 : e.2.2 = x.2.2
      · exact ⟨e, he, h1, h2, Or.inl h4⟩
      · exact ⟨e, he, h1, h2, Or.inr ⟨s.mem_slotEqIds hx he h1 h2 h4, h3⟩⟩
  · rintro ⟨e, he, h1, h2, h3 | h3⟩
    · exact ⟨e, he, h1, h2, Or.inl h3⟩
    · exact ⟨e, he, h1, h2, Or.inr h3.2⟩

end Shape

/-! ### Computability -/

section Comp

open Primrec

theorem memSpaces_computable : Computable₂ Shape.memSpaces := by
  have hsenc : Computable fun x : Shape × List ℕ => Prog.sencTT x.1 x.2 [(0, [0], [])] :=
    Prog.sencTT_computable.comp (Computable.pair Computable.fst (Computable.pair Computable.snd
      (Computable.const [(0, [0], [])])))
  have inner : Computable₂ fun (y : (Shape × GPart) × TM) (p : Prog.TB) =>
      (Prog.sencTT y.1.1 y.2.2.1 [(0, [0], [])]).map fun p' => ((p.1, p.2.1), (p'.1, p'.2.1)) :=
    (comp_map (hsenc.comp (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))))
      (Computable.pair (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))))
        (Computable.pair (Computable.fst.comp Computable.snd)
          (Computable.fst.comp (Computable.snd.comp Computable.snd)))).to₂).to₂
  have mid : Computable₂ fun (x : Shape × GPart) (m : TM) => (Prog.sencTT x.1 m.1 [(0, [0], [])]).flatMap fun p =>
      (Prog.sencTT x.1 m.2.1 [(0, [0], [])]).map fun p' => ((p.1, p.2.1), (p'.1, p'.2.1)) :=
    (comp_flatMap (hsenc.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd))) inner).to₂
  show Computable fun p : Shape × GPart => p.1.memSpaces p.2
  exact (comp_flatMap reqList_computable mid).of_eq fun _ => rfl

theorem spaceKeys_computable :
    Computable fun x : Shape × ((ℕ × List ℕ) × (ℕ × List ℕ)) => x.1.spaceKeys x.2 := by
  have hs : Computable fun x : Shape × ((ℕ × List ℕ) × (ℕ × List ℕ)) => x.1 := Computable.fst
  have k1 : Computable fun x : Shape × ((ℕ × List ℕ) × (ℕ × List ℕ)) => x.2.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have u1 : Computable fun x : Shape × ((ℕ × List ℕ) × (ℕ × List ℕ)) => x.2.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.snd)
  have k2 : Computable fun x : Shape × ((ℕ × List ℕ) × (ℕ × List ℕ)) => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have u2 : Computable fun x : Shape × ((ℕ × List ℕ) × (ℕ × List ℕ)) => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have o1 := ocN_primrec.to_comp.comp (Computable.pair hs k1)
  have o2 := ocN_primrec.to_comp.comp (Computable.pair hs k2)
  have n2 := nrmC_computable.comp (Computable.pair hs u2)
  have hf : Computable₂ fun (x : Shape × ((ℕ × List ℕ) × (ℕ × List ℕ))) (b : ℕ × ℕ × List ℕ × ℕ) =>
      decide (b.1 = ocN x.1 x.2.1.1) && decide (b.2.1 = ocN x.1 x.2.2.1) :=
    (Primrec.and.to_comp.comp (Primrec.eq.decide.to_comp.comp (Computable.fst.comp Computable.snd) (o1.comp Computable.fst))
      (Primrec.eq.decide.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (o2.comp Computable.fst))).to₂
  have hfil : Computable fun x : Shape × ((ℕ × List ℕ) × (ℕ × List ℕ)) =>
      x.1.bmaps.filter fun b => decide (b.1 = ocN x.1 x.2.1.1) && decide (b.2.1 = ocN x.1 x.2.2.1) :=
    (comp_flatMap (Shape.bmaps_primrec.to_comp.comp hs) (Computable.cond hf
      (Computable.list_cons.comp Computable.snd (Computable.const [])) (Computable.const [])).to₂).of_eq fun x => by
        simp only [Bool.cond_eq_ite]
        induction x.1.bmaps with
        | nil => rfl
        | cons b l ih => by_cases hb : (decide (b.1 = ocN x.1 x.2.1.1) && decide (b.2.1 = ocN x.1 x.2.2.1)) = true <;>
            simp_all [List.filter_cons]
  have hm : Computable₂ fun (x : Shape × ((ℕ × List ℕ) × (ℕ × List ℕ))) (b : ℕ × ℕ × List ℕ × ℕ) =>
      (x.2.1.2, Prog.nrm x.1 b.2.2.1 ++ Prog.nrm x.1 x.2.2.2 ++ [1]) :=
    (Computable.pair (u1.comp Computable.fst) (Computable.list_append.comp (Computable.list_append.comp
      (nrmC_computable.comp (Computable.pair (hs.comp Computable.fst)
        (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))) (n2.comp Computable.fst))
      (Computable.const [1]))).to₂
  have hlast : Computable fun x : Shape × ((ℕ × List ℕ) × (ℕ × List ℕ)) =>
      if ocN x.1 x.2.1.1 = ocN x.1 x.2.2.1 then [(x.2.1.2, [0] ++ Prog.nrm x.1 x.2.2.2 ++ [1])] else [] :=
    (Computable.cond (Primrec.eq.decide.to_comp.comp o1 o2)
      (Computable.list_cons.comp (Computable.pair u1 (Computable.list_append.comp
        (Computable.list_append.comp (Computable.const [0]) n2) (Computable.const [1]))) (Computable.const []))
      (Computable.const [])).of_eq fun x => by simp only [Bool.cond_eq_ite, decide_eq_true_eq]
  exact (Computable.list_append.comp (comp_map hfil hm) hlast).of_eq fun _ => rfl

theorem memQueryKeys_computable : Computable₂ Shape.memQueryKeys := by
  show Computable fun p : Shape × GPart => p.1.memQueryKeys p.2
  exact (comp_flatMap memSpaces_computable
    (spaceKeys_computable.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂).of_eq
    fun _ => rfl

/-- The slot identities as a double flat map. -/
theorem slotEqIds_eq (s : Shape) : s.slotEqIds = s.sharpItems.flatMap fun x => s.catGens.flatMap fun e =>
    bif decide (e.1 = x.1) && decide (e.2.1 = x.2.1) && !decide (e.2.2 = x.2.2) then
      [(([(0, e.2.2, 0)] : List MTok), ([(0, x.2.2, 0)] : List MTok))] else [] := by
  unfold Shape.slotEqIds
  congr 1
  funext x
  induction s.catGens with
  | nil => rfl
  | cons e l ih =>
    rw [List.filter_cons, List.flatMap_cons, ← ih]
    cases decide (e.1 = x.1) && decide (e.2.1 = x.2.1) && !decide (e.2.2 = x.2.2) <;> rfl

theorem slotEqIds_computable : Computable Shape.slotEqIds := by
  have hsh : Computable Shape.sharpItems := Prog.sharpItems_computable
  have hc : Computable fun z : (Shape × (List ℕ × List ℕ × ℕ)) × (List ℕ × List ℕ × ℕ) =>
      decide (z.2.1 = z.1.2.1) && decide (z.2.2.1 = z.1.2.2.1) && !decide (z.2.2.2 = z.1.2.2.2) :=
    (Primrec.and.comp (Primrec.and.comp (Primrec.eq.decide.comp (fst.comp snd) (fst.comp (snd.comp fst)))
      (Primrec.eq.decide.comp (fst.comp (snd.comp snd)) (fst.comp (snd.comp (snd.comp fst)))))
      (Primrec.not.comp (Primrec.eq.decide.comp (snd.comp (snd.comp snd))
        (snd.comp (snd.comp (snd.comp fst)))))).to_comp
  have hid : Computable fun z : (Shape × (List ℕ × List ℕ × ℕ)) × (List ℕ × List ℕ × ℕ) =>
      [(([(0, z.2.2.2, 0)] : List MTok), ([(0, z.1.2.2.2, 0)] : List MTok))] :=
    (Primrec.list_cons.comp (Primrec.pair
      (Primrec.list_cons.comp (Primrec.pair (const 0) (Primrec.pair (snd.comp (snd.comp snd)) (const 0))) (const []))
      (Primrec.list_cons.comp (Primrec.pair (const 0) (Primrec.pair (snd.comp (snd.comp (snd.comp fst)))
        (const 0))) (const []))) (const [])).to_comp
  have inner : Computable₂ fun (y : Shape × (List ℕ × List ℕ × ℕ)) (e : List ℕ × List ℕ × ℕ) =>
      bif decide (e.1 = y.2.1) && decide (e.2.1 = y.2.2.1) && !decide (e.2.2 = y.2.2.2) then
        [(([(0, e.2.2, 0)] : List MTok), ([(0, y.2.2.2, 0)] : List MTok))] else [] :=
    (Computable.cond hc hid (Computable.const [])).to₂
  have mid : Computable₂ fun (s : Shape) (x : List ℕ × List ℕ × ℕ) => s.catGens.flatMap fun e =>
      bif decide (e.1 = x.1) && decide (e.2.1 = x.2.1) && !decide (e.2.2 = x.2.2) then
        [(([(0, e.2.2, 0)] : List MTok), ([(0, x.2.2, 0)] : List MTok))] else [] :=
    (comp_flatMap (Shape.catGens_primrec.to_comp.comp Computable.fst) inner).to₂
  exact (comp_flatMap hsh mid).of_eq fun s => (slotEqIds_eq s).symm

end Comp

end SymPlGH.Decision.Compile.Bal
