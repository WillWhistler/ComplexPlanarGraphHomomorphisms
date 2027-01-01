module

public import SymPlGH.Paper.Section13LabelTables

/-!
# Several sorts of labels

The step "Several sorts of labels" of Section 13.10. A family of label wires `w i`, one for each sort
`i : ι`, has its own numbers `Fin (d i)` at each sort. The label set of the family is the tagged
union `LabelSet d`, the pairs `⟨i, j⟩` of a sort and a number of it.

The input (`SortedLegDiagrams`) is what the step uses of the diagrams of the family whose legs are
label legs: for every word of sorts `w : Fin n → ι` (the sort of each leg), the diagrams with legs of
these sorts, their values in the space of tensors at the boundary of the list wire, in and out, and of
these legs, and the linear map that reads a value as a table. A table of such a diagram is read at
the tuples of labels whose `t`th label is of the sort of the `t`th leg (a number `j` of the sort `i`
being the label `⟨i, j⟩`); its entries at other tuples are not used. The diagrams are closed under
the constructions of the step `The family`, each for legs of matching sorts: the empty diagram,
diagrams side by side with their legs joined, legs passed through one another, tied, or added, and
a leg closed.

A *sorted diagram* with `k` places (`SortedDiagram`) is a diagram whose legs sit at distinct places
(the constrained places, each with the sort of its leg) and a complex number `c`. Its table on the
label set (`SortedDiagram.table`) is `c` times the table of the diagram at the tuples whose labels at
the constrained places have the sorts of the places, and `0` at every other tuple.

Results.
* The sorted diagrams are closed under the four operations (`SortedDiagram.exists_one`,
  `SortedDiagram.exists_mul`, `SortedDiagram.exists_reindex`, `SortedDiagram.exists_sum`), so their
  tables form a closed family (`SortedLegDiagrams.family`), on the labels numbered by `Fin |L|`.
* If the values at every word of at most `k` legs lie on finitely many lines, the members with `k`
  places lie on finitely many lines (`SortedLegDiagrams.family_rays_finite_of_le`); at `k = |L|²`
  this is finite type (`SortedLegDiagrams.family_finiteType`).
* If the values at every word lie on finitely many lines, the sorted diagrams, with values in the
  direct sum over the choices of constrained places and sorts, form a scheme of label tables on the
  label set (`SortedLegDiagrams.scheme`) whose family is the family above
  (`SortedLegDiagrams.scheme_family`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.SortedLabels

open SymPlGH.Evaluation.Frames SymPlGH.Problem.CaiChen SymPlGH.Paper.LabelTables
open scoped BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The label set of a family of label wires**: the pairs `⟨i, j⟩` of a sort `i` and a number
`j` of that sort. -/
abbrev LabelSet (d : ι → ℕ) : Type := Σ i : ι, Fin (d i)

/-- The labels numbered by `Fin |L|`. -/
abbrev labelEquiv (d : ι → ℕ) : LabelSet d ≃ Fin (Fintype.card (LabelSet d)) :=
  Fintype.equivFin (LabelSet d)

/-- **The diagrams of a family of label wires whose legs are label legs.** For every word of sorts
`w : Fin n → ι`, the diagrams with `n` legs, the `t`th of the sort `w t` (`Diagram w`); their values
at the boundary of the list wire and these legs (`value w`); and the linear map reading a value as a
table, a function of the labels on the legs, used at the tuples whose labels have the sorts of the
legs (`read w`). The diagrams are closed under the constructions on legs of matching sorts: the
empty diagram reads `1`; two diagrams with the same legs, side by side with their legs joined, read
the product; legs passed through one another, tied, or added, read the reindexed table; and the last
leg closed reads the sum over the numbers of its sort. -/
structure SortedLegDiagrams (d : ι → ℕ) where
  Diagram : {n : ℕ} → (Fin n → ι) → Type
  V : {n : ℕ} → (Fin n → ι) → Type
  [addCommGroup : ∀ {n : ℕ} (w : Fin n → ι), AddCommGroup (V w)]
  [module : ∀ {n : ℕ} (w : Fin n → ι), Module ℂ (V w)]
  value : ∀ {n : ℕ} (w : Fin n → ι), Diagram w → V w
  read : ∀ {n : ℕ} (w : Fin n → ι), V w →ₗ[ℂ] ((Fin n → LabelSet d) → ℂ)
  empty : ∃ D : Diagram (Fin.elim0 : Fin 0 → ι), ∀ z, read _ (value _ D) z = 1
  product : ∀ {n : ℕ} {w : Fin n → ι} (D E : Diagram w), ∃ F : Diagram w,
    ∀ z : Fin n → LabelSet d, (∀ t, (z t).1 = w t) →
      read w (value w F) z = read w (value w D) z * read w (value w E) z
  relabel : ∀ {n m : ℕ} {w : Fin n → ι} {w' : Fin m → ι} (D : Diagram w) (index : Fin n → Fin m),
    (∀ t, w' (index t) = w t) → ∃ F : Diagram w',
      ∀ z : Fin m → LabelSet d, (∀ t, (z t).1 = w' t) →
        read w' (value w' F) z = read w (value w D) (z ∘ index)
  close : ∀ {n : ℕ} {w : Fin (n + 1) → ι} (D : Diagram w), ∃ F : Diagram (fun t => w t.castSucc),
    ∀ z : Fin n → LabelSet d, (∀ t, (z t).1 = w t.castSucc) →
      read _ (value _ F) z =
        ∑ j : Fin (d (w (Fin.last n))), read w (value w D) (Fin.snoc z ⟨w (Fin.last n), j⟩)

attribute [instance] SortedLegDiagrams.addCommGroup SortedLegDiagrams.module

namespace SortedLegDiagrams

variable {d : ι → ℕ} (S : SortedLegDiagrams d)

/-- A diagram whose legs sit at places among `k` (`pos`, not necessarily distinct), of the sorts
`word`, with a complex number `c`. -/
structure LooseDiagram (k : ℕ) where
  n : ℕ
  pos : Fin n → Fin k
  word : Fin n → ι
  diagram : S.Diagram word
  c : ℂ

/-- The table on the label set: `c` times the table of the diagram at the tuples whose labels at the
places of the legs have the sorts of the legs, and `0` at every other tuple. -/
def LooseDiagram.table {S : SortedLegDiagrams d} {k : ℕ} (D : S.LooseDiagram k)
    (z : Fin k → LabelSet d) : ℂ :=
  if ∀ t, (z (D.pos t)).1 = D.word t then D.c * S.read D.word (S.value D.word D.diagram) (z ∘ D.pos)
  else 0

/-- **A sorted diagram with `k` places**: a diagram whose legs sit at distinct places, the
constrained places, each with the sort of its leg, and a complex number `c`. The other places are
dummy places. Its table (`table`, inherited) is `c` times the table of the diagram at the tuples in
which every constrained place carries a label of its sort, and `0` at every other tuple. -/
structure SortedDiagram (k : ℕ) extends S.LooseDiagram k where
  pos_injective : Function.Injective pos

variable {S}

omit [Fintype ι] in
/-- The table of a sorted diagram does not depend on the labels at the dummy places. -/
theorem SortedDiagram.table_eq_of_eqOn {k : ℕ} (D : S.SortedDiagram k) {z z' : Fin k → LabelSet d}
    (h : ∀ t, z (D.pos t) = z' (D.pos t)) : D.table z = D.table z' := by
  have hc : z ∘ D.pos = z' ∘ D.pos := funext h
  unfold LooseDiagram.table
  simp only [h, hc]

/-- The sorted diagram with no constrained place and `c = 0`; its table is `0`. -/
def zeroDiagram (k : ℕ) : S.SortedDiagram k where
  n := 0
  pos := Fin.elim0
  word := Fin.elim0
  diagram := S.empty.choose
  c := 0
  pos_injective := fun a => a.elim0

omit [Fintype ι] in
theorem zeroDiagram_table (k : ℕ) (z : Fin k → LabelSet d) : (zeroDiagram (S := S) k).table z = 0 := by
  unfold LooseDiagram.table
  split_ifs <;> simp [zeroDiagram]

omit [Fintype ι] in
/-- Every loose diagram has the table of a sorted diagram: legs at one place are tied, and two legs
of different sorts at one place give the zero table. -/
theorem LooseDiagram.exists_sorted {k : ℕ} (D : S.LooseDiagram k) :
    ∃ E : S.SortedDiagram k, ∀ z, E.table z = D.table z := by
  classical
  by_cases hc : ∀ t t', D.pos t = D.pos t' → D.word t = D.word t'
  · let I : Finset (Fin k) := Finset.univ.image D.pos
    let e : Fin I.card ≃ I := (I.orderIsoOfFin rfl).toEquiv
    have hpre : ∀ j : Fin I.card, ∃ t, D.pos t = (e j : Fin k) := fun j => by
      obtain ⟨t, -, ht⟩ := Finset.mem_image.mp (e j).2
      exact ⟨t, ht⟩
    let pre : Fin I.card → Fin D.n := fun j => (hpre j).choose
    have hpre' : ∀ j, D.pos (pre j) = e j := fun j => (hpre j).choose_spec
    let index : Fin D.n → Fin I.card := fun t =>
      e.symm ⟨D.pos t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
    have hindex : ∀ t, ((e (index t)) : Fin k) = D.pos t := by
      intro t
      simp only [index, Equiv.apply_symm_apply]
    let w' : Fin I.card → ι := fun j => D.word (pre j)
    have hw : ∀ t, w' (index t) = D.word t := fun t => hc _ _ ((hpre' _).trans (hindex t))
    obtain ⟨F, hF⟩ := S.relabel D.diagram index hw
    refine ⟨⟨⟨I.card, fun j => (e j : Fin k), w', F, D.c⟩,
      fun a b h => e.injective (Subtype.ext h)⟩, fun z => ?_⟩
    have hiff : (∀ j, (z (e j : Fin k)).1 = w' j) ↔ ∀ t, (z (D.pos t)).1 = D.word t := by
      constructor
      · intro h t
        rw [← hindex t, h, hw]
      · intro h j
        rw [← hpre' j]
        exact h _
    unfold LooseDiagram.table
    dsimp only
    by_cases hs : ∀ t, (z (D.pos t)).1 = D.word t
    · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs, hF (z ∘ fun j => (e j : Fin k)) (hiff.mpr hs)]
      rw [show ((z ∘ fun j => (e j : Fin k)) ∘ index) = z ∘ D.pos from
        funext fun t => congrArg z (hindex t)]
    · rw [ite_eq_right (mt hiff.mp hs), ite_eq_right hs]
  · push Not at hc
    obtain ⟨t, t', hp, hw⟩ := hc
    refine ⟨zeroDiagram k, fun z => ?_⟩
    rw [zeroDiagram_table]
    unfold LooseDiagram.table
    rw [ite_eq_right]
    intro h
    have h1 := h t
    have h2 := h t'
    rw [hp] at h1
    exact hw (h1.symm.trans h2)

omit [Fintype ι] in
/-- **The constant table**: every place a dummy place, the empty diagram, `c = 1`. -/
theorem SortedDiagram.exists_one (k : ℕ) : ∃ D : S.SortedDiagram k, ∀ z, D.table z = 1 := by
  refine ⟨⟨⟨0, Fin.elim0, Fin.elim0, S.empty.choose, 1⟩, fun a => a.elim0⟩, fun z => ?_⟩
  unfold LooseDiagram.table
  rw [ite_eq_left (fun t => t.elim0)]
  simp only [one_mul]
  exact S.empty.choose_spec _

omit [Fintype ι] in
/-- **Products**: the two diagrams side by side, the legs of a place constrained in both joined, the
numbers multiplied; the product is zero when a place is constrained in both with different sorts. -/
theorem SortedDiagram.exists_mul {k : ℕ} (D E : S.SortedDiagram k) :
    ∃ F : S.SortedDiagram k, ∀ z, F.table z = D.table z * E.table z := by
  obtain ⟨G1, hG1⟩ := S.relabel (w' := Fin.append D.word E.word) D.diagram (Fin.castAdd E.n)
    (fun t => Fin.append_left _ _ t)
  obtain ⟨G2, hG2⟩ := S.relabel (w' := Fin.append D.word E.word) E.diagram (Fin.natAdd D.n)
    (fun t => Fin.append_right _ _ t)
  obtain ⟨G, hG⟩ := S.product G1 G2
  obtain ⟨F, hF⟩ := LooseDiagram.exists_sorted (S := S)
    { n := D.n + E.n, pos := Fin.append D.pos E.pos, word := Fin.append D.word E.word,
      diagram := G, c := D.c * E.c }
  refine ⟨F, fun z => ?_⟩
  rw [hF]
  have hiff : (∀ t, (z (Fin.append D.pos E.pos t)).1 = Fin.append D.word E.word t) ↔
      (∀ t, (z (D.pos t)).1 = D.word t) ∧ (∀ t, (z (E.pos t)).1 = E.word t) := by
    rw [Fin.forall_fin_add]
    simp only [Fin.append_left, Fin.append_right]
  have h1 : (z ∘ Fin.append D.pos E.pos) ∘ Fin.castAdd E.n = z ∘ D.pos := by
    funext t
    simp only [Function.comp_apply, Fin.append_left]
  have h2 : (z ∘ Fin.append D.pos E.pos) ∘ Fin.natAdd D.n = z ∘ E.pos := by
    funext t
    simp only [Function.comp_apply, Fin.append_right]
  unfold LooseDiagram.table
  dsimp only
  by_cases hs : ∀ t, (z (Fin.append D.pos E.pos t)).1 = Fin.append D.word E.word t
  · obtain ⟨hD, hE⟩ := hiff.mp hs
    rw [ite_eq_left hs, ite_eq_left hD, ite_eq_left hE, hG (z ∘ Fin.append D.pos E.pos) hs,
      hG1 (z ∘ Fin.append D.pos E.pos) hs, hG2 (z ∘ Fin.append D.pos E.pos) hs, h1, h2]
    ring
  · rw [ite_eq_right hs]
    by_cases hD : ∀ t, (z (D.pos t)).1 = D.word t
    · by_cases hE : ∀ t, (z (E.pos t)).1 = E.word t
      · exact absurd (hiff.mpr ⟨hD, hE⟩) hs
      · rw [ite_eq_right hE, mul_zero]
    · rw [ite_eq_right hD, zero_mul]

omit [Fintype ι] in
/-- **Reindexing** along any map of places: the legs sent to one place are tied (the table is zero
if they have different sorts); the places outside the image are dummy places. -/
theorem SortedDiagram.exists_reindex {k k' : ℕ} (D : S.SortedDiagram k) (index : Fin k → Fin k') :
    ∃ F : S.SortedDiagram k', ∀ z, F.table z = D.table (z ∘ index) := by
  obtain ⟨F, hF⟩ := LooseDiagram.exists_sorted (S := S)
    { n := D.n, pos := index ∘ D.pos, word := D.word, diagram := D.diagram, c := D.c }
  exact ⟨F, fun z => (hF z).trans rfl⟩

/-- The sum over the labels of one sort. -/
theorem sum_labels_of_sort (i0 : ι) (g : LabelSet d → ℂ) :
    (∑ a : LabelSet d, if a.1 = i0 then g a else 0) = ∑ j : Fin (d i0), g ⟨i0, j⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single i0]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- **Summation** over the last place: a constrained place is closed by its leg, a dummy place
multiplies `c` by the number `|L|` of all labels. -/
theorem SortedDiagram.exists_sum {k : ℕ} (D : S.SortedDiagram (k + 1)) :
    ∃ F : S.SortedDiagram k, ∀ z, F.table z = ∑ a : LabelSet d, D.table (Fin.snoc z a) := by
  classical
  obtain ⟨⟨n, pos, w, diag, c⟩, inj⟩ := D
  dsimp only at inj ⊢
  by_cases h0 : ∃ t0, pos t0 = Fin.last k
  · obtain ⟨t0, ht0⟩ := h0
    cases n with
    | zero => exact t0.elim0
    | succ n =>
      let π : Equiv.Perm (Fin (n + 1)) := Equiv.swap t0 (Fin.last n)
      have hππ : ∀ s, π (π s) = s := fun s => Equiv.swap_apply_self _ _ _
      obtain ⟨F1, hF1⟩ := S.relabel (w' := fun s => w (π s)) diag π (fun t => by rw [hππ])
      obtain ⟨F2, hF2⟩ := S.close F1
      have hne : ∀ j : Fin n, pos (π j.castSucc) ≠ Fin.last k := by
        intro j h
        rw [← ht0] at h
        have h' := inj h
        have : j.castSucc = Fin.last n := by
          rw [← hππ j.castSucc, h']
          exact Equiv.swap_apply_left _ _
        exact (Fin.castSucc_lt_last j).ne this
      let pos' : Fin n → Fin k := fun j => (pos (π j.castSucc)).castPred (hne j)
      have hpos' : ∀ j, pos (π j.castSucc) = (pos' j).castSucc := fun j =>
        (Fin.castSucc_castPred _ _).symm
      refine ⟨⟨⟨n, pos', fun j => w (π j.castSucc), F2, c⟩, fun a b h => ?_⟩, fun z => ?_⟩
      · have h' : pos (π a.castSucc) = pos (π b.castSucc) := by
          rw [hpos', hpos', show pos' a = pos' b from h]
        exact Fin.castSucc_injective _ (π.injective (inj h'))
      · have hu : ∀ a : LabelSet d, ∀ s, (Fin.snoc z a : Fin (k + 1) → LabelSet d) (pos (π s)) =
            (Fin.snoc (z ∘ pos') a : Fin (n + 1) → LabelSet d) s := by
          intro a s
          refine Fin.lastCases ?_ (fun j => ?_) s
          · have : π (Fin.last n) = t0 := Equiv.swap_apply_right _ _
            rw [this, ht0, Fin.snoc_last, Fin.snoc_last]
          · rw [hpos', Fin.snoc_castSucc, Fin.snoc_castSucc]
            rfl
        have hcomp : ∀ a : LabelSet d, (Fin.snoc z a : Fin (k + 1) → _) ∘ pos =
            (Fin.snoc (z ∘ pos') a : Fin (n + 1) → LabelSet d) ∘ π := by
          intro a
          funext t
          simp only [Function.comp_apply]
          rw [← hu a (π t), hππ]
        have hcond : ∀ a : LabelSet d, (∀ t, ((Fin.snoc z a : Fin (k + 1) → _) (pos t)).1 = w t) ↔
            (∀ j, (z (pos' j)).1 = w (π j.castSucc)) ∧ a.1 = w (π (Fin.last n)) := by
          intro a
          rw [← π.forall_congr_right]
          simp only [hu]
          rw [Fin.forall_fin_succ']
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply]
        have hterm : ∀ a : LabelSet d,
            LooseDiagram.table { n := n + 1, pos := pos, word := w, diagram := diag, c := c }
              (Fin.snoc z a) =
            if (∀ j, (z (pos' j)).1 = w (π j.castSucc)) then
              (if a.1 = w (π (Fin.last n)) then c * S.read _ (S.value _ F1) (Fin.snoc (z ∘ pos') a) else 0)
            else 0 := by
          intro a
          unfold LooseDiagram.table
          dsimp only
          by_cases hy : ∀ j, (z (pos' j)).1 = w (π j.castSucc)
          · by_cases ha : a.1 = w (π (Fin.last n))
            · have hs := (hcond a).mpr ⟨hy, ha⟩
              have hsy : ∀ s, ((Fin.snoc (z ∘ pos') a : Fin (n + 1) → LabelSet d) s).1 = w (π s) := by
                intro s
                rw [← hu]
                exact hs _
              rw [ite_eq_left hs, ite_eq_left hy, ite_eq_left ha, hF1 _ hsy, hcomp]
            · rw [ite_eq_right (fun h => ha ((hcond a).mp h).2), ite_eq_left hy, ite_eq_right ha]
          · rw [ite_eq_right (fun h => hy ((hcond a).mp h).1), ite_eq_right hy]
        simp only [hterm]
        unfold LooseDiagram.table
        dsimp only
        by_cases hy : ∀ j, (z (pos' j)).1 = w (π j.castSucc)
        · rw [ite_eq_left hy]
          simp only [ite_eq_left hy]
          rw [sum_labels_of_sort, hF2 (z ∘ pos') hy, Finset.mul_sum]
        · rw [ite_eq_right hy]
          simp only [ite_eq_right hy, Finset.sum_const_zero]
  · push Not at h0
    let pos' : Fin n → Fin k := fun t => (pos t).castPred (h0 t)
    have hpos' : ∀ t, pos t = (pos' t).castSucc := fun t => (Fin.castSucc_castPred _ _).symm
    refine ⟨⟨⟨n, pos', w, diag, c * (Fintype.card (LabelSet d) : ℂ)⟩, fun a b h => ?_⟩,
      fun z => ?_⟩
    · exact inj (by rw [hpos', hpos', show pos' a = pos' b from h])
    · have key : ∀ a : LabelSet d, ∀ t, (Fin.snoc z a : Fin (k + 1) → _) (pos t) = z (pos' t) := by
        intro a t
        rw [hpos', Fin.snoc_castSucc]
      have keyc : ∀ a : LabelSet d, (Fin.snoc z a : Fin (k + 1) → _) ∘ pos = z ∘ pos' := by
        intro a
        funext t
        exact key a t
      unfold LooseDiagram.table
      dsimp only
      simp only [key, keyc]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      split_ifs <;> ring

/-- The table of a sorted diagram, on the labels numbered by `Fin |L|`. -/
def SortedDiagram.tableFin {k : ℕ} (D : S.SortedDiagram k) :
    (Fin k → Fin (Fintype.card (LabelSet d))) → ℂ :=
  fun a => D.table ((labelEquiv d).symm ∘ a)

variable (S)

variable (P : SymPlGH.Statement.Presentation (Fintype.card (LabelSet d))) (κ : P.K →+* ℂ)

/-- The tables of the sorted diagrams with `k` places, with values in `P.K` through `κ`. -/
def tables (k : ℕ) : Set ((Fin k → Fin (Fintype.card (LabelSet d))) → P.K) :=
  {f | ∃ D : S.SortedDiagram k, ∀ a, κ (f a) = D.tableFin a}

/-- **The tables of the sorted diagrams form a closed family** on the label set. -/
def family : ClosedRecordFamily P where
  functions := S.tables P κ
  one k := by
    obtain ⟨D, hD⟩ := SortedDiagram.exists_one (S := S) k
    exact ⟨D, fun a => by rw [map_one]; exact (hD _).symm⟩
  mul := by
    rintro k f g ⟨D, hD⟩ ⟨E, hE⟩
    obtain ⟨F, hF⟩ := SortedDiagram.exists_mul D E
    exact ⟨F, fun a => by rw [map_mul, hD, hE]; exact (hF _).symm⟩
  reindex := by
    rintro k m f ⟨D, hD⟩ index
    obtain ⟨F, hF⟩ := SortedDiagram.exists_reindex D index
    exact ⟨F, fun a => by rw [hD]; exact (hF ((labelEquiv d).symm ∘ a)).symm⟩
  sumLast := by
    rintro k f ⟨D, hD⟩
    obtain ⟨F, hF⟩ := SortedDiagram.exists_sum D
    refine ⟨F, fun a => ?_⟩
    rw [map_sum]
    show _ = F.table _
    rw [hF]
    exact Fintype.sum_equiv (labelEquiv d).symm _ _ (fun c => by
      rw [hD, SortedDiagram.tableFin, Fin.comp_snoc])

theorem mem_family_iff (k : ℕ) (f : (Fin k → Fin (Fintype.card (LabelSet d))) → P.K) :
    f ∈ (S.family P κ).functions k ↔ ∃ D : S.SortedDiagram k, ∀ a, κ (f a) = D.tableFin a :=
  Iff.rfl

/-- The extension by zero of a table of a diagram with legs at the places `pos` of the sorts `w`:
the table at the tuples whose labels at those places have those sorts, and `0` elsewhere. -/
def extend {k n : ℕ} (pos : Fin n → Fin k) (w : Fin n → ι) :
    ((Fin n → LabelSet d) → ℂ) →ₗ[ℂ] ((Fin k → Fin (Fintype.card (LabelSet d))) → ℂ) where
  toFun g a := if ∀ t, ((labelEquiv d).symm (a (pos t))).1 = w t then
    g ((labelEquiv d).symm ∘ a ∘ pos) else 0
  map_add' g h := by
    funext a
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c g := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem extend_read {k : ℕ} (D : S.SortedDiagram k) :
    extend D.pos D.word (S.read D.word (D.c • S.value D.word D.diagram)) = D.tableFin := by
  funext a
  simp only [extend, LinearMap.coe_mk, AddHom.coe_mk, map_smul, Pi.smul_apply, smul_eq_mul,
    SortedDiagram.tableFin, LooseDiagram.table]
  rw [mul_ite, mul_zero]
  rfl

/-- The choices of the constrained places among `k` places and of their sorts, as legs at places. -/
abbrev Choice (k : ℕ) : Type := Σ n : Fin (k + 1), (Fin n → Fin k) × (Fin n → ι)

/-- The choice of a sorted diagram. -/
def SortedDiagram.choice {S : SortedLegDiagrams d} {k : ℕ} (D : S.SortedDiagram k) : Choice (ι := ι) k :=
  ⟨⟨D.n, Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_injective _ D.pos_injective)⟩,
    D.pos, D.word⟩

/-- Scalar multiples of a set on finitely many lines lie on finitely many lines. -/
theorem rays_smul_finite {V : Type} [AddCommGroup V] [Module ℂ V] {T : Set V}
    (hT : (projectiveRay ℂ '' T).Finite) :
    (projectiveRay ℂ '' {v | ∃ c : ℂ, ∃ x ∈ T, v = c • x}).Finite := by
  apply (hT.insert ⊥).subset
  rintro _ ⟨_, ⟨c, x, hx, rfl⟩, rfl⟩
  by_cases hc : c = 0
  · left
    simp [hc]
  · right
    exact ⟨x, hx, (projectiveRay_smul_nonzero ℂ c hc x).symm⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Finitely many fixed linear readings, each from its own space, of sets on finitely many lines. -/
theorem finite_rays_of_readings_dep {J : Type} [Finite J] {V : J → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] {W : Type} [AddCommGroup W] [Module ℂ W] {T : ∀ i, Set (V i)}
    (reading : ∀ i, V i →ₗ[ℂ] W) (finite : ∀ i, (projectiveRay ℂ '' T i).Finite) {U : Set W}
    (read : ∀ u ∈ U, ∃ i, ∃ x ∈ T i, reading i x = u) : (projectiveRay ℂ '' U).Finite := by
  apply (Set.finite_iUnion fun i => finite_rays_image (reading i) (finite i)).subset
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨i, x, hx, rfl⟩ := read u hu
  exact Set.mem_iUnion.mpr ⟨i, ⟨reading i x, ⟨x, hx, rfl⟩, rfl⟩⟩

/-- **The tables of the sorted diagrams with `k` places lie on finitely many lines** if the values at
every word of at most `k` legs do: each table is the image of `c` times a value at the boundary of
its choice under one fixed linear map, and there are finitely many choices. -/
theorem tableFin_rays_finite (k : ℕ)
    (hfin : ∀ n ≤ k, ∀ w : Fin n → ι, (projectiveRay ℂ '' Set.range (S.value w)).Finite) :
    (projectiveRay ℂ '' Set.range (SortedDiagram.tableFin (S := S) (k := k))).Finite := by
  classical
  refine finite_rays_of_readings_dep (J := Choice (ι := ι) k)
    (T := fun i => {v : S.V i.2.2 | ∃ c : ℂ, ∃ x ∈ Set.range (S.value i.2.2), v = c • x})
    (fun i => extend i.2.1 i.2.2 ∘ₗ S.read i.2.2)
    (fun i => rays_smul_finite (hfin _ (Nat.lt_succ_iff.mp i.1.2) i.2.2)) ?_
  rintro _ ⟨D, rfl⟩
  refine ⟨D.choice, D.c • S.value D.word D.diagram, ⟨D.c, _, ⟨D.diagram, rfl⟩, rfl⟩, ?_⟩
  exact extend_read S D

omit [DecidableEq ι] in
/-- Functions with values in `P.K` whose images under `κ` lie in a set on finitely many lines lie on
finitely many lines. -/
theorem rays_finite_of_complex {k : ℕ} {T : Set ((Fin k → Fin (Fintype.card (LabelSet d))) → ℂ)}
    (hT : (projectiveRay ℂ '' T).Finite) {A : Set ((Fin k → Fin (Fintype.card (LabelSet d))) → P.K)}
    (hA : ∀ f ∈ A, (fun a => κ (f a)) ∈ T) : (projectiveRay P.K '' A).Finite := by
  classical
  let g : Submodule ℂ ((Fin k → Fin (Fintype.card (LabelSet d))) → ℂ) →
      Submodule P.K ((Fin k → Fin (Fintype.card (LabelSet d))) → P.K) := fun ρ =>
    if h : ∃ f ∈ A, projectiveRay ℂ (fun a => κ (f a)) = ρ then projectiveRay P.K (Classical.choose h)
    else ⊥
  refine (hT.image g).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨projectiveRay ℂ (fun a => κ (f a)), ⟨_, hA f hf, rfl⟩, ?_⟩
  have h : ∃ f' ∈ A, projectiveRay ℂ (fun a => κ (f' a)) = projectiveRay ℂ (fun a => κ (f a)) :=
    ⟨f, hf, rfl⟩
  show g _ = _
  simp only [g]
  rw [dite_eq_left h]
  obtain ⟨-, h0⟩ := Classical.choose_spec h
  exact SymPlGH.Evaluation.Odd.Record.RecordCodeLegs.projectiveRay_eq_of_complex κ
    (fun v : (Fin k → Fin (Fintype.card (LabelSet d))) → ℂ => v) (fun _ _ => rfl) rfl rfl h0

/-- **The members with `k` places lie on finitely many lines** if the values at every word of at
most `k` legs do. -/
theorem family_rays_finite_of_le (k : ℕ)
    (hfin : ∀ n ≤ k, ∀ w : Fin n → ι, (projectiveRay ℂ '' Set.range (S.value w)).Finite) :
    (projectiveRay P.K '' (S.family P κ).functions k).Finite :=
  rays_finite_of_complex P κ (S.tableFin_rays_finite k hfin) (by
    rintro f ⟨D, hD⟩
    exact ⟨D, (funext hD).symm⟩)

omit [DecidableEq ι] in
/-- The boundaries of at most `b` label legs of the wires of the family are finitely many. -/
theorem boundaries_finite (b : ℕ) : Finite (Σ n : Fin (b + 1), Fin n → ι) := inferInstance

/-- **Several sorts of labels, finite type**: if the values at each of the finitely many boundaries
of the list wire and at most `|L|²` label legs lie on finitely many lines, the closed family of the
tables of the sorted diagrams has finite type: its members with `|L|²` places lie on finitely many
lines. -/
theorem family_finiteType
    (hfin : ∀ n ≤ Fintype.card (LabelSet d) * Fintype.card (LabelSet d), ∀ w : Fin n → ι,
      (projectiveRay ℂ '' Set.range (S.value w)).Finite) :
    (projectiveRay P.K '' (S.family P κ).functions
      (Fintype.card (LabelSet d) * Fintype.card (LabelSet d))).Finite :=
  S.family_rays_finite_of_le P κ _ hfin

/-- The value space of the sorted diagrams with `k` places: the direct sum, over the choices of the
constrained places and of their sorts, of the spaces at the boundaries of the choices. -/
abbrev SchemeSpace (k : ℕ) : Type := (i : Choice (ι := ι) k) → S.V i.2.2

/-- The value of a sorted diagram: `c` times the value of its diagram, in the summand of its
choice. -/
def schemeValue (k : ℕ) (D : S.SortedDiagram k) : S.SchemeSpace k :=
  Pi.single (M := fun i : Choice (ι := ι) k => S.V i.2.2) D.choice (D.c • S.value D.word D.diagram)

/-- The table map: on each summand, the reading of the diagrams of its choice followed by the
extension by zero. -/
def schemeRead (k : ℕ) :
    S.SchemeSpace k →ₗ[ℂ] ((Fin k → Fin (Fintype.card (LabelSet d))) → ℂ) :=
  ∑ i : Choice (ι := ι) k, (extend i.2.1 i.2.2 ∘ₗ S.read i.2.2) ∘ₗ
    LinearMap.proj (R := ℂ) (φ := fun i : Choice (ι := ι) k => S.V i.2.2) i

theorem schemeRead_value (k : ℕ) (D : S.SortedDiagram k) :
    S.schemeRead k (S.schemeValue k D) = D.tableFin := by
  rw [schemeRead, LinearMap.sum_apply, Finset.sum_eq_single D.choice]
  · have h : Pi.single (M := fun i : Choice (ι := ι) k => S.V i.2.2) D.choice
        (D.c • S.value D.word D.diagram) D.choice = D.c • S.value D.word D.diagram :=
      Pi.single_eq_same _ _
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, schemeValue]
    rw [h]
    exact extend_read S D
  · intro i _ hi
    have h : Pi.single (M := fun i : Choice (ι := ι) k => S.V i.2.2) D.choice
        (D.c • S.value D.word D.diagram) i = 0 := Pi.single_eq_of_ne hi _
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, schemeValue]
    rw [h, map_zero, map_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem schemeValue_rays_finite (k : ℕ)
    (hfin : ∀ n ≤ k, ∀ w : Fin n → ι, (projectiveRay ℂ '' Set.range (S.value w)).Finite) :
    (projectiveRay ℂ '' Set.range (S.schemeValue k)).Finite := by
  refine finite_rays_of_readings_dep (J := Choice (ι := ι) k)
    (T := fun i => {v : S.V i.2.2 | ∃ c : ℂ, ∃ x ∈ Set.range (S.value i.2.2), v = c • x})
    (fun i => LinearMap.single ℂ (fun i : Choice (ι := ι) k => S.V i.2.2) i)
    (fun i => rays_smul_finite (hfin _ (Nat.lt_succ_iff.mp i.1.2) i.2.2)) ?_
  rintro _ ⟨D, rfl⟩
  refine ⟨D.choice, D.c • S.value D.word D.diagram, ⟨D.c, _, ⟨D.diagram, rfl⟩, rfl⟩, ?_⟩
  rfl

/-- **Several sorts of labels, the scheme**: if the values at every boundary of the list wire and
label legs of the wires of the family lie on finitely many lines, the sorted diagrams, with their
values in the direct sum over the choices of constrained places and sorts and the tables above, form
a scheme of label tables on the label set. -/
def scheme (hfin : ∀ (n : ℕ) (w : Fin n → ι), (projectiveRay ℂ '' Set.range (S.value w)).Finite) :
    LabelTableScheme (Fintype.card (LabelSet d)) where
  Diagram := S.SortedDiagram
  V := S.SchemeSpace
  value := S.schemeValue
  read := S.schemeRead
  finite k := S.schemeValue_rays_finite k (fun n _ w => hfin n w)
  empty k := by
    obtain ⟨D, hD⟩ := SortedDiagram.exists_one (S := S) k
    exact ⟨D, by rw [schemeRead_value]; funext a; exact hD _⟩
  product D E := by
    obtain ⟨F, hF⟩ := SortedDiagram.exists_mul D E
    exact ⟨F, by simp only [schemeRead_value]; funext a; exact hF _⟩
  relabel D index := by
    obtain ⟨F, hF⟩ := SortedDiagram.exists_reindex D index
    exact ⟨F, by simp only [schemeRead_value]; funext a; exact hF _⟩
  close D := by
    obtain ⟨F, hF⟩ := SortedDiagram.exists_sum D
    refine ⟨F, ?_⟩
    simp only [schemeRead_value]
    funext a
    show F.table _ = _
    rw [hF]
    exact (Fintype.sum_equiv (labelEquiv d).symm _ _ (fun c => by
      show D.table ((labelEquiv d).symm ∘ Fin.snoc a c) = _
      rw [Fin.comp_snoc])).symm

/-- The family of the scheme is the closed family of the tables of the sorted diagrams. -/
theorem scheme_family
    (hfin : ∀ (n : ℕ) (w : Fin n → ι), (projectiveRay ℂ '' Set.range (S.value w)).Finite) :
    (S.scheme hfin).family P κ = S.family P κ := by
  have h : ((S.scheme hfin).family P κ).functions = (S.family P κ).functions := by
    funext k
    ext f
    show (∃ D, (fun t => κ (f t)) = (S.scheme hfin).tableC k D) ↔ _
    exact ⟨fun ⟨D, hD⟩ => ⟨D, fun a => (congrFun hD a).trans (congrFun (S.schemeRead_value k D) a)⟩,
      fun ⟨D, hD⟩ => ⟨D, funext fun a => (hD a).trans (congrFun (S.schemeRead_value k D) a).symm⟩⟩
  generalize (S.scheme hfin).family P κ = F at h
  generalize S.family P κ = G at h
  cases F
  cases G
  cases h
  rfl

end SortedLegDiagrams

end SymPlGH.Paper.SortedLabels
