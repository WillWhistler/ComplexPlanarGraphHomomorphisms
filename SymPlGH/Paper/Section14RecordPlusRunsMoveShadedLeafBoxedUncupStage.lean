module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedSteps
public import SymPlGH.Paper.Section14RecordPlusRunsUncupChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassTail

/-!
# The runs of the shaded doubled leaf: the cups of `W` absorbed into the box, one chain at a time (proof of Lemma
14.23, Lemma 14.39(d))

Between the closed tree of the leaf put into the box (`Record.slTreeBoxed`) and the record with the cups of `W`
absorbed (`Record.slUncupped`) the records have one shape (`Record.boxStage`): the trees `VT`, then the fresh
crossings of the items of the closed tree `t` with the indices `js` (`freshAt`); the faces of a record `S` with the
face `W` reading `rdW` and holding `cW`, and a last face, the box, reading `rdB` and holding `cB`.

Taking away the fresh crossings with the indices `rem` together with a chain of cups of the content of `W` is a step
of taking away a chain of cups and a block of crossings (`Record.UncupHyps`), when the readings take the shape of that
step, the keys of the trees `VT`, of the stretches and of the other faces lie below the fresh keys, and every node that
the step takes away reaches no letter that the record after it does not reach (`Record.boxStage_uncupHyps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The shape -/

/-- The passage of the fresh crossing of the item `j` of `t`, as in `Record.freshTrees`. -/
def freshInv (r₀ : Record) (t : RTree) (j : ℕ) : Bool := !Record.sideDual r₀ (tItem t j).key (tItem t j).sideCode

/-- **The fresh crossings of the items of `t` with the indices `js`**, each a tree of its own. -/
def freshAt (r₀ : Record) (t : RTree) (kf : ℕ → ℕ) (js : List ℕ) : List (ℕ × RTree) :=
  js.map fun j => (0, .crossing (kf j) (tItem t j).node (freshInv r₀ t j) (.equality .nil))

/-- **The block of the fresh crossings with the indices `js`** (key, node, passage). -/
def freshKs (r₀ : Record) (t : RTree) (kf : ℕ → ℕ) (js : List ℕ) : List (ℕ × ℕ × Bool) :=
  js.map fun j => (kf j, (tItem t j).node, freshInv r₀ t j)

theorem freshTrees_eq_freshAt (r₀ : Record) (t : RTree) (kf : ℕ → ℕ) (n : ℕ) :
    r₀.freshTrees t kf n = freshAt r₀ t kf (List.range n) := rfl

/-- **A record between the box and the cups absorbed** (see the head of the file). -/
def Record.boxStage (S : Record) (iW : ℕ) (fst : List ℕ) (VT : List (ℕ × RTree)) (r₀ : Record) (t : RTree)
    (kf : ℕ → ℕ) (js : List ℕ) (rdW : List RItem) (cW : ℕ) (rdB : List RItem) (cB : ℕ) : Record :=
  { S with
    vertexTrees := VT ++ freshAt r₀ t kf js
    faces := S.faces.set iW (fst, [rdW], cW) ++ [([], [rdB], cB)] }

namespace Record

variable (S : Record) (iW : ℕ) (fst : List ℕ) (VT : List (ℕ × RTree)) (r₀ : Record) (t : RTree) (kf : ℕ → ℕ)

/-- The trees of the shape other than the fresh crossings. -/
abbrev boxBase : List RTree := VT.map Prod.snd ++ S.stretches.flatMap fun s => s.2.map Prod.snd

theorem boxStage_trees (js : List ℕ) (rdW : List RItem) (cW : ℕ) (rdB : List RItem) (cB : ℕ) :
    (S.boxStage iW fst VT r₀ t kf js rdW cW rdB cB).trees =
      VT.map Prod.snd ++ (freshAt r₀ t kf js).map Prod.snd ++ S.stretches.flatMap fun s => s.2.map Prod.snd := by
  simp [Record.boxStage, Record.trees, List.append_assoc]

theorem boxStage_cross (js : List ℕ) (rdW : List RItem) (cW : ℕ) (rdB : List RItem) (cB : ℕ) (κ p : ℕ) :
    (κ, p) ∈ Record.crossingItems (S.boxStage iW fst VT r₀ t kf js rdW cW rdB cB) ↔
      (κ, p) ∈ (S.boxBase VT).flatMap RTree.crossingsKN ∨ ∃ j ∈ js, κ = kf j ∧ p = (tItem t j).node := by
  unfold Record.crossingItems
  rw [boxStage_trees]
  simp only [List.flatMap_append, List.mem_append, freshAt, List.map_map, List.flatMap_map, List.mem_flatMap,
    Function.comp_apply, RTree.crossingsKN, RForest.crossingsKN, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, boxBase]
  constructor
  · rintro ((h | ⟨j, hj, h⟩) | h)
    · exact .inl (.inl h)
    · exact .inr ⟨j, hj, h⟩
    · exact .inl (.inr h)
  · rintro ((h | h) | ⟨j, hj, h⟩)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr ⟨j, hj, h⟩)

theorem boxStage_read (js : List ℕ) (rdW : List RItem) (cW : ℕ) (rdB : List RItem) (cB : ℕ) (x : ℕ × ℕ × ℕ) :
    x ∈ Record.readoutItems (S.boxStage iW fst VT r₀ t kf js rdW cW rdB cB) ↔
      x ∈ (S.boxBase VT).flatMap RTree.readoutsKND := by
  unfold Record.readoutItems
  rw [boxStage_trees]
  simp [freshAt, RTree.readoutsKND, RForest.readoutsKND, boxBase]

theorem boxStage_invs (js : List ℕ) (rdW : List RItem) (cW : ℕ) (rdB : List RItem) (cB : ℕ) :
    Record.crossingInvs (S.boxStage iW fst VT r₀ t kf js rdW cW rdB cB) =
      (VT.map Prod.snd).flatMap RTree.crossingsKI ++ js.map (fun j => (kf j, freshInv r₀ t j)) ++
        (S.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKI := by
  unfold Record.crossingInvs
  rw [boxStage_trees]
  simp only [List.flatMap_append]
  congr 2
  unfold freshAt
  rw [List.map_map, List.flatMap_map]
  induction js with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_cons, ih]; rfl

theorem boxStage_faces_length (js : List ℕ) (rdW : List RItem) (cW : ℕ) (rdB : List RItem) (cB : ℕ) :
    (S.boxStage iW fst VT r₀ t kf js rdW cW rdB cB).faces.length = S.faces.length + 1 := by
  simp [Record.boxStage]

theorem boxStage_getD_W (js : List ℕ) (rdW : List RItem) (cW : ℕ) (rdB : List RItem) (cB : ℕ)
    (hW : iW < S.faces.length) :
    (S.boxStage iW fst VT r₀ t kf js rdW cW rdB cB).faces.getD iW ([], [], 0) = (fst, [rdW], cW) := by
  show (_ ++ _ : List _).getD _ _ = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hW), List.getElem?_set_self hW]
  rfl

theorem boxStage_getD_B (js : List ℕ) (rdW : List RItem) (cW : ℕ) (rdB : List RItem) (cB : ℕ) :
    (S.boxStage iW fst VT r₀ t kf js rdW cW rdB cB).faces.getD S.faces.length ([], [], 0) = ([], [rdB], cB) := by
  show (_ ++ _ : List _).getD _ _ = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

theorem boxStage_getD_O (js : List ℕ) (rdW : List RItem) (cW : ℕ) (rdB : List RItem) (cB : ℕ) {f : ℕ}
    (h1 : f ≠ iW) (h2 : f ≠ S.faces.length) :
    (S.boxStage iW fst VT r₀ t kf js rdW cW rdB cB).faces.getD f ([], [], 0) =
      (if f < S.faces.length then S.faces.getD f ([], [], 0) else ([], [], 0)) := by
  show (_ ++ _ : List _).getD _ _ = _
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h), List.getElem?_set_ne (Ne.symm h1),
      ← List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_default _ _ (by simp; omega)]

/-! ## Lookups past removed keys -/

theorem lookup_filter_of (κ : ℕ) (q : ℕ × Bool → Bool) :
    ∀ l : List (ℕ × Bool), (∀ e ∈ l, e.1 = κ → q e = true) → (l.filter q).lookup κ = l.lookup κ
  | [], _ => rfl
  | e :: l, h => by
    have ih := lookup_filter_of κ q l (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    obtain ⟨a, b⟩ := e
    by_cases hq : q (a, b) = true
    · rw [List.filter_cons_of_pos hq]
      simp only [List.lookup_cons]
      split <;> simp [ih]
    · rw [List.filter_cons_of_neg hq, ih]
      have hne : a ≠ κ := fun hk => hq (h _ List.mem_cons_self hk)
      simp only [List.lookup_cons]
      have : (κ == a) = false := by simp [Ne.symm hne]
      rw [this]

end Record

/-! ## The step -/

section Step

variable (S : Record) (iW : ℕ) (fst : List ℕ) (VT : List (ℕ × RTree)) (r₀ : Record) (t : RTree) (kf : ℕ → ℕ)
  (js rem : List ℕ) (bnd : ℕ) (lo : Bool) (Pre Mv Rest Pw Qw : List RItem) (cW cW' cB : ℕ)
  (s : List Item × List Item) (pn : List ℕ)

/-- The indices that stay. -/
abbrev keepIdx : List ℕ := js.filter fun j => decide (j ∉ rem)

/-- The record before the step. -/
abbrev Record.boxSrc : Record :=
  S.boxStage iW fst VT r₀ t kf js (Pre ++ uncupHalves lo Mv ((freshKs r₀ t kf rem).map uncupNear) ++ Rest) cW
    (Pw ++ ((freshKs r₀ t kf rem).map uncupFar).reverse ++ Qw) cB

/-- The record after the step. -/
abbrev Record.boxTgt : Record :=
  S.boxStage iW fst VT r₀ t kf (keepIdx js rem) (Pre ++ Rest) cW' (Pw ++ Mv ++ Qw) cB

theorem freshKs_fst : (freshKs r₀ t kf rem).map Prod.fst = rem.map kf := by
  simp [freshKs]

/-- **Taking away the fresh crossings with the indices `rem` and a chain of cups of `W`** (see the head of the file). -/
theorem Record.boxStage_uncupHyps (hW : iW < S.faces.length)
    (hrem : ∀ j ∈ rem, j ∈ js) (hremNd : rem.Nodup) (hkf : ∀ a b, kf a = kf b → a = b)
    (hbnd : ∀ j, bnd ≤ kf j)
    (hbc : ∀ x ∈ (S.boxBase VT).flatMap RTree.crossingsKN, x.1 < bnd)
    (hbr : ∀ x ∈ (S.boxBase VT).flatMap RTree.readoutsKND, x.1 < bnd)
    (hbk : ∀ {κ p p' : ℕ},
      ((κ, p) ∈ (S.boxBase VT).flatMap RTree.crossingsKN ∨ ∃ e, (κ, p, e) ∈ (S.boxBase VT).flatMap RTree.readoutsKND) →
      ((κ, p') ∈ (S.boxBase VT).flatMap RTree.crossingsKN ∨ ∃ e, (κ, p', e) ∈ (S.boxBase VT).flatMap RTree.readoutsKND) →
        p = p')
    (hfresh : ∀ it ∈ Pre ++ Rest ++ Pw ++ Mv ++ Qw, it.key ∉ rem.map kf)
    (hO : ∀ f < S.faces.length, f ≠ iW → ∀ it ∈ Record.faceReading (S.faces.getD f ([], [], 0)), it.key < bnd)
    (htag : Record.nodeTagged Cat K S cW = Cat.chainE S.program (Record.nodeTagged Cat K S cW')
      (Cat.cupDatas S.program s pn pn.length))
    (hX : (runTgt (Cat.plusProgram S.program) (Record.nodeTagged Cat K S cW') 0).length =
      Cat.pLen S.program (Cat.ports S.program (s.1 ++ s.2)))
    (hA : Cat.pLen S.program (Cat.ports S.program s.1) = (Record.itemSlots Cat S Pre).length)
    (hRest : Cat.pLen S.program (Cat.ports S.program s.2) = (Record.itemSlots Cat S Rest).length)
    (hL : Cat.pLen S.program (Cat.ports S.program (fwdItems pn)) = (Record.itemSlots Cat S Mv).length)
    (hLK : (Record.itemSlots Cat S ((freshKs r₀ t kf rem).map uncupNear)).length = (Record.itemSlots Cat S Mv).length)
    (tgtLen : ∀ f < S.faces.length + 1,
      (runTgt (Cat.plusProgram S.program)
        (Record.tagF Cat K (Record.boxSrc S iW fst VT r₀ t kf js rem lo Pre Mv Rest Pw Qw cW cB) f) 0).length =
      (Record.readingSlots Cat (Record.boxSrc S iW fst VT r₀ t kf js rem lo Pre Mv Rest Pw Qw cW cB) f).length)
    (hreach : ∀ j ∈ rem, ∀ q c o, S.program.getD q .empty = .letter c o → ProgReach S.program (tItem t j).node q →
      ∃ p ∈ Record.itemNodes (Record.boxTgt S iW fst VT r₀ t kf js rem Pre Mv Rest Pw Qw cW' cB),
        ProgReach S.program p q) :
    Record.UncupHyps Cat K (Record.boxSrc S iW fst VT r₀ t kf js rem lo Pre Mv Rest Pw Qw cW cB)
      (Record.boxTgt S iW fst VT r₀ t kf js rem Pre Mv Rest Pw Qw cW' cB) iW S.faces.length lo Pre Mv Rest Pw Qw
      (freshKs r₀ t kf rem) s pn := by
  set r := Record.boxSrc S iW fst VT r₀ t kf js rem lo Pre Mv Rest Pw Qw cW cB with hr
  set r' := Record.boxTgt S iW fst VT r₀ t kf js rem Pre Mv Rest Pw Qw cW' cB with hr'
  set Ks := freshKs r₀ t kf rem with hKs
  have hKf : Ks.map Prod.fst = rem.map kf := freshKs_fst r₀ t kf rem
  have hlen : r.faces.length = S.faces.length + 1 := Record.boxStage_faces_length _ _ _ _ _ _ _ _ _ _ _ _
  have hlen' : r'.faces.length = S.faces.length + 1 := Record.boxStage_faces_length _ _ _ _ _ _ _ _ _ _ _ _
  have hp : r.program = S.program := rfl
  have hp' : r'.program = S.program := rfl
  -- the fresh keys of the removed crossings
  have hkeep : ∀ j, j ∈ keepIdx js rem ↔ j ∈ js ∧ j ∉ rem := fun j => by simp [keepIdx]
  have hmemrem : ∀ j, kf j ∈ rem.map kf ↔ j ∈ rem := fun j => by
    constructor
    · intro h; obtain ⟨j', hj', e⟩ := List.mem_map.mp h; rw [← hkf _ _ e]; exact hj'
    · intro h; exact List.mem_map_of_mem h
  have hcr : ∀ κ p, (κ, p) ∈ Record.crossingItems r ↔
      (κ, p) ∈ Record.crossingItems r' ∨ (κ, p) ∈ Ks.map fun k => (k.1, k.2.1) := by
    intro κ p
    rw [Record.boxStage_cross, Record.boxStage_cross]
    have hK : (κ, p) ∈ Ks.map (fun k => (k.1, k.2.1)) ↔ ∃ j ∈ rem, κ = kf j ∧ p = (tItem t j).node := by
      simp only [hKs, freshKs, List.map_map, List.mem_map, Function.comp_apply, Prod.mk.injEq]
      constructor
      · rintro ⟨j, hj, h1, h2⟩; exact ⟨j, hj, h1.symm, h2.symm⟩
      · rintro ⟨j, hj, h1, h2⟩; exact ⟨j, hj, h1.symm, h2.symm⟩
    rw [hK]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact .inl (.inl h)
      · by_cases hjr : j ∈ rem
        · exact .inr ⟨j, hjr, h⟩
        · exact .inl (.inr ⟨j, (hkeep j).mpr ⟨hj, hjr⟩, h⟩)
    · rintro ((h | ⟨j, hj, h⟩) | ⟨j, hj, h⟩)
      · exact .inl h
      · exact .inr ⟨j, ((hkeep j).mp hj).1, h⟩
      · exact .inr ⟨j, hrem j hj, h⟩
  have hrd : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r ↔ (κ, p, d) ∈ Record.readoutItems r' := by
    intro κ p d; rw [Record.boxStage_read, Record.boxStage_read]
  -- the faces
  have hgW : r.faces.getD iW ([], [], 0) = (fst, [Pre ++ uncupHalves lo Mv (Ks.map uncupNear) ++ Rest], cW) :=
    Record.boxStage_getD_W _ _ _ _ _ _ _ _ _ _ _ _ hW
  have hgW' : r'.faces.getD iW ([], [], 0) = (fst, [Pre ++ Rest], cW') :=
    Record.boxStage_getD_W _ _ _ _ _ _ _ _ _ _ _ _ hW
  have hgB : r.faces.getD S.faces.length ([], [], 0) = ([], [Pw ++ (Ks.map uncupFar).reverse ++ Qw], cB) :=
    Record.boxStage_getD_B _ _ _ _ _ _ _ _ _ _ _ _
  have hgB' : r'.faces.getD S.faces.length ([], [], 0) = ([], [Pw ++ Mv ++ Qw], cB) :=
    Record.boxStage_getD_B _ _ _ _ _ _ _ _ _ _ _ _
  have hgO : ∀ f, f ≠ iW → f ≠ S.faces.length → r'.faces.getD f ([], [], 0) = r.faces.getD f ([], [], 0) := by
    intro f h1 h2
    rw [Record.boxStage_getD_O _ _ _ _ _ _ _ _ _ _ _ _ h1 h2, Record.boxStage_getD_O _ _ _ _ _ _ _ _ _ _ _ _ h1 h2]
  have hgO' : ∀ f, f ≠ iW → f ≠ S.faces.length → f < S.faces.length →
      r'.faces.getD f ([], [], 0) = S.faces.getD f ([], [], 0) := by
    intro f h1 h2 h3
    rw [Record.boxStage_getD_O _ _ _ _ _ _ _ _ _ _ _ _ h1 h2, _root_.if_pos h3]
  have hne : S.faces.length ≠ iW := by omega
  -- the keys of the record after the step
  have hbase_lt : ∀ {κ p : ℕ}, ((κ, p) ∈ (S.boxBase VT).flatMap RTree.crossingsKN ∨
      ∃ e, (κ, p, e) ∈ (S.boxBase VT).flatMap RTree.readoutsKND) → κ < bnd := by
    rintro κ p (h | ⟨e, h⟩)
    · exact hbc _ h
    · exact hbr _ h
  refine
    { prog := rfl
      exprs := rfl
      len := by rw [hlen, hlen']
      hfa := by rw [hlen]; omega
      hfW := by rw [hlen]; omega
      hne := hne
      readA := by rw [hgW, faceReading_single]
      readA' := by rw [hgW', faceReading_single]
      readW := by rw [hgB, faceReading_single]
      readW' := by rw [hgB', faceReading_single]
      faceO := hgO
      contentW := by unfold Record.faceContent; rw [hgB, hgB']
      htag := by
        show Record.nodeTagged Cat K S _ = _
        unfold Record.faceContent; rw [hgW, hgW']; exact htag
      hX := by
        show (runTgt _ (Record.nodeTagged Cat K S _) 0).length = _
        unfold Record.faceContent; rw [hgW']; exact hX
      hA := hA
      hRest := hRest
      hL := hL
      hLK := hLK
      tgtLen := fun f hf => tgtLen f (by rw [hlen] at hf; exact hf)
      cross := hcr
      reads := hrd
      keysNd := by rw [hKf]; exact hremNd.map_on fun a _ b _ h => hkf a b h
      freshC := ?_
      freshR := ?_
      dual := ?_
      freshS := ?_
      keyNode := ?_
      shared := ?_ }
  · -- no crossing of `r'` has a removed key
    intro k hk p h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (show k ∈ Ks from hk)
    rw [Record.boxStage_cross] at h
    rcases h with h | ⟨j', hj', e, -⟩
    · have h1 : kf j < bnd := hbc _ h
      have := hbnd j; omega
    · have e' : j = j' := hkf _ _ e
      exact ((hkeep j').mp hj').2 (e' ▸ hj)
  · intro k hk p d h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (show k ∈ Ks from hk)
    rw [Record.boxStage_read] at h
    have h1 : kf j < bnd := hbr _ h
    have := hbnd j; omega
  · -- the passages of the other keys
    intro κ c hκ
    rw [hKf] at hκ
    have hI : Record.crossingInvs r' = (Record.crossingInvs r).filter fun e => decide (e.1 ∉ rem.map kf) := by
      rw [Record.boxStage_invs, Record.boxStage_invs, List.filter_append, List.filter_append]
      have hA1 : ((VT.map Prod.snd).flatMap RTree.crossingsKI).filter (fun e => decide (e.1 ∉ rem.map kf)) =
          (VT.map Prod.snd).flatMap RTree.crossingsKI := by
        refine List.filter_eq_self.mpr fun e he => ?_
        simp only [decide_eq_true_eq]
        intro hm
        obtain ⟨j, -, hj⟩ := List.mem_map.mp hm
        obtain ⟨tr, htr, he'⟩ := List.mem_flatMap.mp he
        have hk : e.1 ∈ tr.crossingsKN.map Prod.fst := by
          rw [← RTree.crossingsKI_map_fst]; exact List.mem_map_of_mem he'
        obtain ⟨y, hy, hy1⟩ := List.mem_map.mp hk
        have := hbc y (List.mem_flatMap.mpr ⟨tr, List.mem_append_left _ htr, hy⟩)
        have := hbnd j
        omega
      have hC1 : ((S.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKI).filter
          (fun e => decide (e.1 ∉ rem.map kf)) = (S.stretches.flatMap fun s => s.2.map Prod.snd).flatMap
            RTree.crossingsKI := by
        refine List.filter_eq_self.mpr fun e he => ?_
        simp only [decide_eq_true_eq]
        intro hm
        obtain ⟨j, -, hj⟩ := List.mem_map.mp hm
        obtain ⟨tr, htr, he'⟩ := List.mem_flatMap.mp he
        have hk : e.1 ∈ tr.crossingsKN.map Prod.fst := by
          rw [← RTree.crossingsKI_map_fst]; exact List.mem_map_of_mem he'
        obtain ⟨y, hy, hy1⟩ := List.mem_map.mp hk
        have := hbc y (List.mem_flatMap.mpr ⟨tr, List.mem_append_right _ htr, hy⟩)
        have := hbnd j
        omega
      have hB1 : (js.map fun j => (kf j, freshInv r₀ t j)).filter (fun e => decide (e.1 ∉ rem.map kf)) =
          (keepIdx js rem).map fun j => (kf j, freshInv r₀ t j) := by
        rw [List.filter_map]
        congr 1
        refine List.filter_congr fun j _ => ?_
        simp only [Function.comp_apply, hmemrem]
      rw [hA1, hB1, hC1]
    unfold Record.sideDual
    rw [hI, Record.lookup_filter_of κ _ _ (fun e _ he => by simp only [decide_eq_true_eq]; rw [he]; exact hκ)]
  · -- the readings of `r'` have no removed key
    intro f hf sl hsl
    rw [hKf]
    rw [readingSlots_eq_itemSlots] at hsl
    obtain ⟨it, hit, h1, -, -⟩ := (mem_itemSlots (Cat := Cat)).mp hsl
    rw [h1]
    rw [hlen] at hf
    by_cases h1 : f = iW
    · subst h1; rw [hgW', faceReading_single] at hit
      exact hfresh it (by simp only [List.mem_append] at hit ⊢; tauto)
    by_cases h2 : f = S.faces.length
    · subst h2; rw [hgB', faceReading_single] at hit
      exact hfresh it (by simp only [List.mem_append] at hit ⊢; tauto)
    · rw [hgO' f h1 h2 (by omega)] at hit
      intro hm
      obtain ⟨j, -, hj⟩ := List.mem_map.mp hm
      have := hO f (by omega) h1 it hit
      have := hbnd j
      omega
  · -- one node for a key of `r'`
    intro κ p p' h h'
    have split : ∀ {q : ℕ}, ((κ, q) ∈ Record.crossingItems r' ∨ ∃ d, (κ, q, d) ∈ Record.readoutItems r') →
        ((κ, q) ∈ (S.boxBase VT).flatMap RTree.crossingsKN ∨
          ∃ e, (κ, q, e) ∈ (S.boxBase VT).flatMap RTree.readoutsKND) ∨
        ∃ j ∈ keepIdx js rem, κ = kf j ∧ q = (tItem t j).node := by
      rintro q (hq | ⟨d, hq⟩)
      · rw [Record.boxStage_cross] at hq
        rcases hq with hq | hq
        · exact .inl (.inl hq)
        · exact .inr hq
      · rw [Record.boxStage_read] at hq
        exact .inl (.inr ⟨d, hq⟩)
    rcases split h with hb | ⟨j, -, e1, e2⟩ <;> rcases split h' with hb' | ⟨j', -, e1', e2'⟩
    · exact hbk hb hb'
    · have := hbase_lt hb; have := hbnd j'; omega
    · have := hbase_lt hb'; have := hbnd j; omega
    · have := hkf _ _ (e1.symm.trans e1'); subst this; rw [e2, e2']
  · -- the shared leaves
    intro q _
    have hsub : ∀ p ∈ Record.itemNodes r', p ∈ Record.itemNodes r := by
      intro p hpn
      unfold Record.itemNodes at hpn ⊢
      simp only [List.mem_append, List.mem_map] at hpn ⊢
      rcases hpn with (⟨it, hit, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
      · left; left
        refine ⟨it, ?_, rfl⟩
        obtain ⟨F, hF, hitF⟩ := List.mem_flatMap.mp hit
        obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem hF
        have hit' : it ∈ Record.faceReading (r'.faces.getD f ([], [], 0)) := by
          rw [faceReading_mem_iff, List.getD_eq_getElem _ _ hf]; exact hitF
        rw [hlen'] at hf
        by_cases h1 : f = iW
        · subst h1; rw [hgW', faceReading_single] at hit'
          refine mem_allItems_of_faceReading (g := f) ?_
          rw [hgW, faceReading_single]
          simp only [List.mem_append] at hit' ⊢; tauto
        by_cases h2 : f = S.faces.length
        · subst h2; rw [hgB', faceReading_single] at hit'
          simp only [List.mem_append] at hit'
          rcases hit' with (h | h) | h
          · exact mem_allItems_of_faceReading (g := S.faces.length) (by rw [hgB, faceReading_single]; simp [h])
          · refine mem_allItems_of_faceReading (g := iW) ?_
            rw [hgW, faceReading_single]
            unfold uncupHalves; cases lo <;> simp [h]
          · exact mem_allItems_of_faceReading (g := S.faces.length) (by rw [hgB, faceReading_single]; simp [h])
        · rw [hgO f h1 h2] at hit'
          exact mem_allItems_of_faceReading hit'
      · left; right
        exact ⟨x, (hcr x.1 x.2).mpr (.inl hx), rfl⟩
      · right
        exact ⟨x, (hrd x.1 x.2.1 x.2.2).mpr hx, rfl⟩
    have hlost : ∀ p ∈ Record.itemNodes r, p ∈ Record.itemNodes r' ∨ ∃ j ∈ rem, p = (tItem t j).node := by
      intro p hpn
      unfold Record.itemNodes at hpn
      simp only [List.mem_append, List.mem_map] at hpn
      rcases hpn with (⟨it, hit, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
      · obtain ⟨F, hF, hitF⟩ := List.mem_flatMap.mp hit
        obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem hF
        have hit' : it ∈ Record.faceReading (r.faces.getD f ([], [], 0)) := by
          rw [faceReading_mem_iff, List.getD_eq_getElem _ _ hf]; exact hitF
        have keep : ∀ (g : ℕ), it ∈ Record.faceReading (r'.faces.getD g ([], [], 0)) →
            it.node ∈ Record.itemNodes r' := fun g h => by
          unfold Record.itemNodes
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (mem_allItems_of_faceReading h)))
        rw [hlen] at hf
        by_cases h1 : f = iW
        · subst h1; rw [hgW, faceReading_single] at hit'
          simp only [uncupHalves, List.mem_append] at hit'
          have hK : it ∈ Ks.map uncupNear → ∃ j ∈ rem, it.node = (tItem t j).node := fun h => by
            simp only [hKs, freshKs, List.map_map, List.mem_map, Function.comp_apply] at h
            obtain ⟨j, hj, rfl⟩ := h
            exact ⟨j, hj, rfl⟩
          cases lo
          · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hit'
            rcases hit' with (h | h | h) | h
            · exact .inl (keep f (by rw [hgW', faceReading_single]; simp [h]))
            · exact .inr (hK h)
            · exact .inl (keep S.faces.length (by rw [hgB', faceReading_single]; simp [h]))
            · exact .inl (keep f (by rw [hgW', faceReading_single]; simp [h]))
          · simp only [↓reduceIte, List.mem_append] at hit'
            rcases hit' with (h | h | h) | h
            · exact .inl (keep f (by rw [hgW', faceReading_single]; simp [h]))
            · exact .inl (keep S.faces.length (by rw [hgB', faceReading_single]; simp [h]))
            · exact .inr (hK h)
            · exact .inl (keep f (by rw [hgW', faceReading_single]; simp [h]))
        by_cases h2 : f = S.faces.length
        · subst h2; rw [hgB, faceReading_single] at hit'
          simp only [List.mem_append, List.mem_reverse] at hit'
          rcases hit' with (h | h) | h
          · exact .inl (keep S.faces.length (by rw [hgB', faceReading_single]; simp [h]))
          · simp only [hKs, freshKs, List.map_map, List.mem_map, Function.comp_apply] at h
            obtain ⟨j, hj, rfl⟩ := h
            exact .inr ⟨j, hj, rfl⟩
          · exact .inl (keep S.faces.length (by rw [hgB', faceReading_single]; simp [h]))
        · exact .inl (keep f (by rw [hgO f h1 h2]; exact hit'))
      · rcases (hcr x.1 x.2).mp hx with h | h
        · left; unfold Record.itemNodes
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))
        · simp only [hKs, freshKs, List.map_map, List.mem_map, Function.comp_apply] at h
          obtain ⟨j, hj, e⟩ := h
          right; refine ⟨j, hj, ?_⟩
          exact (congrArg Prod.snd e).symm
      · left; unfold Record.itemNodes
        exact List.mem_append_right _ (List.mem_map_of_mem ((hrd x.1 x.2.1 x.2.2).mp hx))
    unfold Record.SharedLeaf
    constructor
    · rintro ⟨hA, hB⟩
      refine ⟨hA, fun p hpn hR => ?_⟩
      rcases hlost p hpn with h' | ⟨j, hj, rfl⟩
      · exact hB p h' hR
      · obtain ⟨c, o, hco, -⟩ := hA
        obtain ⟨p', hp', hR'⟩ := hreach j hj q c o hco hR
        exact hB p' hp' hR'
    · rintro ⟨hA, hB⟩
      exact ⟨hA, fun p hpn hR => hB p (hsub p hpn) hR⟩

end Step

end SymPlGH.Paper.Section14Record
