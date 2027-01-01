module

public import SymPlGH.Paper.AutomorphismSupport
public import SymPlGH.Paper.Statement.SheetTest

@[expose] public section

attribute [local simp] Function.swap

/-!
# The criterion of Theorem A is decidable

The criterion is a property of the matrix code (`criterionHolds_iff_of_matrixCode_eq`), so it may be
decided at any embedding of the field; the computed run of Section 40 uses the selected
embedding (`selected P`, a re-embedding of `P` with the same code). The run computes the support
components from the exact zero pattern. A component of no basic shape (complete looped, complete
bipartite, or a single colour with zero entry) fails the criterion, since a block in normal form has
no zero entry (`not_criterionHolds_of_nonbasic`). A single colour with zero entry is an isolated
colour. On a complete looped or complete bipartite component the criterion is the existence of a
normal form of the block whose Hadamard part has finite type (`blockCriterion_iff_edgeFormFinite`).
The block algorithm decides that, given the structural theorem in two parts: a rejection means that
the block has no such form (`StructuralRejection`); an output is the code of a sheet whose finite
raw type is the finite type of the Hadamard part (`StructuralSheet`). The test of finite raw type at
sheet codes (`exists_sheetTest`) then answers the criterion (`criterionTest_selected`). No
complexity hypothesis enters.
-/

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision SymPlGH.Assembly
  SymPlGH.Decision.Run
open SymPlGH.Paper (NormalForm BipartiteNormalForm HasFiniteTypeNormalForm
  HasFiniteTypeBipartiteNormalForm supportAdjacency supportBlock IsIsolatedColour BlockCriterion
  SatisfiesCriterion CriterionHolds)
open PlanarHom.RootedRestriction

/-! ### The criterion on a block of a given shape -/

section Shapes

variable {K : Type} [Field K] {X : Type} {M : X → X → K} {C : Set X}

/-- On a block with no zero entry the criterion asks for a normal form whose Hadamard part has
finite type. -/
theorem blockCriterion_iff_of_ne_zero (hC : ∀ x ∈ C, ∀ y ∈ C, M x y ≠ 0) (hne : C.Nonempty) :
    BlockCriterion M C ↔ HasFiniteTypeNormalForm (fun x y : C => M x y) := by
  constructor
  · rintro (⟨x, hx, h0⟩ | h | ⟨side, hside, -⟩)
    · have hm : x ∈ C := by rw [hx]; exact Set.mem_singleton x
      exact absurd h0 (hC x hm x hm)
    · exact h
    · obtain ⟨x, hx⟩ := hne
      exact absurd (hside ⟨x, hx⟩ ⟨x, hx⟩ rfl) (hC x hx x hx)
  · exact fun h => .inr (.inl h)

/-- On a complete bipartite block with sides `side0` (an entry vanishes exactly between colours of
one side) the criterion asks for a bipartite normal form between the two sides whose Hadamard part
has finite type. -/
theorem blockCriterion_iff_of_sides [CharZero K] (hsym : ∀ x y, M x y = M y x) (side0 : C → Bool)
    (hside : ∀ x y : C, M x y = 0 ↔ side0 x = side0 y)
    (hL : ∃ x, side0 x = false) (hR : ∃ y, side0 y = true) :
    BlockCriterion M C ↔ HasFiniteTypeBipartiteNormalForm
      (fun (x : {x : C // side0 x = false}) (y : {y : C // side0 y = true}) => M x y) := by
  obtain ⟨x0, hx0⟩ := hL
  obtain ⟨y0, hy0⟩ := hR
  constructor
  · rintro (⟨x, hx, -⟩ | ⟨F, -⟩ | ⟨side, hs, h⟩)
    · have h1 : (x0 : X) = x := (Set.ext_iff.1 hx _).1 x0.2
      have h2 : (y0 : X) = x := (Set.ext_iff.1 hx _).1 y0.2
      have e : x0 = y0 := Subtype.ext (h1.trans h2.symm)
      rw [e, hy0] at hx0
      exact absurd hx0 (by decide)
    · exact absurd ((hside x0 x0).2 rfl) (F.entry_ne_zero x0 x0)
    · have h' := h
      obtain ⟨F, -⟩ := h'
      have hsame : ∀ x y : C, side x = side y ↔ side0 x = side0 y := by
        intro x y
        refine ⟨fun e => (hside x y).1 (hs x y e), fun e => ?_⟩
        by_contra ne
        have hz := (hside x y).2 e
        cases hx : side x <;> cases hy : side y <;> rw [hx, hy] at ne
        · exact ne rfl
        · exact F.entry_ne_zero ⟨x, hx⟩ ⟨y, hy⟩ hz
        · exact F.entry_ne_zero ⟨y, hy⟩ ⟨x, hx⟩ (by rw [hsym]; exact hz)
        · exact ne rfl
      cases hsx : side x0
      · have hf : ∀ x : C, side0 x = false ↔ side x = false := fun x => by
          have := hsame x x0
          rw [hsx, hx0] at this
          exact this.symm
        have ht : ∀ x : C, side0 x = true ↔ side x = true := fun x => by
          rw [← Bool.not_eq_false, ← Bool.not_eq_false (side x)]
          exact not_congr (hf x)
        exact (hasFiniteTypeBipartiteNormalForm_reindex_iff _ (Equiv.subtypeEquivRight hf)
          (Equiv.subtypeEquivRight ht)).2 h
      · have hf : ∀ x : C, side0 x = false ↔ side x = true := fun x => by
          have := hsame x x0
          rw [hsx, hx0] at this
          exact this.symm
        have ht : ∀ x : C, side0 x = true ↔ side x = false := fun x => by
          rw [← Bool.not_eq_false, ← Bool.not_eq_true (side x)]
          exact not_congr (hf x)
        have h3 := (hasFiniteTypeBipartiteNormalForm_transpose_iff _).2 h
        have h4 := (hasFiniteTypeBipartiteNormalForm_reindex_iff _ (Equiv.subtypeEquivRight hf)
          (Equiv.subtypeEquivRight ht)).2 h3
        have e : (fun (x : {x : C // side0 x = false}) (y : {y : C // side0 y = true}) =>
            M (((Equiv.subtypeEquivRight ht) y : {y : C // side y = false}) : C)
              (((Equiv.subtypeEquivRight hf) x : {x : C // side x = true}) : C)) =
            fun (x : {x : C // side0 x = false}) (y : {y : C // side0 y = true}) => M x y := by
          funext x y
          exact hsym _ _
        exact e ▸ h4
  · exact fun h => .inr (.inr ⟨side0, fun x y e => (hside x y).2 e, h⟩)

end Shapes

/-! ### Lists of colours -/

/-- The positions of a list without repetitions, as the elements of a type that it lists through an
injective numbering. -/
noncomputable def finListEquiv {Y : Type} (f : Y → ℕ) (hf : Function.Injective f) (C : List ℕ)
    (hnd : C.Nodup) (hmem : ∀ j, j ∈ C ↔ ∃ y, f y = j) : Fin C.length ≃ Y :=
  Equiv.ofBijective (fun k => Classical.choose ((hmem C[k]).1 (List.getElem_mem k.isLt)))
    ⟨fun k k' h => by
      have e1 := Classical.choose_spec ((hmem C[k]).1 (List.getElem_mem k.isLt))
      have e2 := Classical.choose_spec ((hmem C[k']).1 (List.getElem_mem k'.isLt))
      have : C[k] = C[k'] := by rw [← e1, ← e2]; exact congrArg f h
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 this),
     fun y => by
      obtain ⟨k, hk, hky⟩ := List.getElem_of_mem ((hmem (f y)).2 ⟨y, rfl⟩)
      refine ⟨⟨k, hk⟩, hf ?_⟩
      rw [Classical.choose_spec ((hmem C[(⟨k, hk⟩ : Fin C.length)]).1 (List.getElem_mem _))]
      exact hky⟩

theorem finListEquiv_apply {Y : Type} (f : Y → ℕ) (hf : Function.Injective f) (C : List ℕ)
    (hnd : C.Nodup) (hmem : ∀ j, j ∈ C ↔ ∃ y, f y = j) (k : Fin C.length) :
    f (finListEquiv f hf C hnd hmem k) = C.getD k 0 := by
  rw [List.getD_eq_getElem _ _ k.isLt]
  exact Classical.choose_spec ((hmem C[k]).1 (List.getElem_mem k.isLt))

/-! ### Edge problems and the structural theorem -/

/-- Over the algebraic numbers, an edge problem has a normal form whose Hadamard part has finite
type: a nonbipartite form for an ordinary edge, a bipartite form for a rectangular block. -/
def EdgeFormFinite : EdgeProblem → Prop
  | .ordinary P => HasFiniteTypeNormalForm P.denotation.table
  | .sorted F B => HasFiniteTypeBipartiteNormalForm fun x y => F.intoQbar (B x y)

/-- **The structural theorem, rejections**: when the block algorithm rejects the code of a block
with no zero entry, the block has no normal form whose Hadamard part has finite type. -/
def StructuralRejection : Prop :=
  ∀ (b : SheetCode) (S : EdgeProblem), Denotes b S → S.Inhabited → S.ZeroFree →
    blockAlgorithm.run b = none → ¬ EdgeFormFinite S

/-- **The structural theorem, outputs**: an output of the block algorithm at the code of a block
with no zero entry is the code of a sheet, whose finite raw type is the existence of a normal form
of the block whose Hadamard part has finite type. -/
def StructuralSheet : Prop :=
  ∀ (b : SheetCode) (S : EdgeProblem), Denotes b S → S.Inhabited → S.ZeroFree →
    ∀ c, blockAlgorithm.run b = some c →
      ∃ T : EdgeProblem, Denotes c T ∧ T.IsSheet ∧ (T.FRT ↔ EdgeFormFinite S)

/-! ### The components of the support at the selected embedding -/

section AtPresentation

variable {q : ℕ} (P : Presentation q)

/-- The blocks of the criterion are the components of the support graph. -/
theorem supportBlock_selected (a : Fin q) :
    supportBlock (selected P).denotation.table a =
      ((graph (selected P).interaction.table (selected
        P).interaction.symmetric).connectedComponentMk
        a).supp := by
  have hg : supportAdjacency (selected P).denotation.table =
      graph (selected P).interaction.table (selected P).interaction.symmetric := by
    ext x y
    change (x ≠ y ∧ ((selected P).field.intoQbar ((selected P).interaction.table x y) ≠ 0 ∨
        (selected P).field.intoQbar ((selected P).interaction.table y x) ≠ 0)) ↔
      (x ≠ y ∧ (selected P).interaction.table x y ≠ 0)
    rw [map_ne_zero, map_ne_zero, (selected P).interaction.symmetric y x, or_self]
  ext y
  simp only [supportBlock, hg, Set.mem_ofPred_eq, SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- A component of no basic shape fails the criterion. -/
theorem not_criterionHolds_of_nonbasic
    (c : (graph (selected P).interaction.table
      (selected P).interaction.symmetric).ConnectedComponent)
    (h : ¬ BasicSupportShape (restrictComp (selected P).interaction.table
      (selected P).interaction.symmetric c)) :
    ¬ CriterionHolds (selected P) := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h a =>
  intro hc
  have hb := hc a
  rw [supportBlock_selected] at hb
  have ι0 : ∀ x : (selected P).field.K, (selected P).field.intoQbar x = 0 ↔ x = 0 :=
    fun x => map_eq_zero _
  apply h
  rcases hb with ⟨x, hC, h0⟩ | ⟨F, -⟩ | ⟨side, hside, F, -⟩
  · refine .inr (.inr ⟨⟨⟨a, rfl⟩⟩, ⟨fun i j => ?_⟩, fun i j => ?_⟩)
    · have hi : (i : Fin q) = x := (Set.ext_iff.1 hC _).1 i.2
      have hj : (j : Fin q) = x := (Set.ext_iff.1 hC _).1 j.2
      exact Subtype.ext (hi.trans hj.symm)
    · have hi : (i : Fin q) = x := (Set.ext_iff.1 hC _).1 i.2
      have hj : (j : Fin q) = x := (Set.ext_iff.1 hC _).1 j.2
      show (selected P).interaction.table i j = 0
      rw [hi, hj]
      exact (ι0 _).1 h0
  · refine .inl ⟨F.nonempty, fun i j h0 => F.entry_ne_zero i j ?_⟩
    change (selected P).field.intoQbar ((selected P).interaction.table i j) = 0
    rw [show (selected P).interaction.table i j = 0 from h0, map_zero]
  · refine .inr (.inl ⟨side, fun s => ?_, fun i j => ⟨fun h0 => ?_, fun e => ?_⟩⟩)
    · cases s
      · obtain ⟨x⟩ := F.nonempty_left
        exact ⟨x.1, x.2⟩
      · obtain ⟨y⟩ := F.nonempty_right
        exact ⟨y.1, y.2⟩
    · by_contra ne
      have h0' : (selected P).field.intoQbar ((selected P).interaction.table i j) = 0 := by
        rw [show (selected P).interaction.table i j = 0 from h0, map_zero]
      cases hi : side i <;> cases hj : side j <;> rw [hi, hj] at ne
      · exact ne rfl
      · exact F.entry_ne_zero ⟨i, hi⟩ ⟨j, hj⟩ h0'
      · refine F.entry_ne_zero ⟨j, hj⟩ ⟨i, hi⟩ ?_
        change (selected P).field.intoQbar ((selected P).interaction.table j i) = 0
        rw [(selected P).interaction.symmetric j i]
        exact h0'
      · exact ne rfl
    · exact (ι0 _).1 (hside i j e)

/-- An omitted class of the support plan is an isolated colour. -/
theorem blockCriterion_omitted
    (ht : transB (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) = true) (a : Fin q)
    (h : classify (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) a = some none) :
    BlockCriterion (selected P).denotation.table
      (supportBlock (selected P).denotation.table a) := by
  set Z := zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P) with hZ
  have hlen : Z.length = q := length_zeroPattern P
  have hz := hzp P
  have hlen1 := classify_some_none h
  have ha : (a : ℕ) ∈ compOf Z a := self_mem_compOf (by rw [hlen]; exact a.isLt)
  have hc : compOf Z a = [(a : ℕ)] := by
    obtain ⟨u, hu⟩ := List.length_eq_one_iff.1 hlen1
    rw [hu] at ha ⊢
    rw [List.mem_singleton.1 ha]
  have hzaa : zget Z a a = true := by
    rw [classify_eq, hc] at h
    by_contra hn
    rw [Bool.not_eq_true] at hn
    simp [hn] at h
  refine .inl ⟨a, ?_, ?_⟩
  · ext y
    rw [supportBlock_selected, Set.mem_singleton_iff]
    have hm := mem_compOf (selected P).interaction.table
      (selected P).interaction.symmetric hlen hz ht
      a y
    rw [hc] at hm
    constructor
    · intro hy
      have := (hm).2 ⟨y.isLt, hy⟩
      exact Fin.ext (List.mem_singleton.1 this)
    · rintro rfl
      rfl
  · change (selected P).field.intoQbar ((selected P).interaction.table a a) = 0
    rw [(hz a a).1 hzaa, map_zero]

/-- **On a complete looped or complete bipartite component, the criterion is the existence of a
normal form of the block whose Hadamard part has finite type.** -/
theorem blockCriterion_iff_edgeFormFinite
    (ht : transB (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) = true) (a : Fin q)
    {b : Block}
    (h : classify (zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P)) a = some (some b)) :
    BlockCriterion (selected P).denotation.table (supportBlock (selected P).denotation.table a) ↔
      EdgeFormFinite (blockEdge (selected P) b) := by
  set Z := zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P) with hZ
  have hlen : Z.length = q := length_zeroPattern P
  have hz := hzp P
  set M := (selected P).denotation.table
  set S := supportBlock M a
  have hmemS : ∀ j, j ∈ compOf Z a ↔ ∃ y : S, ((y : Fin q) : ℕ) = j := by
    intro j
    rw [mem_compOf (selected P).interaction.table (selected P).interaction.symmetric hlen hz ht a j]
    constructor
    · rintro ⟨hj, hm⟩
      refine ⟨⟨⟨j, hj⟩, ?_⟩, rfl⟩
      change _ ∈ supportBlock (selected P).denotation.table a
      rw [supportBlock_selected]
      exact hm
    · rintro ⟨y, rfl⟩
      refine ⟨y.1.isLt, ?_⟩
      have := y.2
      change _ ∈ supportBlock (selected P).denotation.table a at this
      rw [supportBlock_selected] at this
      exact this
  have hval : Function.Injective fun y : S => ((y : Fin q) : ℕ) :=
    fun x y e => Subtype.ext (Fin.ext e)
  have hzM : ∀ u v : Fin q, zget Z u v = true ↔ M u v = 0 := fun u v => by
    rw [hz u v]
    exact (map_eq_zero _).symm
  have haS : a ∈ S := SimpleGraph.Reachable.refl a
  rcases classify_some_some h with ⟨rfl, hnz⟩ | ⟨rfl, hR, hbip⟩
  · have hC : ∀ x ∈ S, ∀ y ∈ S, M x y ≠ 0 := by
      intro x hx y hy h0
      have hx' := (hmemS x).2 ⟨⟨x, hx⟩, rfl⟩
      have hy' := (hmemS y).2 ⟨⟨y, hy⟩, rfl⟩
      have := hnz x hx' y hy'
      rw [(hzM x y).2 h0] at this
      cases this
    rw [blockCriterion_iff_of_ne_zero hC ⟨a, haS⟩]
    let e := finListEquiv _ hval (compOf Z a) (compOf_nodup a) hmemS
    rw [← hasFiniteTypeNormalForm_reindex_iff _ e]
    have hv := finListEquiv_apply _ hval (compOf Z a) (compOf_nodup a) hmemS
    have hfun : (fun y y' => M (e y) (e y')) =
        (listPres (selected P) (compOf Z a)).denotation.table := by
      funext i j
      change (selected P).field.intoQbar ((selected P).interaction.table (e i) (e j)) =
        (selected P).field.intoQbar (tab (selected P) ((compOf Z a).getD i 0)
          ((compOf Z a).getD j 0))
      rw [← tab_fin, hv, hv]
    show _ ↔ HasFiniteTypeNormalForm _
    rw [hfun]
  · set C := compOf Z a
    set Lf := C.filter fun j => zget Z a j
    set Rt := C.filter fun j => !zget Z a j
    let side0 : S → Bool := fun x => !zget Z a (x : Fin q)
    have hside : ∀ x y : S, M x y = 0 ↔ side0 x = side0 y := by
      intro x y
      have hx := (hmemS x).2 ⟨x, rfl⟩
      have hy := (hmemS y).2 ⟨y, rfl⟩
      rw [← hzM, hbip _ hx _ hy]
      simp only [side0, beq_iff_eq, Bool.not_inj_iff]
    have hzaa : zget Z a a = true := by
      have := hbip a ((hmemS a).2 ⟨⟨a, haS⟩, rfl⟩) a ((hmemS a).2 ⟨⟨a, haS⟩, rfl⟩)
      rw [this]
      simp
    have hL : ∃ x, side0 x = false := ⟨⟨a, haS⟩, by simp [side0, hzaa]⟩
    have hR' : ∃ y, side0 y = true := by
      obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hR
      obtain ⟨hjC, hja⟩ := List.mem_filter.1 hj
      obtain ⟨y, rfl⟩ := (hmemS _).1 hjC
      exact ⟨y, by simpa [side0] using hja⟩
    have hsym : ∀ x y, M x y = M y x := fun x y => by
      change (selected P).field.intoQbar _ = (selected P).field.intoQbar _
      rw [(selected P).interaction.symmetric]
    rw [blockCriterion_iff_of_sides hsym side0 hside hL hR']
    have hmemL : ∀ j, j ∈ Lf ↔ ∃ y : {x : S // side0 x = false}, (((y : S) : Fin q) : ℕ) = j := by
      intro j
      rw [List.mem_filter, hmemS]
      constructor
      · rintro ⟨⟨y, rfl⟩, hy⟩
        exact ⟨⟨y, by simpa [side0] using hy⟩, rfl⟩
      · rintro ⟨⟨y, hy⟩, rfl⟩
        exact ⟨⟨y, rfl⟩, by simpa [side0] using hy⟩
    have hmemR : ∀ j, j ∈ Rt ↔ ∃ y : {x : S // side0 x = true}, (((y : S) : Fin q) : ℕ) = j := by
      intro j
      rw [List.mem_filter, hmemS]
      constructor
      · rintro ⟨⟨y, rfl⟩, hy⟩
        exact ⟨⟨y, by simpa [side0] using hy⟩, rfl⟩
      · rintro ⟨⟨y, hy⟩, rfl⟩
        exact ⟨⟨y, rfl⟩, by simpa [side0] using hy⟩
    have hvL : Function.Injective fun y : {x : S // side0 x = false} => (((y : S) : Fin q) : ℕ) :=
      fun x y e => Subtype.ext (Subtype.ext (Fin.ext e))
    have hvR : Function.Injective fun y : {x : S // side0 x = true} => (((y : S) : Fin q) : ℕ) :=
      fun x y e => Subtype.ext (Subtype.ext (Fin.ext e))
    let eL := finListEquiv _ hvL Lf ((compOf_nodup a).filter _) hmemL
    let eR := finListEquiv _ hvR Rt ((compOf_nodup a).filter _) hmemR
    rw [← hasFiniteTypeBipartiteNormalForm_reindex_iff _ eL eR]
    have hl := finListEquiv_apply _ hvL Lf ((compOf_nodup a).filter _) hmemL
    have hr := finListEquiv_apply _ hvR Rt ((compOf_nodup a).filter _) hmemR
    have hfun : (fun x y => M ((eL x : S) : Fin q) ((eR y : S) : Fin q)) =
        fun x y => (selected P).field.intoQbar (listBlock (selected P) Lf Rt x y) := by
      funext i j
      change (selected P).field.intoQbar ((selected P).interaction.table _ _) =
        (selected P).field.intoQbar (tab (selected P) (Lf.getD i 0) (Rt.getD j 0))
      rw [← tab_fin, hl, hr]
    show _ ↔ HasFiniteTypeBipartiteNormalForm _
    rw [hfun]

end AtPresentation

/-! ### The decider -/

/-- **The decider of the criterion**: reject on a structural failure of the run, and otherwise test
every sheet code. -/
noncomputable def criterionTest (test : SheetCode → Bool) (code : MatrixCode) : Bool :=
  match runWith blockAlgorithm.run code with
  | none => false
  | some cs => cs.all test

theorem criterionTest_computable {test : SheetCode → Bool} (ht : Computable test) :
    Computable (criterionTest test) := by
  have eq : criterionTest test = fun code =>
      Option.casesOn (runWith blockAlgorithm.run code) false fun cs => cs.all test := by
    funext code
    unfold criterionTest
    cases runWith blockAlgorithm.run code <;> rfl
  rw [eq]
  exact Computable.option_casesOn (runWith_computable blockAlgorithm.run blockAlgorithm.computable)
    (Computable.const false) ((computable_list_all ht).comp Computable.snd).to₂

/-- **The decider answers the criterion** at the selected embedding, given the structural theorem
and a correct test of finite raw type at sheet codes. -/
theorem criterionTest_selected (h1 : StructuralRejection) (h2 : StructuralSheet)
    {test : SheetCode → Bool}
    (htest : ∀ (c : SheetCode) (S : EdgeProblem), Denotes c S → S.IsSheet → (test c = true ↔ S.FRT))
    {q : ℕ} (P : Presentation q) :
    criterionTest test (matrixCode P) = true ↔ CriterionHolds (selected P) := by
  have hlen := length_zeroPattern P
  have hz := hzp P
  set Z := zeroPattern (selectEmbedding (matrixCode P)) (matrixCode P) with hZ
  set M0 := (selected P).interaction.table
  set hs := (selected P).interaction.symmetric
  unfold criterionTest
  cases hr : runWith blockAlgorithm.run (matrixCode P) with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    unfold runWith at hr
    cases hplan : supportPlan Z with
    | none =>
      unfold supportPlan at hplan
      cases ht : transB Z
      · obtain ⟨c, hc⟩ := exists_nonbasic_of_transB_false M0 hs hlen hz ht
        exact not_criterionHolds_of_nonbasic P c hc
      · rw [ht] at hplan
        simp only [Bool.cond_true, Option.map_eq_none_iff] at hplan
        obtain ⟨o, ho, hnone⟩ := List.mem_map.1 (optSeq_eq_none hplan)
        obtain ⟨hi, -⟩ := List.mem_filter.1 ho
        rw [List.mem_range, hlen] at hi
        exact not_criterionHolds_of_nonbasic P _ (classify_none M0 hs hlen hz ht ⟨o, hi⟩ hnone)
    | some bs =>
      rw [← hZ, hplan] at hr
      simp only [Option.bind_some] at hr
      obtain ⟨o, ho, hnone⟩ := List.mem_map.1 (optSeq_eq_none hr)
      obtain ⟨ht, os, hos, rfl⟩ := supportPlan_some hplan
      obtain ⟨x, hx, hxo⟩ :=
        forall₂_mem_right (optSeq_eq_some.1 hos) _ (List.reduceOption_mem_iff.1 ho)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have hi := (List.mem_filter.1 ha).1
      rw [List.mem_range, hlen] at hi
      obtain ⟨hD, hInh, hZF, -⟩ := block_facts P ht ⟨a, hi⟩ hxo
      intro hc
      exact h1 _ _ hD hInh hZF hnone
        ((blockCriterion_iff_edgeFormFinite P ht ⟨a, hi⟩ hxo).1 (hc ⟨a, hi⟩))
  | some cs =>
    unfold runWith at hr
    cases hplan : supportPlan Z with
    | none => rw [← hZ, hplan] at hr; cases hr
    | some bs =>
    rw [← hZ, hplan] at hr
    simp only [Option.bind_some] at hr
    obtain ⟨ht, os, hos, rfl⟩ := supportPlan_some hplan
    have hos' := optSeq_eq_some.1 hos
    have hmap := optSeq_eq_some.1 hr
    rw [List.forall₂_map_left_iff] at hmap
    have fromRep : ∀ b ∈ os.reduceOption, ∃ a : Fin q, classify Z a = some (some b) := by
      intro b hb
      obtain ⟨x, hx, hxo⟩ := forall₂_mem_right hos' _ (List.reduceOption_mem_iff.1 hb)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have hi := (List.mem_filter.1 ha).1
      rw [List.mem_range, hlen] at hi
      exact ⟨⟨a, hi⟩, hxo⟩
    constructor
    · intro hall x
      obtain ⟨a, hrep, hax⟩ := exists_rep M0 hs hlen hz ((graph M0 hs).connectedComponentMk x)
      have hblk : supportBlock (selected P).denotation.table x =
          supportBlock (selected P).denotation.table a := by
        rw [supportBlock_selected, supportBlock_selected, hax]
      rw [hblk]
      have ha : (a : ℕ) ∈ (List.range Z.length).filter (isRep Z) :=
        List.mem_filter.2 ⟨List.mem_range.2 (by rw [hlen]; exact a.isLt), hrep⟩
      obtain ⟨o, ho, hco⟩ := forall₂_mem_left hos' _ (List.mem_map_of_mem ha)
      cases o with
      | none => exact blockCriterion_omitted P ht a hco
      | some b =>
        have hb : b ∈ os.reduceOption := List.reduceOption_mem_iff.2 ho
        obtain ⟨c, hc, hrun⟩ := forall₂_mem_left hmap b hb
        obtain ⟨hD, hInh, hZF, -⟩ := block_facts P ht a hco
        obtain ⟨T, hT, hsheet, hfrt⟩ := h2 _ _ hD hInh hZF c hrun
        refine (blockCriterion_iff_edgeFormFinite P ht a hco).2 (hfrt.1 ?_)
        exact (htest c T hT hsheet).1 (List.all_eq_true.1 hall c hc)
    · intro hcrit
      refine List.all_eq_true.2 fun c hc => ?_
      obtain ⟨b, hb, hrun⟩ := forall₂_mem_right hmap c hc
      obtain ⟨a, ha⟩ := fromRep b hb
      obtain ⟨hD, hInh, hZF, -⟩ := block_facts P ht a ha
      obtain ⟨T, hT, hsheet, hfrt⟩ := h2 _ _ hD hInh hZF c hrun
      exact (htest c T hT hsheet).2
        (hfrt.2 ((blockCriterion_iff_edgeFormFinite P ht a ha).1 (hcrit a)))

/-- **The criterion of Theorem A is decidable**, given the structural theorem: one total computable
function on matrix codes accepts exactly the presentations whose matrix satisfies the criterion. -/
theorem exists_criterionTest_of_structural (h1 : StructuralRejection) (h2 : StructuralSheet) :
    ∃ test : MatrixCode → Bool, Computable test ∧
      ∀ (q : ℕ) (P : Presentation q), test (matrixCode P) = true ↔ CriterionHolds P := by
  obtain ⟨test, htest, hcorrect⟩ := exists_sheetTest
  refine ⟨criterionTest test, criterionTest_computable htest, fun q P => ?_⟩
  rw [criterionTest_selected h1 h2 hcorrect P]
  exact criterionHolds_iff_of_matrixCode_eq (matrixCode_reembed P _)

end SymPlGH.Paper
