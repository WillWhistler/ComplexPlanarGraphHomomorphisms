module

public import SymPlGH.Hardness.Sorted.ShoreQuery
public import PlanarHom.GraphComponentMachines
public import PlanarHom.FisherExpansionMachines
public import PlanarHom.FiniteLabelLookupMachines
public import PlanarHom.ConditionalMachines
public import PlanarHom.BinaryAdditionMachine
public import PlanarHom.MachineOutputTransport
public import PlanarHom.ListMutationMachines
public import PlanarHom.UnaryPolynomialMachines
public import PlanarHom.DynamicListIndexMachines
public import PlanarHom.SelectedStretchMachines

/-!
# The machines of the typed queries

Polynomial-time programs for the double cover (`fp_cover`), the propagated
shores (`fp_shoreOf`), the consistency and liveness checks, the piece rewrite,
the contraction of the identity edges and the prescribed domains, assembled
into `fp_queries`. All are built from the list machines; the fixed
finite data (the shore permutations and the pieces of the labels) enter
through finite lookup tables.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.ShoreRewrite

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.GraphComponentCode
open PlanarHom.GraphComponentMachines PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.FiniteLabelLookupMachines
open scoped Classical

/-! ### Combinators -/

section Combinators

variable {α β γ : Type} {ea : Complexity.BitEncoding α}

/-- The sum of two polynomial-time natural maps is polynomial-time computable. -/
theorem fp_natAdd {f g : α → ℕ} (hf : FP ea natCode f) (hg : FP ea natCode g) :
    FP ea natCode (fun a => f a + g a) :=
  ((hf.pair hg).comp BinaryArithmetic.fp_addition).congr fun _ => rfl

/-- Equality of two polynomial-time natural maps is polynomial-time decidable. -/
theorem fp_natEq {f g : α → ℕ} (hf : FP ea natCode f) (hg : FP ea natCode g) :
    FP ea Complexity.BitEncoding.bool (fun a => decide (f a = g a)) :=
  ((hf.pair hg).comp NatListSumMachines.fp_equal).congr fun _ => rfl

/-- Strict comparison of two polynomial-time natural maps is polynomial-time decidable. -/
theorem fp_natLt {f g : α → ℕ} (hf : FP ea natCode f) (hg : FP ea natCode g) :
    FP ea Complexity.BitEncoding.bool (fun a => decide (f a < g a)) :=
  ((hf.pair hg).comp BinaryArithmetic.fp_comparison).congr fun _ => rfl

/-- Lookup in a fixed table at a polynomial-time key is polynomial-time computable. -/
theorem fp_lookupOf (table : List (ℕ × ℕ)) {f : α → ℕ} (hf : FP ea natCode f) :
    FP ea natCode (fun a => lookup table (f a)) :=
  (hf.comp (fp_lookup table)).congr fun _ => rfl

/-- The conjunction of two polynomial-time predicates is polynomial-time computable. -/
theorem fp_boolAnd {f g : α → Bool} (hf : FP ea Complexity.BitEncoding.bool f) (hg : FP ea Complexity.BitEncoding.bool g) :
    FP ea Complexity.BitEncoding.bool (fun a => f a && g a) :=
  ((hf.pair hg).comp (ArithmeticCircuitPrimitives.fp_bool_gate (fun p => p.1 && p.2))).congr fun _ => rfl

/-- The negation of a polynomial-time predicate is polynomial-time computable. -/
theorem fp_boolNot {f : α → Bool} (hf : FP ea Complexity.BitEncoding.bool f) :
    FP ea Complexity.BitEncoding.bool (fun a => !f a) :=
  (hf.comp (ArithmeticCircuitPrimitives.fp_bool_unary Complexity.BitEncoding.bool Bool.not)).congr fun _ => rfl

/-- Consing a polynomial-time value onto a polynomial-time list is polynomial-time computable. -/
theorem fp_listCons {eb : Complexity.BitEncoding β} {f : α → β} {l : α → List β} (hf : FP ea eb f)
    (hl : FP ea eb.list l) : FP ea eb.list (fun a => f a :: l a) :=
  ((hf.pair hl).comp (ListMutationMachines.fp_cons eb)).congr fun _ => rfl

/-- Appending two polynomial-time lists is polynomial-time computable. -/
theorem fp_listAppend {eb : Complexity.BitEncoding β} {l m : α → List β} (hl : FP ea eb.list l)
    (hm : FP ea eb.list m) : FP ea eb.list (fun a => l a ++ m a) :=
  ((hl.pair hm).comp (ListMutationMachines.fp_append eb)).congr fun _ => rfl

/-- Mapping a polynomial-time function with the input retained over a polynomial-time list is
    polynomial-time computable. -/
theorem fp_mapCtx {eb : Complexity.BitEncoding β} {ec : Complexity.BitEncoding γ} {L : α → List β} (F : α × β → γ)
    (hL : FP ea eb.list L) (hF : FP (ea.prod eb) ec F) :
    FP ea ec.list (fun a => (L a).map (fun x => F (a, x))) :=
  (((fp_id ea).pair hL).comp (ListContextMachines.fp_mapWithContext ea eb ec F hF)).congr fun _ => rfl

/-- Flat-mapping a polynomial-time function with the input retained over a polynomial-time list is
    polynomial-time computable. -/
theorem fp_flatMapCtx {eb : Complexity.BitEncoding β} {ec : Complexity.BitEncoding γ} {L : α → List β}
    (F : α → β → List γ) (hL : FP ea eb.list L) (hF : FP (ea.prod eb) ec.list (fun p => F p.1 p.2)) :
    FP ea ec.list (fun a => (L a).flatMap (F a)) :=
  (((fp_id ea).pair hL).comp (FisherCodeMachines.fp_flatMap ea eb ec F hF)).congr fun _ => rfl

/-- Filtering a polynomial-time list by a polynomial-time predicate with the input retained is
    polynomial-time computable. -/
theorem fp_filterCtx {eb : Complexity.BitEncoding β} {L : α → List β} (p : α × β → Bool)
    (hL : FP ea eb.list L) (hp : FP (ea.prod eb) Complexity.BitEncoding.bool p) :
    FP ea eb.list (fun a => (L a).filter (fun x => p (a, x))) :=
  (((fp_id ea).pair hL).comp (ListContextFilterMachines.fp_filterWithContext ea eb p hp)).congr fun _ => rfl

/-- Checking a polynomial-time predicate with the input retained on every entry of a
    polynomial-time list is polynomial-time computable. -/
theorem fp_allCtx {eb : Complexity.BitEncoding β} {L : α → List β} (p : α × β → Bool)
    (hL : FP ea eb.list L) (hp : FP (ea.prod eb) Complexity.BitEncoding.bool p) :
    FP ea Complexity.BitEncoding.bool (fun a => (L a).all (fun x => p (a, x))) := by
  have hm := fp_mapCtx (fun q => !p q) hL (fp_boolNot hp)
  have hany := hm.comp (ListPredicateMachines.fp_any Complexity.BitEncoding.bool id (fp_id _))
  refine (fp_boolNot hany).congr fun a => ?_
  simp only [Function.comp_apply, List.any_map, Function.comp_def, id]
  induction L a with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Membership of a polynomial-time natural in a polynomial-time list is polynomial-time decidable. -/
theorem fp_memOf {f : α → ℕ} {l : α → List ℕ} (hf : FP ea natCode f) (hl : FP ea natCode.list l) :
    FP ea Complexity.BitEncoding.bool (fun a => decide (f a ∈ l a)) :=
  ((hf.pair hl).comp fp_mem).congr fun _ => rfl

end Combinators

/-! ### Finite tables -/

/-- Lookup in a concatenated association list uses the first list when the key occurs there. -/
theorem lookup_append (l₁ l₂ : List (ℕ × ℕ)) (n : ℕ) :
    lookup (l₁ ++ l₂) n = if n ∈ l₁.map Prod.fst then lookup l₁ n else lookup l₂ n := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, lookup, List.map_cons, List.mem_cons]
    by_cases h : n = x.1
    · simp [h]
    · simp only [h, ite_false, false_or]; exact ih

/-- A finite table of the values of `f` below `b`. -/
def rangeTable (b : ℕ) (f : ℕ → ℕ) : List (ℕ × ℕ) := (List.range b).map fun j => (j, f j)

/-- Lookup in the range table returns `f n` below the bound and zero beyond. -/
theorem lookup_rangeTable (b : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    lookup (rangeTable b f) n = if n < b then f n else 0 := by
  induction b with
  | zero => simp [rangeTable, lookup]
  | succ b ih =>
    rw [rangeTable, List.range_succ, List.map_append, lookup_append, ← rangeTable, ih]
    simp only [rangeTable, List.map_map, Function.comp_def, List.map_id', List.mem_range]
    by_cases h : n < b
    · simp [h, show n < b + 1 by omega]
    · by_cases h' : n = b
      · subst h'; simp [lookup]
      · simp [h, h', lookup, show ¬ n < b + 1 by omega]

/-! ### The double cover -/

section Cover

variable {b : ℕ} (π : Fin b → Equiv.Perm (Fin 2))

/-- The table of the shore permutations at the shore `0`. -/
def piTable : List (ℕ × ℕ) := rangeTable b fun j => (piN π j 0).val

/-- Lookup in the permutation table returns the image of shore zero. -/
theorem lookup_piTable (j : ℕ) : lookup (piTable π) j = (piN π j 0).val := by
  rw [piTable, lookup_rangeTable]
  split_ifs with h
  · rfl
  · simp [piN, h]

/-- The image of shore one is the other shore from the image of shore zero. -/
theorem piN_one (j : ℕ) : (piN π j 1).val = if (piN π j 0).val = 0 then 1 else 0 := by
  have hne : piN π j 1 ≠ piN π j 0 := fun h => by
    have := piN_injective π j h; exact absurd this (by decide)
  have h0 := (piN π j 0).isLt
  have h1 := (piN π j 1).isLt
  have hv : (piN π j 1).val ≠ (piN π j 0).val := fun h => hne (Fin.ext h)
  split_ifs with h <;> omega

/-- The double cover of an edge is polynomial-time computable. -/
theorem fp_coverEdge : FP edgeCode edgeCode.list (coverEdge π) := by
  have hu := fp_fst natCode (natCode.prod natCode)
  have hv := (fp_snd natCode (natCode.prod natCode)).comp (fp_fst natCode natCode)
  have hj := (fp_snd natCode (natCode.prod natCode)).comp (fp_snd natCode natCode)
  have p0 := fp_lookupOf (piTable π) hj
  have p1 : FP edgeCode natCode (fun e => if lookup (piTable π) e.2.2 = 0 then 1 else 0) :=
    FP.ite (fp_natEq p0 (fp_const _ _ 0)) (fp_const _ _ 1) (fp_const _ _ 0)
  have u2 := fp_natAdd hu hu
  have v2 := fp_natAdd hv hv
  have e0 := u2.pair ((fp_natAdd v2 p0).pair (fp_const edgeCode natCode 0))
  have e1 := (fp_natAdd u2 (fp_const _ _ 1)).pair ((fp_natAdd v2 p1).pair (fp_const edgeCode natCode 0))
  refine (fp_listCons e0 (fp_listCons e1 (fp_const _ _ []))).congr fun e => ?_
  simp only [coverEdge, lookup_piTable, piN_one, two_mul, Function.comp_apply]

/-- The double cover of a graph is polynomial-time computable. -/
theorem fp_cover : FP MixedCode.encoding MixedCode.encoding (cover π) := by
  have hn := (fp_vertices.pair fp_vertices).comp UnaryPolynomialMachines.fp_add
  have he := fp_flatMapCtx (fun _ e => coverEdge π e) fp_edges
    ((fp_snd MixedCode.encoding edgeCode).comp (fp_coverEdge π))
  have hu := fp_const MixedCode.encoding MixedCode.unaryEncoding []
  refine (hn.pair (he.pair hu)).transportOutput fun g => ?_
  simp only [cover, two_mul]
  rfl

/-- The first match with a default is the head of the filtered list with that default. -/
theorem find_getD_eq {δ : Type} (l : List δ) (p : δ → Bool) (d : δ) :
    (l.find? p).getD d = (l.filter p).headD d := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x
    · rw [List.find?_cons_of_pos h, List.filter_cons_of_pos h]; rfl
    · rw [List.find?_cons_of_neg h, List.filter_cons_of_neg h, ih]

/-- The root part of the double cover is polynomial-time computable. -/
theorem fp_rootPart (s : Fin 2) : FP MixedCode.encoding natCode.list (fun g => rootPart π g s) := by
  have hp := (fp_cover π).comp fp_parts
  have hf := hp.comp (ListFilterMachines.fp_filter natCode.list (fun xs => decide (s.val ∈ xs))
    (fp_memOf (fp_const _ _ s.val) (fp_id _)))
  refine (hf.comp (ListDecompositionMachines.fp_headD natCode.list [])).congr fun g => ?_
  simp only [Function.comp_apply, rootPart, find_getD_eq]
  congr 2

/-- The propagated shores as numbers. -/
theorem fp_shoreOf (s : Fin 2) :
    FP (MixedCode.encoding.prod natCode) natCode (fun p => (shoreOf π p.1 s p.2).val) := by
  have hv := fp_snd MixedCode.encoding natCode
  have hr := (fp_fst MixedCode.encoding natCode).comp (fp_rootPart π s)
  have hm := fp_memOf (fp_natAdd (fp_natAdd hv hv) (fp_const _ _ 1)) hr
  refine (FP.ite hm (fp_const _ _ 1) (fp_const _ _ 0)).congr fun p => ?_
  simp only [shoreOf, Function.comp_apply, two_mul]
  split_ifs with h1 h2 h2 <;> simp_all

end Cover

/-! ### The pieces as finite tables -/

section Pieces

variable {a b : ℕ} (kind : Fin b → Fin 2 → Fin 2 → PieceKind a)

/-- The shape of a piece: zero `1`, identity `2`, placed `3`, power `4`. -/
def PieceKind.code : PieceKind a → ℕ
  | .zero => 1
  | .identity => 2
  | .placed _ => 3
  | .power _ _ => 4

/-- The label of the language in a placed or power piece. -/
def PieceKind.index : PieceKind a → ℕ
  | .placed i => i.val
  | .power i _ => i.val
  | _ => 0

/-- The exponent of a power piece. -/
def PieceKind.exponent : PieceKind a → ℕ
  | .power _ p => p
  | _ => 0

/-- The piece at a key `4 j + 2 s + t`. -/
def kindAt (k : ℕ) : Option (PieceKind a) :=
  if h : k / 4 < b then
    some (kind ⟨k / 4, h⟩ ⟨(k / 2) % 2, Nat.mod_lt _ (by norm_num)⟩ ⟨k % 2, Nat.mod_lt _ (by norm_num)⟩)
  else none

/-- The table of piece codes at the `4b` positions, with `0` where there is no piece. -/
def codeTable : List (ℕ × ℕ) := rangeTable (4 * b) fun k => ((kindAt kind k).map PieceKind.code).getD 0
/-- The table of piece indices at the `4b` positions, with `0` where there is no piece. -/
def indexTable : List (ℕ × ℕ) := rangeTable (4 * b) fun k => ((kindAt kind k).map PieceKind.index).getD 0
/-- The table of piece exponents at the `4b` positions, with `0` where there is no piece. -/
def exponentTable : List (ℕ × ℕ) := rangeTable (4 * b) fun k => ((kindAt kind k).map PieceKind.exponent).getD 0

/-- A bound for the exponents. -/
def exponentBound : ℕ := ((List.range (4 * b)).map fun k => ((kindAt kind k).map PieceKind.exponent).getD 0).sum

/-- The piece kind at the key of `(j, s, t)` is the kind of that piece. -/
theorem kindAt_key {j : ℕ} (hj : j < b) (s t : Fin 2) :
    kindAt kind (4 * j + 2 * s.val + t.val) = some (kind ⟨j, hj⟩ s t) := by
  have hs := s.isLt
  have ht := t.isLt
  have h4 : (4 * j + 2 * s.val + t.val) / 4 = j := by omega
  unfold kindAt
  have hk : (4 * j + 2 * s.val + t.val) / 4 < b := by rw [h4]; exact hj
  simp only [hk, ↓reduceDIte, Option.some.injEq]
  congr
  all_goals omega

/-- Lookup in a piece table at the key of `(j, s, t)` returns the value of that piece. -/
theorem lookup_table_key (f : PieceKind a → ℕ) {j : ℕ} (hj : j < b) (s t : Fin 2) :
    lookup (rangeTable (4 * b) fun k => ((kindAt kind k).map f).getD 0) (4 * j + 2 * s.val + t.val) =
      f (kind ⟨j, hj⟩ s t) := by
  have hs := s.isLt
  have ht := t.isLt
  rw [lookup_rangeTable, ite_eq_left (show 4 * j + 2 * s.val + t.val < 4 * b by omega),
    kindAt_key kind hj]
  rfl

/-- Lookup in a piece table at a key beyond the labels returns zero. -/
theorem lookup_table_out (f : PieceKind a → ℕ) {j : ℕ} (hj : ¬ j < b) (s t : ℕ) (hs : s < 2) (ht : t < 2) :
    lookup (rangeTable (4 * b) fun k => ((kindAt kind k).map f).getD 0) (4 * j + 2 * s + t) = 0 := by
  rw [lookup_rangeTable]
  split_ifs with h
  · omega
  · rfl

end Pieces

/-! ### One edge -/

section Edge

variable {a b : ℕ} (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (π : Fin b → Equiv.Perm (Fin 2))

/-- The key of an edge with the shores of its ends. -/
def edgeKey (e : ℕ × (ℕ × ℕ)) (tu tv : ℕ) : ℕ := 4 * e.2.2 + 2 * tu + tv

/-- The liveness of one edge, on numbers. -/
def liveEdgeB (e : ℕ × (ℕ × ℕ)) (tu tv : ℕ) : Bool :=
  decide (lookup (codeTable kind) (edgeKey e tu tv) ≠ 1) &&
    (decide (lookup (codeTable kind) (edgeKey e tu tv) ≠ 2) || decide (tu = tv))

/-- The shore permutation on numbers. -/
def piVal (j t : ℕ) : ℕ :=
  if t = 0 then lookup (piTable π) j else if lookup (piTable π) j = 0 then 1 else 0

/-- The consistency of one edge, on numbers. -/
def consEdgeB (e : ℕ × (ℕ × ℕ)) (tu tv : ℕ) : Bool := decide (tv = piVal π e.2.2 tu)

/-- `p` copies, for `p` at most the bound `P`. -/
def replicateB {δ : Type} (P p : ℕ) (x : δ) : List δ :=
  ((List.range P).filter (fun i => decide (i < p))).map (fun _ => x)

/-- The rewrite of one edge, on numbers. -/
def rewriteEdgeC (e : ℕ × (ℕ × ℕ)) (tu tv : ℕ) : List (ℕ × (ℕ × ℕ)) :=
  if lookup (codeTable kind) (edgeKey e tu tv) = 2 then [(e.1, (e.2.1, a))]
  else if lookup (codeTable kind) (edgeKey e tu tv) = 3 then
    [(e.1, (e.2.1, lookup (indexTable kind) (edgeKey e tu tv)))]
  else if lookup (codeTable kind) (edgeKey e tu tv) = 4 then
    replicateB (exponentBound kind) (lookup (exponentTable kind) (edgeKey e tu tv))
      (e.1, (e.2.1, lookup (indexTable kind) (edgeKey e tu tv)))
  else []

/-- The bounded replication of `p ≤ P` copies is the ordinary replication. -/
theorem replicateB_eq {δ : Type} {P p : ℕ} (h : p ≤ P) (x : δ) : replicateB P p x = List.replicate p x := by
  unfold replicateB
  rw [List.map_const']
  congr 1
  induction P with
  | zero => simp at h ⊢; omega
  | succ P ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hp : p ≤ P
    · rw [ih hp]
      simp [show ¬ P < p by omega]
    · have hp' : p = P + 1 := by omega
      subst hp'
      have : ((List.range P).filter (fun i => decide (i < P + 1))) = List.range P :=
        List.filter_eq_self.mpr fun i hi => by
          have := List.mem_range.mp hi
          simp only [decide_eq_true_eq]; omega
      rw [this]
      simp

/-- Every exponent in the table is at most the exponent bound. -/
theorem exponent_le {k : ℕ} : lookup (exponentTable kind) k ≤ exponentBound kind := by
  rw [exponentTable, lookup_rangeTable]
  split_ifs with h
  · exact List.le_sum_of_mem (List.mem_map.mpr ⟨k, List.mem_range.mpr h, rfl⟩)
  · exact Nat.zero_le _

/-- The liveness check of an edge holds exactly when identity pieces join equal shores. -/
theorem liveEdgeB_iff (τ : ℕ → Fin 2) (e : ℕ × (ℕ × ℕ)) :
    liveEdgeB kind e (τ e.1).val (τ e.2.1).val = true ↔
      ∀ h : e.2.2 < b, kind ⟨e.2.2, h⟩ (τ e.1) (τ e.2.1) ≠ .zero ∧
        (kind ⟨e.2.2, h⟩ (τ e.1) (τ e.2.1) = .identity → τ e.1 = τ e.2.1) := by
  unfold liveEdgeB edgeKey
  by_cases hj : e.2.2 < b
  · rw [codeTable, lookup_table_key kind PieceKind.code hj]
    have hval : (τ e.1).val = (τ e.2.1).val ↔ τ e.1 = τ e.2.1 := Fin.val_inj
    constructor
    · intro h hj'
      generalize kind ⟨e.2.2, hj'⟩ (τ e.1) (τ e.2.1) = k at h ⊢
      cases k <;> simp_all [PieceKind.code]
    · intro h
      have := h hj
      generalize kind ⟨e.2.2, hj⟩ (τ e.1) (τ e.2.1) = k at this ⊢
      cases k <;> simp_all [PieceKind.code]
  · rw [codeTable, lookup_table_out kind PieceKind.code hj _ _ (τ e.1).isLt (τ e.2.1).isLt]
    simp only [ne_eq, zero_ne_one, not_false_eq_true, decide_true, OfNat.zero_ne_ofNat,
      Bool.true_or, Bool.and_self, true_iff]
    intro h; exact absurd h hj

/-- The permutation value at a shore is the image of that shore. -/
theorem piVal_eq (j : ℕ) (t : Fin 2) : piVal π j t.val = (piN π j t).val := by
  unfold piVal
  have ht := t.isLt
  by_cases h0 : t.val = 0
  · have : t = 0 := Fin.ext h0
    subst this
    rw [ite_eq_left h0, lookup_piTable]
  · have : t = 1 := Fin.ext (by omega)
    subst this
    rw [ite_eq_right h0, lookup_piTable, piN_one]

/-- The consistency check of an edge holds exactly when its target shore is the image of its source
    shore. -/
theorem consEdgeB_iff (τ : ℕ → Fin 2) (e : ℕ × (ℕ × ℕ)) :
    consEdgeB π e (τ e.1).val (τ e.2.1).val = true ↔ τ e.2.1 = piN π e.2.2 (τ e.1) := by
  unfold consEdgeB
  rw [piVal_eq, decide_eq_true_iff, Fin.val_inj]

/-- The computable edge rewrite agrees with the edge rewrite. -/
theorem rewriteEdgeC_eq (τ : ℕ → Fin 2) (e : ℕ × (ℕ × ℕ)) :
    rewriteEdgeC kind e (τ e.1).val (τ e.2.1).val = rewriteEdge kind τ e := by
  unfold rewriteEdgeC rewriteEdge edgeKey
  by_cases hj : e.2.2 < b
  · rw [codeTable, indexTable, lookup_table_key kind PieceKind.code hj,
      lookup_table_key kind PieceKind.index hj]
    simp only [hj, ↓reduceDIte]
    have hle := exponent_le kind (k := 4 * e.2.2 + 2 * (τ e.1).val + (τ e.2.1).val)
    rw [exponentTable, lookup_table_key kind PieceKind.exponent hj] at hle
    rw [exponentTable, lookup_table_key kind PieceKind.exponent hj]
    generalize kind ⟨e.2.2, hj⟩ (τ e.1) (τ e.2.1) = k at hle ⊢
    cases k with
    | zero => simp [PieceKind.code]
    | identity => simp [PieceKind.code]
    | placed i => simp [PieceKind.code, PieceKind.index]
    | power i p =>
      simp only [PieceKind.code, PieceKind.index, PieceKind.exponent, ↓reduceIte] at hle ⊢
      exact replicateB_eq hle _
  · rw [codeTable, lookup_table_out kind PieceKind.code hj _ _ (τ e.1).isLt (τ e.2.1).isLt]
    simp [hj]

end Edge

/-! ### Machines for one edge -/

section EdgeMachines

variable {a b : ℕ} (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (π : Fin b → Equiv.Perm (Fin 2))

/-- An edge with the shores of its ends. -/
abbrev edgeShoresCode := edgeCode.prod (natCode.prod natCode)

/-- Reading the first endpoint of an edge is polynomial-time computable. -/
theorem fp_edgeU : FP edgeShoresCode natCode (fun x => x.1.1) :=
  (fp_fst edgeCode _).comp (fp_fst natCode (natCode.prod natCode))
/-- Reading the second endpoint of an edge is polynomial-time computable. -/
theorem fp_edgeV : FP edgeShoresCode natCode (fun x => x.1.2.1) :=
  ((fp_fst edgeCode _).comp (fp_snd natCode (natCode.prod natCode))).comp (fp_fst natCode natCode)
/-- Reading the label of an edge is polynomial-time computable. -/
theorem fp_edgeJ : FP edgeShoresCode natCode (fun x => x.1.2.2) :=
  ((fp_fst edgeCode _).comp (fp_snd natCode (natCode.prod natCode))).comp (fp_snd natCode natCode)
/-- Reading the first shore of an edge is polynomial-time computable. -/
theorem fp_edgeTu : FP edgeShoresCode natCode (fun x => x.2.1) :=
  (fp_snd edgeCode _).comp (fp_fst natCode natCode)
/-- Reading the second shore of an edge is polynomial-time computable. -/
theorem fp_edgeTv : FP edgeShoresCode natCode (fun x => x.2.2) :=
  (fp_snd edgeCode _).comp (fp_snd natCode natCode)

/-- The piece key of an edge is polynomial-time computable. -/
theorem fp_edgeKey : FP edgeShoresCode natCode (fun x => edgeKey x.1 x.2.1 x.2.2) := by
  have hj := fp_edgeJ
  have h4 := fp_natAdd (fp_natAdd hj hj) (fp_natAdd hj hj)
  have h2 := fp_natAdd fp_edgeTu fp_edgeTu
  refine (fp_natAdd (fp_natAdd h4 h2) fp_edgeTv).congr fun x => ?_
  simp only [edgeKey]; ring

/-- The liveness check of an edge is polynomial-time computable. -/
theorem fp_liveEdgeB : FP edgeShoresCode Complexity.BitEncoding.bool
    (fun x => liveEdgeB kind x.1 x.2.1 x.2.2) := by
  have hc := fp_lookupOf (codeTable kind) fp_edgeKey
  have h1 := fp_boolNot (fp_natEq hc (fp_const _ _ 1))
  have h2 := fp_boolNot (fp_natEq hc (fp_const _ _ 2))
  have h3 := fp_natEq fp_edgeTu fp_edgeTv
  have hor : FP edgeShoresCode Complexity.BitEncoding.bool
      (fun x => !(lookup (codeTable kind) (edgeKey x.1 x.2.1 x.2.2) = 2 : Bool) ||
        decide (x.2.1 = x.2.2)) :=
    ((h2.pair h3).comp (ArithmeticCircuitPrimitives.fp_bool_gate (fun p => p.1 || p.2))).congr fun _ => rfl
  refine (fp_boolAnd h1 hor).congr fun x => ?_
  simp [liveEdgeB]

/-- The consistency check of an edge is polynomial-time computable. -/
theorem fp_consEdgeB : FP edgeShoresCode Complexity.BitEncoding.bool
    (fun x => consEdgeB π x.1 x.2.1 x.2.2) := by
  have hl := fp_lookupOf (piTable π) fp_edgeJ
  have hp : FP edgeShoresCode natCode (fun x => piVal π x.1.2.2 x.2.1) :=
    (FP.ite (fp_natEq fp_edgeTu (fp_const _ _ 0)) hl
      (FP.ite (fp_natEq hl (fp_const _ _ 0)) (fp_const _ _ 1) (fp_const _ _ 0))).congr fun x => by
        simp only [piVal]
  exact (fp_natEq fp_edgeTv hp).congr fun x => rfl

/-- Bounded replication of polynomial-time data is polynomial-time computable. -/
theorem fp_replicateB {δ : Type} {ec : Complexity.BitEncoding δ} {α : Type} {ea : Complexity.BitEncoding α}
    (P : ℕ) {p : α → ℕ} {x : α → δ} (hp : FP ea natCode p) (hx : FP ea ec x) :
    FP ea ec.list (fun c => replicateB P (p c) (x c)) := by
  have hf := fp_filterCtx (fun q : α × ℕ => decide (q.2 < p q.1)) (fp_const ea natCode.list (List.range P))
    (fp_natLt (fp_snd ea natCode) ((fp_fst ea natCode).comp hp))
  exact fp_mapCtx (fun q : α × ℕ => x q.1) hf ((fp_fst ea natCode).comp hx)

/-- The computable edge rewrite is polynomial-time computable. -/
theorem fp_rewriteEdgeC : FP edgeShoresCode edgeCode.list (fun x => rewriteEdgeC kind x.1 x.2.1 x.2.2) := by
  have hc := fp_lookupOf (codeTable kind) fp_edgeKey
  have hi := fp_lookupOf (indexTable kind) fp_edgeKey
  have hp := fp_lookupOf (exponentTable kind) fp_edgeKey
  have eId := fp_listCons (fp_edgeU.pair (fp_edgeV.pair (fp_const edgeShoresCode natCode a)))
    (fp_const _ edgeCode.list [])
  have ePl := fp_listCons (fp_edgeU.pair (fp_edgeV.pair hi)) (fp_const _ edgeCode.list [])
  have ePw := fp_replicateB (exponentBound kind) hp (fp_edgeU.pair (fp_edgeV.pair hi))
  refine (FP.ite (fp_natEq hc (fp_const _ _ 2)) eId
    (FP.ite (fp_natEq hc (fp_const _ _ 3)) ePl
      (FP.ite (fp_natEq hc (fp_const _ _ 4)) ePw (fp_const _ _ [])))).congr fun x => ?_
  simp only [rewriteEdgeC]

end EdgeMachines

/-! ### Machines for the checks and the rewrite -/

section GraphMachines

variable {a b : ℕ} (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (π : Fin b → Equiv.Perm (Fin 2))
  (s : Fin 2)

/-- Pairing an edge with the shores of its ends is polynomial-time computable. -/
theorem fp_edgeCtx : FP (MixedCode.encoding.prod edgeCode) edgeShoresCode
    (fun q => (q.2, ((shoreOf π q.1 s q.2.1).val, (shoreOf π q.1 s q.2.2.1).val))) := by
  have hg := fp_fst MixedCode.encoding edgeCode
  have he := fp_snd MixedCode.encoding edgeCode
  have hu := he.comp (fp_fst natCode (natCode.prod natCode))
  have hv := (he.comp (fp_snd natCode (natCode.prod natCode))).comp (fp_fst natCode natCode)
  exact he.pair (((hg.pair hu).comp (fp_shoreOf π s)).pair ((hg.pair hv).comp (fp_shoreOf π s)))

/-- The consistency check of the propagated shores is polynomial-time computable. -/
theorem fp_consistent : FP MixedCode.encoding Complexity.BitEncoding.bool
    (fun g => decide (Consistent π (shoreOf π g s) g)) := by
  have h := fp_allCtx (fun q : MixedCode × (ℕ × (ℕ × ℕ)) =>
      consEdgeB π q.2 (shoreOf π q.1 s q.2.1).val (shoreOf π q.1 s q.2.2.1).val) fp_edges
    ((fp_edgeCtx π s).comp (fp_consEdgeB π))
  refine h.congr fun g => ?_
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  exact ⟨fun h e he => (consEdgeB_iff π _ e).mp (h e he),
    fun h e he => (consEdgeB_iff π _ e).mpr (h e he)⟩

/-- The liveness check of a graph is polynomial-time computable. -/
theorem fp_live : FP MixedCode.encoding Complexity.BitEncoding.bool
    (fun g => decide (Live kind (shoreOf π g s) g)) := by
  have h := fp_allCtx (fun q : MixedCode × (ℕ × (ℕ × ℕ)) =>
      liveEdgeB kind q.2 (shoreOf π q.1 s q.2.1).val (shoreOf π q.1 s q.2.2.1).val) fp_edges
    ((fp_edgeCtx π s).comp (fp_liveEdgeB kind))
  refine h.congr fun g => ?_
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  exact ⟨fun h e he => (liveEdgeB_iff kind _ e).mp (h e he),
    fun h e he => (liveEdgeB_iff kind _ e).mpr (h e he)⟩

/-- Checking the shore of the root is polynomial-time computable. -/
theorem fp_rootShore : FP MixedCode.encoding Complexity.BitEncoding.bool
    (fun g => decide (shoreOf π g s 0 = s)) := by
  have h := fp_natEq (((fp_id MixedCode.encoding).pair (fp_const _ natCode 0)).comp (fp_shoreOf π s))
    (fp_const _ natCode s.val)
  refine h.congr fun g => ?_
  simp only [Function.comp_apply, id]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, Fin.val_inj]

/-- The piece rewrite of a graph is polynomial-time computable. -/
theorem fp_relabel : FP MixedCode.encoding MixedCode.encoding
    (fun g => relabel kind (shoreOf π g s) g) := by
  have he := fp_flatMapCtx (fun g e => rewriteEdgeC kind e (shoreOf π g s e.1).val (shoreOf π g s e.2.1).val)
    fp_edges ((fp_edgeCtx π s).comp (fp_rewriteEdgeC kind))
  have heq : ∀ g : MixedCode, g.edges.flatMap
      (fun e => rewriteEdgeC kind e (shoreOf π g s e.1).val (shoreOf π g s e.2.1).val) =
      (relabel kind (shoreOf π g s) g).edges := fun g =>
    List.flatMap_congr fun e _ => rewriteEdgeC_eq kind _ e
  refine (fp_vertices.pair (he.pair fp_unaries)).transportOutput fun g => ?_
  simp only [heq]
  rfl

end GraphMachines

/-! ### Machines for the contraction and the domains -/

section ContractMachines

variable {a : ℕ}

/-- The first index satisfying a predicate is the index of the first `true` in the mapped list. -/
theorem findIdx_eq_idxOf {δ : Type} (l : List δ) (p : δ → Bool) :
    l.findIdx p = (l.map p).idxOf true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.findIdx_cons, List.map_cons, List.idxOf_cons, ih]
    cases p x <;> rfl

/-- The identity-edge code is polynomial-time computable. -/
theorem fp_idCode : FP MixedCode.encoding MixedCode.encoding (idCode a) := by
  have he := fp_filterCtx (fun q : MixedCode × (ℕ × (ℕ × ℕ)) => decide (q.2.2.2 = a)) fp_edges
    (fp_natEq (((fp_snd MixedCode.encoding edgeCode).comp (fp_snd natCode (natCode.prod natCode))).comp
      (fp_snd natCode natCode)) (fp_const _ _ a))
  refine (fp_vertices.pair (he.pair (fp_const _ MixedCode.unaryEncoding []))).transportOutput fun g => ?_
  rfl

/-- The parts of the identity-edge code are polynomial-time computable. -/
theorem fp_idParts : FP MixedCode.encoding partsCode (fun g => parts (idCode a g)) :=
  fp_idCode.comp fp_parts

/-- The identity class of a vertex is polynomial-time computable. -/
theorem fp_classOf : FP (MixedCode.encoding.prod natCode) natCode (fun p => classOf a p.1 p.2) := by
  have hP := (fp_fst MixedCode.encoding natCode).comp (fp_idParts (a := a))
  have hm := fp_mapCtx (fun q : (MixedCode × ℕ) × List ℕ => decide (q.1.2 ∈ q.2)) hP
    (fp_memOf ((fp_fst (MixedCode.encoding.prod natCode) natCode.list).comp (fp_snd _ _))
      (fp_snd (MixedCode.encoding.prod natCode) natCode.list))
  have heq : FP (Complexity.BitEncoding.bool.prod Complexity.BitEncoding.bool) Complexity.BitEncoding.bool
      (fun p => decide (p.1 = p.2)) :=
    (ArithmeticCircuitPrimitives.fp_bool_gate (fun p => p.1 == p.2)).congr fun p => by
      cases p.1 <;> cases p.2 <;> rfl
  have hi := ((fp_const _ Complexity.BitEncoding.bool true).pair hm).comp
    (DynamicListIndexMachines.fp_index Complexity.BitEncoding.bool heq)
  refine hi.congr fun p => ?_
  simp only [Function.comp_apply, classOf, findIdx_eq_idxOf]
  congr 2

/-- The contraction of the identity edges is polynomial-time computable. -/
theorem fp_contract : FP MixedCode.encoding MixedCode.encoding (contract a) := by
  have hn := (fp_idParts (a := a)).comp (ListUnaryLengthMachine.fp_length natCode.list)
  have hf := fp_filterCtx (fun q : MixedCode × (ℕ × (ℕ × ℕ)) => decide (q.2.2.2 ≠ a)) fp_edges
    (fp_boolNot (fp_natEq (((fp_snd MixedCode.encoding edgeCode).comp
      (fp_snd natCode (natCode.prod natCode))).comp (fp_snd natCode natCode)) (fp_const _ _ a)))
  have hg := fp_fst MixedCode.encoding edgeCode
  have he := fp_snd MixedCode.encoding edgeCode
  have hu := he.comp (fp_fst natCode (natCode.prod natCode))
  have hv := (he.comp (fp_snd natCode (natCode.prod natCode))).comp (fp_fst natCode natCode)
  have hj := (he.comp (fp_snd natCode (natCode.prod natCode))).comp (fp_snd natCode natCode)
  have hmap := fp_mapCtx (fun q : MixedCode × (ℕ × (ℕ × ℕ)) =>
      (classOf a q.1 q.2.1, (classOf a q.1 q.2.2.1, q.2.2.2))) hf
    (((hg.pair hu).comp fp_classOf).pair (((hg.pair hv).comp fp_classOf).pair hj))
  exact (hn.pair (hmap.pair (fp_const _ MixedCode.unaryEncoding []))).transportOutput fun g => rfl

/-- The representative of an identity class is polynomial-time computable. -/
theorem fp_classRep : FP (MixedCode.encoding.prod natCode) natCode (fun p => classRep a p.1 p.2) := by
  have hP := (fp_fst MixedCode.encoding natCode).comp (fp_idParts (a := a))
  have hg := ((hP.pair (fp_snd MixedCode.encoding natCode)).comp
    (FisherCodeMachines.fp_getD natCode.list [])).comp (ListDecompositionMachines.fp_headD natCode 0)
  exact hg.congr fun p => rfl

end ContractMachines

/-! ### The queries -/

section QueryMachines

variable {a b : ℕ} (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (π : Fin b → Equiv.Perm (Fin 2))

/-- The list of `f v` over `v < n` is the map of `f` over `range n`. -/
theorem ofFn_eq_map_range {δ : Type} (n : ℕ) (f : ℕ → δ) :
    List.ofFn (fun v : Fin n => f v.val) = (List.range n).map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- The typed query for a shore is polynomial-time computable. -/
theorem fp_query (s : Fin 2) : FP MixedCode.encoding MixedCode.encoding (fun g =>
    PrescribedDomains.withDomains (unaryTypes := 0) (contract a (relabel kind (shoreOf π g s) g))
      (fun c => shoreOf π g s (classRep a (relabel kind (shoreOf π g s) g) c.val))) := by
  have hg1 := fp_relabel kind π s
  have hm := hg1.comp (fp_contract (a := a))
  have hrange := (hm.comp fp_vertices).comp UnaryArithmeticMachines.fp_range
  have hrep : FP (MixedCode.encoding.prod natCode) natCode
      (fun q => classRep a (relabel kind (shoreOf π q.1 s) q.1) q.2) :=
    (((fp_fst MixedCode.encoding natCode).comp hg1).pair (fp_snd MixedCode.encoding natCode)).comp
      fp_classRep
  have hsh : FP (MixedCode.encoding.prod natCode) natCode
      (fun q => (shoreOf π q.1 s (classRep a (relabel kind (shoreOf π q.1 s) q.1) q.2)).val) :=
    ((fp_fst MixedCode.encoding natCode).pair hrep).comp (fp_shoreOf π s)
  have hdom := fp_mapCtx (fun q : MixedCode × ℕ =>
      (q.2, (shoreOf π q.1 s (classRep a (relabel kind (shoreOf π q.1 s) q.1) q.2)).val)) hrange
    ((fp_snd MixedCode.encoding natCode).pair hsh)
  have hun := fp_listAppend (hm.comp fp_unaries) hdom
  refine ((hm.comp fp_vertices).pair ((hm.comp fp_edges).pair hun)).transportOutput fun g => ?_
  simp only [Function.comp_apply, PrescribedDomains.withDomains, PrescribedDomains.domainOccurrences,
    Nat.zero_add]
  rw [ofFn_eq_map_range (contract a (relabel kind (shoreOf π g s) g)).vertices
    (fun c => (c, (shoreOf π g s (classRep a (relabel kind (shoreOf π g s) g) c)).val))]
  rfl

/-- **The queries are computed in polynomial time.** -/
theorem fp_queries : FP MixedCode.encoding MixedCode.encoding.list (queries kind π) := by
  have part (s : Fin 2) : FP MixedCode.encoding MixedCode.encoding.list
      (fun g => (queryOf kind π g s).toList) := by
    have hc := fp_boolAnd (fp_consistent π s) (fp_boolAnd (fp_rootShore π s) (fp_live kind π s))
    refine (FP.ite (p := fun g => Consistent π (shoreOf π g s) g ∧ shoreOf π g s 0 = s ∧
        Live kind (shoreOf π g s) g) (hc.congr fun g => by simp)
      (fp_listCons (fp_query kind π s) (fp_const _ _ [])) (fp_const _ _ [])).congr fun g => ?_
    unfold queryOf
    split_ifs <;> rfl
  refine (fp_listAppend (part 0) (part 1)).congr fun g => ?_
  unfold queries
  simp only [List.filterMap_cons, List.filterMap_nil]
  cases queryOf kind π g 0 <;> cases queryOf kind π g 1 <;> rfl

end QueryMachines

end SymPlGH.Hardness.Sorted.ShoreRewrite
