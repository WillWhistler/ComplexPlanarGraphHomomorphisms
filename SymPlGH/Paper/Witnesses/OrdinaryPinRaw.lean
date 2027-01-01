module

public import SymPlGH.Paper.Witnesses.OrdinaryPinValue
public import SymPlGH.Paper.Witnesses.RankOneProgram

/-!
# The augmented code and the factors from the input record

Pinned one-face evaluation of ordinary sheets with a nonzero odd moment, for the one-face theorem of
Section 48. The machine reads the multigraph
code of a pinned input and its pins as pairs of numbers. From these it computes, by finite tables
of the sheet data, the loops of every vertex (`rawLoops`), the augmented code (`rawCode`) and the
factors `κ_v` (`rawFactors`). On the record of a pinned input they are the loops `pinLoops`, the
mixed code of `pinCode` and the factors `pinFactors` (`rawCode_record`, `rawFactors_record`).

The tables are keyed by `kind · M + (d mod M)`, where `d` is the degree, `M = T B`, and the kind
is `0` at a free vertex and `1 + i` at a vertex pinned in the class `i` (for the loops) or
`1 + y` at a vertex pinned to the colour `y` (for the factors).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement PlanarHom.Complexity
open PlanarHom.FiniteLabelLookupMachines (lookup)
open scoped BigOperators

/-! ### Finite tables -/

theorem lookup_map_of_mem (f : ℕ → ℕ) : ∀ (l : List ℕ) {n : ℕ}, n ∈ l →
    lookup (l.map fun k => (k, f k)) n = f n
  | [], _, h => absurd h (List.not_mem_nil)
  | k :: l, n, h => by
    simp only [List.map_cons, lookup]
    by_cases hk : n = k
    · rw [ite_eq_left hk, hk]
    · rw [ite_eq_right hk]
      exact lookup_map_of_mem f l ((List.mem_cons.mp h).resolve_left hk)

/-- A finite table of field values with default zero. -/
def fieldLookup {K : Type} [Zero K] : List (ℕ × K) → ℕ → K
  | [], _ => 0
  | (i, x) :: table, n => if n = i then x else fieldLookup table n

theorem fieldLookup_map_of_mem {K : Type} [Zero K] (f : ℕ → K) : ∀ (l : List ℕ) {n : ℕ}, n ∈ l →
    fieldLookup (l.map fun k => (k, f k)) n = f n
  | [], _, h => absurd h (List.not_mem_nil)
  | k :: l, n, h => by
    simp only [List.map_cons, fieldLookup]
    by_cases hk : n = k
    · rw [ite_eq_left hk, hk]
    · rw [ite_eq_right hk]
      exact fieldLookup_map_of_mem f l ((List.mem_cons.mp h).resolve_left hk)

theorem key_mem_range {kind M d n : ℕ} (hM : 0 < M) (hk : kind < n) :
    kind * M + d % M ∈ List.range (n * M) := by
  rw [List.mem_range]
  have := Nat.mod_lt d hM
  calc kind * M + d % M < kind * M + M := by omega
    _ = (kind + 1) * M := by ring
    _ ≤ n * M := Nat.mul_le_mul_right _ hk

theorem key_div {kind M d : ℕ} (hM : 0 < M) : (kind * M + d % M) / M = kind := by
  rw [add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (Nat.mod_lt _ hM), zero_add]

theorem key_mod {kind M d : ℕ} : (kind * M + d % M) % M = d % M := by
  rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]

theorem loopsTo_congr {M τ x y : ℕ} (h : x % M = y % M) : loopsTo M τ x = loopsTo M τ y := by
  rw [← loopsTo_mod M τ x, h, loopsTo_mod]

/-! ### The raw data of a record -/

/-- The colour pinned at the vertex `i` of a record, if any: the first pin at it. -/
def rawPin (pins : List (ℕ × ℕ)) (i : ℕ) : Option ℕ :=
  (pinColours pins i).head?

/-- The pins of a record are consistent. -/
def rawConsistent (pins : List (ℕ × ℕ)) : Bool :=
  pins.all fun p => pins.all fun p' => !(p.1 = p'.1) || p.2 = p'.2

/-- The pinned vertices of odd degree of a record, in increasing order. -/
def rawOdd (g : MixedCode) (pins : List (ℕ × ℕ)) : List ℕ :=
  (List.range g.vertices).filter fun i =>
    (rawPin pins i).isSome && PlanarHom.GraphDegreeMachines.degree g i % 2 == 1

section Tables

variable {q : ℕ} {K : Type} [Field K] {o : ℕ} {A : Matrix (Fin q) (Fin q) K} (S : PinSheet K q o A)

/-- The class of a colour, as a number. -/
noncomputable def classTable : List (ℕ × ℕ) :=
  (List.range q).map fun c => (c, if h : c < q then (S.a ⟨c, h⟩ : ℕ) else 0)

/-- The loops at a key. -/
noncomputable def loopVal (key : ℕ) : ℕ :=
  if key / S.M = 0 then loopsTo S.M (S.crt (key % S.M % S.T) 0) (key % S.M)
  else if h : key / S.M - 1 < o then
    loopsTo S.M (S.crt 0 (patternBeta (pinPrime S.T) ⟨key / S.M - 1, h⟩))
      (key % S.M + key % S.M % 2)
  else 0

/-- The table of the loops. -/
noncomputable def loopTable : List (ℕ × ℕ) :=
  (List.range ((o + 1) * S.M)).map fun key => (key, loopVal S key)

/-- The loop key of a vertex with pin `y` and degree `d`. -/
noncomputable def loopKey (y : Option ℕ) (d : ℕ) : ℕ :=
  y.elim 0 (fun c => 1 + lookup (classTable S) c) * S.M + d % S.M

/-- The loops at the vertex `w` of the augmented code of a record. -/
noncomputable def rawLoops (g : MixedCode) (pins : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  if w < g.vertices then
    lookup (loopTable S) (loopKey S (rawPin pins w) (PlanarHom.GraphDegreeMachines.degree g w))
  else S.leafLoops

/-- **The augmented code of a record**: the leaves at the odd pins and the loops. -/
noncomputable def rawCode (g : MixedCode) (pins : List (ℕ × ℕ)) : MixedCode :=
  ⟨g.vertices + (rawOdd g pins).length,
    g.edges ++ (rawOdd g pins).zipIdx.map (fun p => (p.1, g.vertices + p.2, 0)) ++
      ((List.range (g.vertices + (rawOdd g pins).length)).flatMap fun w =>
        List.replicate (rawLoops S g pins w) w).map (fun r => (r, r, 0)),
    []⟩

/-- The factor `κ_v` at a key. -/
noncomputable def factorVal (key : ℕ) : K :=
  if key / S.M = 0 then S.μ ^ loopVal S (key % S.M) * (S.B : K) ^ o
  else if h : key / S.M - 1 < q then
    S.μ ^ loopVal S ((1 + (S.a ⟨key / S.M - 1, h⟩ : ℕ)) * S.M + key % S.M) *
      (S.μ ^ (1 + S.leafLoops) * (S.B : K) ^ o * S.H (S.a ⟨key / S.M - 1, h⟩) S.a₀ *
        classMoment S.a S.θ S.a₀ S.r) ^ (key % S.M % 2) * (S.B : K) ^ o * S.t /
      S.θ ⟨key / S.M - 1, h⟩ ^ (key % S.M)
  else 0

/-- The table of the factors. -/
noncomputable def factorTable : List (ℕ × K) :=
  (List.range ((q + 1) * S.M)).map fun key => (key, factorVal S key)

/-- The factor key of a vertex with pin `y` and degree `d`. -/
noncomputable def factorKey (y : Option ℕ) (d : ℕ) : ℕ :=
  y.elim 0 (fun c => 1 + c) * S.M + d % S.M

/-- **The factors of a record**: the product over the vertices of the tabulated `κ_v`. -/
noncomputable def rawFactors (g : MixedCode) (pins : List (ℕ × ℕ)) : K :=
  ((List.range g.vertices).map fun i =>
    fieldLookup (factorTable S) (factorKey S (rawPin pins i)
      (PlanarHom.GraphDegreeMachines.degree g i))).prod

end Tables

/-! ### Records of pinned inputs -/

section Record

variable {q : ℕ} (input : PinnedFaceInput q)

theorem rawPin_record (v : Fin input.graph.vertices) :
    rawPin input.pinPairs v = (input.pinOf v).map Fin.val := by
  unfold rawPin pinColours PinnedFaceInput.pinPairs PinnedFaceInput.pinOf
  rw [List.head?_map, List.head?_filter, List.find?_map]
  simp only [Option.map_map]
  have hpred : ((fun p : ℕ × ℕ => decide (p.1 = (v : ℕ))) ∘
      fun p : Fin input.graph.vertices × Fin q => ((p.1 : ℕ), (p.2 : ℕ))) =
      fun p => decide (p.1 = v) := by
    funext p
    simp [Fin.val_inj]
  rw [hpred]
  rfl

theorem degree_record (v : Fin input.graph.vertices) :
    PlanarHom.GraphDegreeMachines.degree input.graph.toPlanarHomMixedCode v = input.deg v :=
  (publicDegree_eq_mixedDegree input.graph input.valid v).symm

theorem range_eq_map_finRange (n : ℕ) : List.range n = (List.finRange n).map Fin.val :=
  List.ext_getElem (by simp) (by simp)

theorem rawOdd_record : rawOdd input.graph.toPlanarHomMixedCode input.pinPairs =
    (oddPins input).map Fin.val := by
  unfold rawOdd oddPins
  have hv : input.graph.toPlanarHomMixedCode.vertices = input.graph.vertices := rfl
  rw [hv, range_eq_map_finRange, List.filter_map]
  congr 1
  apply List.filter_congr
  intro v _
  simp only [Function.comp_apply, rawPin_record, degree_record, Option.isSome_map, Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one (input.deg v) with h | h <;> simp [h]

theorem rawConsistent_record : rawConsistent input.pinPairs = decide input.Consistent := by
  unfold rawConsistent PinnedFaceInput.pinPairs PinnedFaceInput.Consistent
  simp only [List.all_map, Function.comp_def]
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, Fin.val_inj]
  constructor
  · intro h p hp p' hp' he
    exact (h p hp p' hp').resolve_left (not_not.mpr he)
  · intro h p hp p' hp'
    by_cases he : p.1 = p'.1
    · exact Or.inr (h p hp p' hp' he)
    · exact Or.inl he

variable {K : Type} [Field K] {o : ℕ} {A : Matrix (Fin q) (Fin q) K} (S : PinSheet K q o A)

theorem lookup_classTable (y : Fin q) : lookup (classTable S) y = S.a y := by
  unfold classTable
  rw [lookup_map_of_mem _ _ (List.mem_range.mpr y.2), dite_eq_left y.2]

theorem lookup_loopTable_key (y : Option (Fin q)) (d : ℕ) :
    lookup (loopTable S) (loopKey S (y.map Fin.val) d) = S.vertexLoops y d := by
  have hM := S.M_pos
  cases y with
  | none =>
    simp only [Option.map_none, loopKey, Option.elim_none, zero_mul, zero_add,
      PinSheet.vertexLoops]
    unfold loopTable
    rw [lookup_map_of_mem _ _
      (by simpa using (key_mem_range (kind := 0) (d := d) hM (Nat.succ_pos o)))]
    unfold loopVal
    rw [ite_eq_left (by rw [Nat.div_eq_of_lt (Nat.mod_lt _ hM)]), Nat.mod_mod,
      Nat.mod_mod_of_dvd d (dvd_mul_right S.T S.B), loopsTo_mod]
  | some y =>
    simp only [Option.map_some, loopKey, Option.elim_some, PinSheet.vertexLoops]
    rw [lookup_classTable]
    unfold loopTable
    rw [lookup_map_of_mem _ _ (key_mem_range hM (by have := (S.a y).2; omega))]
    unfold loopVal
    rw [key_div hM, key_mod, ite_eq_right (by omega), dite_eq_left (by have := (S.a y).2; omega)]
    have hcls : (⟨1 + (S.a y : ℕ) - 1, by have := (S.a y).2; omega⟩ : Fin o) = S.a y :=
      Fin.ext (by simp)
    rw [hcls]
    apply loopsTo_congr
    have h2 : d % S.M % 2 = d % 2 := Nat.mod_mod_of_dvd d S.two_dvd_M
    rw [h2, Nat.mod_add_mod]

theorem rawLoops_record (w : ℕ) :
    rawLoops S input.graph.toPlanarHomMixedCode input.pinPairs w = pinLoops input S w := by
  unfold rawLoops pinLoops
  have hv : input.graph.toPlanarHomMixedCode.vertices = input.graph.vertices := rfl
  rw [hv]
  by_cases hw : w < input.graph.vertices
  · rw [ite_eq_left hw, dite_eq_left hw]
    have hd := degree_record input ⟨w, hw⟩
    have hp := rawPin_record input ⟨w, hw⟩
    simp only at hd hp
    rw [hd, hp, lookup_loopTable_key]
  · rw [ite_eq_right hw, dite_eq_right hw]

theorem zipIdx_leaves (n : ℕ) {N : ℕ} (l : List (Fin N)) :
    (l.map Fin.val).zipIdx.map (fun p => (p.1, n + p.2, 0)) =
      (List.ofFn fun j : Fin l.length => ((l.get j : ℕ), n + j)).map
        fun e => (e.1, (e.2, 0)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_zipIdx]

/-- **The augmented code of a record** is the mixed code of the augmented code of the input. -/
theorem rawCode_record :
    rawCode S input.graph.toPlanarHomMixedCode input.pinPairs =
      (pendantCode input.graph (oddAtt input) (pinLoops input S)).toPlanarHomMixedCode := by
  have hl : rawLoops S input.graph.toPlanarHomMixedCode input.pinPairs = pinLoops input S :=
    funext (rawLoops_record input S)
  have hlen : (rawOdd input.graph.toPlanarHomMixedCode input.pinPairs).length =
      (oddPins input).length := by rw [rawOdd_record, List.length_map]
  unfold rawCode
  rw [hl, hlen, rawOdd_record]
  simp only [pendantCode, PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode,
    List.map_append]
  have h1 := zipIdx_leaves input.graph.vertices (oddPins input)
  have h2 : ((List.range (input.graph.vertices + (oddPins input).length)).flatMap fun w =>
      List.replicate (pinLoops input S w) w).map (fun r => (r, r, 0)) =
      ((List.range (input.graph.vertices + (oddPins input).length)).flatMap fun w =>
        List.replicate (pinLoops input S w) (w, w)).map (fun e => (e.1, e.2, 0)) := by
    simp [List.map_flatMap, List.map_replicate]
  rw [h1, h2]
  rfl

theorem list_prod_map_range {M' : Type} [CommMonoid M'] (f : ℕ → M') :
    ∀ n, ((List.range n).map f).prod = ∏ i : Fin n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, list_prod_map_range f n,
      Fin.prod_univ_castSucc]
    simp

end Record

section Factors

variable {q : ℕ} {P : Presentation q}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y)}
  (R : PinField P L)
  (odd : ∃ a n, Odd n ∧ SymPlGH.Evaluation.Parity.liftMoment
    (SymPlGH.Hardness.Ordinary.normalizeLift L) a n ≠ 0)
  (input : PinnedFaceInput q)

theorem prod_att_const {n k : ℕ} {K : Type} [CommMonoid K] (att : Fin k → Fin n) (v : Fin n)
    (x : K) : (∏ j, if att j = v then x else 1) = x ^ attCount att v := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, attCount]

theorem leafFactor_const {n k : ℕ} {K : Type} [Field K] {o : ℕ} {B : ℕ} (att : Fin k → Fin n)
    (ℓ : ℕ → ℕ) (H : Matrix (Fin o) (Fin o) K) (μ w : K) (a₀ : Fin o) {lam : ℕ}
    (hℓ : ∀ j : Fin k, ℓ (n + j) = lam) (v : Fin n) (c : Fin o) :
    leafFactor (B := B) att ℓ H μ w a₀ v c =
      (μ ^ (1 + lam) * (B : K) ^ Fintype.card (Fin o) * H c a₀ * w) ^ attCount att v := by
  unfold leafFactor
  rw [← prod_att_const]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hℓ j]

/-- **The factors of a record** are the factors `κ_v` of the input. -/
theorem rawFactors_record :
    rawFactors (pinS R odd) input.graph.toPlanarHomMixedCode input.pinPairs =
      pinFactors R odd input := by
  set S := pinS R odd
  have hM := S.M_pos
  have hθM : ∀ x, S.θ x ^ S.M = 1 := fun x => pow_eq_one_of_dvd (S.hθ x) (dvd_mul_right _ _)
  unfold rawFactors pinFactors
  rw [show input.graph.toPlanarHomMixedCode.vertices = input.graph.vertices from rfl,
    list_prod_map_range]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hd := degree_record input v
  have hp := rawPin_record input v
  rw [hd, hp]
  set d := input.deg v
  have hleafl : ∀ j : Fin (oddPins input).length,
      pinLoops input S (input.graph.vertices + j) = S.leafLoops := by
    intro j; simp [pinLoops]
  have hlv : pinLoops input S v = S.vertexLoops (input.pinOf v) d := by
    unfold pinLoops
    rw [dite_eq_left (show (v : ℕ) < input.graph.vertices from v.2)]
  unfold pinFactor
  rw [show pinS R odd = S from rfl, hlv]
  simp_rw [leafFactor_const (hℓ := hleafl)]
  cases hy : input.pinOf v with
  | none =>
    simp only [Option.map_none, factorKey, Option.elim_none, zero_mul, zero_add, Fintype.card_fin]
    unfold factorTable
    rw [fieldLookup_map_of_mem _ _
      (by simpa using (key_mem_range (kind := 0) (d := d) hM (Nat.succ_pos q)))]
    unfold factorVal
    rw [ite_eq_left (by rw [Nat.div_eq_of_lt (Nat.mod_lt _ hM)]), Nat.mod_mod]
    congr 2
    have := lookup_loopTable_key S none d
    simp only [Option.map_none, loopKey, Option.elim_none, zero_mul, zero_add] at this
    unfold loopTable at this
    rw [lookup_map_of_mem _ _
      (by simpa using (key_mem_range (kind := 0) (d := d) hM (Nat.succ_pos L.order)))] at this
    exact this
  | some y =>
    simp only [Option.map_some, factorKey, Option.elim_some, Fintype.card_fin]
    unfold factorTable
    rw [fieldLookup_map_of_mem _ _ (key_mem_range hM (by have := y.2; omega))]
    unfold factorVal
    rw [key_div hM, key_mod, ite_eq_right (by omega), dite_eq_left (by have := y.2; omega)]
    have hy' : (⟨1 + (y : ℕ) - 1, by have := y.2; omega⟩ : Fin q) = y := Fin.ext (by simp)
    rw [hy']
    have hloop := lookup_loopTable_key S (some y) d
    simp only [Option.map_some, loopKey, Option.elim_some] at hloop
    rw [lookup_classTable] at hloop
    unfold loopTable at hloop
    rw [lookup_map_of_mem _ _ (key_mem_range hM (by have := (S.a y).2; omega))] at hloop
    rw [hloop, attCount_oddAtt_pin input v y hy, Nat.mod_mod_of_dvd d S.two_dvd_M,
      pow_eq_pow_of_mod (hθM y) (Nat.mod_mod d S.M).symm]
    rfl

end Factors


end SymPlGH.Paper.Witnesses
