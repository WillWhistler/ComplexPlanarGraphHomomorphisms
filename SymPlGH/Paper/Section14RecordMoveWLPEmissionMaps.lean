module

public import SymPlGH.Paper.Section14RecordMoveWLPEmission
public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentDisk

/-!
# The bent maps of the emitted vectors (Lemma 14.13, (B5))

The two emitted vectors of a base-vector form `J(β_{N'} ⊗ β_N)` take the base vector of one side out of the form and
bend its leg. On the left side the map `(J ⊗ 1_{M^∨})(1_{N'} ⊗ cup of M)` reads `J` at `o` and `b x` at the index
list `o x` and the index `b` of the right wire (`emittedMap_f`); on the right side the map
`(1_{M^∨} ⊗ J)(cup of M^∨ ⊗ 1_N)` reads `J` at `o` and `x a` at the index list `x o` and the index `a` of the left
wire (`emittedMapR_f`), and without the other wire the cup alone (`emittedMapR_f_none`). A scalar multiple of the map
applied to a vector is the scalar multiple of the applied map (`comp_smul_f`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open scoped BigOperators

/-- The scalar multiple of a map applied to a vector. -/
theorem comp_smul_f (dim : ℕ → ℕ) (β G : NVal) (c : ℂ) (o i : List ℕ) :
    (NVal.comp dim β (NVal.smul c G)).f o i = c * (NVal.comp dim β G).f o i := by
  by_cases h : β.tgt = G.src
  · simp only [NVal.comp, NVal.smul, h, ite_true]
    rw [← sumOver_mul_left]
    exact sumOver_congr dim _ fun m _ => by ring
  · simp [NVal.comp, NVal.smul, h]

/-- **The right bent map at the index `a` of the left wire.** -/
theorem emittedMapR_f (dim : ℕ → ℕ) (J : NVal) {wa M : Letter} (hJ : J.src = [M, wa]) (o : List ℕ)
    (ho : o.length = J.tgt.length) (x a : ℕ) (hx : x < dim M.1) (ha : a < dim wa.1) :
    (NVal.comp dim (NVal.insertOut 0 (NVal.cupOf (WordNode.dualWord [M])) (identVal [wa]))
        ((identVal (WordNode.dualWord [M])).tensor J)).f ([x] ++ o) [a] = J.f o [x, a] := by
  have ht : (NVal.insertOut 0 (NVal.cupOf (WordNode.dualWord [M])) (identVal [wa])).tgt =
      ((identVal (WordNode.dualWord [M])).tensor J).src := by
    simp [NVal.insertOut, NVal.cupOf, identVal, NVal.tensor, hJ, WordNode.dualWord]
  simp only [NVal.comp, ite_eq_left ht]
  have hs : (NVal.insertOut 0 (NVal.cupOf (WordNode.dualWord [M])) (identVal [wa])).tgt = [(M.1, !M.2), M, wa] := by
    simp [NVal.insertOut, NVal.cupOf, identVal, WordNode.dualWord]
  rw [hs]
  simp only [sumOver, NVal.tensor, NVal.insertOut, NVal.cupOf, identVal, WordNode.dualWord, List.length_cons,
    List.length_nil, List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.take, List.drop, List.drop_zero, Nat.reduceAdd, Bool.not_not, Prod.mk.eta,
    List.singleton_append]
  rw [Finset.sum_eq_single (⟨x, hx⟩ : Fin _)]
  · rw [Finset.sum_eq_single (⟨x, hx⟩ : Fin _)]
    · rw [Finset.sum_eq_single (⟨a, ha⟩ : Fin _)]
      · simp
      · intro k _ hk
        have : k.val ≠ a := fun h => hk (Fin.ext h)
        simp [this]
      · simp
    · intro k _ hk
      refine Finset.sum_eq_zero fun m _ => ?_
      have : k.val ≠ x := fun h => hk (Fin.ext h)
      simp [this]
    · simp
  · intro k _ hk
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
    have : x ≠ k.val := fun h => hk (Fin.ext h.symm)
    simp [this]
  · simp

/-- **The right bent map without the other wire.** -/
theorem emittedMapR_f_none (dim : ℕ → ℕ) (J : NVal) {M : Letter} (hJ : J.src = [M]) (o : List ℕ)
    (ho : o.length = J.tgt.length) (x : ℕ) (hx : x < dim M.1) :
    (NVal.comp dim (NVal.cupOf (WordNode.dualWord [M]))
        ((identVal (WordNode.dualWord [M])).tensor J)).f ([x] ++ o) [] = J.f o [x] := by
  have ht : (NVal.cupOf (WordNode.dualWord [M])).tgt = ((identVal (WordNode.dualWord [M])).tensor J).src := by
    simp [NVal.cupOf, identVal, NVal.tensor, hJ, WordNode.dualWord]
  simp only [NVal.comp, ite_eq_left ht]
  have hs : (NVal.cupOf (WordNode.dualWord [M])).tgt = [(M.1, !M.2), M] := by
    simp [NVal.cupOf, WordNode.dualWord]
  rw [hs]
  simp only [sumOver, NVal.tensor, NVal.cupOf, identVal, WordNode.dualWord, List.length_cons,
    List.length_nil, List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.take, List.drop, Nat.reduceAdd, Bool.not_not, Prod.mk.eta, List.singleton_append]
  rw [Finset.sum_eq_single (⟨x, hx⟩ : Fin _)]
  · rw [Finset.sum_eq_single (⟨x, hx⟩ : Fin _)]
    · simp
    · intro k _ hk
      have : k.val ≠ x := fun h => hk (Fin.ext h)
      simp [this]
    · simp
  · intro k _ hk
    refine Finset.sum_eq_zero fun m _ => ?_
    have : x ≠ k.val := fun h => hk (Fin.ext h.symm)
    simp [this]
  · simp

/-! ## The emitted vectors at an index list -/

/-- A composite at an index list, the middle strings agreeing. -/
theorem emitComp_f (dim : ℕ → ℕ) {β G : NVal} (h : β.tgt = G.src) (o i : List ℕ) :
    (NVal.comp dim β G).f o i = sumOver dim β.tgt (fun k => G.f o k * β.f k i) := by
  simp only [NVal.comp]
  exact if_pos h

/-- **The left emitted vector** `c G(β)` at `o x`, with a right wire. -/
theorem emitVal_left_some (dim : ℕ → ℕ) (J β β' : NVal) {wa M : Letter} (hJ : J.src = [wa, M]) (hβ : β.tgt = [wa])
    (hββ : ∀ b, Valid dim [wa] b → β.f b [] = β'.f b []) (c : ℂ) (o : List ℕ) (ho : o.length = J.tgt.length)
    (x : ℕ) (hx : x < dim M.1) :
    (NVal.comp dim β (NVal.smul c (NVal.comp dim (NVal.insertOut 1 (NVal.cupOf [M]) (identVal [wa]))
        (J.tensor (identVal (WordNode.dualWord [M])))))).f (o ++ [x]) [] =
      c * sumOver dim [wa] (fun b => J.f o (b ++ [x]) * β'.f b []) := by
  rw [comp_smul_f, emitted_f dim J β hJ hβ o ho x hx, vacSumOver_single]
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hββ [b] (valid_singleton_lt (Finset.mem_range.mp hb))]
  rfl

/-- **The left emitted vector** `c G(1)` at `o x`, without a right wire. -/
theorem emitVal_left_none (dim : ℕ → ℕ) (J u : NVal) {M : Letter} (hJ : J.src = [M]) (hu : u.tgt = [])
    (hu1 : u.f [] [] = 1) (c : ℂ) (o : List ℕ) (ho : o.length = J.tgt.length) (x : ℕ) (hx : x < dim M.1) :
    (NVal.comp dim u (NVal.smul c (NVal.comp dim (NVal.cupOf [M])
        (J.tensor (identVal (WordNode.dualWord [M])))))).f (o ++ [x]) [] =
      c * sumOver dim [] (fun b => J.f o (b ++ [x]) * NVal.unit.f b []) := by
  rw [comp_smul_f, emitted_f_none dim J u hJ hu hu1 o ho x hx]
  simp [sumOver, NVal.unit]

/-- **The right emitted vector** `c G(β)` at `x o`, with a left wire. -/
theorem emitVal_right_some (dim : ℕ → ℕ) (J β β' : NVal) {wa M : Letter} (hJ : J.src = [M, wa]) (hβ : β.tgt = [wa])
    (hββ : ∀ b, Valid dim [wa] b → β.f b [] = β'.f b []) (c : ℂ) (o : List ℕ) (ho : o.length = J.tgt.length)
    (x : ℕ) (hx : x < dim M.1) :
    (NVal.comp dim β (NVal.smul c (NVal.comp dim (NVal.insertOut 0 (NVal.cupOf (WordNode.dualWord [M]))
        (identVal [wa])) ((identVal (WordNode.dualWord [M])).tensor J)))).f ([x] ++ o) [] =
      c * sumOver dim [wa] (fun b => J.f o ([x] ++ b) * β'.f b []) := by
  rw [comp_smul_f]
  congr 1
  have hs : β.tgt = (NVal.comp dim (NVal.insertOut 0 (NVal.cupOf (WordNode.dualWord [M])) (identVal [wa]))
      ((identVal (WordNode.dualWord [M])).tensor J)).src := by rw [hβ]; rfl
  rw [emitComp_f dim hs, hβ]
  refine sumOver_congr dim _ fun b vb => ?_
  obtain ⟨i, rfl, hi⟩ : ∃ i, b = [i] ∧ i < dim wa.1 := by
    cases vb with
    | cons h hr => cases hr; exact ⟨_, rfl, h⟩
  rw [hββ [i] vb]
  rw [emittedMapR_f dim J hJ o ho x i hx hi]
  rfl

/-- **The right emitted vector** `c G(1)` at `x o`, without a left wire. -/
theorem emitVal_right_none (dim : ℕ → ℕ) (J u : NVal) {M : Letter} (hJ : J.src = [M]) (hu : u.tgt = [])
    (hu1 : u.f [] [] = 1) (c : ℂ) (o : List ℕ) (ho : o.length = J.tgt.length) (x : ℕ) (hx : x < dim M.1) :
    (NVal.comp dim u (NVal.smul c (NVal.comp dim (NVal.cupOf (WordNode.dualWord [M]))
        ((identVal (WordNode.dualWord [M])).tensor J)))).f ([x] ++ o) [] =
      c * sumOver dim [] (fun b => J.f o ([x] ++ b) * NVal.unit.f b []) := by
  rw [comp_smul_f]
  have hs : u.tgt = (NVal.comp dim (NVal.cupOf (WordNode.dualWord [M]))
      ((identVal (WordNode.dualWord [M])).tensor J)).src := by rw [hu]; rfl
  rw [emitComp_f dim hs, hu]
  simp only [sumOver]
  rw [emittedMapR_f_none dim J hJ o ho x hx, hu1]
  simp [NVal.unit]

end SymPlGH.Paper.Section14Record
