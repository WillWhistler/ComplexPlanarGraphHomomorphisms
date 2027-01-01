module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentDefs

/-!
# The unshaded bigon on records: the value of the emitted vector (Theorem 14.10, `The content`, (B5))

The map `G = (J ⊗ 1_{M^∨})(1_{N'} ⊗ cup of M)` of the emitted vector applied to a vector `β` on the right wire reads,
at an index list `o x` of the target `Y M^∨` of `G`, the sum over the index `b` of the right wire of `J` at `o` and
`b x` times `β` at `b` (`emitted_f`); without a right wire `G` applied to the box `1` reads `J` at `o` and `x`
(`emitted_f_none`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open scoped BigOperators

theorem vacSumOver_single {dim : ℕ → ℕ} (a : Letter) (f : List ℕ → ℂ) :
    sumOver dim [a] f = ∑ x ∈ Finset.range (dim a.1), f [x] := by
  simp only [sumOver]
  rw [Finset.sum_range (fun x => f [x])]

theorem sum_range_ite_eq {n x : ℕ} (hx : x < n) (f : ℕ → ℂ) :
    ∑ y ∈ Finset.range n, (if y = x then f y else 0) = f x := by
  rw [Finset.sum_ite_eq' (Finset.range n) x f, ite_eq_left (Finset.mem_range.mpr hx)]

/-- The map `G` at the index `b` of the right wire. -/
theorem emittedMap_f (dim : ℕ → ℕ) (J : NVal) {wb M : Letter} (hJ : J.src = [wb, M]) (o : List ℕ)
    (ho : o.length = J.tgt.length) (x b : ℕ) (hx : x < dim M.1) (hb : b < dim wb.1) :
    (NVal.comp dim (NVal.insertOut 1 (NVal.cupOf [M]) (identVal [wb]))
        (J.tensor (identVal (WordNode.dualWord [M])))).f (o ++ [x]) [b] = J.f o [b, x] := by
  have ht : (NVal.insertOut 1 (NVal.cupOf [M]) (identVal [wb])).tgt =
      (J.tensor (identVal (WordNode.dualWord [M]))).src := by
    simp [NVal.insertOut, NVal.cupOf, identVal, NVal.tensor, hJ, WordNode.dualWord]
  simp only [NVal.comp, ht, ↓reduceIte]
  have hs : (J.tensor (identVal (WordNode.dualWord [M]))).src = [wb, M, (M.1, !M.2)] := by
    simp [NVal.tensor, identVal, hJ, WordNode.dualWord]
  rw [hs]
  simp only [sumOver, NVal.tensor, NVal.insertOut, NVal.cupOf, identVal, hJ, ho, List.take_left',
    List.drop_left', List.length_cons, List.length_nil]
  simp only [WordNode.dualWord, List.take, List.drop, List.length_cons, List.length_nil,
    List.reverse_cons, List.reverse_nil, List.map, List.nil_append, List.cons_append,
    true_and, List.cons.injEq, and_true, Nat.reduceAdd]
  rw [Finset.sum_eq_single (⟨b, hb⟩ : Fin _)]
  · rw [Finset.sum_eq_single (⟨x, hx⟩ : Fin _)]
    · rw [Finset.sum_eq_single (⟨x, hx⟩ : Fin _)]
      · simp
      · intro k _ hk
        have : x ≠ k.val := fun h => hk (Fin.ext h.symm)
        simp [this]
      · simp
    · intro k _ hk
      have : ∀ m : Fin (dim M.1), m.val = k.val → x = m.val → False := fun m h₁ h₂ => hk (Fin.ext (h₁ ▸ h₂ ▸ rfl))
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases h₁ : x = m.val
      · by_cases h₂ : m.val = k.val
        · exact absurd (h₂.symm.trans h₁.symm) (fun h => hk (Fin.ext h))
        · simp [h₂]
      · simp [h₁]
    · simp
  · intro k _ hk
    have : k.val ≠ b := fun h => hk (Fin.ext h)
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
    simp [this]
  · simp

/-- **The emitted vector at an index list**, with a right wire `wb`. -/
theorem emitted_f (dim : ℕ → ℕ) (J β : NVal) {wb M : Letter} (hJ : J.src = [wb, M]) (hβ : β.tgt = [wb])
    (o : List ℕ) (ho : o.length = J.tgt.length) (x : ℕ) (hx : x < dim M.1) :
    (NVal.comp dim β (NVal.comp dim (NVal.insertOut 1 (NVal.cupOf [M]) (identVal [wb]))
        (J.tensor (identVal (WordNode.dualWord [M]))))).f (o ++ [x]) [] =
      ∑ b ∈ Finset.range (dim wb.1), J.f o [b, x] * β.f [b] [] := by
  have hs : (NVal.comp dim (NVal.insertOut 1 (NVal.cupOf [M]) (identVal [wb]))
      (J.tensor (identVal (WordNode.dualWord [M])))).src = [wb] := rfl
  rw [show (NVal.comp dim β (NVal.comp dim (NVal.insertOut 1 (NVal.cupOf [M]) (identVal [wb]))
      (J.tensor (identVal (WordNode.dualWord [M]))))).f (o ++ [x]) [] = sumOver dim β.tgt (fun m =>
        (NVal.comp dim (NVal.insertOut 1 (NVal.cupOf [M]) (identVal [wb]))
          (J.tensor (identVal (WordNode.dualWord [M])))).f (o ++ [x]) m * β.f m []) from by
    rw [NVal.comp_f (by rw [hβ, hs])], hβ, vacSumOver_single]
  exact Finset.sum_congr rfl fun b hb => by
    rw [emittedMap_f dim J hJ o ho x b hx (Finset.mem_range.mp hb)]

/-- **The emitted vector at an index list**, without a right wire: `G` applied to the box `1`. -/
theorem emitted_f_none (dim : ℕ → ℕ) (J u : NVal) {M : Letter} (hJ : J.src = [M]) (hu : u.tgt = []) (hu1 : u.f [] [] = 1)
    (o : List ℕ) (ho : o.length = J.tgt.length) (x : ℕ) (hx : x < dim M.1) :
    (NVal.comp dim u (NVal.comp dim (NVal.cupOf [M]) (J.tensor (identVal (WordNode.dualWord [M]))))).f (o ++ [x]) [] =
      J.f o [x] := by
  have hs : (NVal.comp dim (NVal.cupOf [M]) (J.tensor (identVal (WordNode.dualWord [M])))).src = [] := rfl
  rw [NVal.comp_f (by rw [hu, hs]), hu]
  simp only [sumOver, hu1, mul_one]
  have ht : (NVal.cupOf [M]).tgt = (J.tensor (identVal (WordNode.dualWord [M]))).src := by
    simp [NVal.cupOf, NVal.tensor, identVal, hJ, WordNode.dualWord]
  rw [NVal.comp_f ht]
  have hs' : (NVal.cupOf [M]).tgt = [M, (M.1, !M.2)] := by simp [NVal.cupOf, WordNode.dualWord]
  rw [hs']
  simp only [sumOver, NVal.tensor, NVal.cupOf, identVal, hJ, ho, List.take_left', List.drop_left',
    List.length_cons, List.length_nil, WordNode.dualWord, List.take, List.drop, List.reverse_cons, List.reverse_nil,
    List.map, List.nil_append, List.cons_append, true_and, List.cons.injEq, and_true, Nat.reduceAdd]
  rw [Finset.sum_eq_single (⟨x, hx⟩ : Fin _)]
  · rw [Finset.sum_eq_single (⟨x, hx⟩ : Fin _)]
    · simp
    · intro k _ hk
      have : x ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [this]
    · simp
  · intro k _ hk
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases h₁ : x = m.val
    · by_cases h₂ : m.val = k.val
      · exact absurd (h₂.symm.trans h₁.symm) (fun h => hk (Fin.ext h))
      · simp [h₂]
    · simp [h₁]
  · simp

/-- The value of the `k`-th node pushed onto the expressions. -/
theorem nodeValue_pushExprs_get (K : RecordKit) (r : Record) (es : List ENode) (k : ℕ) (hk : k < es.length) :
    nodeValue K (r.pushExprs es) (r.exprs.length + k) = es[k].value K r.program (nodeValue K (r.pushExprs (es.take k))) := by
  have e : es = es.take k ++ es[k] :: es.drop (k + 1) := by simp
  have hl : (es.take k).length = k := by simp; omega
  have h := nodeValue_pushExprs_mid K r (es.take k) es[k] (es.drop (k + 1))
  rw [← e, hl] at h
  exact h

section DiskValues

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The values of the map and of the emitted vector of the disk**, with a right wire `b`. -/
theorem vacDiskNodes_value_some (ops : KitFormOps K Kt letters bank Gen) (uTag j pA : ℕ) (r : Record) {M : Letter}
    {b : ℕ} (hj : j < r.exprs.length) (hpA : pA < r.program.length) (hM : r.program.word pA = [M]) :
    let r₁ := r.vacPushWords ([WordNode.dual pA] ++ [WordNode.letter (K.wire b).1 (K.wire b).2])
    let G := NVal.comp K.A.dim ((K.fixedVal (ops.holdTag true b) [K.wire b] [K.wire b]).tensor (NVal.cupOf [M]))
      ((nodeValue K r₁ j).tensor (identVal (WordNode.dualWord [M])))
    nodeValue K (r₁.pushExprs (vacDiskNodes ops uTag r.exprs.length j pA r.program.length (r.program.length + 1)
        (some b))) (vacDiskMap r.exprs.length (some b)) = G ∧
      nodeValue K (r₁.pushExprs (vacDiskNodes ops uTag r.exprs.length j pA r.program.length (r.program.length + 1)
        (some b))) (vacDiskNode r.exprs.length (some b)) =
        NVal.comp K.A.dim (K.fixedVal (ops.baseTag b) [] [K.wire b]) G := by
  intro r₁ G
  have hn : r₁.exprs.length = r.exprs.length := rfl
  have wA : r₁.program.word pA = [M] := by
    show (r.program ++ _).word pA = _; rw [WordProgram.word_append _ _ hpA, hM]
  have wAd : r₁.program.word r.program.length = WordNode.dualWord [M] := by
    show (r.program ++ ([WordNode.dual pA] ++ [WordNode.letter (K.wire b).1 (K.wire b).2])).word r.program.length = _
    rw [show r.program ++ ([WordNode.dual pA] ++ [WordNode.letter (K.wire b).1 (K.wire b).2]) =
      (r.program ++ [WordNode.dual pA]) ++ [WordNode.letter (K.wire b).1 (K.wire b).2] by simp,
      WordProgram.word_append _ _ (by simp), word_snoc]
    simp [WordNode.read, hM]
  have wB : r₁.program.word (r.program.length + 1) = [K.wire b] := by
    show (r.program ++ ([WordNode.dual pA] ++ [WordNode.letter (K.wire b).1 (K.wire b).2])).word (r.program.length + 1) = _
    rw [show r.program ++ ([WordNode.dual pA] ++ [WordNode.letter (K.wire b).1 (K.wire b).2]) =
      (r.program ++ [WordNode.dual pA]) ++ [WordNode.letter (K.wire b).1 (K.wire b).2] by simp,
      show r.program.length + 1 = (r.program ++ [WordNode.dual pA]).length by simp, word_snoc]
    simp [WordNode.read]
  set es := vacDiskNodes ops uTag r.exprs.length j pA r.program.length (r.program.length + 1) (some b) with hes
  have v : ∀ k (hk : k < es.length), nodeValue K (r₁.pushExprs es) (r.exprs.length + k) =
      es[k].value K r₁.program (nodeValue K (r₁.pushExprs (es.take k))) := fun k hk =>
    nodeValue_pushExprs_get K r₁ es k hk
  have pre : ∀ k (hk : k ≤ es.length) i, i < r.exprs.length + k →
      nodeValue K (r₁.pushExprs (es.take k)) i = nodeValue K (r₁.pushExprs es) i := by
    intro k hk i hi
    rw [← nodeValue_pushExprs_prefix K r₁ (es.take k) (es.drop k) (by simp; omega), List.take_append_drop]
  have old : ∀ k, nodeValue K (r₁.pushExprs (es.take k)) j = nodeValue K r₁ j := fun k =>
    nodeValue_pushExprs_lt K r₁ _ hj
  have L : es.length = 8 := rfl
  have v0 : nodeValue K (r₁.pushExprs es) r.exprs.length = K.fixedVal (ops.holdTag true b) [K.wire b] [K.wire b] := by
    rw [show r.exprs.length = r.exprs.length + 0 from rfl, v 0 (by simp [hes, vacDiskNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 0)))
      (ENode.fixedMap (ops.holdTag true b) [r.program.length + 1] [r.program.length + 1]) = _
    simp [ENode.value, legWord, wB, RecordKit.fixedVal]
  have v1 : nodeValue K (r₁.pushExprs es) (r.exprs.length + 1) = NVal.cupOf [M] := by
    rw [v 1 (by omega)]
    show ENode.value K r₁.program _ (ENode.cup pA) = _
    simp [ENode.value, wA]
  have v2 : nodeValue K (r₁.pushExprs es) (r.exprs.length + 2) = (K.fixedVal (ops.holdTag true b) [K.wire b] [K.wire b]).tensor (NVal.cupOf [M]) := by
    rw [v 2 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 2)))
      (ENode.mtensor r.exprs.length (r.exprs.length + 1)) = _
    simp only [ENode.value]
    rw [pre 2 (by omega) _ (by omega), pre 2 (by omega) _ (by omega), v0, v1]
  have v3 : nodeValue K (r₁.pushExprs es) (r.exprs.length + 3) = identVal (WordNode.dualWord [M]) := by
    rw [v 3 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 3))) (ENode.ident r.program.length) = _
    simp [ENode.value, wAd, identVal]
  have v4 : nodeValue K (r₁.pushExprs es) (r.exprs.length + 4) =
      (nodeValue K r₁ j).tensor (identVal (WordNode.dualWord [M])) := by
    rw [v 4 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 4))) (ENode.mtensor j (r.exprs.length + 3)) = _
    simp only [ENode.value]
    rw [old, pre 4 (by omega) _ (by omega), v3]
  have v5 : nodeValue K (r₁.pushExprs es) (r.exprs.length + 5) = G := by
    rw [v 5 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 5)))
      (ENode.mcomp (r.exprs.length + 2) (r.exprs.length + 4)) = _
    simp only [ENode.value]
    rw [pre 5 (by omega) _ (by omega), pre 5 (by omega) _ (by omega), v2, v4]
  have v6 : nodeValue K (r₁.pushExprs es) (r.exprs.length + 6) = K.fixedVal (ops.baseTag b) [] [K.wire b] := by
    rw [v 6 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 6)))
      (ENode.fixed (ops.baseTag b) [] [r.program.length + 1]) = _
    simp [ENode.value, legWord, wB, RecordKit.fixedVal]
  have v7 : nodeValue K (r₁.pushExprs es) (r.exprs.length + 7) =
      NVal.comp K.A.dim (K.fixedVal (ops.baseTag b) [] [K.wire b]) G := by
    rw [v 7 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 7)))
      (ENode.apply (r.exprs.length + 5) (r.exprs.length + 6)) = _
    simp only [ENode.value]
    rw [pre 7 (by omega) _ (by omega), pre 7 (by omega) _ (by omega), v5, v6]
  exact ⟨v5, v7⟩

/-- **The values of the map and of the emitted vector of the disk**, without a right wire. -/
theorem vacDiskNodes_value_none (ops : KitFormOps K Kt letters bank Gen) (uTag j pA : ℕ) (r : Record) {M : Letter}
    (hj : j < r.exprs.length) (hpA : pA < r.program.length) (hM : r.program.word pA = [M]) :
    let r₁ := r.vacPushWords [WordNode.dual pA]
    let G := NVal.comp K.A.dim (NVal.cupOf [M]) ((nodeValue K r₁ j).tensor (identVal (WordNode.dualWord [M])))
    nodeValue K (r₁.pushExprs (vacDiskNodes ops uTag r.exprs.length j pA r.program.length (r.program.length + 1)
        none)) (vacDiskMap r.exprs.length none) = G ∧
      nodeValue K (r₁.pushExprs (vacDiskNodes ops uTag r.exprs.length j pA r.program.length (r.program.length + 1)
        none)) (vacDiskNode r.exprs.length none) = NVal.comp K.A.dim (K.fixedVal uTag [] []) G := by
  intro r₁ G
  have hn : r₁.exprs.length = r.exprs.length := rfl
  have wA : r₁.program.word pA = [M] := by
    show (r.program ++ _).word pA = _; rw [WordProgram.word_append _ _ hpA, hM]
  have wAd : r₁.program.word r.program.length = WordNode.dualWord [M] := by
    show (r.program ++ [WordNode.dual pA]).word r.program.length = _
    rw [word_snoc]
    simp [WordNode.read, hM]
  set es := vacDiskNodes ops uTag r.exprs.length j pA r.program.length (r.program.length + 1) none with hes
  have v : ∀ k (hk : k < es.length), nodeValue K (r₁.pushExprs es) (r.exprs.length + k) =
      es[k].value K r₁.program (nodeValue K (r₁.pushExprs (es.take k))) := fun k hk =>
    nodeValue_pushExprs_get K r₁ es k hk
  have pre : ∀ k (hk : k ≤ es.length) i, i < r.exprs.length + k →
      nodeValue K (r₁.pushExprs (es.take k)) i = nodeValue K (r₁.pushExprs es) i := by
    intro k hk i hi
    rw [← nodeValue_pushExprs_prefix K r₁ (es.take k) (es.drop k) (by simp; omega), List.take_append_drop]
  have old : ∀ k, nodeValue K (r₁.pushExprs (es.take k)) j = nodeValue K r₁ j := fun k =>
    nodeValue_pushExprs_lt K r₁ _ hj
  have L : es.length = 6 := rfl
  have v0 : nodeValue K (r₁.pushExprs es) r.exprs.length = NVal.cupOf [M] := by
    rw [show r.exprs.length = r.exprs.length + 0 from rfl, v 0 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 0))) (ENode.cup pA) = _
    simp [ENode.value, wA]
  have v1 : nodeValue K (r₁.pushExprs es) (r.exprs.length + 1) = identVal (WordNode.dualWord [M]) := by
    rw [v 1 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 1))) (ENode.ident r.program.length) = _
    simp [ENode.value, wAd, identVal]
  have v2 : nodeValue K (r₁.pushExprs es) (r.exprs.length + 2) =
      (nodeValue K r₁ j).tensor (identVal (WordNode.dualWord [M])) := by
    rw [v 2 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 2))) (ENode.mtensor j (r.exprs.length + 1)) = _
    simp only [ENode.value]
    rw [old, pre 2 (by omega) _ (by omega), v1]
  have v3 : nodeValue K (r₁.pushExprs es) (r.exprs.length + 3) = G := by
    rw [v 3 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 3)))
      (ENode.mcomp r.exprs.length (r.exprs.length + 2)) = _
    simp only [ENode.value]
    rw [pre 3 (by omega) _ (by omega), pre 3 (by omega) _ (by omega), v0, v2]
  have v4 : nodeValue K (r₁.pushExprs es) (r.exprs.length + 4) = K.fixedVal uTag [] [] := by
    rw [v 4 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 4))) (ENode.fixed uTag [] []) = _
    simp [ENode.value, legWord, RecordKit.fixedVal]
  have v5 : nodeValue K (r₁.pushExprs es) (r.exprs.length + 5) = NVal.comp K.A.dim (K.fixedVal uTag [] []) G := by
    rw [v 5 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 5)))
      (ENode.apply (r.exprs.length + 3) (r.exprs.length + 4)) = _
    simp only [ENode.value]
    rw [pre 5 (by omega) _ (by omega), pre 5 (by omega) _ (by omega), v3, v4]
  exact ⟨v3, v5⟩

end DiskValues

end SymPlGH.Paper.Section14Record
