module

public import SymPlGH.Paper.Section14RecordPlusRunsFormJuxt
public import SymPlGH.Paper.Section14RecordPlusRunsFormChain
public import SymPlGH.Paper.Section14RecordPlusRunsFlowStarts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeLegs

/-!
# The runs of the stored forms after a juxtaposition, on records

The markers of the expansion of a node carry the codes of legs of local tensors of nodes of the expressions
(`markers_code_lt`), so the leaf letters, the starts and the auxiliary flags at them stay when nodes are appended. The
runs of a stored form on two expressions pass to a record with the same program and shared leaves when these stay at
the markers of the two expressions (`formRunsX_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The codes of the markers -/

/-- **A marker of the expansion of a node is a leg of a local tensor of a node of the expressions.** -/
theorem markers_code_lt (htr : Cat.TransColour) {r : Record} (hcov : r.Covered Cat K) (c : ℕ) :
    ∀ e ∈ markers (Record.nodeTagged Cat K r c), (legOfCode e.2.1).1 < r.exprs.length := by
  intro e he
  have hblk : Blk Cat r.program (recQ Cat K r) (Record.nodeTagged Cat K r c) := by
    unfold Record.nodeTagged
    cases hx : (PlusCatalogue.plusFrom Cat r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD
        c none with
    | none => exact .plain trivial
    | some x =>
        have hall := blk_plusFrom htr r hcov (r.exprLegs K) 0 [] r.exprs rfl rfl
          (fun c hc => absurd hc List.not_mem_nil)
        rcases Nat.lt_or_ge c (PlusCatalogue.plusFrom Cat r.program (Cat.legTag r.program) K (r.exprLegs K) 0 []
          r.exprs).length with hl | hl
        · rw [List.getD_eq_getElem _ _ hl] at hx
          exact hall _ (List.getElem_mem hl) x hx
        · rw [List.getD_eq_default _ _ hl] at hx; cases hx
  unfold markers at he
  obtain ⟨⟨o, x⟩, hx, hex⟩ := List.mem_filterMap.mp he
  cases x with
  | table l s t =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hex
    split at hex
    · rename_i hc
      simp only [Option.some.injEq] at hex
      subst hex
      rcases blk_leaf hblk 0 _ hx with h | ⟨k, h⟩ | ⟨i, j, off, a, u, v, hw, -, -, h⟩
      · simp only [PlusCatalogue.FlowLeaf, PlusCatalogue.GoodTable] at h
        rw [h.1] at hc; simp at hc
      · cases h
      · simp only [legTag_eq, CExpr.table.injEq] at h
        simp only
        rw [h.1, legOfCode_legCode]
        by_contra hi
        unfold Record.legWords at hw
        rw [List.getD_eq_default _ _ (by omega)] at hw
        cases hw
    · cases hex
  | _ => simp at hex

/-! ## The runs on two expressions in another record -/

/-- **The runs of a stored form on two expressions pass to a record with the same program and shared leaves**, when the
leaf letters, the starts and the auxiliary flags stay at the markers of the two expressions. -/
theorem formRunsX_congr {r r' : Record} {Em Ec : CExpr P.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsX Cat K r Em Ec back fwd bBack bFwd NewM NewC) (hp : r'.program = r.program)
    (hsh : ∀ q, Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q)
    (hml : ∀ e, e ∈ markers Em ∨ e ∈ markers Ec → Record.markerLeaf Cat r' e = Record.markerLeaf Cat r e)
    (hrs : ∀ e, e ∈ markers Em ∨ e ∈ markers Ec →
      Record.runStarts Cat K r' (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 =
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2)
    (hma : ∀ e, e ∈ markers Em ∨ e ∈ markers Ec → Record.markerAux Cat K r' e = Record.markerAux Cat K r e) :
    FormRunsX Cat K r' Em Ec back fwd bBack bFwd NewM NewC := by
  have eSh : Record.SharedLeaf K r' = Record.SharedLeaf K r := funext fun q => propext (hsh q)
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21⟩ := X
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun x hx hn => ?st, ?_, ?_, ?_, ?_, ?_, ?_, fun e he hn => ?mk, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  case st =>
    rw [hp] at hx ⊢
    obtain ⟨a, ⟨ha, hla⟩, hu⟩ := x7 x hx hn
    have conv : ∀ a', ((∃ e ∈ markers Em, a' = (e.1, 0) ∧
        Record.runStarts Cat K r' (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true) ∨
        SrcStart (Cat.plusProgram r.program) Em
          (fun c => Record.runStarts Cat K r' (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) a') ↔
        ((∃ e ∈ markers Em, a' = (e.1, 0) ∧
        Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true) ∨
        SrcStart (Cat.plusProgram r.program) Em
          (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) a') := by
      intro a'
      constructor
      · rintro (⟨e, he, h1, h2⟩ | h)
        · exact .inl ⟨e, he, h1, by rw [← hrs e (.inl he)]; exact h2⟩
        · exact .inr ⟨h.1, fun e he hs hl => h.2 e he (by beta_reduce at hs ⊢; rw [hrs e (.inl he)]; exact hs) hl⟩
      · rintro (⟨e, he, h1, h2⟩ | h)
        · exact .inl ⟨e, he, h1, by rw [hrs e (.inl he)]; exact h2⟩
        · exact .inr ⟨h.1, fun e he hs hl => h.2 e he (by beta_reduce at hs ⊢; rw [← hrs e (.inl he)]; exact hs) hl⟩
    exact ⟨a, ⟨(conv a).mpr ha, hla⟩, fun a' ⟨ha', hla'⟩ => hu a' ⟨(conv a').mp ha', hla'⟩⟩
  case mk =>
    obtain ⟨e₀, he₀, h1, h2, h3, h4, h5⟩ := x14 e he hn
    refine ⟨e₀, he₀, h1, h2, ?_, ?_, ?_⟩
    · rw [hml e₀ (.inr he₀), hml e (.inl he)]; exact h3
    · rw [hrs e₀ (.inr he₀), hrs e (.inl he)]; exact h4
    · rw [hma e₀ (.inr he₀), hma e (.inl he)]; exact h5
  all_goals first
    | (simp only [hp, eSh]; assumption)
    | assumption

/-! ## The expansion of a fixed map -/

/-- **The expansion of a fixed map** is its coupon with a marker on each leg. -/
theorem plusAt_fixedMap {R : Record} {j t : ℕ} {s g : List ℕ} {k : Fin P.R.signature.coupons}
    (he : R.exprs[j]? = some (.fixedMap t s g))
    (hk : Cat.fixed t (legWord R.program s) (legWord R.program g) = some k) :
    Record.plusAt Cat (Cat.legTag R.program) K R j = some (Cat.wrapOcc R.program (Cat.legTag R.program j 0) k
      (Cat.flatW (legWord R.program s)) (Cat.flatW (legWord R.program g))) := by
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  rw [plusAt_eq Cat _ K R j hj, hej]
  simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, hk, Option.map_some]

end SymPlGH.Paper.Section14Record
