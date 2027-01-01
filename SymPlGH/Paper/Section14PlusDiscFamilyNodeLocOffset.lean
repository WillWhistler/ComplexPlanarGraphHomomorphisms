module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterChains
public import SymPlGH.Paper.Section14RecordPlusRunsOffset
public import SymPlGH.Paper.Section14RecordPlusRunsCompRight
public import SymPlGH.Paper.Section14RecordPlusExpand

/-!
# The runs of a local tensor at a translated position (Lemma 14.47)

When the letters of a term at the offset `oT` are mapped to the same letters at the offset `oD`, the sources and
targets of its runs are mapped accordingly (`wireLoc_src`, `wireLoc_tgt`); the expression of the selection of an
occurrence has no selection after an occurrence (`wireLoc_sel`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {ws : WordProgram} {t : CExpr S}
  {oT oD k : ℕ} {x : (ℕ × ℕ) × Bool} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}

private theorem wireLoc_get {r : ℕ → List ((ℕ × ℕ) × Bool)}
    (ho : ∀ o, r o = (r 0).map (shiftLB o))
    (hb : ∀ x ∈ r 0, x.1.1 < 0 + leafCount t)
    (hlm : ∀ x : ℕ × ℕ, oT ≤ x.1 → x.1 < oT + leafCount t → U x → lm x = (oD + (x.1-oT), x.2))
    (hx : (r oT)[k]? = some x) (hu : U x.1) : ((r oD)[k]?).map Prod.fst = some (lm x.1) := by
  rw [ho oT, List.getElem?_map] at hx
  obtain ⟨u, h, rfl⟩ := Option.map_eq_some_iff.mp hx
  have hh := hb u (List.mem_of_getElem? h)
  have he := hlm (shiftLB oT u).1 (by simp [shiftLB, shiftL])
    (by simp only [shiftLB, shiftL]; omega) hu
  rw [ho oD, List.getElem?_map, h, he]
  simp [shiftLB, shiftL, Nat.add_comm]

theorem wireLoc_src
    (hlm : ∀ x : ℕ × ℕ, oT ≤ x.1 → x.1 < oT + leafCount t → U x → lm x = (oD + (x.1-oT), x.2))
    (hx : (runSrc ws t oT)[k]? = some x) (hu : U x.1) :
    ((runSrc ws t oD)[k]?).map Prod.fst = some (lm x.1) :=
  wireLoc_get (runSrc_offset ws t) (runSrc_bound ws t 0) hlm hx hu

theorem wireLoc_tgt
    (hlm : ∀ x : ℕ × ℕ, oT ≤ x.1 → x.1 < oT + leafCount t → U x → lm x = (oD + (x.1-oT), x.2))
    (hx : (runTgt ws t oT)[k]? = some x) (hu : U x.1) :
    ((runTgt ws t oD)[k]?).map Prod.fst = some (lm x.1) :=
  wireLoc_get (runTgt_offset ws t) (runTgt_bound ws t 0) hlm hx hu

theorem wireLoc_sel {P : PlusData} {Cat : PlusCatalogue P}
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i j : ℕ}
    {k : Option (Fin P.R.signature.coupons)} {u v : Word} {e : CExpr P.R.signature}
    (h : Cat.occSelAt ws leg i j k u v = some e) : ∀ f, selAfterOcc f e = false := by
  unfold PlusCatalogue.occSelAt PlusCatalogue.occAt at h
  obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp h
  intro f
  cases f <;> rfl

end SymPlGH.Paper.Section14Record
