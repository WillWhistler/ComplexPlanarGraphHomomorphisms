module

public import SymPlGH.Evaluation.Summation.EqGateFold

/-!
# Equality gates with separate tuple and label alphabets

The definitions of a gate use only the label alphabet. The two labels may be
congruences with different induced operations, provided their equality is
preserved on the domain.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Summation.CheckFold

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record

section Relations

variable {n d q : ℕ} (dom : (Fin n → Fin d) → Prop) (lab : ℕ → (Fin n → Fin d) → Fin q) (K : ℕ)

/-- The domain restricted by all the equality tests. -/
def GateDom (z : Fin n → Fin d) : Prop :=
  dom z ∧ ∀ k < K, lab (2 * k) z = lab (2 * k + 1) z

/-- Gate membership is pointwise in the domain test and the labels of a tuple.
Apply the original gate to the empty tuple with the given test and labels. -/
def GateRel (j : ℕ) (z : Fin n → Fin d) : Prop :=
  Summation.GateRel (fun _ : Fin 0 → Fin q => dom z) (fun l _ => lab l z) K j Fin.elim0

theorem gateRel_last (z : Fin n → Fin d) :
    GateRel dom lab K (gateStart q K + 0) z ↔ GateDom dom lab K z :=
  Summation.gateRel_last (fun _ : Fin 0 → Fin q => dom z) (fun l _ => lab l z) K Fin.elim0

theorem dom_of_gateRel {j : ℕ} {z : Fin n → Fin d} (h : GateRel dom lab K j z) : dom z :=
  Summation.dom_of_gateRel (fun _ : Fin 0 → Fin q => dom z) (fun l _ => lab l z) K h

/-- The dependency facts are independent of the labels. A single coordinate supplies
a label function even when the alphabet is empty. The semantic facts hold pointwise. -/
theorem gateDefs_denotes : Denotes dom lab (gateDefs q K) (GateRel dom lab K) := by
  have deps := Summation.gateDefs_denotes (fun _ : Fin 1 → Fin q => True) (fun _ z => z 0) K
  have atZ := fun z => Summation.gateDefs_denotes (fun _ : Fin 0 → Fin q => dom z) (fun l _ => lab l z) K
  exact ⟨deps.refs, deps.fibreEarlier, fun i hi hn z => (atZ z).union i hi hn Fin.elim0,
    fun i hi ref href z => (atZ z).fibre i hi ref href Fin.elim0⟩

variable {op : Fin d → Fin d → Fin d → Fin d}

/-- Each fibre is preserved by congruence and idempotence. For the unions
we use preservation of the individual equality tests. -/
theorem gateRel_preserved (malTsev : IsMalTsev op) (hdom : PreservesRelation op dom)
    (hcong : ∀ l < 2 * K, LabelCongruence op dom (lab l))
    (hpair : ∀ k < K, PreservesRelation op (fun z => dom z ∧ lab (2 * k) z = lab (2 * k + 1) z))
    (j : ℕ) : PreservesRelation op (GateRel dom lab K j) := by
  intro a b c ha hb hc
  have da := dom_of_gateRel dom lab K ha
  have db := dom_of_gateRel dom lab K hb
  have dc := dom_of_gateRel dom lab K hc
  have dz := hdom a b c da db dc
  have fibre (l : ℕ) (hl : l < 2 * K) {v : ℕ} (ea : (lab l a).val = v)
      (eb : (lab l b).val = v) (ec : (lab l c).val = v) :
      (lab l (fun i => op (a i) (b i) (c i))).val = v := by
    have eq := hcong l hl a b c a a a da db dc da da da rfl
      (Fin.ext (eb.trans ea.symm)) (Fin.ext (ec.trans ea.symm))
    have idem : tupleTernaryOperation op a a a = a := funext fun i => malTsev.1 (a i) (a i)
    rw [idem] at eq
    exact (congrArg Fin.val eq).trans ea
  unfold GateRel Summation.GateRel at ha hb hc ⊢
  split_ifs at ha hb hc ⊢ with h0 hk ha' hb'
  · exact dz
  · exact ⟨dz, fibre (2 * ((j - 1) / (2 * q + 1))) (by omega) ha.2 hb.2 hc.2⟩
  · exact ⟨dz, fibre (2 * ((j - 1) / (2 * q + 1))) (by omega) ha.2.1 hb.2.1 hc.2.1,
      fibre (2 * ((j - 1) / (2 * q + 1)) + 1) (by omega) ha.2.2 hb.2.2 hc.2.2⟩
  · exact hpair _ hk a b c ha hb hc
  · exact ⟨dz, fun k h => (hpair k h a b c ⟨da, ha.2 k h⟩ ⟨db, hb.2 k h⟩ ⟨dc, hc.2 k h⟩).2⟩

end Relations

variable {C : Type} {bits : BitEncoding C} {n d q : ℕ} {op : Fin d → Fin d → Fin d → Fin d}
  {dom : (Fin n → Fin d) → Prop} {lab : ℕ → (Fin n → Fin d) → Fin q} {K : ℕ}
  {query : Program ((C × ℕ) × List (Fin d)) (Fin q)
    (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding d))) (finBitEncoding q)}
  {c : C} {domCode : RecordFrameCode d}

/-- The original equality-gate program works with a separate label alphabet. -/
theorem gateDefs_hyps (malTsev : IsMalTsev op) (hdomFor : RecordFrameFor dom domCode)
    (hdomClosed : PreservesRelation op dom)
    (hcong : ∀ l < 2 * K, LabelCongruence op dom (lab l))
    (hpair : ∀ k < K, PreservesRelation op (fun z => dom z ∧ lab (2 * k) z = lab (2 * k + 1) z))
    (hread : ∀ l < 2 * K, ∀ a, dom a → query.run ((c, l), List.ofFn a) = lab l a) :
    FoldHyps op dom (fun _ _ => False) lab query c domCode [] (gateDefs q K) := by
  refine foldHyps_of_denote hdomFor hdomClosed (gateDefs_denotes dom lab K)
    (fun i _ _ => gateRel_preserved dom lab K malTsev hdomClosed hcong hpair i)
    (fun i hi ref href => ?_)
    (fun i hi ref href a ha => hread _ (mem_gateDefs_label (List.getElem_mem hi) href) a
      (dom_of_gateRel dom lab K ha))
  intro a b c' a' b' c'' ha hb hc ha' hb' hc'
  exact hcong _ (mem_gateDefs_label (List.getElem_mem hi) href) a b c' a' b' c''
    (dom_of_gateRel dom lab K ha) (dom_of_gateRel dom lab K hb) (dom_of_gateRel dom lab K hc)
    (dom_of_gateRel dom lab K ha') (dom_of_gateRel dom lab K hb') (dom_of_gateRel dom lab K hc')


end SymPlGH.Evaluation.Summation.CheckFold
