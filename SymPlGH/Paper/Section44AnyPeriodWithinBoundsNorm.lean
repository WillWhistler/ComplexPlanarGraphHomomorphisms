module

public import SymPlGH.Paper.Section44WithinBoundsNorm
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsMatsComp
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsVB1

/-!
# The norm bound of the shapes within the bounds at candidate data of any period

The bounds of Table 45.bounds and of rules (VB1) to (VB5) of Section 41.4 for the sorted odd branch are computed from the order `n` and the period `2^t` of the weighted Hadamard matrix of the candidate data (Section 44.1). Here they are formed at the index `t` of the candidate data themselves: the integers `candIntsAny c w` have the tag period `2^(t+1)` of the candidate `w`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language

/-! ### Small facts -/

/-! ### The base quantities -/

section Base

variable (c : SheetCode) (w : PrimCert)

/-- The matrices (VB1). -/
def bMAny : ℕ := matsN0Any c w + bNu w + 2 * bNu w * bO w + bGS w + bWn w
end Base

/-! ### Stage one: the shape without its generators, queries and further identities -/

section StageShape

variable {s : Shape} {n M : ℕ}

end StageShape

/-! ### Stage one: the grading part -/

section StageGraded

variable {s : Shape} {g : GPart}

end StageGraded

/-! ### What validity gives -/

section Valid

variable {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart}

end Valid

/-! ### The base facts of a certificate within the bounds -/

/-- The numbers of a certificate within the bounds that the later stages read. -/
structure WBBaseFactsAny (c : SheetCode) (w : PrimCert) (s : Shape) (g : GPart) : Prop where
  kdim : s.kdim ≤ bNu w
  dimsLen : s.dims.length ≤ bDl w
  dim : ∀ i, s.dim i ≤ bDm w
  facLen : g.fac.length ≤ bF w
  facLe : ∀ o ∈ g.fac, o ≤ bFo w
  rulesLen : (allRules g.fac).length ≤ bRA w
  rulesLe : ∀ r ∈ allRules g.fac, tyNorm ruleCT r ≤ bRA w
  brg : g.brg.length ≤ bNu w
  ans : g.ans.length ≤ bAns w
  outerLen : g.outer.length ≤ bO w
  outerLe : ∀ o ∈ g.outer, o.1 ≤ bOD w
  letter : ∀ x, letterSize s g x ≤ bLS w
  cdim : ∀ x, s.cdim x ≤ bLS w
  nO : s.dims.length + g.outer.length ≤ bNO w
  lets : g.lets.length ≤ 2 * bF w
  wraps : g.wraps.length ≤ bWn w
  wrapTerms : ∀ wr ∈ g.wraps, wr.2.2.length ≤ bWS w
  ruleTerms : ∀ r ∈ g.rules, r.2.1.2.length ≤ bPS w
  ansTerms : ∀ a ∈ g.ans, a.2.2.1.2.length ≤ bPS w
  rules : g.rules.length ≤ bRA w
  slots : gSlotCount g ≤ bGS w
  mats : s.mats.length ≤ bMAny c w

theorem wbBaseFacts_ofAny {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {lay lay' : Cols.ColsLayout}
    (hV : VB1AtAny c w s g lay (dCarried w.n)) (hR : PrintedRows13to26 w.n (printedPeriod w) s lay' g) :
    WBBaseFactsAny c w s g := by
  have hK : s.kdim ≤ bNu w := hR.kdim_le
  have hDl : s.dims.length ≤ bDl w := dims_length_le hR.nrem_le hR.nsym_le
  have hDm : ∀ i, s.dim i ≤ bDm w := shape_dim_le_printed hR.exDim_le hR.remDim_le
  have hfl : g.fac.length ≤ bF w := hR.factors_le
  have hfn : tyNorm (.list .nat) g.fac ≤ bF w * (bFo w + 1) := tyNorm_list_le_mul hfl hR.order_le
  have hra := le_maxEnum (.list .nat) (fun fac => tyNorm (.list ruleCT) (allRules fac)) hfn
  have hRA : (allRules g.fac).length ≤ bRA w := (length_le_tyNorm (a := ruleCT) _).trans hra
  have hRA' : ∀ r ∈ allRules g.fac, tyNorm ruleCT r ≤ bRA w := fun r hr => (tyNorm_le_of_mem hr).trans hra
  have hbrg : g.brg.length ≤ bNu w := hR.components_le
  have hans : g.ans.length ≤ bAns w := by
    have := hV.ans.1
    have h2 : g.brg.length ^ 2 ≤ bNu w ^ 2 := Nat.pow_le_pow_left hbrg 2
    unfold bAns; omega
  have hO : g.outer.length ≤ bO w := by
    have h1 := hV.outer.1.length_eq
    have h2 := hV.outer.1.outerN_le
    unfold bO
    omega
  have hOD : ∀ o ∈ g.outer, o.1 ≤ bOD w := outer_size_le hV.outer.1 hV.proof
  have hcd : ∀ x, s.cdim x ≤ bLS w := by
    intro x
    unfold Shape.cdim bLS
    split_ifs
    · omega
    · have := hDm (x - 1); omega
  have hLS : ∀ x, letterSize s g x ≤ bLS w := letterSize_le_printed hK hDm hOD
  have hlets : g.lets.length ≤ 2 * bF w := hV.lets.trans (by omega)
  have hwr : g.wraps.length ≤ bWn w := by
    have := hV.wraps
    have h2 : g.lets.length * (s.dims.length + 1) ≤ 2 * bF w * (bDl w + 1) := Nat.mul_le_mul hlets (by omega)
    unfold bWn; omega
  have hws : ∀ wr ∈ g.wraps, wr.2.2.length ≤ bWS w := by
    intro wr hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
    have hd := hR.wrapDims.2 i hi
    rw [List.getD_eq_getElem _ _ hi] at hd
    have h1 := le_of_vb2Slots hd.2.1
    have h2 := hd.2.2.trans (wrapSize_le hLS hcd _)
    have h3 : wrapDim s g i ^ 2 ≤ bLS w ^ 6 :=
      calc _ ≤ (bLS w ^ 3) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = bLS w ^ 6 := by ring
    unfold bWS; omega
  have hps : ∀ r ∈ g.rules, r.2.1.2.length ≤ bPS w := by
    intro r hr
    have h1 := le_of_vb2Slots (hR.ruleTerms_le r hr)
    have h2 := presSize_le_of_single hLS (hV.presLen.1 r hr).le
    have h3 := Nat.pow_le_pow_left h2 2
    unfold bPS; omega
  have hpa : ∀ a ∈ g.ans, a.2.2.1.2.length ≤ bPS w := by
    intro a ha
    have h1 := le_of_vb2Slots (hR.ansTerms_le a ha)
    have h2 := presSize_le_of_single hLS (hV.presLen.2 a ha)
    have h3 := Nat.pow_le_pow_left h2 2
    unfold bPS; omega
  have hrl : g.rules.length ≤ bRA w := hV.rules.trans hRA
  have hgs : gSlotCount g ≤ bGS w := by
    unfold gSlotCount bGS
    have e1 := wb_sum_map_le (fun wr : WrapC => wr.2.2.length) hwr hws
    have e2 := wb_sum_map_le (fun r : RulC => r.2.1.2.length + 3) hrl fun r hr => Nat.add_le_add_right (hps r hr) 3
    have e3 := wb_sum_map_le (fun a : AnsC => a.2.2.1.2.length + 3) hans fun a ha => Nat.add_le_add_right (hpa a ha) 3
    omega
  have hM : s.mats.length ≤ bMAny c w := by
    have h1 := hV.mats_len
    have h2 : 2 * s.kdim * g.outer.length ≤ 2 * bNu w * bO w := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hK) hO
    unfold bMAny; omega
  exact ⟨hK, hDl, hDm, hfl, hR.order_le, hRA, hRA', hbrg, hans, hO, hOD, hLS, hcd, by unfold bNO; omega, hlets,
    hwr, hws, hps, hpa, hrl, hgs, hM⟩

/-! ### Stage one: the bound -/

/-- The bound of stage one on the shape. -/
def bShape1Any (c : SheetCode) (w : PrimCert) : ℕ :=
  bDl w * (bDm w + 1) + 2 + bMAny c w * (2 * slotSizeBAny c w + bUC w + bLit c w + 1 + 1) +
    2 * (2 * (bMAny c w + 1) + 1) + 2 * (nRem w.n * (bMAny c w + 1) + 1) +
    nRk w.n * (2 * nRem w.n + (6 * bLL w + 1) + bMAny c w + 1) +
    (nRem w.n + 1) * (nRem w.n * (2 ^ (2 * nPrime w.n) * (nRem w.n + (6 * nCmp w.n + 1) + bMAny c w + 1) + 1) + 1) +
    (2 + bNu w * vb4Sum (dEx w.n) (bLL w)) * (6 * bLL w + 2 + bMAny c w + 1) + bNu w +
    2 * ((bDl w + 1) * (bNu w * (bMAny c w + 1) + 1))

theorem shapeOne_leAny {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {lay lay' : Cols.ColsLayout}
    (hV : VB1AtAny c w s g lay (dCarried w.n)) (hR : PrintedRows13to26 w.n (printedPeriod w) s lay' g)
    (hB : WBBaseFactsAny c w s g) : tyNorm Prog.shapeT (coreA s) ≤ bShape1Any c w := by
  rw [tyNorm_coreA]
  have hM := hB.mats
  have e1 : tyNorm (.list .nat) s.dims ≤ bDl w * (bDm w + 1) :=
    tyNorm_dims_le hR.nrem_le hR.nsym_le hR.exDim_le hR.remDim_le
  have e2 : tyNorm (.list Prog.slotT) s.mats ≤ bMAny c w * (2 * slotSizeBAny c w + bUC w + bLit c w + 1 + 1) := by
    refine tyNorm_mats_le hM (fun m hm => ?_) (fun i hi => ?_)
    · obtain ⟨h1, h2, h3⟩ := hV.mats_entries m hm
      refine ⟨h1, h2, ?_⟩
      rcases h3 with h | h | ⟨lit, h, hl⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨lit, hl, tyNorm_le_of_mem h⟩)
    · have hp : tyNorm (.prod .nat .nat) ((s.kdim, i) : ℕ × ℕ) ≤ 2 * bNu w := by
        show s.kdim + i ≤ _
        have := hB.kdim; omega
      exact le_maxEnum (.prod .nat .nat) (fun p => tyNorm (.list (.list Prog.numT)) (unitCol p.1 p.2)) hp
  have e3 : tyNorm (.list (.list .nat)) s.swaps ≤ 2 * (2 * (bMAny c w + 1) + 1) :=
    tyNorm_table_le' hM hR.nsym_le hR.nsym_le hV.swaps
  have e4 : tyNorm (.list (.list .nat)) s.remPass ≤ 2 * (nRem w.n * (bMAny c w + 1) + 1) :=
    tyNorm_table_le' hM hR.nsym_le hR.nrem_le hV.remPass
  have e5 : tyNorm (.list Prog.bmT) s.bmaps ≤ nRk w.n * (2 * nRem w.n + (6 * bLL w + 1) + bMAny c w + 1) :=
    tyNorm_bmaps_le hR.listed_le hM hR.nrem_le hV.bmaps fun b hb => ⟨hV.symToks.1 b hb, hR.listedLen_le b hb⟩
  have e6 : tyNorm (.list (.list (.list Prog.eblT))) s.eblocks ≤
      (nRem w.n + 1) * (nRem w.n * (2 ^ (2 * nPrime w.n) * (nRem w.n + (6 * nCmp w.n + 1) + bMAny c w + 1) + 1) + 1) :=
    tyNorm_eblocks_le hM hR.nrem_le hV.eblocks hR.cmpTerms_le
      fun row hr blk hb x hx => ⟨hV.symToks.2 row hr blk hb x hx, hR.cmp_le row hr blk hb x hx⟩
  have hsg : s.symGens.length ≤ 2 + bNu w * vb4Sum (dEx w.n) (bLL w) := by
    have h1 := hR.further_le
    rw [← vb4Sum_eq] at h1
    have h2 : s.kdim * vb4Sum (exDimOf s) (lenListed w.n (printedPeriod w)) ≤ bNu w * vb4Sum (dEx w.n) (bLL w) :=
      Nat.mul_le_mul hB.kdim (vb4Sum_mono (exDimOf_le hR.exDim_le) _)
    have h3 : s.symGens.length ≤ (s.symGens.drop 2).length + 2 := by rw [List.length_drop]; omega
    omega
  have e7 : tyNorm (.list Prog.genT) s.symGens ≤ (2 + bNu w * vb4Sum (dEx w.n) (bLL w)) * (6 * bLL w + 2 + bMAny c w + 1) :=
    tyNorm_symGens_le hsg hM hV.symGens hR.furtherLen_le
  have e8 : tyNorm (.list (.list .nat)) s.actL ≤ (bDl w + 1) * (bNu w * (bMAny c w + 1) + 1) :=
    tyNorm_table_le' hM (by have := hB.dimsLen; omega) hB.kdim hV.actL
  have e9 : tyNorm (.list (.list .nat)) s.actR ≤ (bDl w + 1) * (bNu w * (bMAny c w + 1) + 1) :=
    tyNorm_table_le' hM (by have := hB.dimsLen; omega) hB.kdim hV.actR
  have hk := hB.kdim
  have hn := hR.nsym_le
  unfold bShape1Any
  omega

/-! ### Stage one: the grading part -/

section GSlots

variable {g : GPart} {k : ℕ}

end GSlots

/-- The bound of stage one on the grading part. -/
def bGAny (c : SheetCode) (w : PrimCert) : ℕ :=
  bF w * (bFo w + 1) + bO w * (bOD w + 2 * (bNu w * (bMAny c w + 1)) + 1) + bNu w * (bMAny c w + 1) +
    2 * bF w * (bF w + 2 * bNO w + 4 * bMAny c w + 1) +
    bWn w * (2 * bF w + bDl w + bWS w * (lCj w.n (printedPeriod w) * (bDl w + 1) + bMAny c w + 1) + 1) +
    bRA w * (bRA w + ((bNO w + 1) + bPS w * (lRel w.n (printedPeriod w) * (bDl w + 1) + bMAny c w + 1)) +
      3 * bMAny c w + 1) +
    bAns w * (4 * (bNO w + 1) + (lGw w.n (printedPeriod w) + bF w) +
      ((bNO w + 1) + bPS w * (lRel w.n (printedPeriod w) * (bDl w + 1) + bMAny c w + 1)) + 3 * bMAny c w + 1) +
    bNu w * (2 * bMAny c w + bNu w + 2 * bNO w + 1)

theorem gOne_leAny {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {lay lay' : Cols.ColsLayout}
    (hV : VB1AtAny c w s g lay (dCarried w.n)) (hR : PrintedRows13to26 w.n (printedPeriod w) s lay' g)
    (hB : WBBaseFactsAny c w s g) (hG : GValid s g) : tyNorm gPartT g ≤ bGAny c w := by
  rw [tyNorm_gPart]
  have hM := hB.mats
  have hsl : ∀ k ∈ gSlots g, k < bMAny c w := fun k hk => (hV.slots_lt.2 k hk).trans_le hM
  have hNO := hB.nO
  have e1 : tyNorm (.list .nat) g.fac ≤ bF w * (bFo w + 1) := tyNorm_list_le_mul hB.facLen hB.facLe
  have e2 : tyNorm (.list (.prod .nat (.prod (.list .nat) (.list .nat)))) g.outer ≤
      bO w * (bOD w + 2 * (bNu w * (bMAny c w + 1)) + 1) := by
    refine tyNorm_list_le_mul (m := bOD w + 2 * (bNu w * (bMAny c w + 1))) hB.outerLen
      fun (o : ℕ × List ℕ × List ℕ) ho => ?_
    have h1 := hB.outerLe o ho
    obtain ⟨hl1, hl2⟩ := hV.outer.2 o ho
    have h2 : tyNorm (.list .nat) o.2.1 ≤ bNu w * (bMAny c w + 1) :=
      tyNorm_list_le_mul (hl1.le.trans hB.kdim) fun x hx => (hsl x (mem_gSlots_outer ho (List.mem_append_left _ hx))).le
    have h3 : tyNorm (.list .nat) o.2.2 ≤ bNu w * (bMAny c w + 1) :=
      tyNorm_list_le_mul (hl2.le.trans hB.kdim) fun x hx => (hsl x (mem_gSlots_outer ho (List.mem_append_right _ hx))).le
    show o.1 + (tyNorm (.list .nat) o.2.1 + tyNorm (.list .nat) o.2.2) ≤ _
    omega
  have e3 : tyNorm (.list .nat) g.basis ≤ bNu w * (bMAny c w + 1) :=
    tyNorm_list_le_mul (hV.basis.le.trans hB.kdim) fun x hx => (hsl x (mem_gSlots_basis hx)).le
  have e4 : tyNorm (.list (.prod letCT (.prod (.prod .nat .nat) (.prod (.prod .nat (.prod .nat .nat)) .nat)))) g.lets ≤
      2 * bF w * (bF w + 2 * bNO w + 4 * bMAny c w + 1) := by
    refine tyNorm_list_le_mul (m := bF w + 2 * bNO w + 4 * bMAny c w) hB.lets
      fun (ℓ : (ℕ × Bool) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ) hℓ => ?_
    have h1 := mem_allLets (hV.gKeys.1 ℓ hℓ)
    have h2 := hG.letc ℓ hℓ
    have k1 := hsl _ (mem_gSlots_let (k := ℓ.2.2.1.1) hℓ (by simp))
    have k2 := hsl _ (mem_gSlots_let (k := ℓ.2.2.1.2.1) hℓ (by simp))
    have k3 := hsl _ (mem_gSlots_let (k := ℓ.2.2.1.2.2) hℓ (by simp))
    have k4 := hsl _ (mem_gSlots_let (k := ℓ.2.2.2) hℓ (by simp))
    have hf := hB.facLen
    show ℓ.1.1 + 0 + (ℓ.2.1.1 + ℓ.2.1.2 + (ℓ.2.2.1.1 + (ℓ.2.2.1.2.1 + ℓ.2.2.1.2.2) + ℓ.2.2.2)) ≤ _
    simp only [Graded.lS, Graded.lSb] at h2
    omega
  have e5 : tyNorm (.list (.prod .nat (.prod .nat (.list sumCT)))) g.wraps ≤
      bWn w * (2 * bF w + bDl w + bWS w * (lCj w.n (printedPeriod w) * (bDl w + 1) + bMAny c w + 1) + 1) := by
    refine tyNorm_list_le_mul (m := 2 * bF w + bDl w + bWS w * (lCj w.n (printedPeriod w) * (bDl w + 1) + bMAny c w + 1))
      hB.wraps fun (wr : ℕ × ℕ × List (List ℕ × ℕ)) hw => ?_
    obtain ⟨h1, h2⟩ := hV.gKeys.2.2 wr hw
    have h3 : tyNorm (.list sumCT) wr.2.2 ≤ bWS w * (lCj w.n (printedPeriod w) * (bDl w + 1) + bMAny c w + 1) :=
      tyNorm_sums_le (hB.wrapTerms wr hw) (fun x hx => hR.conj_le wr hw x hx)
        (fun x hx c hc => (hG.wle wr hw x hx c hc).trans hB.dimsLen) fun x hx => hsl _ (mem_gSlots_wrap hw hx)
    have hl := hB.lets
    have hd := hB.dimsLen
    show wr.1 + (wr.2.1 + tyNorm (.list sumCT) wr.2.2) ≤ _
    omega
  have hpres : ∀ (p : PresC), p.1.length ≤ 1 → (∀ c ∈ p.1, c ≤ s.dims.length + g.outer.length) →
      p.2.length ≤ bPS w → (∀ x ∈ p.2, x.1.length ≤ lRel w.n (printedPeriod w)) →
      (∀ x ∈ p.2, ∀ c ∈ x.1, c ≤ s.dims.length) → (∀ x ∈ p.2, x.2 < bMAny c w) →
      tyNorm presCT p ≤ (bNO w + 1) + bPS w * (lRel w.n (printedPeriod w) * (bDl w + 1) + bMAny c w + 1) :=
    fun p h1 h2 h3 h4 h5 h6 => tyNorm_pres_le h1 (fun c hc => (h2 c hc).trans hNO) h3 h4
      (fun x hx c hc => (h5 x hx c hc).trans hB.dimsLen) h6
  have e6 : tyNorm (.list (.prod ruleCT (.prod presCT (.prod .nat (.prod .nat .nat))))) g.rules ≤
      bRA w * (bRA w + ((bNO w + 1) + bPS w * (lRel w.n (printedPeriod w) * (bDl w + 1) + bMAny c w + 1)) +
        3 * bMAny c w + 1) := by
    refine tyNorm_list_le_mul (m := bRA w + ((bNO w + 1) + bPS w * (lRel w.n (printedPeriod w) * (bDl w + 1) +
      bMAny c w + 1)) + 3 * bMAny c w) hB.rules fun (r : RuleC × PresC × ℕ × ℕ × ℕ) hr => ?_
    have h1 := hB.rulesLe r.1 (hV.gKeys.2.1 r hr)
    have h2 := hpres r.2.1 (hV.presLen.1 r hr).le (hG.robj r hr) (hB.ruleTerms r hr) (fun x hx => hR.rel_le r hr x.1
      (List.mem_map_of_mem hx)) (hG.rle r hr) fun x hx => hsl _ (mem_gSlots_rule hr (List.mem_append_left _
        (List.mem_map_of_mem hx)))
    have k1 := hsl _ (mem_gSlots_rule (k := r.2.2.1) hr (by simp))
    have k2 := hsl _ (mem_gSlots_rule (k := r.2.2.2.1) hr (by simp))
    have k3 := hsl _ (mem_gSlots_rule (k := r.2.2.2.2) hr (by simp))
    show tyNorm ruleCT r.1 + (tyNorm presCT r.2.1 + (r.2.2.1 + (r.2.2.2.1 + r.2.2.2.2))) ≤ _
    omega
  have e7 : tyNorm (.list (.prod (.list .nat) (.prod (.list .int) (.prod presCT (.prod .nat (.prod .nat .nat))))))
      g.ans ≤ bAns w * (4 * (bNO w + 1) + (lGw w.n (printedPeriod w) + bF w) +
      ((bNO w + 1) + bPS w * (lRel w.n (printedPeriod w) * (bDl w + 1) + bMAny c w + 1)) + 3 * bMAny c w + 1) := by
    refine tyNorm_list_le_mul (m := 4 * (bNO w + 1) + (lGw w.n (printedPeriod w) + bF w) +
      ((bNO w + 1) + bPS w * (lRel w.n (printedPeriod w) * (bDl w + 1) + bMAny c w + 1)) + 3 * bMAny c w) hB.ans
      fun (a : List ℕ × List ℤ × PresC × ℕ × ℕ × ℕ) ha => ?_
    obtain ⟨ha1, ha2, ha3⟩ := hG.ans a ha
    have h1 : tyNorm (.list .nat) a.1 ≤ 4 * (bNO w + 1) :=
      tyNorm_list_le_mul (hV.ans.2 a ha).1 fun c hc => (ha1 c hc).trans hNO
    have h2 : tyNorm (.list .int) a.2.1 ≤ lGw w.n (printedPeriod w) + bF w := by
      rw [tyNorm_exps_le]
      have := hR.gradeWord_le a ha
      have := (hV.ans.2 a ha).2
      have := hB.facLen
      omega
    have h3 := hpres a.2.2.1 (hV.presLen.2 a ha) ha2 (hB.ansTerms a ha) (fun x hx => hR.carried_le a ha x.1
      (List.mem_map_of_mem hx)) ha3 fun x hx => hsl _ (mem_gSlots_ans ha (List.mem_append_left _
        (List.mem_map_of_mem hx)))
    have k1 := hsl _ (mem_gSlots_ans (k := a.2.2.2.1) ha (by simp))
    have k2 := hsl _ (mem_gSlots_ans (k := a.2.2.2.2.1) ha (by simp))
    have k3 := hsl _ (mem_gSlots_ans (k := a.2.2.2.2.2) ha (by simp))
    show tyNorm (.list .nat) a.1 + (tyNorm (.list .int) a.2.1 + (tyNorm presCT a.2.2.1 +
      (a.2.2.2.1 + (a.2.2.2.2.1 + a.2.2.2.2.2)))) ≤ _
    omega
  have e8 : tyNorm (.list (.prod .nat (.prod .nat (.prod (.prod .nat .nat) .nat)))) g.brg ≤
      bNu w * (2 * bMAny c w + bNu w + 2 * bNO w + 1) := by
    refine tyNorm_list_le_mul (m := 2 * bMAny c w + bNu w + 2 * bNO w) hB.brg fun (b : ℕ × ℕ × (ℕ × ℕ) × ℕ) hb => ?_
    obtain ⟨h1, h2, h3⟩ := hG.brg b hb
    have k1 := hsl _ (mem_gSlots_brg (k := b.1) hb (by simp))
    have k2 := hsl _ (mem_gSlots_brg (k := b.2.2.2) hb (by simp))
    have := hB.brg
    show b.1 + (b.2.1 + (b.2.2.1.1 + b.2.2.1.2 + b.2.2.2)) ≤ _
    omega
  have e9 : tyNorm (.list (.list (.prod .nat (.prod .nat (.list .nat))))) g.mems = 0 := by
    rw [hV.mems_nil]; rfl
  unfold bGAny
  omega

/-! ### Stage one: the layout without its rows -/

/-- The bound of stage one on the layout without its rows. -/
def bLayAny (c : SheetCode) (w : PrimCert) : ℕ :=
  2 * bMAny c w + 2 * (bMAny c w + 3) + bNu w * (bMAny c w + 1) + 2 * (bNO w + 1 + bMAny c w + 1) +
    (nRep w.n (printedPeriod w) + 1) * (bMAny c w + lRep w.n (printedPeriod w) * (bNO w + 1) + 1) +
    2 * 2 ^ ((ccOf c w).1 + 1) + 2 * (2 * bMAny c w + 4 + 1)

theorem layOne_leAny {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {lay : Cols.ColsLayout}
    (hv : oddSpecP.valid c (oddSpecP.fill (s, g, w)) = true) (hl : s.layout Cols.ColsLayout = some lay)
    (hV : VB1AtAny c w s g lay (dCarried w.n)) (hB : WBBaseFactsAny c w s g) :
    tyNorm OddPal.Prog.colsLayT (eraseRows lay) ≤ bLayAny c w := by
  obtain ⟨hcu, ⟨htl, ht0⟩, him⟩ := lay_cups_printed hv hl hV.layCups hV.layImages
  rw [tyNorm_lay]
  have hM := hB.mats
  have hsl : ∀ k ∈ laySlots lay, k < bMAny c w := fun k hk => (hV.slots_lt.1 k hk).trans_le hM
  have hNO : (layShape s g).dims.length ≤ bNO w := (layShape_dims_le s g).trans hB.nO
  have k1 := hsl lay.1.1 List.mem_cons_self
  have k2 := hsl lay.1.2.1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have e1 : tyNorm (.list (.prod .nat (.prod .nat .nat))) lay.1.2.2.1 ≤ 2 * (bMAny c w + 3) := by
    refine tyNorm_list_le_mul (m := bMAny c w + 2) hV.layCups.le fun (cu : ℕ × ℕ × ℕ) h => ?_
    have := hsl _ (mem_laySlots_cup h)
    have := hcu cu h
    show cu.1 + (cu.2.1 + cu.2.2) ≤ _
    omega
  have e2 : tyNorm (.list .nat) lay.1.2.2.2.1 ≤ bNu w * (bMAny c w + 1) :=
    tyNorm_list_le_mul (hV.layBasis.1.le.trans hB.kdim) fun k hk => (hsl k (mem_laySlots_basis hk)).le
  have e3 : tyNorm (.list (.prod (.list .nat) .nat)) lay.1.2.2.2.2 ≤ 2 * (bNO w + 1 + bMAny c w + 1) := by
    refine tyNorm_list_le_mul (m := bNO w + 1 + bMAny c w) hV.layLits.le fun (x : List ℕ × ℕ) h => ?_
    obtain ⟨h1, h2⟩ := hV.layWords.1 x h
    have h3 : tyNorm (.list .nat) x.1 ≤ 1 * (bNO w + 1) := tyNorm_list_le_mul h1.le fun c hc => (h2 c hc).trans hNO
    have := hsl _ (mem_laySlots_lit h)
    show tyNorm (.list .nat) x.1 + x.2 ≤ _
    omega
  have e4 : tyNorm (.list (.prod .nat (.list .nat))) lay.2.1 ≤
      (nRep w.n (printedPeriod w) + 1) * (bMAny c w + lRep w.n (printedPeriod w) * (bNO w + 1) + 1) := by
    refine tyNorm_list_le_mul (m := bMAny c w + lRep w.n (printedPeriod w) * (bNO w + 1)) hV.layCols.1
      fun (a : ℕ × List ℕ) h => ?_
    have h1 : tyNorm (.list .nat) a.2 ≤ lRep w.n (printedPeriod w) * (bNO w + 1) :=
      tyNorm_list_le_mul (hV.rep_le a h) fun c hc => (hV.layWords.2 a h c hc).trans hNO
    have := hsl _ (mem_laySlots_col h)
    show a.1 + tyNorm (.list .nat) a.2 ≤ _
    omega
  have e5 : tyNorm (.list .nat) lay.2.2.1 ≤ 2 * 2 ^ ((ccOf c w).1 + 1) := by
    have := tyNorm_list_le_mul (a := .nat) (n := 2 * 2 ^ ((ccOf c w).1 + 1)) (m := 0) htl.le fun i hi => (ht0 i hi).le
    omega
  have e6 : tyNorm (.list OddPal.Prog.imageT) lay.2.2.2.1 ≤ 2 * (2 * bMAny c w + 4 + 1) := by
    refine tyNorm_list_le_mul (m := 2 * bMAny c w + 4) hV.layImages.le fun (im : ℕ × ℕ × List ℕ × List ℕ) h => ?_
    obtain ⟨h1, h2⟩ := him im h
    have k1 := hsl _ (mem_laySlots_img (k := im.1) h (by simp))
    have k2 := hsl _ (mem_laySlots_img (k := im.2.1) h (by simp))
    have h3 : tyNorm (.list .nat) im.2.2.2 ≤ 4 := by rcases h2 with h2 | h2 <;> rw [h2] <;> decide
    have h4 : tyNorm (.list .nat) im.2.2.1 = 0 := by rw [h1]; rfl
    show im.1 + (im.2.1 + (tyNorm (.list .nat) im.2.2.1 + tyNorm (.list .nat) im.2.2.2)) ≤ _
    omega
  have e7 : tyNorm (.list OddPal.Prog.colRowT) (eraseRows lay).2.2.2.2 = 0 := rfl
  show lay.1.1 + (lay.1.2.1 + (tyNorm (.list (.prod .nat (.prod .nat .nat))) lay.1.2.2.1 +
      (tyNorm (.list .nat) lay.1.2.2.2.1 + tyNorm (.list (.prod (.list .nat) .nat)) lay.1.2.2.2.2))) +
    (tyNorm (.list (.prod .nat (.list .nat))) lay.2.1 + (tyNorm (.list .nat) lay.2.2.1 +
      (tyNorm (.list OddPal.Prog.imageT) lay.2.2.2.1 + tyNorm (.list OddPal.Prog.colRowT) (eraseRows lay).2.2.2.2))) ≤ _
  unfold bLayAny
  omega

/-! ### The stages -/

section Stages

variable (c : SheetCode) (w : PrimCert)

/-- **Stage one.** -/
def bStage1Any : ℕ := bShape1Any c w + bGAny c w + bLayAny c w

/-- The largest size of the rows asked for, over the first stage. -/
def bRKAny : ℕ :=
  maxEnum sglT (fun σ => tyNorm (.list rowKeyT) (reqRowKeys (layShape σ.1 σ.2.1) σ.2.2 (wbLeaves c w))) (bStage1Any c w)

/-- The terms of a row: one for each leaf and one more. -/
def bTermsAny : ℕ := OddCol.oddLeafN (candIntsAny c w) + 1

/-- **Stage two**: the rows. -/
def bStage2Any : ℕ :=
  bStage1Any c w + (1 + bCols w ^ 2 + 2 * bCols w + (wbLeaves c w).length) * (bRKAny c w + bTermsAny c w * (2 * bMAny c w + 1) + 1)

/-- The largest size of the generators of the plain calculus and of the layout, over the second stage. -/
def bGMAny : ℕ :=
  maxEnum sglT (fun σ => tyNorm (.list Prog.genT) (Shape.sharpItems σ.1) + tyNorm (.list Prog.genT) (origGens σ.2.2))
    (bStage2Any c w)

/-- The largest number of a layout, over the second stage. -/
def bHDAny : ℕ := maxEnum OddPal.Prog.colsLayT (fun lay => Encodable.encode (lay : Cols.ColsLayout)) (bStage2Any c w)

/-- **Stage three**: the generators of the whole category and the header. -/
def bStage3Any : ℕ := bStage2Any c w + bGMAny c w * (bGMAny c w + bMAny c w + 2 + 1) + (2 * bHDAny c w + 5)

/-- The largest size of the queries asked for, over the third stage. -/
def bQKAny : ℕ :=
  maxEnum sglT (fun σ => tyNorm (.list qKeyT) (reqQueryKeys w (Shape.fillUniv σ.1) σ.2.1 σ.2.2)) (bStage3Any c w)

/-- The largest size of the identities asked for, over the third stage. -/
def bIAAny : ℕ := maxEnum sglT (fun σ => tyNorm (.list Prog.extraT)
  (reqIdsAll c w σ.1 σ.2.1 σ.2.2 ++ dimIdsAll (Shape.fillUniv σ.1) σ.2.1)) (bStage3Any c w)

/-- **The bound on the shapes within the bounds** of Theorem 44.4 at the code `c` and the certificate `w` of
Lemma 45.1. -/
def withinBndAny : ℕ := bStage3Any c w + bQKAny c w * (bQKAny c w + 1) + bIAAny c w * (bIAAny c w + 1)

end Stages

/-! ### The bound -/

/-- **A valid certificate within the bounds has size at most `withinBndAny c w`** (Theorem 44.4: the list of the
valid shapes within the bounds is finite and computed from the code and the certificate of Lemma 45.1). -/
theorem norm_le_withinBndAny {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart}
    (hv : oddSpecP.valid c (oddSpecP.fill (s, g, w)) = true) (hR : PrintedRowsCert (s, g, w))
    (hW : WithinVB1Any (dCarried w.n) c (s, g, w)) : tyNorm Prog.shapeT s + tyNorm gPartT g ≤ withinBndAny c w := by
  obtain ⟨lay, hl, hV⟩ := hW
  obtain ⟨lay', -, hr⟩ := hR
  replace hl : s.layout Cols.ColsLayout = some lay := hl
  replace hV : VB1AtAny c w s g lay (dCarried w.n) := hV
  replace hr : PrintedRows13to26 w.n (printedPeriod w) s lay' g := hr
  have hB := wbBaseFacts_ofAny hV hr
  have hG := gValid_of (valid_parts hv).2 hV.rules
  have hM := hB.mats
  -- stage one
  have h1 : tyNorm sglT ((coreA s, g, eraseRows lay) : Shape × GPart × Cols.ColsLayout) ≤ bStage1Any c w := by
    rw [tyNorm_sgl]
    have := shapeOne_leAny hV hr hB
    have := gOne_leAny hV hr hB hG
    have := layOne_leAny hv hl hV hB
    unfold bStage1Any
    omega
  -- stage two: the rows
  have hrk : tyNorm (.list rowKeyT) (reqRowKeys (layShape s g) lay (wbLeaves c w)) ≤ bRKAny c w := by
    have := le_maxEnum sglT (fun σ => tyNorm (.list rowKeyT) (reqRowKeys (layShape σ.1 σ.2.1) σ.2.2 (wbLeaves c w))) h1
    simp only [reqRowKeys_coreA] at this
    exact this
  have hcols : lay.2.1.length ≤ bCols w := hV.layCols.1
  have hrows : tyNorm (.list OddPal.Prog.colRowT) lay.2.2.2.2 ≤
      (1 + bCols w ^ 2 + 2 * bCols w + (wbLeaves c w).length) * (bRKAny c w + bTermsAny c w * (2 * bMAny c w + 1) + 1) := by
    have hcnt : lay.2.2.2.2.length ≤ 1 + bCols w ^ 2 + 2 * bCols w + (wbLeaves c w).length := by
      have h0 := hV.layRows.1
      have h2 : lay.2.1.length ^ 2 ≤ bCols w ^ 2 := Nat.pow_le_pow_left hcols 2
      have h3 : (OddPal.oddLeafD ((cycOf c w).getD default)).length = (wbLeaves c w).length := rfl
      omega
    refine tyNorm_list_le_mul (m := bRKAny c w + bTermsAny c w * (2 * bMAny c w + 1)) hcnt
      fun (r : List MTok × List ℕ × List (ℕ × ℕ)) hrr => ?_
    obtain ⟨hk, ht⟩ := hV.layRowKeys r hrr
    have e1 : tyNorm rowKeyT (r.1, r.2.1) ≤ bRKAny c w := (tyNorm_le_of_mem hk).trans hrk
    have e2 : tyNorm (.list (.prod .nat .nat)) r.2.2 ≤ bTermsAny c w * (2 * bMAny c w + 1) := by
      refine tyNorm_list_le_mul (m := 2 * bMAny c w) (hV.layRows.2 r hrr).1
        fun (t : ℕ × ℕ) htt => ?_
      have k1 := ((hV.layRows.2 r hrr).2 t htt).trans_le hM
      obtain ⟨a, ha, hat⟩ := List.mem_map.1 (ht t htt)
      have k2 := (hV.slots_lt.1 _ (mem_laySlots_col ha)).trans_le hM
      rw [hat] at k2
      show t.1 + t.2 ≤ _
      omega
    show tyNorm (.list Prog.mtokT) r.1 + (tyNorm (.list .nat) r.2.1 + tyNorm (.list (.prod .nat .nat)) r.2.2) ≤ _
    have : tyNorm rowKeyT (r.1, r.2.1) = tyNorm (.list Prog.mtokT) r.1 + tyNorm (.list .nat) r.2.1 := rfl
    omega
  have h2 : tyNorm sglT ((coreA s, g, lay) : Shape × GPart × Cols.ColsLayout) ≤ bStage2Any c w := by
    rw [tyNorm_sgl] at h1 ⊢
    rw [tyNorm_lay_split]
    unfold bStage2Any
    omega
  -- stage three: the generators of the whole category and the header
  have hgm : tyNorm (.list Prog.genT) s.sharpItems + tyNorm (.list Prog.genT) (origGens lay) ≤ bGMAny c w := by
    have := le_maxEnum sglT (fun σ => tyNorm (.list Prog.genT) (Shape.sharpItems σ.1) +
      tyNorm (.list Prog.genT) (origGens σ.2.2)) h2
    simp only [sharpItems_coreA] at this
    exact this
  have hcat : tyNorm (.list Prog.genT) s.catGens ≤ bGMAny c w * (bGMAny c w + bMAny c w + 2 + 1) := by
    have hcnt : s.catGens.length ≤ bGMAny c w := by
      have := hV.catGens.1
      have := length_le_tyNorm (a := Prog.genT) s.sharpItems
      have := length_le_tyNorm (a := Prog.genT) (origGens lay)
      omega
    refine tyNorm_list_le_mul (m := bGMAny c w + bMAny c w + 2) hcnt fun (e : List ℕ × List ℕ × ℕ) he => ?_
    obtain ⟨hs, hx⟩ := hV.catGens.2 e he
    have hs' := hs.trans_le hM
    show tyNorm (.list .nat) e.1 + (tyNorm (.list .nat) e.2.1 + e.2.2) ≤ _
    rcases hx with ⟨x, hxm, h1, h2⟩ | ⟨o, hom, h1, h2, h3⟩
    · have := (tyNorm_le_of_mem (a := Prog.genT) hxm).trans (Nat.le_add_right _ (tyNorm (.list Prog.genT) (origGens lay)))
      have hxx : tyNorm Prog.genT x = tyNorm (.list .nat) x.1 + (tyNorm (.list .nat) x.2.1 + x.2.2) := rfl
      rw [h1, h2]
      omega
    · have := (tyNorm_le_of_mem (a := Prog.genT) hom).trans (Nat.le_add_left _ (tyNorm (.list Prog.genT) s.sharpItems))
      have hoo : tyNorm Prog.genT o = tyNorm (.list .nat) o.1 + (tyNorm (.list .nat) o.2.1 + o.2.2) := rfl
      have k1 := tyNorm_le_of_olc h1
      have k2 := tyNorm_le_of_olc h2
      rw [h3]
      omega
  have hhd : Encodable.encode lay ≤ bHDAny c w := by
    have : tyNorm OddPal.Prog.colsLayT lay ≤ bStage2Any c w := by rw [tyNorm_sgl] at h2; omega
    exact le_maxEnum OddPal.Prog.colsLayT (fun lay => Encodable.encode (lay : Cols.ColsLayout)) this
  obtain ⟨rest, hex, hrest⟩ := hV.header
  have h3 : tyNorm sglT ((s.withMEQ s.mats [headerPair (Encodable.encode lay)] [], g, lay) :
      Shape × GPart × Cols.ColsLayout) ≤ bStage3Any c w := by
    rw [tyNorm_sgl] at h2 ⊢
    rw [tyNorm_withMEQ_nil, tyNorm_headerPair]
    unfold bStage3Any
    omega
  -- stage four: the queries and the further identities
  have hx1 : [headerPair (Encodable.encode lay)].take 1 = s.fillUniv.extra.take 1 := by
    show _ = s.extra.take 1
    rw [hex]; rfl
  have hqk : tyNorm (.list qKeyT) (reqQueryKeys w s.fillUniv g lay) ≤ bQKAny c w := by
    have := le_maxEnum sglT (fun σ => tyNorm (.list qKeyT) (reqQueryKeys w (Shape.fillUniv σ.1) σ.2.1 σ.2.2)) h3
    have e : (s.withMEQ s.mats [headerPair (Encodable.encode lay)] []).fillUniv =
        s.fillUniv.withMEQ s.fillUniv.mats [headerPair (Encodable.encode lay)] [] := rfl
    simp only [e, reqQueryKeys_withMEQ _ _ _ _ _ _ hx1] at this
    exact this
  have hia : tyNorm (.list Prog.extraT) (reqIdsAll c w s g lay ++ dimIdsAll s.fillUniv g) ≤ bIAAny c w := by
    have := le_maxEnum sglT (fun σ => tyNorm (.list Prog.extraT)
      (reqIdsAll c w σ.1 σ.2.1 σ.2.2 ++ dimIdsAll (Shape.fillUniv σ.1) σ.2.1)) h3
    simp only [reqIdsAll_withMEQ] at this
    exact this
  have hq : tyNorm (.list Prog.queryT) s.queries ≤ bQKAny c w * (bQKAny c w + 1) := by
    obtain ⟨hnd, hkeys⟩ := hV.queries_req
    have hcnt : s.queries.length ≤ bQKAny c w := by
      have h1 := length_le_of_nodup_sub hnd fun k hk => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk
        exact (hkeys e he).2
      rw [List.length_map] at h1
      exact h1.trans ((length_le_tyNorm (a := qKeyT) _).trans hqk)
    refine tyNorm_list_le_mul (m := bQKAny c w) hcnt fun (e : List ℕ × List ℕ × List (List ℕ)) he => ?_
    have h1 := (tyNorm_le_of_mem (a := qKeyT) (hkeys e he).2).trans hqk
    have h2 := hV.queries_bare e he
    have h4 : tyNorm (.list (.list .nat)) e.2.2 = 0 := by rw [h2]; rfl
    show tyNorm (.list .nat) e.1 + (tyNorm (.list .nat) e.2.1 + tyNorm (.list (.list .nat)) e.2.2) ≤ _
    have : tyNorm qKeyT (e.1, e.2.1) = tyNorm (.list .nat) e.1 + tyNorm (.list .nat) e.2.1 := rfl
    omega
  have hrst : tyNorm (.list Prog.extraT) rest ≤ bIAAny c w * (bIAAny c w + 1) := by
    have hl := hrest.1.trans (length_le_tyNorm (a := Prog.extraT) _)
    exact tyNorm_list_le_mul (hl.trans hia) fun x hx => (tyNorm_le_of_mem (a := Prog.extraT) (hrest.2 x hx)).trans hia
  -- the sum
  have hs := tyNorm_shape_split s
  have hs0 := tyNorm_withMEQ_nil s []
  have hs1 := tyNorm_withMEQ_nil s [headerPair (Encodable.encode lay)]
  have hnil : tyNorm (.list Prog.extraT) ([] : List (List MTok × List MTok)) = 0 := rfl
  have hext : tyNorm (.list Prog.extraT) s.extra =
      tyNorm (.list Prog.extraT) [headerPair (Encodable.encode lay)] + tyNorm (.list Prog.extraT) rest := by
    rw [hex]
    rfl
  rw [tyNorm_sgl] at h3
  unfold withinBndAny
  omega

end SymPlGH.Paper.PrintedRows

